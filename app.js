/* =========================================================
   RLC / ダイオード / FET 過渡応答シミュレータ
   ========================================================= */
const $ = id => document.getElementById(id);
const canvas = $('cv');
const ctx = canvas.getContext('2d');
const tooltip = $('tip');

const UNITS = { R: ['Ω', 1], L: ['mH', 1e-3], C: ['µF', 1e-6] };
const DEFAULTS = { R: 10, L: 10, C: 100 };
const DIODE_DEFAULTS = { Is: 1e-12, n: 1, rs: 0.1 };
const FET_DEFAULTS = { fsw: 10e3, duty: 50, Ron: 0.05, Roff: 1e6 };
const VT = 0.025852;
const PRESETS = [
  'R+L+C',
  'R+(L|C)',
  '(R+L)|C',
  'R1+C1+(R2|C2)',
  'R1+L+(R2|C)',
  '(R1+C1)|(R2+C2)',
  'R+D',
  "R+D'",
  'R+C+D',
  "M+(D'|(L+(C|R)))",
  'L+(M|(D+(C|R)))',
];
const STEP_COUNT = 3000;
const MAX_WINDOW_STEPS = 60000;
const NON_FET_MAX_WINDOW_STEPS = 12000;
const SWITCH_STEPS_PER_PERIOD = 100;
const NEWTON_MAX_ITERATIONS = 60;

const state = {
  values: {},
  initial: {},
  diode: {},
  fet: { ...FET_DEFAULTS },
  selected: new Set(),
  signals: [],
  tree: null,
  elements: [],
  elementKey: '',
  result: null,
  hoverX: null,
};

/* ---------- 小さなユーティリティ ---------- */
const clamp = (value, min, max) => Math.min(max, Math.max(min, value));

const numberFrom = (element, fallback = 0) => {
  const value = parseFloat(element.value);
  return Number.isFinite(value) ? value : fallback;
};

const valueOf = (id, fallback = 0) => numberFrom($(id), fallback);

const diodeParameters = id => state.diode[id] || (state.diode[id] = { ...DIODE_DEFAULTS });

const cssVar = name => getComputedStyle(document.documentElement).getPropertyValue(name).trim();

const signalBuffer = (type, id) => type + ':' + id;

/* ---------- 式の解析 ---------- */
const normalizeExpression = source => source
  .replace(/＋/g, '+')
  .replace(/[｜∥]/g, '|')
  .replace(/\/\//g, '|')
  .replace(/（/g, '(')
  .replace(/）/g, ')')
  .replace(/[’＇`′]/g, "'")
  .replace(/\s+/g, '')
  .toUpperCase()
  .replace(/FET/g, 'M');

function parseCircuit(source) {
  const text = normalizeExpression(source);
  const seen = new Set();
  let position = 0;

  const fail = message => {
    throw new Error(message);
  };

  const expression = () => {
    const parts = [term()];
    while (text[position] === '+') {
      position += 1;
      parts.push(term());
    }
    return parts.length > 1 ? { type: 'series', parts } : parts[0];
  };

  const term = () => {
    const parts = [factor()];
    while (text[position] === '|') {
      position += 1;
      parts.push(factor());
    }
    return parts.length > 1 ? { type: 'parallel', parts } : parts[0];
  };

  const factor = () => {
    if (text[position] === '(') {
      position += 1;
      const node = expression();
      if (text[position] !== ')') fail('「)」が足りません');
      position += 1;
      return node;
    }

    const match = /^(?:[RLC]\d*|D\d*'?|M\d*)/.exec(text.slice(position));
    if (!match) {
      fail(position < text.length
        ? '「' + text[position] + '」は使えません。R・L・C・D・M と + | ( ) を使ってください'
        : '式が途中で終わっています');
    }

    position += match[0].length;
    const id = match[0];
    if (seen.has(id)) {
      fail(id + ' が2回使われています。R1, R2 のように別の名前にしてください');
    }
    seen.add(id);

    return {
      type: 'element',
      id,
      kind: id[0],
      direction: id.endsWith("'") ? -1 : 1,
    };
  };

  if (!text) fail('式を入力してください');
  const tree = expression();
  if (position < text.length) {
    fail('「' + text[position] + '」の位置で式が解釈できません');
  }
  return tree;
}

const flattenElements = node => (
  node.type === 'element' ? [node] : node.parts.flatMap(flattenElements)
);

/* ---------- 回路図 ---------- */
function layoutNode(node) {
  if (node.type === 'element') {
    node.width = 80;
    node.height = 52;
    node.ty = 32;
    return;
  }

  node.parts.forEach(layoutNode);

  if (node.type === 'series') {
    node.ty = Math.max(...node.parts.map(part => part.ty));
    node.width = node.parts.reduce((sum, part) => sum + part.width, 0);
    node.height = node.ty + Math.max(...node.parts.map(part => part.height - part.ty));
    return;
  }

  let y = 0;
  node.parts.forEach(part => {
    part.oy = y;
    y += part.height;
  });
  const last = node.parts[node.parts.length - 1];
  node.width = Math.max(...node.parts.map(part => part.width)) + 24;
  node.height = y;
  node.ty = (node.parts[0].ty + last.oy + last.ty) / 2;
}

const line = (x1, y1, x2, y2) => `<line x1="${x1}" y1="${y1}" x2="${x2}" y2="${y2}"/>`;

function drawElement(element, x, y) {
  const center = y + element.ty;

  if (element.kind === 'D') {
    const forward = element.direction > 0;
    const symbol = forward
      ? line(x, center, x + 28, center)
        + `<polygon points="${x + 28},${center - 10} ${x + 28},${center + 10} ${x + 48},${center}" fill="currentColor" stroke="none"/>`
        + line(x + 48, center - 10, x + 48, center + 10)
        + line(x + 48, center, x + 80, center)
      : line(x, center, x + 32, center)
        + line(x + 32, center - 10, x + 32, center + 10)
        + `<polygon points="${x + 52},${center - 10} ${x + 52},${center + 10} ${x + 32},${center}" fill="currentColor" stroke="none"/>`
        + line(x + 52, center, x + 80, center);

    return symbol + `<text x="${x + 40}" y="${y + 10}" text-anchor="middle" stroke="none" fill="currentColor" font-size="12">${element.id}</text>`;
  }

  if (element.kind === 'M') {
    const left = x + 22;
    const right = x + 58;
    const symbol = line(x, center, left, center)
      + `<circle cx="${left}" cy="${center}" r="2.5" fill="currentColor" stroke="none"/>`
      + `<circle cx="${right}" cy="${center}" r="2.5" fill="currentColor" stroke="none"/>`
      + line(left, center, right - 8, center - 9)
      + line(x + 40, center - 16, x + 40, center - 8)
      + line(x + 33, center - 16, x + 47, center - 16)
      + line(right, center, x + 80, center);

    return symbol + `<text x="${x + 40}" y="${y + 10}" text-anchor="middle" stroke="none" fill="currentColor" font-size="12">${element.id}</text>`;
  }

  const lead = x + 12;
  const unit = UNITS[element.kind][0];
  const label = `${element.id} ${state.values[element.id]}${unit}`;
  let symbol;

  if (element.kind === 'R') {
    const points = [[0, 0], [8, 0], [12, -9], [20, 9], [28, -9], [36, 9], [44, -9], [48, 0], [56, 0]];
    symbol = line(x, center, lead, center)
      + `<polyline fill="none" points="${points.map(point => (lead + point[0]) + ',' + (center + point[1])).join(' ')}"/>`
      + line(lead + 56, center, x + 80, center);
  } else if (element.kind === 'L') {
    symbol = line(x, center, lead, center)
      + `<path fill="none" d="M${lead} ${center}${' a7 7 0 0 1 14 0'.repeat(4)}"/>`
      + line(lead + 56, center, x + 80, center);
  } else {
    symbol = line(x, center, x + 34, center)
      + line(x + 34, center - 12, x + 34, center + 12)
      + line(x + 46, center - 12, x + 46, center + 12)
      + line(x + 46, center, x + 80, center);
  }

  return symbol + `<text x="${x + 40}" y="${y + 10}" text-anchor="middle" stroke="none" fill="currentColor" font-size="12">${label}</text>`;
}

function drawNode(node, x, y) {
  const center = y + node.ty;

  if (node.type === 'element') return drawElement(node, x, y);

  if (node.type === 'series') {
    let cursor = x;
    let output = '';
    node.parts.forEach(part => {
      output += drawNode(part, cursor, y + node.ty - part.ty);
      cursor += part.width;
    });
    return output;
  }

  const first = node.parts[0];
  const last = node.parts[node.parts.length - 1];
  let output = line(x, y + first.ty, x, y + last.oy + last.ty)
    + line(x + node.width, y + first.ty, x + node.width, y + last.oy + last.ty);
  output += `<circle cx="${x}" cy="${center}" r="3" fill="currentColor"/>`
    + `<circle cx="${x + node.width}" cy="${center}" r="3" fill="currentColor"/>`;

  node.parts.forEach(part => {
    const childX = x + (node.width - part.width) / 2;
    const childCenter = y + part.oy + part.ty;
    output += line(x, childCenter, childX, childCenter)
      + line(childX + part.width, childCenter, x + node.width, childCenter)
      + drawNode(part, childX, y + part.oy);
  });

  return output;
}

function sourceGlyph(waveform, x, y) {
  if (waveform === 'sin') {
    return `<circle cx="${x}" cy="${y}" r="15" fill="var(--card)" stroke="none"/>`
      + `<path d="M${x - 9} ${y} q4.5 -10 9 0 t9 0"/>`;
  }
  if (waveform === 'square') {
    return `<circle cx="${x}" cy="${y}" r="15" fill="var(--card)" stroke="none"/>`
      + `<path d="M${x - 9} ${y + 4} h3 v-8 h5 v8 h5 v-8 h5"/>`;
  }
  if (waveform === 'pulse') {
    return `<circle cx="${x}" cy="${y}" r="15" fill="var(--card)" stroke="none"/>`
      + `<path d="M${x - 9} ${y + 5} h3 v-9 h5 v9 h5 v-9 h5"/>`;
  }
  return '';
}

function renderDiagram() {
  if (!state.tree) return;

  layoutNode(state.tree);
  const waveform = $('wf').value;
  const periodic = waveform !== 'step';
  const sourceX = 96;
  const nodeX = 136;
  const nodeY = 16;
  const top = nodeY + state.tree.ty;
  const bottom = nodeY + state.tree.height + 30;
  const center = (top + bottom) / 2;
  const width = nodeX + state.tree.width + 40;
  const height = bottom + 16;

  const wires = line(sourceX, top, nodeX, top)
    + line(nodeX + state.tree.width, top, nodeX + state.tree.width + 20, top)
    + line(nodeX + state.tree.width + 20, top, nodeX + state.tree.width + 20, bottom)
    + line(nodeX + state.tree.width + 20, bottom, sourceX, bottom)
    + line(sourceX, top, sourceX, center - 16)
    + line(sourceX, center + 16, sourceX, bottom);

  const source = `<circle cx="${sourceX}" cy="${center}" r="16" fill="none"/>`
    + `<text x="${sourceX}" y="${center - 3}" text-anchor="middle" stroke="none" fill="currentColor" font-size="13">+</text>`
    + `<text x="${sourceX}" y="${center + 12}" text-anchor="middle" stroke="none" fill="currentColor" font-size="13">−</text>`
    + `<text x="${sourceX - 22}" y="${center + 4}" text-anchor="end" stroke="none" fill="currentColor" font-size="12">${$('V').value}V${periodic ? ' ' + $('fq').value + 'Hz' : ''}</text>`;

  $('dg').innerHTML = `<svg viewBox="0 0 ${width} ${height}" style="max-width:${width}px" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round">`
    + wires + source + sourceGlyph(waveform, sourceX, center) + drawNode(state.tree, nodeX, nodeY)
    + '</svg>';

  renderEquations();
}

/* ---------- 式の表示 ---------- */
function impedance(node) {
  if (node.type === 'element') {
    if (node.kind === 'R') return node.id;
    if (node.kind === 'L') return 's' + node.id;
    if (node.kind === 'C') return '1/(s' + node.id + ')';
    return 'Z_' + node.id;
  }
  return node.parts
    .map(part => part.type === 'element' ? impedance(part) : '(' + impedance(part) + ')')
    .join(node.type === 'series' ? ' + ' : ' ∥ ');
}

function renderEquations() {
  const relations = state.elements.map(element => {
    if (element.kind === 'R') return `<div>${element.id}: v = ${element.id}·i</div>`;
    if (element.kind === 'L') {
      return `<div>${element.id}: v = ${element.id}·di/dt　（i(0) = ${state.initial[element.id] || 0} A）</div>`;
    }
    if (element.kind === 'C') {
      return `<div>${element.id}: i = ${element.id}·dv/dt　（v(0) = ${state.initial[element.id] || 0} V）</div>`;
    }
    if (element.kind === 'M') {
      return `<div>${element.id}: PWMスイッチ（ON: v = Ron·i、OFF: v = Roff·i）</div>`;
    }
    return `<div>${element.id}: i = Is·(exp(v/(n·Vt)) − 1)　（${element.direction < 0 ? '右→左' : '左→右'}が順方向、直列抵抗 Rs）</div>`;
  }).join('');

  const hasDiode = state.elements.some(element => element.kind === 'D');
  const hasFet = state.elements.some(element => element.kind === 'M');
  const nonLinearParts = [hasDiode ? 'ダイオード' : '', hasFet ? 'FET' : ''].filter(Boolean).join('と');
  const impedanceBlock = hasDiode || hasFet
    ? `<div>Z(s): ${nonLinearParts}を含むため線形インピーダンスでは表せません（時間領域で解析）</div>`
    : `<div>Z(s) = ${impedance(state.tree)}</div>`;
  const gateRelation = hasFet
    ? `<div>ゲート: fsw = ${formatSI(state.fet.fsw, 'Hz')}、D = ${state.fet.duty}%（複数の M は同時駆動）</div>`
    : '';

  $('eq').innerHTML = '<div><b>素子の関係式</b></div>' + relations + gateRelation
    + '<div><b>合成インピーダンス</b></div>' + impedanceBlock
    + '<div id="wfx"></div>'
    + '<div class="n">∥ は並列合成（Z₁∥Z₂ = Z₁Z₂/(Z₁+Z₂)）。直列は電流が共通で電圧が加算、並列は電圧が共通で電流が加算されます。初期値がある場合、ラプラス領域では C に v₀/s、L に −L·i₀ の電圧源が加わった形になります（V(s) = I/(sC) + v₀/s、V(s) = sL·I − L·i₀）。'
    + (hasDiode ? ' ダイオードは Is・n・Rs を用いた Shockley モデルで、向きは D が左→右、D′ が右→左の順方向です。' : '')
    + (hasFet ? ' FET は PWM 駆動の2端子スイッチとして扱い、ON 時は Ron、OFF 時は Roff の抵抗で近似しています（ボディダイオードは含みません）。' : '')
    + '</div>';

  renderWaveformEquation();
}

function renderWaveformEquation() {
  const waveform = $('wf').value;
  const hasDiode = state.elements.some(element => element.kind === 'D');
  const hasFet = state.elements.some(element => element.kind === 'M');

  let voltage;
  if (waveform === 'sin') {
    voltage = '<div>V(s) = V·(s·sinφ + ω·cosφ)/(s²+ω²)　（V·sin(ωt+φ) のラプラス変換）</div>';
  } else if (waveform === 'square') {
    voltage = '<div>V(s) = (V/s)·tanh(sT/4)　（振幅 ±V、周期 T = 1/f の方形波、位相0のとき）</div>';
  } else if (waveform === 'pulse') {
    voltage = '<div>V(s) = (V/s)·(1 − e<sup>−sDT</sup>) / (1 − e<sup>−sT</sup>)　（0〜V のパルス波、D: デューティ、T = 1/f）</div>';
  } else {
    voltage = '<div>V(s) = V/s　（ステップ入力）</div>';
  }

  const current = hasDiode || hasFet
    ? '<div>I(s) = V(s) / Z(s)　（非線形または時間可変のため、この関係は成り立ちません）</div>'
    : '<div>I(s) = V(s) / Z(s)　（初期値0のとき）</div>';

  const container = $('wfx');
  if (container) container.innerHTML = voltage + current;
}

/* ---------- 過渡解析（修正節点法＋台形則） ---------- */
function createMatrix(size) {
  return Array.from({ length: size }, () => new Array(size).fill(0));
}

function multiplyMatrixVector(matrix, vector) {
  return matrix.map(row => row.reduce((sum, value, index) => sum + value * vector[index], 0));
}

function invertMatrix(matrix) {
  const size = matrix.length;
  const augmented = matrix.map((row, i) => [
    ...row,
    ...Array.from({ length: size }, (_, j) => +(i === j)),
  ]);

  for (let column = 0; column < size; column += 1) {
    let pivot = column;
    for (let row = column + 1; row < size; row += 1) {
      if (Math.abs(augmented[row][column]) > Math.abs(augmented[pivot][column])) {
        pivot = row;
      }
    }

    if (Math.abs(augmented[pivot][column]) < 1e-300) {
      throw new Error('回路方程式が解けませんでした');
    }

    [augmented[column], augmented[pivot]] = [augmented[pivot], augmented[column]];
    const divisor = augmented[column][column];
    for (let j = 0; j < 2 * size; j += 1) {
      augmented[column][j] /= divisor;
    }

    for (let row = 0; row < size; row += 1) {
      if (row === column) continue;
      const factor = augmented[row][column];
      if (!factor) continue;
      for (let j = 0; j < 2 * size; j += 1) {
        augmented[row][j] -= factor * augmented[column][j];
      }
    }
  }

  return augmented.map(row => row.slice(size));
}

function limitJunctionVoltage(next, previous, thermalVoltage, criticalVoltage) {
  if (next > criticalVoltage && Math.abs(next - previous) > 2 * thermalVoltage) {
    if (previous > 0) {
      const argument = 1 + (next - previous) / thermalVoltage;
      next = previous + thermalVoltage * Math.log(Math.max(argument, 1e-12));
    } else {
      next = thermalVoltage * Math.log(Math.max(next / thermalVoltage, 1e-12));
    }
  }
  return next;
}

const nodeVoltage = (solution, node) => (node > 0 ? solution[node - 1] : 0);

function stamp(matrix, a, b, conductance) {
  if (a > 0) matrix[a - 1][a - 1] += conductance;
  if (b > 0) matrix[b - 1][b - 1] += conductance;
  if (a > 0 && b > 0) {
    matrix[a - 1][b - 1] -= conductance;
    matrix[b - 1][a - 1] -= conductance;
  }
}

function addCurrentSource(rhs, a, b, current) {
  if (a > 0) rhs[a - 1] -= current;
  if (b > 0) rhs[b - 1] += current;
}

function companionConductance(element, backwardEuler, stepSize) {
  if (element.kind === 'R') return 1 / element.value;
  if (element.kind === 'C') return (backwardEuler ? 1 : 2) * element.value / stepSize;
  return stepSize / ((backwardEuler ? 1 : 2) * element.value);
}

function companionCurrent(element, step) {
  if (element.kind === 'C') {
    return -element.g * element.vp - (step > 1 ? element.ip : 0);
  }
  if (element.kind === 'L') {
    return element.ip + (step > 1 ? element.g * element.vp : 0);
  }
  return 0;
}

function createSignalBuffers(elements, count) {
  const signals = {
    is: new Float64Array(count + 1),
    vs: new Float64Array(count + 1),
  };
  elements.forEach(element => {
    signals[signalBuffer('v', element.id)] = new Float64Array(count + 1);
    signals[signalBuffer('i', element.id)] = new Float64Array(count + 1);
  });
  return signals;
}

function buildNetwork(tree) {
  let nodeCount = 1;
  const elements = [];

  const walk = (node, a, b) => {
    if (node.type === 'element') {
      if (node.kind === 'M') {
        elements.push({
          kind: 'M',
          id: node.id,
          a,
          b,
          Ron: state.fet.Ron,
          Roff: state.fet.Roff,
        });
        return;
      }

      if (node.kind === 'D') {
        const parameters = diodeParameters(node.id);
        const Is = +parameters.Is;
        const ideality = +parameters.n;
        const rs = +parameters.rs;

        if (!(Is > 0)) throw new Error(node.id + ' の Is は0より大きい値にしてください');
        if (!(ideality > 0)) throw new Error(node.id + ' の n は0より大きい値にしてください');
        if (!(rs > 0)) throw new Error(node.id + ' の Rs は0より大きい値にしてください');

        const direction = node.direction || 1;
        const internal = ++nodeCount;
        const anode = direction > 0 ? a : b;
        const cathode = direction > 0 ? b : a;
        const vt = ideality * VT;

        elements.push({
          kind: 'D',
          id: node.id,
          a,
          b,
          direction,
          p: anode,
          q: cathode,
          internal,
          Is,
          rs,
          vt,
          vcrit: vt * Math.log(vt / (Math.SQRT2 * Is)),
          vj: 0,
          gd: 0,
          ieq: 0,
        });
        return;
      }

      const scale = UNITS[node.kind][1];
      let value = Number(state.values[node.id] ?? DEFAULTS[node.kind]) * scale;
      if (!(value > 0)) {
        if (node.kind === 'R') value = 1e-6;
        else throw new Error(node.id + ' は0より大きい値にしてください');
      }

      elements.push({
        kind: node.kind,
        id: node.id,
        a,
        b,
        value,
        vp: node.kind === 'C' ? (state.initial[node.id] || 0) : 0,
        ip: node.kind === 'L' ? (state.initial[node.id] || 0) : 0,
      });
      return;
    }

    if (node.type === 'parallel') {
      node.parts.forEach(part => walk(part, a, b));
      return;
    }

    let current = a;
    node.parts.forEach((part, index) => {
      const next = index === node.parts.length - 1 ? 0 : ++nodeCount;
      walk(part, current, next);
      current = next;
    });
  };

  walk(tree, 1, 0);
  return { elements, nodeCount };
}

function runLinearSimulation({ elements, N, h, nodeCount, source, sourceIndex, gate }) {
  const size = nodeCount + 1;
  const t = new Float64Array(N + 1);
  const signals = createSignalBuffers(elements, N);

  const buildInverse = (backwardEuler, fetOn) => {
    const matrix = createMatrix(size);
    elements.forEach(element => {
      element.g = element.kind === 'M'
        ? (fetOn ? 1 / element.Ron : 1 / element.Roff)
        : companionConductance(element, backwardEuler, h);
      stamp(matrix, element.a, element.b, element.g);
    });
    matrix[0][sourceIndex] = 1;
    matrix[sourceIndex][0] = 1;
    return invertMatrix(matrix);
  };

  let inverseOn = buildInverse(true, true);
  let inverseOff = buildInverse(true, false);

  for (let step = 1; step <= N; step += 1) {
    if (step === 2) {
      inverseOn = buildInverse(false, true);
      inverseOff = buildInverse(false, false);
    }

    t[step] = step * h;
    const backwardEuler = step === 1;
    const fetOn = gate ? gate.sample(t[step]) : false;
    const inverse = fetOn ? inverseOn : inverseOff;
    const sourceValue = source.sample(t[step]);
    const rhs = new Array(size).fill(0);
    rhs[sourceIndex] = sourceValue;

    elements.forEach(element => {
      if (element.kind === 'M') {
        element.g = fetOn ? 1 / element.Ron : 1 / element.Roff;
        element.j = 0;
      } else {
        element.g = companionConductance(element, backwardEuler, h);
        element.j = companionCurrent(element, step);
      }
      addCurrentSource(rhs, element.a, element.b, element.j);
    });

    const solution = multiplyMatrixVector(inverse, rhs);
    signals.is[step] = -solution[sourceIndex];
    signals.vs[step] = sourceValue;

    elements.forEach(element => {
      const voltage = nodeVoltage(solution, element.a) - nodeVoltage(solution, element.b);
      const current = element.g * voltage + element.j;
      element.vp = voltage;
      element.ip = current;
      signals[signalBuffer('v', element.id)][step] = voltage;
      signals[signalBuffer('i', element.id)][step] = current;
    });
  }

  return { t, signals };
}

function runNonlinearSimulation({ elements, N, h, nodeCount, source, sourceIndex, gate }) {
  const size = nodeCount + 1;
  const t = new Float64Array(N + 1);
  const signals = createSignalBuffers(elements, N);
  let previous = new Array(size).fill(0);

  for (let step = 1; step <= N; step += 1) {
    t[step] = step * h;
    const backwardEuler = step === 1;
    const fetOn = gate ? gate.sample(t[step]) : false;
    const sourceValue = source.sample(t[step]);
    let solution = previous;
    let converged = false;

    for (let iteration = 0; iteration < NEWTON_MAX_ITERATIONS; iteration += 1) {
      elements.forEach(element => {
        if (element.kind !== 'D') return;
        const raw = nodeVoltage(solution, element.internal) - nodeVoltage(solution, element.q);
        const voltage = limitJunctionVoltage(raw, element.vj, element.vt, element.vcrit);
        const exponential = Math.exp(Math.min(voltage / element.vt, 40));
        const current = element.Is * (exponential - 1);
        const conductance = Math.max(element.Is / element.vt * exponential, 1e-18);
        element.vj = voltage;
        element.gd = conductance;
        element.ieq = current - conductance * voltage;
      });

      const matrix = createMatrix(size);
      const rhs = new Array(size).fill(0);
      rhs[sourceIndex] = sourceValue;

      elements.forEach(element => {
        if (element.kind === 'D') {
          stamp(matrix, element.p, element.internal, 1 / element.rs);
          stamp(matrix, element.internal, element.q, element.gd);
          addCurrentSource(rhs, element.internal, element.q, element.ieq);
          return;
        }

        if (element.kind === 'M') {
          element.g = fetOn ? 1 / element.Ron : 1 / element.Roff;
          element.j = 0;
          stamp(matrix, element.a, element.b, element.g);
          return;
        }

        element.g = companionConductance(element, backwardEuler, h);
        stamp(matrix, element.a, element.b, element.g);
        element.j = companionCurrent(element, step);
        addCurrentSource(rhs, element.a, element.b, element.j);
      });

      matrix[0][sourceIndex] = 1;
      matrix[sourceIndex][0] = 1;
      const next = multiplyMatrixVector(invertMatrix(matrix), rhs);

      let maxDelta = 0;
      let maxAbsolute = 0;
      let maxDiodeDelta = 0;
      for (let index = 0; index < size; index += 1) {
        const delta = Math.abs(next[index] - solution[index]);
        if (delta > maxDelta) maxDelta = delta;
        maxAbsolute = Math.max(maxAbsolute, Math.abs(next[index]));
      }
      elements.forEach(element => {
        if (element.kind !== 'D') return;
        const delta = Math.abs(
          nodeVoltage(next, element.internal) - nodeVoltage(next, element.q) - element.vj,
        );
        if (delta > maxDiodeDelta) maxDiodeDelta = delta;
      });

      solution = next;
      if (maxDelta <= 1e-9 + 1e-7 * maxAbsolute && maxDiodeDelta <= 1e-6) {
        converged = true;
        break;
      }
    }

    if (!converged) {
      throw new Error('非線形回路の計算が収束しませんでした。Rs を大きくするか、電圧・素子値・FET の設定を確認してください');
    }

    previous = solution;
    elements.forEach(element => {
      if (element.kind === 'D') {
        element.vj = nodeVoltage(solution, element.internal) - nodeVoltage(solution, element.q);
      }
    });

    signals.is[step] = -solution[sourceIndex];
    signals.vs[step] = sourceValue;

    elements.forEach(element => {
      if (element.kind === 'D') {
        const current = (
          nodeVoltage(solution, element.p) - nodeVoltage(solution, element.internal)
        ) / element.rs;
        signals[signalBuffer('v', element.id)][step] = element.direction
          * (nodeVoltage(solution, element.p) - nodeVoltage(solution, element.q));
        signals[signalBuffer('i', element.id)][step] = element.direction * current;
        return;
      }

      const voltage = nodeVoltage(solution, element.a) - nodeVoltage(solution, element.b);
      const current = element.g * voltage + element.j;
      element.vp = voltage;
      element.ip = current;
      signals[signalBuffer('v', element.id)][step] = voltage;
      signals[signalBuffer('i', element.id)][step] = current;
    });
  }

  return { t, signals };
}

function finalizeSignals(elements, signals, source) {
  elements.forEach(element => {
    ['v', 'i'].forEach(type => {
      const buffer = signals[signalBuffer(type, element.id)];
      buffer[0] = buffer[1];
    });
  });

  signals.is[0] = signals.is[1];
  signals.vs[0] = source.sample(0);

  elements.forEach(element => {
    if (element.kind === 'C') {
      signals[signalBuffer('v', element.id)][0] = state.initial[element.id] || 0;
    }
    if (element.kind === 'L') {
      signals[signalBuffer('i', element.id)][0] = state.initial[element.id] || 0;
    }
  });
}

function makeSource(waveform, amplitude, frequency, phaseDegrees, dutyPercent) {
  const omega = 2 * Math.PI * frequency;
  const phase = phaseDegrees * Math.PI / 180;
  const duty = clamp(dutyPercent, 0, 100) / 100;

  const position = t => {
    const cycles = (omega * t + phase) / (2 * Math.PI);
    return ((cycles % 1) + 1) % 1;
  };

  return {
    periodic: waveform !== 'step',
    sample(t) {
      if (waveform === 'pulse') return position(t) < duty ? amplitude : 0;
      if (waveform === 'square') return position(t) < 0.5 ? amplitude : -amplitude;
      if (waveform === 'sin') return amplitude * Math.sin(omega * t + phase);
      return amplitude;
    },
  };
}

function makeGate(frequency, dutyPercent) {
  const period = 1 / frequency;
  const duty = clamp(dutyPercent, 0, 100) / 100;

  return {
    frequency,
    duty,
    sample(t) {
      if (duty <= 0) return false;
      if (duty >= 1) return true;
      const cycles = t / period;
      const phase = ((cycles % 1) + 1) % 1;
      return phase < duty;
    },
  };
}

function resolveTimeRange(periodic, frequency, automaticSpan) {
  const start = Math.max(0, valueOf('t0') * 1e-3);
  let end = valueOf('tm') * 1e-3;

  if (!(end > 0)) {
    const span = periodic
      ? Math.min(Math.max(automaticSpan, 3 / frequency), 50 * automaticSpan)
      : automaticSpan;
    end = start > 0 ? start + span : span;
  }

  if (!(end > start)) {
    throw new Error('表示開始は表示終了より小さくしてください');
  }

  return { start, end };
}

function simulate() {
  const waveform = $('wf').value;
  const frequency = valueOf('fq', 1) || 1;
  const source = makeSource(
    waveform,
    valueOf('V'),
    frequency,
    valueOf('ph'),
    valueOf('duty', 50),
  );

  const hasFetElement = state.elements.some(element => element.kind === 'M');
  if (hasFetElement) {
    const { fsw, duty, Ron, Roff } = state.fet;
    if (!(fsw > 0)) throw new Error('FET のスイッチング周波数は0より大きい値にしてください');
    if (!(duty >= 0 && duty <= 100)) throw new Error('FET のデューティは0〜100%で指定してください');
    if (!(Ron > 0)) throw new Error('FET の Ron は0より大きい値にしてください');
    if (!(Roff > 0)) throw new Error('FET の Roff は0より大きい値にしてください');
    if (!(Roff > Ron)) throw new Error('FET の Roff は Ron より大きくしてください');
  }

  const { elements, nodeCount } = buildNetwork(state.tree);
  const hasDiode = elements.some(element => element.kind === 'D');
  const hasFet = elements.some(element => element.kind === 'M');
  const gate = hasFet ? makeGate(state.fet.fsw, state.fet.duty) : null;

  let resistance = 0;
  let inductance = 0;
  let capacitance = 0;
  elements.forEach(element => {
    if (element.kind === 'R') resistance += element.value;
    else if (element.kind === 'L') inductance += element.value;
    else if (element.kind === 'C') capacitance += element.value;
    else if (element.kind === 'D') resistance += element.rs;
    else if (element.kind === 'M') resistance += element.Ron;
  });

  const timeCandidates = [];
  if (inductance && capacitance) timeCandidates.push(Math.sqrt(inductance * capacitance));
  if (resistance && capacitance) timeCandidates.push(resistance * capacitance);
  if (resistance && inductance) timeCandidates.push(inductance / resistance);
  const circuitSpan = 10 * (timeCandidates.length ? Math.max(...timeCandidates) : 1e-3);
  const automaticSpan = hasFet
    ? Math.min(circuitSpan, 200 / state.fet.fsw)
    : circuitSpan;

  const periodicSpan = source.periodic || hasFet;
  const periodicFrequency = hasFet ? state.fet.fsw : frequency;
  const { start, end } = resolveTimeRange(periodicSpan, periodicFrequency, automaticSpan);
  const stepLimit = hasFet ? MAX_WINDOW_STEPS : NON_FET_MAX_WINDOW_STEPS;
  const baseSteps = clamp(
    Math.ceil(STEP_COUNT * end / Math.max(end - start, end * 1e-9)),
    STEP_COUNT,
    stepLimit,
  );
  const switchingSteps = hasFet
    ? Math.ceil(end * state.fet.fsw * SWITCH_STEPS_PER_PERIOD)
    : 0;
  const steps = clamp(Math.max(baseSteps, switchingSteps), STEP_COUNT, stepLimit);
  const h = end / steps;
  const sourceIndex = nodeCount;
  const common = { elements, N: steps, h, nodeCount, source, sourceIndex, gate };
  const { t, signals } = hasDiode ? runNonlinearSimulation(common) : runLinearSimulation(common);

  finalizeSignals(elements, signals, source);
  return { t, signals, tmax: end, t0: start };
}

/* ---------- グラフ描画 ---------- */
function makeTicks(min, max, count) {
  if (!(Number.isFinite(min) && Number.isFinite(max))) {
    min = 0;
    max = 1;
  }
  if (!(max > min)) {
    const center = (min + max) / 2 || 0;
    const delta = Math.max(Math.abs(center) * 1e-9, 1e-9);
    min = center - delta;
    max = center + delta;
  }

  const rawStep = (max - min) / count;
  const magnitude = Math.pow(10, Math.floor(Math.log10(rawStep)));
  const normalized = rawStep / magnitude;
  let step = (normalized < 1.5 ? 1 : normalized < 3 ? 2 : normalized < 7 ? 5 : 10) * magnitude;

  if (!(step > 0) || !Number.isFinite(step)) {
    step = Math.abs(min) + Math.abs(max) + 1;
  }

  const low = Math.floor(min / step) * step;
  const high = Math.ceil(max / step) * step;
  const total = Math.max(1, Math.min(100000, Math.round((high - low) / step) + 1));
  const values = [];
  for (let index = 0; index < total; index += 1) {
    values.push(+(low + index * step).toPrecision(12));
  }

  return { low, high, values };
}

function formatSI(value, unit) {
  if (value === 0) return '0 ' + unit;
  const absolute = Math.abs(value);
  const prefixes = [
    [1e9, 'G'],
    [1e6, 'M'],
    [1e3, 'k'],
    [1, ''],
    [1e-3, 'm'],
    [1e-6, 'µ'],
    [1e-9, 'n'],
    [1e-12, 'p'],
  ];

  for (const [scale, prefix] of prefixes) {
    if (absolute >= scale * 0.9995) {
      return (+(value / scale).toPrecision(4)) + ' ' + prefix + unit;
    }
  }
  return value.toExponential(2) + ' ' + unit;
}

function drawChart() {
  const dpr = window.devicePixelRatio || 1;
  const width = canvas.clientWidth;
  const height = canvas.clientHeight;
  canvas.width = width * dpr;
  canvas.height = height * dpr;
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  ctx.clearRect(0, 0, width, height);

  const result = state.result;
  if (!result) {
    tooltip.style.display = 'none';
    return;
  }

  const visible = state.signals
    .map((signal, index) => ({ ...signal, color: '--c' + (index % 8 + 1) }))
    .filter(signal => state.selected.has(signal.key));
  const hasCurrent = visible.some(signal => signal.axis === 'i');
  const marginLeft = 62;
  const marginRight = hasCurrent ? 62 : 14;
  const marginTop = 12;
  const marginBottom = 38;
  const plotWidth = width - marginLeft - marginRight;
  const plotHeight = height - marginTop - marginBottom;
  const muted = cssVar('--mut');
  const grid = cssVar('--grid');
  const start = result.t0 || 0;
  const end = result.tmax;
  const span = end - start;

  const rangeFor = axis => {
    let min = Infinity;
    let max = -Infinity;

    visible.filter(signal => signal.axis === axis).forEach(signal => {
      const values = result.signals[signal.key];
      for (let index = 0; index < values.length; index += 1) {
        if (result.t[index] < start || result.t[index] > end) continue;
        const value = values[index];
        if (value < min) min = value;
        if (value > max) max = value;
      }
    });

    if (!Number.isFinite(min)) return null;

    const epsilon = Math.max(Math.abs(min), Math.abs(max), 1e-9) * 1e-9;
    if (max - min <= epsilon) {
      const center = (min + max) / 2;
      const delta = Math.max(Math.abs(center) * 0.1, 1e-9);
      min = center - delta;
      max = center + delta;
    }

    const padding = (max - min) * 0.06;
    return makeTicks(min - padding, max + padding, 6);
  };

  const voltageRange = rangeFor('v');
  const currentRange = rangeFor('i');
  const primary = voltageRange || currentRange;
  const timeUnit = span < 1e-6 ? [1e9, 'ns'] : span < 1e-3 ? [1e6, 'µs'] : span < 1 ? [1e3, 'ms'] : [1, 's'];
  const startUnit = start * timeUnit[0];
  const endUnit = end * timeUnit[0];
  const unitSpan = endUnit - startUnit;
  const timeTicks = makeTicks(startUnit, endUnit, 8);

  const yFor = range => value => (
    marginTop + plotHeight * (1 - (value - range.low) / (range.high - range.low))
  );
  const xFor = t => marginLeft + plotWidth * (t - start) / span;

  ctx.font = '11px system-ui, sans-serif';
  ctx.lineWidth = 1;
  ctx.fillStyle = muted;

  if (primary) {
    const y = yFor(primary);
    ctx.strokeStyle = grid;
    primary.values.forEach(value => {
      ctx.beginPath();
      ctx.moveTo(marginLeft, y(value));
      ctx.lineTo(marginLeft + plotWidth, y(value));
      ctx.stroke();
    });
  }

  timeTicks.values.forEach(value => {
    if (value < startUnit - unitSpan * 1e-9 || value > endUnit + unitSpan * 1e-9) return;
    const x = marginLeft + plotWidth * (value - startUnit) / unitSpan;
    ctx.strokeStyle = grid;
    ctx.beginPath();
    ctx.moveTo(x, marginTop);
    ctx.lineTo(x, marginTop + plotHeight);
    ctx.stroke();
    ctx.textAlign = 'center';
    ctx.textBaseline = 'top';
    ctx.fillText(+value.toPrecision(6), x, marginTop + plotHeight + 6);
  });

  ctx.textAlign = 'right';
  ctx.textBaseline = 'bottom';
  ctx.fillText('時間 [' + timeUnit[1] + ']', marginLeft + plotWidth, height - 2);

  if (voltageRange) {
    const y = yFor(voltageRange);
    ctx.textBaseline = 'middle';
    ctx.textAlign = 'right';
    voltageRange.values.forEach(value => ctx.fillText(+value.toPrecision(4), marginLeft - 6, y(value)));
    ctx.save();
    ctx.translate(12, marginTop + plotHeight / 2);
    ctx.rotate(-Math.PI / 2);
    ctx.textAlign = 'center';
    ctx.fillText('電圧 [V]', 0, 0);
    ctx.restore();
  }

  if (currentRange) {
    const y = yFor(currentRange);
    ctx.textAlign = 'left';
    ctx.textBaseline = 'middle';
    currentRange.values.forEach(value => ctx.fillText(+value.toPrecision(4), marginLeft + plotWidth + 6, y(value)));
    ctx.save();
    ctx.translate(width - 8, marginTop + plotHeight / 2);
    ctx.rotate(Math.PI / 2);
    ctx.textAlign = 'center';
    ctx.fillText('電流 [A]', 0, 0);
    ctx.restore();
  }

  ctx.strokeStyle = muted;
  ctx.strokeRect(marginLeft, marginTop, plotWidth, plotHeight);

  ctx.save();
  ctx.beginPath();
  ctx.rect(marginLeft, marginTop, plotWidth, plotHeight);
  ctx.clip();

  visible.forEach(signal => {
    const y = yFor(signal.axis === 'i' ? currentRange : voltageRange);
    ctx.strokeStyle = cssVar(signal.color);
    ctx.lineWidth = 2;
    ctx.beginPath();
    result.signals[signal.key].forEach((value, index) => {
      const px = xFor(result.t[index]);
      const py = y(value);
      if (index) ctx.lineTo(px, py);
      else ctx.moveTo(px, py);
    });
    ctx.stroke();
  });

  ctx.restore();

  if (state.hoverX != null && state.hoverX >= marginLeft && state.hoverX <= marginLeft + plotWidth && visible.length) {
    ctx.strokeStyle = muted;
    ctx.lineWidth = 1;
    ctx.setLineDash([4, 3]);
    ctx.beginPath();
    ctx.moveTo(state.hoverX, marginTop);
    ctx.lineTo(state.hoverX, marginTop + plotHeight);
    ctx.stroke();
    ctx.setLineDash([]);

    const timeAtHover = start + (state.hoverX - marginLeft) / plotWidth * span;
    const sampleStep = end / (result.t.length - 1);
    const sampleIndex = clamp(Math.round(timeAtHover / sampleStep), 0, result.t.length - 1);
    tooltip.textContent = [
      't = ' + formatSI(result.t[sampleIndex], 's'),
      ...visible.map(signal => signal.label + ' = ' + formatSI(result.signals[signal.key][sampleIndex], signal.unit)),
    ].join('\n');
    tooltip.style.display = 'block';
    tooltip.style.left = (
      state.hoverX > width / 2
        ? marginLeft + 8
        : width - marginRight - tooltip.offsetWidth - 8
    ) + 'px';
  } else {
    tooltip.style.display = 'none';
  }
}

/* ---------- UI ---------- */
function buildControls() {
  const elementControls = state.elements.map(element => {
    if (element.kind === 'D') {
      const parameters = diodeParameters(element.id);
      return `<label class="field"><span>Is(${element.id})</span><input data-diode="${element.id}" data-field="Is" type="number" step="any" min="0" inputmode="decimal" value="${parameters.Is}"><em>A</em></label>`
        + `<label class="field"><span>n(${element.id})</span><input data-diode="${element.id}" data-field="n" type="number" step="any" min="0" inputmode="decimal" value="${parameters.n}"><em>—</em></label>`
        + `<label class="field"><span>Rs(${element.id})</span><input data-diode="${element.id}" data-field="rs" type="number" step="any" min="0" inputmode="decimal" value="${parameters.rs}"><em>Ω</em></label>`;
    }

    if (element.kind === 'M') return '';

    if (state.values[element.id] === undefined) {
      state.values[element.id] = DEFAULTS[element.kind];
    }
    if (state.initial[element.id] === undefined) {
      state.initial[element.id] = 0;
    }

    const value = state.values[element.id];
    const initial = state.initial[element.id];
    const unit = UNITS[element.kind][0];
    const initialLabel = element.kind === 'C' ? 'v₀' : 'i₀';
    const initialUnit = element.kind === 'C' ? 'V' : 'A';

    return `<label class="field"><span>${element.id}</span><input data-value="${element.id}" type="number" step="any" min="0" inputmode="decimal" value="${value}"><em>${unit}</em></label>`
      + (element.kind === 'R'
        ? ''
        : `<label class="field"><span>${initialLabel}(${element.id})</span><input data-initial="${element.id}" type="number" step="any" inputmode="decimal" value="${initial}"><em>${initialUnit}</em></label>`);
  }).join('');

  const hasFet = state.elements.some(element => element.kind === 'M');
  const fetControls = hasFet ? (
    `<label class="field"><span>周波数</span><input data-fet="fsw" data-scale="1000" type="number" step="any" min="0" inputmode="decimal" value="${state.fet.fsw / 1000}"><em>kHz</em></label>`
    + `<label class="field"><span>デューティ</span><input data-fet="duty" data-scale="1" type="number" step="any" min="0" max="100" inputmode="decimal" value="${state.fet.duty}"><em>%</em></label>`
    + `<label class="field"><span>Ron</span><input data-fet="Ron" data-scale="1" type="number" step="any" min="0" inputmode="decimal" value="${state.fet.Ron}"><em>Ω</em></label>`
    + `<label class="field"><span>Roff</span><input data-fet="Roff" data-scale="1000000" type="number" step="any" min="0" inputmode="decimal" value="${state.fet.Roff / 1e6}"><em>MΩ</em></label>`
  ) : '';

  $('params').innerHTML = elementControls;
  $('fetParams').innerHTML = fetControls;
  $('fetCard').hidden = !hasFet;

  state.signals = [
    { key: 'is', label: 'i(電源)', unit: 'A', axis: 'i' },
    { key: 'vs', label: 'v(電源)', unit: 'V', axis: 'v' },
  ];

  state.elements.forEach(element => {
    state.signals.push(
      { key: signalBuffer('v', element.id), label: 'v(' + element.id + ')', unit: 'V', axis: 'v' },
      { key: signalBuffer('i', element.id), label: 'i(' + element.id + ')', unit: 'A', axis: 'i' },
    );
  });

  const available = new Set(state.signals.map(signal => signal.key));
  [...state.selected].forEach(key => {
    if (!available.has(key)) state.selected.delete(key);
  });

  if (!state.selected.size) {
    state.selected.add('is');
    const preferred = state.elements.find(element => element.kind === 'C')
      || state.elements.find(element => element.kind === 'D')
      || state.elements[0];
    state.selected.add(signalBuffer('v', preferred.id));
  }

  $('chk').innerHTML = state.signals.map((signal, index) => (
    `<label><input type="checkbox" data-key="${signal.key}" ${state.selected.has(signal.key) ? 'checked' : ''}><i class="sw" style="background:var(--c${index % 8 + 1})"></i>${signal.label}</label>`
  )).join('');
}

function refresh() {
  const waveform = $('wf').value;
  $('sinp').hidden = waveform === 'step';
  $('dutyp').hidden = waveform !== 'pulse';

  try {
    state.tree = parseCircuit($('F').value);
    state.elements = flattenElements(state.tree);
    const elementKey = state.elements.map(element => element.id).join();
    if (elementKey !== state.elementKey) {
      state.elementKey = elementKey;
      buildControls();
    }

    $('err').textContent = '';
    state.result = simulate();
    renderDiagram();
  } catch (error) {
    $('err').textContent = error.message;
    state.result = null;
  }

  drawChart();
}

/* ---------- イベント ---------- */
$('pre').innerHTML = PRESETS.map(value => `<button type="button">${value}</button>`).join('');

$('pre').addEventListener('click', event => {
  if (event.target.tagName !== 'BUTTON') return;
  $('F').value = event.target.textContent;
  refresh();
});

function handleParameterInput(event) {
  const data = event.target.dataset;
  if (data.initial !== undefined) {
    state.initial[data.initial] = numberFrom(event.target);
  } else if (data.diode !== undefined) {
    diodeParameters(data.diode)[data.field] = numberFrom(event.target);
  } else if (data.fet !== undefined) {
    const scale = +data.scale || 1;
    state.fet[data.fet] = numberFrom(event.target) * scale;
  } else if (data.value !== undefined) {
    state.values[data.value] = numberFrom(event.target);
  }
  refresh();
}

$('params').addEventListener('input', handleParameterInput);
$('fetParams').addEventListener('input', handleParameterInput);

$('chk').addEventListener('change', event => {
  const key = event.target.dataset.key;
  if (!key) return;
  if (event.target.checked) state.selected.add(key);
  else state.selected.delete(key);
  drawChart();
});

['F', 'V', 'tm', 't0', 'fq', 'ph', 'duty'].forEach(id => {
  $(id).addEventListener('input', refresh);
});

$('wf').addEventListener('change', refresh);

canvas.addEventListener('pointermove', event => {
  state.hoverX = event.clientX - canvas.getBoundingClientRect().left;
  drawChart();
});

canvas.addEventListener('pointerleave', () => {
  state.hoverX = null;
  drawChart();
});

window.addEventListener('resize', drawChart);

const darkMode = matchMedia('(prefers-color-scheme: dark)');
if (darkMode.addEventListener) darkMode.addEventListener('change', drawChart);

refresh();



