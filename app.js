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
const THERMISTOR_DEFAULTS = { R25: 100, B: 3950, Cth: 1e-4, Rth: 100, Tamb: 25 };
const FET_DEFAULTS = {
  mode: 'freq',
  fsw: 10e3,
  duty: 50,
  ton: 50e-6,
  toff: 50e-6,
  Ron: 0.05,
  Roff: 1e6,
};
const TRANSFORMER_DEFAULTS = { n: 1, Lm: 10, k: 0.98, r1: 0.1, r2: 0.1, dot: 1 };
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
  'R+TH',
  "M+(D'|(L+(C|R)))",
  'L+(M|(D+(C|R)))',
];
const TRANSFORMER_PRESETS = [
  {
    label: 'トランス（同相）',
    primary: 'L1',
    secondary: 'L2|R',
    values: { R: 1000 },
    source: { waveform: 'sin', voltage: 10, frequency: 1000, phase: 0 },
    transformer: { a: 'L1', b: 'L2', n: 2, Lm: 1000, k: 0.999, r1: 0.1, r2: 0.1, dot: 1 },
  },
  {
    label: 'トランス（降圧）',
    primary: 'L1',
    secondary: 'L2|R',
    values: { R: 1000 },
    source: { waveform: 'sin', voltage: 10, frequency: 1000, phase: 0 },
    transformer: { a: 'L1', b: 'L2', n: 0.5, Lm: 1000, k: 0.999, r1: 0.1, r2: 0.1, dot: 1 },
  },
  {
    label: 'トランス（逆相）',
    primary: 'L1',
    secondary: 'L2|R',
    values: { R: 1000 },
    source: { waveform: 'sin', voltage: 10, frequency: 1000, phase: 0 },
    transformer: { a: 'L1', b: 'L2', n: 2, Lm: 1000, k: 0.999, r1: 0.1, r2: 0.1, dot: -1 },
  },
];
const STEP_COUNT = 3000;
const MAX_WINDOW_STEPS = 60000;
const NON_FET_MAX_WINDOW_STEPS = 12000;
const SWITCH_STEPS_PER_PERIOD = 100;
const NEWTON_MAX_ITERATIONS = 60;
const SETTINGS_FORMAT = 'rlc-simulator-settings';
const SETTINGS_VERSION = 1;
const WAVEFORMS = ['step', 'sin', 'fullwave', 'square', 'pulse'];

let nextTransformerUid = 0;

const state = {
  mode: 'single',
  values: {},
  initial: {},
  diode: {},
  thermistor: {},
  fet: { ...FET_DEFAULTS },
  transformers: [],
  transformer: null,
  selected: new Set(),
  signals: [],
  tree: null,
  primaryTree: null,
  secondaryTree: null,
  primaryElements: [],
  secondaryElements: [],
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

const thermistorParameters = id => state.thermistor[id]
  || (state.thermistor[id] = { ...THERMISTOR_DEFAULTS });

function thermistorResistance(element) {
  const kelvin = element.temperature + 273.15;
  if (!(kelvin > 0)) return 1e12;
  const resistance = element.R25 * Math.exp(element.B * (1 / kelvin - 1 / 298.15));
  if (!Number.isFinite(resistance) || resistance <= 0) return 1e12;
  return clamp(resistance, 1e-9, 1e12);
}

const cssVar = name => getComputedStyle(document.documentElement).getPropertyValue(name).trim();

const signalBuffer = (type, id) => type + ':' + id;

/* ---------- トランス（結合インダクタ / 一次・二次） ---------- */
const activeTransformers = () => (
  state.mode === 'transformer'
    ? (state.transformer ? [state.transformer] : [])
    : state.transformers
);

const isTransformerWinding = id => activeTransformers().some(
  transformer => transformer.a === id || transformer.b === id,
);

const findTransformer = uid => activeTransformers().find(
  transformer => transformer.uid === uid,
) || null;

function normalizeTransformerMode() {
  const primaryL = new Set(
    state.primaryElements.filter(element => element.kind === 'L').map(element => element.id),
  );
  const secondaryL = new Set(
    state.secondaryElements.filter(element => element.kind === 'L').map(element => element.id),
  );

  if (!state.transformer) {
    if (primaryL.size && secondaryL.size) {
      state.transformer = {
        uid: ++nextTransformerUid,
        a: [...primaryL][0],
        b: [...secondaryL][0],
        ...TRANSFORMER_DEFAULTS,
      };
    }
    return;
  }

  if (!primaryL.has(state.transformer.a)) {
    state.transformer.a = primaryL.size ? [...primaryL][0] : '';
  }
  if (!secondaryL.has(state.transformer.b)) {
    state.transformer.b = secondaryL.size ? [...secondaryL][0] : '';
  }
  if (!primaryL.has(state.transformer.a) || !secondaryL.has(state.transformer.b)) {
    state.transformer = null;
  }
}

function normalizeTransformers() {
  if (state.mode === 'transformer') {
    normalizeTransformerMode();
    return;
  }

  const lIds = new Set(
    state.elements.filter(element => element.kind === 'L').map(element => element.id),
  );
  const used = new Set();
  state.transformers = state.transformers.filter(transformer => {
    if (!lIds.has(transformer.a) || !lIds.has(transformer.b) || transformer.a === transformer.b) {
      return false;
    }
    if (used.has(transformer.a) || used.has(transformer.b)) return false;
    used.add(transformer.a);
    used.add(transformer.b);
    return true;
  });
}

function applyTransformerValues() {
  activeTransformers().forEach(transformer => {
    state.values[transformer.a] = transformer.Lm;
    state.values[transformer.b] = transformer.n * transformer.n * transformer.Lm;
  });
}

function validateTransformers() {
  activeTransformers().forEach(transformer => {
    if (!(transformer.n > 0)) {
      throw new Error('トランスの巻数比 n は0より大きい値にしてください');
    }
    if (!(transformer.Lm > 0)) {
      throw new Error('トランスの Lm は0より大きい値にしてください');
    }
    if (!(transformer.k >= 0 && transformer.k < 1)) {
      throw new Error('トランスの結合係数 k は0以上1未満で指定してください');
    }
  });
}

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

    const match = /^(?:[RLC]\d*|D\d*'?|M\d*|TH\d*)/.exec(text.slice(position));
    if (!match) {
      fail(position < text.length
        ? '「' + text[position] + '」は使えません。R・L・C・D・M・TH と + | ( ) を使ってください'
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
      kind: id.startsWith('TH') ? 'TH' : id[0],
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
  element.pos = { x, y, center };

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

  if (element.kind === 'TH') {
    const lead = x + 12;
    const points = [[0, 0], [8, 0], [12, -9], [20, 9], [28, -9], [36, 9], [44, -9], [48, 0], [56, 0]];
    const parameters = thermistorParameters(element.id);
    const symbol = line(x, center, lead, center)
      + `<polyline fill="none" points="${points.map(point => (lead + point[0]) + ',' + (center + point[1])).join(' ')}"/>`
      + line(lead + 56, center, x + 80, center)
      + line(lead + 6, center + 17, lead + 15, center + 17)
      + line(lead + 15, center + 17, lead + 53, center - 17);
    const label = `${element.id} ${formatSI(parameters.R25, 'Ω')}`;
    return symbol + `<text x="${x + 40}" y="${y + 10}" text-anchor="middle" stroke="none" fill="currentColor" font-size="12">${label}</text>`;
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
  if (waveform === 'fullwave') {
    return `<circle cx="${x}" cy="${y}" r="15" fill="var(--card)" stroke="none"/>`
      + `<path d="M${x - 9} ${y + 4}${' q2.25 -8 4.5 0'.repeat(4)}"/>`;
  }
  return '';
}

function renderTransformerDiagram() {
  if (!state.primaryTree || !state.secondaryTree) return;

  const transformer = state.transformer;
  const waveform = $('wf').value;
  const periodic = waveform !== 'step';
  const sourceX = 96;
  const nodeX = 136;
  const nodeY = 16;

  layoutNode(state.primaryTree);
  layoutNode(state.secondaryTree);

  const primaryTop = nodeY + state.primaryTree.ty;
  const primaryBottom = nodeY + state.primaryTree.height + 30;
  const primaryCenter = (primaryTop + primaryBottom) / 2;
  const primaryWidth = nodeX + state.primaryTree.width + 40;
  const primaryHeight = primaryBottom + 16;

  const secondaryOffset = 0;
  const secondaryX = primaryWidth + 110;
  const secondaryWidth = state.secondaryTree.width;
  const secondaryBottom = nodeY + secondaryOffset + state.secondaryTree.height;
  const totalWidth = secondaryX + secondaryWidth + 24;
  const totalHeight = Math.max(primaryHeight, secondaryBottom + 30) + 40;

  const wires = line(sourceX, primaryTop, nodeX, primaryTop)
    + line(nodeX + state.primaryTree.width, primaryTop, nodeX + state.primaryTree.width + 20, primaryTop)
    + line(nodeX + state.primaryTree.width + 20, primaryTop, nodeX + state.primaryTree.width + 20, primaryBottom)
    + line(nodeX + state.primaryTree.width + 20, primaryBottom, sourceX, primaryBottom)
    + line(sourceX, primaryTop, sourceX, primaryCenter - 16)
    + line(sourceX, primaryCenter + 16, sourceX, primaryBottom);

  const source = `<circle cx="${sourceX}" cy="${primaryCenter}" r="16" fill="none"/>`
    + `<text x="${sourceX}" y="${primaryCenter - 3}" text-anchor="middle" stroke="none" fill="currentColor" font-size="13">+</text>`
    + `<text x="${sourceX}" y="${primaryCenter + 12}" text-anchor="middle" stroke="none" fill="currentColor" font-size="13">−</text>`
    + `<text x="${sourceX - 22}" y="${primaryCenter + 4}" text-anchor="end" stroke="none" fill="currentColor" font-size="12">${$('V').value}V${periodic ? ' ' + $('fq').value + 'Hz' : ''}</text>`;

  const primarySvg = wires + source + sourceGlyph(waveform, sourceX, primaryCenter)
    + drawNode(state.primaryTree, nodeX, nodeY);
  const secondarySvg = drawNode(state.secondaryTree, secondaryX, nodeY + secondaryOffset);

  const primaryLabel = `<text x="${(sourceX + nodeX + state.primaryTree.width) / 2}" y="${primaryBottom + 20}" text-anchor="middle" stroke="none" fill="var(--mut)" font-size="11">一次側（電源）</text>`;
  const secondaryLabel = `<text x="${secondaryX + secondaryWidth / 2}" y="${secondaryBottom + 20}" text-anchor="middle" stroke="none" fill="var(--mut)" font-size="11">二次側（負荷）</text>`;

  let coupling = '';
  let legend = '';
  if (transformer) {
    const primaryWinding = state.primaryElements.find(element => element.id === transformer.a);
    const secondaryWinding = state.secondaryElements.find(element => element.id === transformer.b);
    if (primaryWinding && primaryWinding.pos && secondaryWinding && secondaryWinding.pos) {
      const x1 = primaryWinding.pos.x + 80;
      const y1 = primaryWinding.pos.center;
      const x2 = secondaryWinding.pos.x;
      const y2 = secondaryWinding.pos.center;
      const midpointX = (x1 + x2) / 2;
      const midpointY = (y1 + y2) / 2;
      const polarity = transformer.dot < 0 ? '逆相' : '同相';
      const primaryDotX = primaryWinding.pos.x + 8;
      const secondaryDotX = transformer.dot < 0
        ? secondaryWinding.pos.x + 72
        : secondaryWinding.pos.x + 8;
      const highlight = winding => (
        `<rect x="${winding.pos.x + 2}" y="${winding.pos.center - 20}" width="76" height="40" rx="8" fill="none" stroke="var(--ac)" stroke-width="1.5" stroke-dasharray="5 4"/>`
      );

      coupling = highlight(primaryWinding) + highlight(secondaryWinding)
        + `<line x1="${x1}" y1="${y1}" x2="${x2}" y2="${y2}" stroke="var(--ac)" stroke-width="1.5" stroke-dasharray="6 5"/>`
        + `<circle cx="${primaryDotX}" cy="${y1}" r="3" fill="var(--ac)" stroke="none"/>`
        + `<circle cx="${secondaryDotX}" cy="${y2}" r="3" fill="var(--ac)" stroke="none"/>`
        + `<rect x="${midpointX - 26}" y="${midpointY - 13}" width="52" height="26" rx="6" fill="var(--card)" stroke="var(--ac)" stroke-width="1.5"/>`
        + `<text x="${midpointX}" y="${midpointY + 4}" text-anchor="middle" stroke="none" fill="var(--ac)" font-size="12" font-weight="700">T1</text>`
        + `<text x="${midpointX}" y="${midpointY - 22}" text-anchor="middle" stroke="none" fill="var(--ac)" font-size="12">${polarity} n=${transformer.n} k=${transformer.k}</text>`;

      legend = `<text x="${totalWidth / 2}" y="${totalHeight - 10}" text-anchor="middle" stroke="none" fill="currentColor" font-size="11">T1: ${transformer.a}（一次）– ${transformer.b}（二次）　n=${transformer.n}　k=${transformer.k}　${polarity}</text>`;
    }
  }

  $('dg').innerHTML = `<svg viewBox="0 0 ${totalWidth} ${totalHeight}" style="max-width:${totalWidth}px" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round">`
    + primarySvg + secondarySvg + primaryLabel + secondaryLabel + coupling + legend
    + '</svg>';

  renderEquations();
}

function renderDiagram() {
  if (state.mode === 'transformer') {
    renderTransformerDiagram();
    return;
  }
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
    if (node.kind === 'TH') return 'R_' + node.id + '(T)';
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
    if (element.kind === 'TH') {
      const parameters = thermistorParameters(element.id);
      return `<div>${element.id}: R(T) = R25·exp(B·(1/(T+273.15) − 1/298.15))　（R25 = ${parameters.R25} Ω、B = ${parameters.B} K）</div>`
        + `<div>${element.id}: Cth·dT/dt = v·i − (T − Tamb)/Rth　（Cth = ${parameters.Cth} J/K、Rth = ${parameters.Rth} K/W、Tamb = ${parameters.Tamb} °C）</div>`;
    }
    return `<div>${element.id}: i = Is·(exp(v/(n·Vt)) − 1)　（${element.direction < 0 ? '右→左' : '左→右'}が順方向、直列抵抗 Rs）</div>`;
  }).join('');

  const hasDiode = state.elements.some(element => element.kind === 'D');
  const hasFet = state.elements.some(element => element.kind === 'M');
  const hasThermistor = state.elements.some(element => element.kind === 'TH');
  const transformerMode = state.mode === 'transformer';
  const transformerList = activeTransformers();
  const hasTransformer = transformerList.length > 0;
  const nonLinearParts = [
    hasDiode ? 'ダイオード' : '',
    hasFet ? 'FET' : '',
    hasThermistor ? 'サーミスタ' : '',
    hasTransformer ? (transformerMode ? 'トランス' : '結合インダクタ') : '',
  ].filter(Boolean).join('と');
  const impedanceBlock = hasDiode || hasFet || hasThermistor || hasTransformer
    ? `<div>Z(s): ${nonLinearParts}を含むため、この式のままでは合成インピーダンスで表せません（時間領域で解析）</div>`
    : `<div>Z(s) = ${impedance(state.tree)}</div>`;
  const timing = fetTiming();
  const dutyText = timing.period > 0 ? `${+(timing.duty.toPrecision(4))}%` : '—';
  const gateRelation = hasFet
    ? (state.fet.mode === 'time'
      ? `<div>ゲート: ON = ${formatSI(timing.ton, 's')}、OFF = ${formatSI(timing.toff, 's')}（fsw = ${formatSI(timing.fsw, 'Hz')}、D = ${dutyText}。複数の M は同時駆動）</div>`
      : `<div>ゲート: fsw = ${formatSI(timing.fsw, 'Hz')}、D = ${dutyText}（ON = ${formatSI(timing.ton, 's')}、OFF = ${formatSI(timing.toff, 's')}。複数の M は同時駆動）</div>`)
    : '';
  const transformerBlock = hasTransformer
    ? '<div><b>' + (transformerMode ? 'トランス（一次・二次）' : '結合インダクタ（オートトランス）') + '</b></div>'
      + transformerList.map(transformer => {
        const L1 = transformer.Lm;
        const L2 = transformer.n * transformer.n * L1;
        const M = transformer.k * Math.sqrt(L1 * L2);
        const heading = transformerMode
          ? `一次 ${transformer.a} / 二次 ${transformer.b}`
          : `${transformer.a}–${transformer.b}`;
        return `<div>${heading}: n = ${transformer.n}、L1 = ${L1} mH、L2 = ${L2} mH、M = ${+M.toPrecision(4)} mH、k = ${transformer.k}、R1 = ${transformer.r1} Ω、R2 = ${transformer.r2} Ω、${transformer.dot < 0 ? '逆相' : '同相'}</div>`
          + '<div>v₁ = L1·di₁/dt + M·di₂/dt、v₂ = M·di₁/dt + L2·di₂/dt</div>';
      }).join('')
    : '';

  $('eq').innerHTML = '<div><b>素子の関係式</b></div>' + relations + gateRelation + transformerBlock
    + '<div><b>合成インピーダンス</b></div>' + impedanceBlock
    + '<div id="wfx"></div>'
    + '<div class="n">∥ は並列合成（Z₁∥Z₂ = Z₁Z₂/(Z₁+Z₂)）。直列は電流が共通で電圧が加算、並列は電圧が共通で電流が加算されます。初期値がある場合、ラプラス領域では C に v₀/s、L に −L·i₀ の電圧源が加わった形になります（V(s) = I/(sC) + v₀/s、V(s) = sL·I − L·i₀）。'
    + (hasDiode ? ' ダイオードは Is・n・Rs を用いた Shockley モデルで、向きは D が左→右、D′ が右→左の順方向です。' : '')
    + (hasFet ? ' FET は PWM 駆動の2端子スイッチとして扱い、ON 時は Ron、OFF 時は Roff の抵抗で近似しています（ボディダイオードは含みません）。' : '')
    + (hasThermistor ? ' サーミスタ TH は NTC の B 定数モデルで、温度 T から抵抗 R(T) を計算します。自己発熱はジュール熱 v·i と熱抵抗 Rth・熱容量 Cth の1次熱回路で計算し、周囲温度 Tamb に向かって放熱します。' : '')
    + (hasTransformer
      ? (transformerMode
        ? ' 一次側と二次側を磁気結合した2巻線トランスとして扱い、L1 = Lm、L2 = n²·Lm、M = k·√(L1L2) で解析します。二次側は内部の高抵抗基準（表示なし）で接地しているため、差動動作は絶縁として扱えます。'
        : ' 結合インダクタ（オートトランス）として2つの L を磁気結合し、L1 = Lm、L2 = n²·Lm、M = k·√(L1L2) で解析します（非絶縁）。')
      : '')
    + '</div>';

  renderWaveformEquation();
}

function renderWaveformEquation() {
  const waveform = $('wf').value;
  const hasDiode = state.elements.some(element => element.kind === 'D');
  const hasFet = state.elements.some(element => element.kind === 'M');
  const hasThermistor = state.elements.some(element => element.kind === 'TH');

  let voltage;
  if (waveform === 'sin') {
    voltage = '<div>V(s) = V·(s·sinφ + ω·cosφ)/(s²+ω²)　（V·sin(ωt+φ) のラプラス変換）</div>';
  } else if (waveform === 'fullwave') {
    voltage = '<div>V(s) = V·ω/(s²+ω²)·coth(πs/(2ω))　（V·|sin(ωt+φ)| のラプラス変換、位相0のとき）</div>';
  } else if (waveform === 'square') {
    voltage = '<div>V(s) = (V/s)·tanh(sT/4)　（振幅 ±V、周期 T = 1/f の方形波、位相0のとき）</div>';
  } else if (waveform === 'pulse') {
    voltage = '<div>V(s) = (V/s)·(1 − e<sup>−sDT</sup>) / (1 − e<sup>−sT</sup>)　（0〜V のパルス波、D: デューティ、T = 1/f）</div>';
  } else {
    voltage = '<div>V(s) = V/s　（ステップ入力）</div>';
  }

  const current = hasDiode || hasFet || hasThermistor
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

/* ---------- 結合インダクタの2ポートスタンプ ---------- */
function stampCoupled(matrix, group, conductance) {
  const nodes = [
    [group.ports[0].a, group.ports[0].b],
    [group.ports[1].a, group.ports[1].b],
  ];

  for (let p = 0; p < 2; p += 1) {
    for (let q = 0; q < 2; q += 1) {
      const value = conductance[p][q];
      if (!value) continue;
      const a = nodes[p][0];
      const b = nodes[p][1];
      const c = nodes[q][0];
      const d = nodes[q][1];
      if (a > 0 && c > 0) matrix[a - 1][c - 1] += value;
      if (a > 0 && d > 0) matrix[a - 1][d - 1] -= value;
      if (b > 0 && c > 0) matrix[b - 1][c - 1] -= value;
      if (b > 0 && d > 0) matrix[b - 1][d - 1] += value;
    }
  }
}

function coupledConductance(group, stepSize, backwardEuler) {
  const scale = backwardEuler ? stepSize : stepSize / 2;
  return [
    [scale * group.invL[0][0], scale * group.invL[0][1]],
    [scale * group.invL[1][0], scale * group.invL[1][1]],
  ];
}

function coupledHistory(group, stepSize, backwardEuler) {
  if (backwardEuler) return [group.iPrev[0], group.iPrev[1]];
  const factor = stepSize / 2;
  return [
    group.iPrev[0] + factor * (group.invL[0][0] * group.vPrev[0] + group.invL[0][1] * group.vPrev[1]),
    group.iPrev[1] + factor * (group.invL[1][0] * group.vPrev[0] + group.invL[1][1] * group.vPrev[1]),
  ];
}

function addCoupledHistory(rhs, groups, stepSize, backwardEuler) {
  groups.forEach(group => {
    const current = coupledHistory(group, stepSize, backwardEuler);
    group.ports.forEach((port, p) => {
      if (!port) return;
      addCurrentSource(rhs, port.a, port.b, current[p]);
    });
  });
}

function updateCoupledState(groups, solution) {
  groups.forEach(group => {
    group.ports.forEach((port, p) => {
      if (!port) return;
      group.vPrev[p] = nodeVoltage(solution, port.a) - nodeVoltage(solution, port.b);
      group.iPrev[p] = (
        nodeVoltage(solution, port.outerA) - nodeVoltage(solution, port.a)
      ) / port.r;
    });
  });
}

function writeCoupledSignals(groups, signals, step, solution) {
  groups.forEach(group => {
    group.ports.forEach((port, p) => {
      if (!port) return;
      signals[signalBuffer('v', port.id)][step] = (
        nodeVoltage(solution, port.outerA) - nodeVoltage(solution, port.outerB)
      );
      signals[signalBuffer('i', port.id)][step] = group.iPrev[p];
    });
  });
}

function companionConductance(element, backwardEuler, stepSize) {
  if (element.kind === 'R' || element.kind === 'TH') return 1 / element.value;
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
    if (element.kind === 'TH') {
      signals[signalBuffer('temp', element.id)] = new Float64Array(count + 1);
    }
  });
  return signals;
}

function updateThermistorTemperatures(elements, solution, stepSize, signals, step) {
  elements.forEach(element => {
    if (element.kind !== 'TH') return;
    const voltage = nodeVoltage(solution, element.a) - nodeVoltage(solution, element.b);
    const power = (voltage * voltage) / element.value;
    const thermalConductance = 1 / element.Rth;
    const coefficient = element.Cth / stepSize;
    element.temperature = (
      coefficient * element.temperature + power + thermalConductance * element.Tamb
    ) / (coefficient + thermalConductance);
    if (signals) {
      signals[signalBuffer('temp', element.id)][step] = element.temperature;
    }
  });
}

function prepareThermistorResistance(elements) {
  elements.forEach(element => {
    if (element.kind === 'TH') element.value = thermistorResistance(element);
  });
}

function createTreeWalker(transformers) {
  let nodeCount = 1;
  const elements = [];
  const groups = [];

  // トランス（結合インダクタ）の巻線情報を準備する
  const windingInfo = new Map();
  transformers.forEach(transformer => {
    const L1 = transformer.Lm * 1e-3;
    const L2 = transformer.n * transformer.n * L1;
    const M = transformer.dot * transformer.k * Math.sqrt(L1 * L2);
    const det = L1 * L2 - M * M;
    if (!(det > 0)) {
      throw new Error('トランスの結合係数 k は1未満にしてください');
    }

    const invL = [
      [L2 / det, -M / det],
      [-M / det, L1 / det],
    ];
    const group = {
      invL,
      iPrev: [
        state.initial[transformer.a] || 0,
        state.initial[transformer.b] || 0,
      ],
      vPrev: [0, 0],
      ports: [null, null],
    };
    groups.push(group);
    windingInfo.set(transformer.a, {
      group,
      port: 0,
      r: transformer.r1,
      id: transformer.a,
    });
    windingInfo.set(transformer.b, {
      group,
      port: 1,
      r: transformer.r2,
      id: transformer.b,
    });
  });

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

      // サーミスタは温度依存の抵抗として扱う（自己発熱は熱回路で更新）
      if (node.kind === 'TH') {
        const parameters = thermistorParameters(node.id);
        const R25 = +parameters.R25;
        const B = +parameters.B;
        const Cth = +parameters.Cth;
        const Rth = +parameters.Rth;
        const Tamb = +parameters.Tamb;

        if (!(R25 > 0)) throw new Error(node.id + ' の R25 は0より大きい値にしてください');
        if (!(B > 0)) throw new Error(node.id + ' の B 定数は0より大きい値にしてください');
        if (!(Cth > 0)) throw new Error(node.id + ' の熱容量 Cth は0より大きい値にしてください');
        if (!(Rth > 0)) throw new Error(node.id + ' の熱抵抗 Rth は0より大きい値にしてください');
        if (!(Tamb > -273.15)) throw new Error(node.id + ' の周囲温度は−273.15°C より大きい値にしてください');

        const element = {
          kind: 'TH',
          id: node.id,
          a,
          b,
          R25,
          B,
          Cth,
          Rth,
          Tamb,
          temperature: Tamb,
          value: R25,
          vp: 0,
          ip: 0,
        };
        element.value = thermistorResistance(element);
        elements.push(element);
        return;
      }

      // トランスの巻線は、直列抵抗＋結合インダクタ（グループで解析）に分解する
      if (node.kind === 'L' && windingInfo.has(node.id)) {
        const info = windingInfo.get(node.id);
        const r = info.r > 0 ? info.r : 1e-6;
        const internal = ++nodeCount;
        elements.push({
          kind: 'R',
          id: null,
          a,
          b: internal,
          value: r,
          vp: 0,
          ip: 0,
        });
        info.group.ports[info.port] = {
          a: internal,
          b,
          outerA: a,
          outerB: b,
          r,
          id: node.id,
        };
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
      const next = index === node.parts.length - 1 ? b : ++nodeCount;
      walk(part, current, next);
      current = next;
    });
  };

  return {
    walk,
    elements,
    groups,
    get nodeCount() { return nodeCount; },
    allocateNode: () => ++nodeCount,
  };
}

function buildNetwork(tree) {
  const walker = createTreeWalker(state.transformers);
  walker.walk(tree, 1, 0);
  return { elements: walker.elements, nodeCount: walker.nodeCount, groups: walker.groups };
}

function buildTransformerNetwork(primaryTree, secondaryTree, transformer) {
  const walker = createTreeWalker(transformer ? [transformer] : []);
  walker.walk(primaryTree, 1, 0);

  const secondaryPlus = walker.allocateNode();
  const secondaryMinus = walker.allocateNode();
  walker.walk(secondaryTree, secondaryPlus, secondaryMinus);

  // 二次側は絶縁扱いのため、差動動作に影響しない高抵抗で基準電位を与える
  walker.elements.push({
    kind: 'R',
    id: null,
    a: secondaryMinus,
    b: 0,
    value: 1e8,
    vp: 0,
    ip: 0,
    reference: true,
  });

  return { elements: walker.elements, nodeCount: walker.nodeCount, groups: walker.groups };
}

function runLinearSimulation({ elements, N, h, nodeCount, source, sourceIndex, gate, groups, signalElements }) {
  const size = nodeCount + 1;
  const t = new Float64Array(N + 1);
  const signals = createSignalBuffers(signalElements, N);

  const buildInverse = (backwardEuler, fetOn) => {
    const matrix = createMatrix(size);
    elements.forEach(element => {
      element.g = element.kind === 'M'
        ? (fetOn ? 1 / element.Ron : 1 / element.Roff)
        : companionConductance(element, backwardEuler, h);
      stamp(matrix, element.a, element.b, element.g);
    });
    groups.forEach(group => {
      stampCoupled(matrix, group, coupledConductance(group, h, backwardEuler));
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
    addCoupledHistory(rhs, groups, h, backwardEuler);

    const solution = multiplyMatrixVector(inverse, rhs);
    signals.is[step] = -solution[sourceIndex];
    signals.vs[step] = sourceValue;

    updateCoupledState(groups, solution);
    writeCoupledSignals(groups, signals, step, solution);

    elements.forEach(element => {
      const voltage = nodeVoltage(solution, element.a) - nodeVoltage(solution, element.b);
      const current = element.g * voltage + element.j;
      element.vp = voltage;
      element.ip = current;
      if (!element.id) return;
      signals[signalBuffer('v', element.id)][step] = voltage;
      signals[signalBuffer('i', element.id)][step] = current;
    });
  }

  return { t, signals };
}

function runNonlinearSimulation({ elements, N, h, nodeCount, source, sourceIndex, gate, groups, signalElements }) {
  const size = nodeCount + 1;
  const t = new Float64Array(N + 1);
  const signals = createSignalBuffers(signalElements, N);
  let previous = new Array(size).fill(0);

  for (let step = 1; step <= N; step += 1) {
    t[step] = step * h;
    const backwardEuler = step === 1;
    const fetOn = gate ? gate.sample(t[step]) : false;
    const sourceValue = source.sample(t[step]);
    prepareThermistorResistance(elements);
    const coupledCurrent = groups.map(group => coupledHistory(group, h, backwardEuler));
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

      groups.forEach((group, index) => {
        stampCoupled(matrix, group, coupledConductance(group, h, backwardEuler));
        group.ports.forEach((port, p) => {
          if (!port) return;
          addCurrentSource(rhs, port.a, port.b, coupledCurrent[index][p]);
        });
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
      throw new Error('非線形回路の計算が収束しませんでした。Rs を大きくするか、電圧・素子値・FET・サーミスタの設定を確認してください');
    }

    previous = solution;
    elements.forEach(element => {
      if (element.kind === 'D') {
        element.vj = nodeVoltage(solution, element.internal) - nodeVoltage(solution, element.q);
      }
    });

    updateThermistorTemperatures(elements, solution, h, signals, step);

    signals.is[step] = -solution[sourceIndex];
    signals.vs[step] = sourceValue;

    updateCoupledState(groups, solution);
    writeCoupledSignals(groups, signals, step, solution);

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
      if (!element.id) return;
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
    if (element.kind === 'TH') {
      signals[signalBuffer('temp', element.id)][0] = thermistorParameters(element.id).Tamb;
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
      if (waveform === 'fullwave') return amplitude * Math.abs(Math.sin(omega * t + phase));
      return amplitude;
    },
  };
}

function fetTiming(mode = state.fet.mode) {
  const { fsw, duty, ton, toff } = state.fet;

  if (mode === 'time') {
    const on = Math.max(0, ton);
    const off = Math.max(0, toff);
    const period = on + off;
    return {
      fsw: period > 0 ? 1 / period : 0,
      duty: period > 0 ? (on / period) * 100 : 0,
      ton: on,
      toff: off,
      period,
    };
  }

  const on = fsw > 0 ? (clamp(duty, 0, 100) / 100) / fsw : 0;
  const off = fsw > 0 ? (1 - clamp(duty, 0, 100) / 100) / fsw : 0;
  return {
    fsw,
    duty,
    ton: on,
    toff: off,
    period: on + off,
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

  normalizeTransformers();
  applyTransformerValues();
  validateTransformers();

  const transformerMode = state.mode === 'transformer';
  if (transformerMode && !state.transformer) {
    throw new Error('一次側と二次側に L を1つずつ配置してください');
  }
  const signalElements = transformerMode
    ? [...state.primaryElements, ...state.secondaryElements]
    : state.elements;

  const hasFetElement = signalElements.some(element => element.kind === 'M');
  const timing = fetTiming();
  if (hasFetElement) {
    const { ton, toff, Ron, Roff } = state.fet;
    if (state.fet.mode === 'time') {
      if (!(ton >= 0)) throw new Error('FET の ON 時間は0以上にしてください');
      if (!(toff >= 0)) throw new Error('FET の OFF 時間は0以上にしてください');
      if (!(ton + toff > 0)) throw new Error('FET の ON 時間と OFF 時間の合計は0より大きい値にしてください');
    } else {
      if (!(timing.fsw > 0)) throw new Error('FET のスイッチング周波数は0より大きい値にしてください');
      if (!(timing.duty >= 0 && timing.duty <= 100)) throw new Error('FET のデューティは0〜100%で指定してください');
    }
    if (!(Ron > 0)) throw new Error('FET の Ron は0より大きい値にしてください');
    if (!(Roff > 0)) throw new Error('FET の Roff は0より大きい値にしてください');
    if (!(Roff > Ron)) throw new Error('FET の Roff は Ron より大きくしてください');
  }

  const { elements, nodeCount, groups } = transformerMode
    ? buildTransformerNetwork(state.primaryTree, state.secondaryTree, state.transformer)
    : buildNetwork(state.tree);
  const hasDiode = elements.some(element => element.kind === 'D');
  const hasFet = elements.some(element => element.kind === 'M');
  const hasThermistor = elements.some(element => element.kind === 'TH');
  const gate = hasFet ? makeGate(timing.fsw, timing.duty) : null;

  let resistance = 0;
  let inductance = 0;
  let capacitance = 0;
  elements.forEach(element => {
    if (element.reference) return;
    if (element.kind === 'R') resistance += element.value;
    else if (element.kind === 'L') inductance += element.value;
    else if (element.kind === 'C') capacitance += element.value;
    else if (element.kind === 'D') resistance += element.rs;
    else if (element.kind === 'M') resistance += element.Ron;
    else if (element.kind === 'TH') resistance += element.R25;
  });
  activeTransformers().forEach(transformer => {
    const L1 = transformer.Lm * 1e-3;
    const L2 = transformer.n * transformer.n * L1;
    inductance += L1 + L2;
  });

  const timeCandidates = [];
  if (inductance && capacitance) timeCandidates.push(Math.sqrt(inductance * capacitance));
  if (resistance && capacitance) timeCandidates.push(resistance * capacitance);
  if (resistance && inductance) timeCandidates.push(inductance / resistance);
  elements.forEach(element => {
    if (element.kind === 'TH') timeCandidates.push(element.Rth * element.Cth);
  });
  const circuitSpan = 10 * (timeCandidates.length ? Math.max(...timeCandidates) : 1e-3);
  const automaticSpan = hasFet
    ? Math.min(circuitSpan, 200 / timing.fsw)
    : circuitSpan;

  const periodicSpan = source.periodic || hasFet;
  const periodicFrequency = hasFet ? timing.fsw : frequency;
  const { start, end } = resolveTimeRange(periodicSpan, periodicFrequency, automaticSpan);
  const stepLimit = hasFet ? MAX_WINDOW_STEPS : NON_FET_MAX_WINDOW_STEPS;
  const baseSteps = clamp(
    Math.ceil(STEP_COUNT * end / Math.max(end - start, end * 1e-9)),
    STEP_COUNT,
    stepLimit,
  );
  const switchingSteps = hasFet
    ? Math.ceil(end * timing.fsw * SWITCH_STEPS_PER_PERIOD)
    : 0;
  const steps = clamp(Math.max(baseSteps, switchingSteps), STEP_COUNT, stepLimit);
  const h = end / steps;
  const sourceIndex = nodeCount;
  const common = {
    elements,
    N: steps,
    h,
    nodeCount,
    source,
    sourceIndex,
    gate,
    groups,
    signalElements,
  };
  const { t, signals } = hasDiode || hasThermistor
    ? runNonlinearSimulation(common)
    : runLinearSimulation(common);

  finalizeSignals(signalElements, signals, source);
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
  const hasTemperature = visible.some(signal => signal.axis === 'temp');
  const axisSpacing = 56;
  const marginLeft = 62;
  const marginRight = 14
    + (hasCurrent ? axisSpacing : 0)
    + (hasTemperature ? axisSpacing : 0);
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
  const temperatureRange = rangeFor('temp');
  const primary = voltageRange || currentRange || temperatureRange;
  const timeUnit = span < 1e-6 ? [1e9, 'ns'] : span < 1e-3 ? [1e6, 'µs'] : span < 1 ? [1e3, 'ms'] : [1, 's'];
  const startUnit = start * timeUnit[0];
  const endUnit = end * timeUnit[0];
  const unitSpan = endUnit - startUnit;
  const timeTicks = makeTicks(startUnit, endUnit, 8);

  const yFor = range => value => (
    marginTop + plotHeight * (1 - (value - range.low) / (range.high - range.low))
  );
  const xFor = t => marginLeft + plotWidth * (t - start) / span;
  const rightAxisOffset = axis => {
    if (axis === 'temp') return hasCurrent ? axisSpacing : 0;
    return 0;
  };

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
    const offset = rightAxisOffset('i');
    ctx.textAlign = 'left';
    ctx.textBaseline = 'middle';
    currentRange.values.forEach(value => ctx.fillText(+value.toPrecision(4), marginLeft + plotWidth + 6 + offset, y(value)));
    ctx.save();
    ctx.translate(marginLeft + plotWidth + 40 + offset, marginTop + plotHeight / 2);
    ctx.rotate(Math.PI / 2);
    ctx.textAlign = 'center';
    ctx.fillText('電流 [A]', 0, 0);
    ctx.restore();
  }

  if (temperatureRange) {
    const y = yFor(temperatureRange);
    const offset = rightAxisOffset('temp');
    ctx.textAlign = 'left';
    ctx.textBaseline = 'middle';
    temperatureRange.values.forEach(value => ctx.fillText(+value.toPrecision(4), marginLeft + plotWidth + 6 + offset, y(value)));
    ctx.save();
    ctx.translate(marginLeft + plotWidth + 40 + offset, marginTop + plotHeight / 2);
    ctx.rotate(Math.PI / 2);
    ctx.textAlign = 'center';
    ctx.fillText('温度 [°C]', 0, 0);
    ctx.restore();
  }

  ctx.strokeStyle = muted;
  ctx.strokeRect(marginLeft, marginTop, plotWidth, plotHeight);

  ctx.save();
  ctx.beginPath();
  ctx.rect(marginLeft, marginTop, plotWidth, plotHeight);
  ctx.clip();

  visible.forEach(signal => {
    const range = signal.axis === 'i'
      ? currentRange
      : signal.axis === 'temp' ? temperatureRange : voltageRange;
    if (!range) return;
    const y = yFor(range);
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
function fetSummaryText(timing) {
  const dutyText = timing.period > 0 ? `${+(timing.duty.toPrecision(4))}%` : '—';
  return `fsw = ${formatSI(timing.fsw, 'Hz')}、D = ${dutyText}、周期 = ${formatSI(timing.period, 's')}`;
}

function fetSummary(timing) {
  return `<div class="fet-summary">${fetSummaryText(timing)}</div>`;
}

function fetControlsHtml() {
  const fet = state.fet;
  const timing = fetTiming();
  const modeSwitch = '<div class="mode-switch" role="radiogroup" aria-label="FET ゲートの指定方法">'
    + `<label><input type="radio" name="fetMode" value="freq"${fet.mode === 'time' ? '' : ' checked'}> 周波数・デューティ</label>`
    + `<label><input type="radio" name="fetMode" value="time"${fet.mode === 'time' ? ' checked' : ''}> ON/OFF 時間</label>`
    + '</div>';

  const frequencyFields = `<label class="field"><span>周波数</span><input data-fet="fsw" data-scale="1000" type="number" step="any" min="0" inputmode="decimal" value="${+(fet.fsw / 1000).toPrecision(12)}"><em>kHz</em></label>`
    + `<label class="field"><span>デューティ</span><input data-fet="duty" data-scale="1" type="number" step="any" min="0" max="100" inputmode="decimal" value="${fet.duty}"><em>%</em></label>`;

  const timeFields = `<label class="field"><span>ON 時間</span><input data-fet="ton" data-scale="0.000001" type="number" step="any" min="0" inputmode="decimal" value="${+(fet.ton / 1e-6).toPrecision(12)}"><em>µs</em></label>`
    + `<label class="field"><span>OFF 時間</span><input data-fet="toff" data-scale="0.000001" type="number" step="any" min="0" inputmode="decimal" value="${+(fet.toff / 1e-6).toPrecision(12)}"><em>µs</em></label>`;

  return modeSwitch
    + (fet.mode === 'time' ? timeFields : frequencyFields)
    + fetSummary(timing)
    + `<label class="field"><span>Ron</span><input data-fet="Ron" data-scale="1" type="number" step="any" min="0" inputmode="decimal" value="${fet.Ron}"><em>Ω</em></label>`
    + `<label class="field"><span>Roff</span><input data-fet="Roff" data-scale="1000000" type="number" step="any" min="0" inputmode="decimal" value="${fet.Roff / 1e6}"><em>MΩ</em></label>`;
}

function renderFetControls() {
  const hasFet = state.elements.some(element => element.kind === 'M');
  $('fetParams').innerHTML = hasFet ? fetControlsHtml() : '';
  $('fetCard').hidden = !hasFet;
}

function buildControls() {
  const elementControls = state.elements.map(element => {
    if (element.kind === 'D') {
      const parameters = diodeParameters(element.id);
      return `<label class="field"><span>Is(${element.id})</span><input data-diode="${element.id}" data-field="Is" type="number" step="any" min="0" inputmode="decimal" value="${parameters.Is}"><em>A</em></label>`
        + `<label class="field"><span>n(${element.id})</span><input data-diode="${element.id}" data-field="n" type="number" step="any" min="0" inputmode="decimal" value="${parameters.n}"><em>—</em></label>`
        + `<label class="field"><span>Rs(${element.id})</span><input data-diode="${element.id}" data-field="rs" type="number" step="any" min="0" inputmode="decimal" value="${parameters.rs}"><em>Ω</em></label>`;
    }

    if (element.kind === 'TH') {
      const parameters = thermistorParameters(element.id);
      return `<label class="field"><span>R25(${element.id})</span><input data-thermistor="${element.id}" data-field="R25" type="number" step="any" min="0" inputmode="decimal" value="${parameters.R25}"><em>Ω</em></label>`
        + `<label class="field"><span>B(${element.id})</span><input data-thermistor="${element.id}" data-field="B" type="number" step="any" min="0" inputmode="decimal" value="${parameters.B}"><em>K</em></label>`
        + `<label class="field"><span>Cth(${element.id})</span><input data-thermistor="${element.id}" data-field="Cth" type="number" step="any" min="0" inputmode="decimal" value="${parameters.Cth}"><em>J/K</em></label>`
        + `<label class="field"><span>Rth(${element.id})</span><input data-thermistor="${element.id}" data-field="Rth" type="number" step="any" min="0" inputmode="decimal" value="${parameters.Rth}"><em>K/W</em></label>`
        + `<label class="field"><span>Tamb(${element.id})</span><input data-thermistor="${element.id}" data-field="Tamb" type="number" step="any" inputmode="decimal" value="${parameters.Tamb}"><em>°C</em></label>`;
    }

    if (element.kind === 'M') return '';

    if (element.kind === 'L' && isTransformerWinding(element.id)) {
      const winding = state.mode === 'transformer'
        ? (state.transformer && state.transformer.a === element.id ? 'トランス（一次）' : 'トランス（二次）')
        : '結合インダクタ';
      return `<label class="field"><span>${element.id}</span><input type="text" value="${winding}" disabled><em>—</em></label>`;
    }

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

  $('params').innerHTML = elementControls;
  renderFetControls();

  state.signals = [
    { key: 'is', label: 'i(電源)', unit: 'A', axis: 'i' },
    { key: 'vs', label: 'v(電源)', unit: 'V', axis: 'v' },
  ];

  state.elements.forEach(element => {
    state.signals.push(
      { key: signalBuffer('v', element.id), label: 'v(' + element.id + ')', unit: 'V', axis: 'v' },
      { key: signalBuffer('i', element.id), label: 'i(' + element.id + ')', unit: 'A', axis: 'i' },
    );
    if (element.kind === 'TH') {
      state.signals.push(
        { key: signalBuffer('temp', element.id), label: 'T(' + element.id + ')', unit: '°C', axis: 'temp' },
      );
    }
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

  const firstThermistor = state.elements.find(element => element.kind === 'TH');
  if (firstThermistor) state.selected.add(signalBuffer('temp', firstThermistor.id));

  $('chk').innerHTML = state.signals.map((signal, index) => (
    `<label><input type="checkbox" data-key="${signal.key}" ${state.selected.has(signal.key) ? 'checked' : ''}><i class="sw" style="background:var(--c${index % 8 + 1})"></i>${signal.label}</label>`
  )).join('');

  buildTransformerControls();
}

function transformerUsedByOther(uid, id) {
  return state.transformers.some(transformer => (
    transformer.uid !== uid && (transformer.a === id || transformer.b === id)
  ));
}

function buildTransformerControls() {
  const card = $('transformerCard');
  const title = $('transformerTitle');

  if (state.mode === 'transformer') {
    title.textContent = 'トランス（一次・二次）';
    const primaryL = state.primaryElements.filter(element => element.kind === 'L');
    const secondaryL = state.secondaryElements.filter(element => element.kind === 'L');
    card.hidden = !(primaryL.length && secondaryL.length);
    if (card.hidden) {
      $('transformerParams').innerHTML = '<p class="transformer-hint">一次側の式と二次側の式に、それぞれ L を1つ以上置いてください。</p>';
      return;
    }

    const transformer = state.transformer;
    if (!transformer) {
      $('transformerParams').innerHTML = '';
      return;
    }

    const primaryOptions = primaryL.map(element => (
      `<option value="${element.id}"${element.id === transformer.a ? ' selected' : ''}>${element.id}</option>`
    )).join('');
    const secondaryOptions = secondaryL.map(element => (
      `<option value="${element.id}"${element.id === transformer.b ? ' selected' : ''}>${element.id}</option>`
    )).join('');

    $('transformerParams').innerHTML = `<div class="transformer-row">
      <label class="field"><span>一次巻線</span><select data-tr-a="${transformer.uid}">${primaryOptions}</select></label>
      <label class="field"><span>二次巻線</span><select data-tr-b="${transformer.uid}">${secondaryOptions}</select></label>
      <label class="field"><span>巻数比 n</span><input data-tr="${transformer.uid}" data-field="n" type="number" step="any" min="0" inputmode="decimal" value="${transformer.n}"><em>—</em></label>
      <label class="field"><span>Lm</span><input data-tr="${transformer.uid}" data-field="Lm" type="number" step="any" min="0" inputmode="decimal" value="${transformer.Lm}"><em>mH</em></label>
      <label class="field"><span>結合係数 k</span><input data-tr="${transformer.uid}" data-field="k" type="number" step="any" min="0" max="0.999" inputmode="decimal" value="${transformer.k}"><em>—</em></label>
      <label class="field"><span>R1</span><input data-tr="${transformer.uid}" data-field="r1" type="number" step="any" min="0" inputmode="decimal" value="${transformer.r1}"><em>Ω</em></label>
      <label class="field"><span>R2</span><input data-tr="${transformer.uid}" data-field="r2" type="number" step="any" min="0" inputmode="decimal" value="${transformer.r2}"><em>Ω</em></label>
      <label class="field"><span>極性</span><select data-tr="${transformer.uid}" data-field="dot"><option value="1"${transformer.dot >= 0 ? ' selected' : ''}>同相</option><option value="-1"${transformer.dot < 0 ? ' selected' : ''}>逆相</option></select></label>
    </div>
    <p class="transformer-hint">二次側の式は <code>L2|R</code> のように、巻線と負荷が並列になるよう書くと閉回路になります。二次側は内部の高抵抗基準で接地し、差動動作は絶縁として扱います。</p>`;
    return;
  }

  title.textContent = '結合インダクタ（オートトランス）';
  const lElements = state.elements.filter(element => element.kind === 'L');
  card.hidden = lElements.length < 2;
  if (card.hidden) {
    $('transformerParams').innerHTML = '';
    return;
  }

  const rows = state.transformers.map(transformer => {
    const options = (selectedId, otherId) => lElements
      .filter(element => element.id === selectedId || (
        element.id !== otherId && !transformerUsedByOther(transformer.uid, element.id)
      ))
      .map(element => `<option value="${element.id}"${element.id === selectedId ? ' selected' : ''}>${element.id}</option>`)
      .join('');

    return `<div class="transformer-row">
      <label class="field"><span>一次巻線</span><select data-tr-a="${transformer.uid}">${options(transformer.a, transformer.b)}</select></label>
      <label class="field"><span>二次巻線</span><select data-tr-b="${transformer.uid}">${options(transformer.b, transformer.a)}</select></label>
      <label class="field"><span>巻数比 n</span><input data-tr="${transformer.uid}" data-field="n" type="number" step="any" min="0" inputmode="decimal" value="${transformer.n}"><em>—</em></label>
      <label class="field"><span>Lm</span><input data-tr="${transformer.uid}" data-field="Lm" type="number" step="any" min="0" inputmode="decimal" value="${transformer.Lm}"><em>mH</em></label>
      <label class="field"><span>結合係数 k</span><input data-tr="${transformer.uid}" data-field="k" type="number" step="any" min="0" max="0.999" inputmode="decimal" value="${transformer.k}"><em>—</em></label>
      <label class="field"><span>R1</span><input data-tr="${transformer.uid}" data-field="r1" type="number" step="any" min="0" inputmode="decimal" value="${transformer.r1}"><em>Ω</em></label>
      <label class="field"><span>R2</span><input data-tr="${transformer.uid}" data-field="r2" type="number" step="any" min="0" inputmode="decimal" value="${transformer.r2}"><em>Ω</em></label>
      <label class="field"><span>極性</span><select data-tr="${transformer.uid}" data-field="dot"><option value="1"${transformer.dot >= 0 ? ' selected' : ''}>同相</option><option value="-1"${transformer.dot < 0 ? ' selected' : ''}>逆相</option></select></label>
      <button type="button" class="transformer-remove" data-remove-tr="${transformer.uid}">削除</button>
    </div>`;
  }).join('');

  const usedCount = state.transformers.length * 2;
  const canAdd = lElements.length - usedCount >= 2;
  const addButton = canAdd
    ? '<button type="button" class="transformer-add" data-add-tr="1">トランスを追加</button>'
    : '';
  const hint = state.transformers.length
    ? ''
    : '<p class="transformer-hint">L 巻線を2つ以上配置すると、トランスとして結合できます。</p>';

  $('transformerParams').innerHTML = rows + addButton + hint;
}

function addTransformer() {
  const free = state.elements.filter(
    element => element.kind === 'L' && !isTransformerWinding(element.id),
  );
  if (free.length < 2) return;
  state.transformers.push({
    uid: ++nextTransformerUid,
    a: free[0].id,
    b: free[1].id,
    ...TRANSFORMER_DEFAULTS,
  });
  buildControls();
  refresh();
}

function handleTransformerInput(event) {
  const target = event.target;
  const uid = target.dataset.tr;
  const field = target.dataset.field;
  if (!uid || !field || field === 'dot') return;
  const transformer = findTransformer(+uid);
  if (!transformer) return;
  transformer[field] = numberFrom(target);
  refresh();
}

function handleTransformerChange(event) {
  const target = event.target;
  if (target.dataset.trA !== undefined) {
    const transformer = findTransformer(+target.dataset.trA);
    if (!transformer) return;
    transformer.a = target.value;
    buildControls();
    refresh();
    return;
  }
  if (target.dataset.trB !== undefined) {
    const transformer = findTransformer(+target.dataset.trB);
    if (!transformer) return;
    transformer.b = target.value;
    buildControls();
    refresh();
    return;
  }
  if (target.dataset.tr && target.dataset.field === 'dot') {
    const transformer = findTransformer(+target.dataset.tr);
    if (!transformer) return;
    transformer.dot = +target.value;
    refresh();
  }
}

function handleTransformerClick(event) {
  const target = event.target;
  if (target.dataset.addTr !== undefined) {
    addTransformer();
    return;
  }
  if (target.dataset.removeTr !== undefined) {
    state.transformers = state.transformers.filter(
      item => item.uid !== +target.dataset.removeTr,
    );
    buildControls();
    refresh();
  }
}

function updateModeUI() {
  const transformerMode = state.mode === 'transformer';
  $('singleExpr').hidden = transformerMode;
  $('dualExpr').hidden = !transformerMode;
  document.querySelectorAll('input[name="mode"]').forEach(input => {
    input.checked = input.value === state.mode;
  });
  const title = $('transformerTitle');
  if (title) {
    title.textContent = transformerMode ? 'トランス（一次・二次）' : '結合インダクタ（オートトランス）';
  }
}

function refresh() {
  const waveform = $('wf').value;
  $('sinp').hidden = waveform === 'step';
  $('dutyp').hidden = waveform !== 'pulse';
  updateModeUI();

  try {
    if (state.mode === 'transformer') {
      state.primaryTree = parseCircuit($('Fp').value);
      state.secondaryTree = parseCircuit($('Fs').value);
      state.primaryElements = flattenElements(state.primaryTree);
      state.secondaryElements = flattenElements(state.secondaryTree);

      const ids = new Set();
      [...state.primaryElements, ...state.secondaryElements].forEach(element => {
        if (ids.has(element.id)) {
          throw new Error(element.id + ' が一次側と二次側の両方で使われています。別の名前にしてください');
        }
        ids.add(element.id);
      });

      state.elements = [...state.primaryElements, ...state.secondaryElements];
      normalizeTransformers();
      applyTransformerValues();
      const elementKey = 'T:' + state.elements.map(element => element.id).join();
      if (elementKey !== state.elementKey) {
        state.elementKey = elementKey;
        buildControls();
      }

      $('err').textContent = '';
      state.result = simulate();
      renderDiagram();
    } else {
      state.tree = parseCircuit($('F').value);
      state.elements = flattenElements(state.tree);
      normalizeTransformers();
      applyTransformerValues();
      const elementKey = state.elements.map(element => element.id).join();
      if (elementKey !== state.elementKey) {
        state.elementKey = elementKey;
        buildControls();
      }

      $('err').textContent = '';
      state.result = simulate();
      renderDiagram();
    }
  } catch (error) {
    $('err').textContent = error.message;
    state.result = null;
  }

  drawChart();
}

/* ---------- 設定の保存・読み込み ---------- */
function setIoMessage(message, isError = false) {
  const element = $('ioMsg');
  if (!element) return;
  element.textContent = message;
  element.classList.toggle('is-error', isError);
}

const cloneParameters = parameters => Object.fromEntries(
  Object.entries(parameters || {}).map(([id, values]) => [id, { ...values }]),
);

const transformerSettings = transformer => {
  if (!transformer) return null;
  const { uid, ...rest } = transformer;
  return { ...rest };
};

const settingsNumber = (value, fallback) => {
  const number = typeof value === 'number' ? value : parseFloat(value);
  return Number.isFinite(number) ? number : fallback;
};

const compactNumber = value => (
  Number.isFinite(value) ? +value.toPrecision(12) : value
);

function collectSettings() {
  return {
    format: SETTINGS_FORMAT,
    version: SETTINGS_VERSION,
    savedAt: new Date().toISOString(),
    mode: state.mode,
    expressions: {
      single: $('F').value,
      primary: $('Fp').value,
      secondary: $('Fs').value,
    },
    source: {
      waveform: $('wf').value,
      voltage: $('V').value,
      frequency: $('fq').value,
      phase: $('ph').value,
      duty: $('duty').value,
    },
    range: {
      start: $('t0').value,
      end: $('tm').value,
    },
    values: { ...state.values },
    initial: { ...state.initial },
    diode: cloneParameters(state.diode),
    thermistor: cloneParameters(state.thermistor),
    fet: {
      ...state.fet,
      ton: compactNumber(state.fet.ton),
      toff: compactNumber(state.fet.toff),
    },
    transformers: state.transformers.map(transformerSettings),
    transformer: transformerSettings(state.transformer),
    selected: [...state.selected],
  };
}

function saveSettings() {
  try {
    const blob = new Blob([JSON.stringify(collectSettings(), null, 2)], {
      type: 'application/json',
    });
    const url = URL.createObjectURL(blob);
    const link = document.createElement('a');
    const stamp = new Date().toISOString().replace(/[:.]/g, '-').slice(0, 19);
    link.href = url;
    link.download = 'rlc-settings-' + stamp + '.json';
    document.body.appendChild(link);
    link.click();
    link.remove();
    setTimeout(() => URL.revokeObjectURL(url), 0);
    setIoMessage('設定を JSON ファイルとして保存しました');
  } catch (error) {
    setIoMessage('設定を保存できませんでした: ' + error.message, true);
  }
}

function applySettings(data) {
  if (!data || typeof data !== 'object' || Array.isArray(data)) {
    throw new Error('設定ファイルの形式が正しくありません');
  }
  if (data.format !== undefined && data.format !== SETTINGS_FORMAT) {
    throw new Error('このアプリの設定ファイルではありません');
  }
  if (data.version !== undefined && !(settingsNumber(data.version, 0) <= SETTINGS_VERSION)) {
    throw new Error('未対応の設定ファイルのバージョンです');
  }

  const expressions = data.expressions && typeof data.expressions === 'object'
    ? data.expressions
    : {};
  if (typeof expressions.single === 'string') $('F').value = expressions.single;
  if (typeof expressions.primary === 'string') $('Fp').value = expressions.primary;
  if (typeof expressions.secondary === 'string') $('Fs').value = expressions.secondary;

  if (data.mode === 'single' || data.mode === 'transformer') {
    state.mode = data.mode;
  }

  const source = data.source && typeof data.source === 'object' ? data.source : {};
  if (WAVEFORMS.includes(source.waveform)) $('wf').value = source.waveform;
  const sourceFields = { voltage: 'V', frequency: 'fq', phase: 'ph', duty: 'duty' };
  Object.entries(sourceFields).forEach(([key, id]) => {
    if (source[key] !== undefined && source[key] !== null) {
      $(id).value = source[key];
    }
  });

  const range = data.range && typeof data.range === 'object' ? data.range : {};
  if (range.start !== undefined) $('t0').value = range.start;
  if (range.end !== undefined) $('tm').value = range.end;

  state.values = {};
  Object.entries(data.values && typeof data.values === 'object' ? data.values : {})
    .forEach(([id, value]) => {
      const number = settingsNumber(value, NaN);
      if (Number.isFinite(number)) state.values[id] = number;
    });

  state.initial = {};
  Object.entries(data.initial && typeof data.initial === 'object' ? data.initial : {})
    .forEach(([id, value]) => {
      const number = settingsNumber(value, NaN);
      if (Number.isFinite(number)) state.initial[id] = number;
    });

  state.diode = {};
  Object.entries(data.diode && typeof data.diode === 'object' ? data.diode : {})
    .forEach(([id, parameters]) => {
      if (parameters && typeof parameters === 'object') {
        state.diode[id] = { ...DIODE_DEFAULTS, ...parameters };
      }
    });

  state.thermistor = {};
  Object.entries(data.thermistor && typeof data.thermistor === 'object' ? data.thermistor : {})
    .forEach(([id, parameters]) => {
      if (parameters && typeof parameters === 'object') {
        state.thermistor[id] = { ...THERMISTOR_DEFAULTS, ...parameters };
      }
    });

  const fet = data.fet && typeof data.fet === 'object' ? data.fet : {};
  state.fet = {
    ...FET_DEFAULTS,
    ...fet,
    mode: fet.mode === 'time' ? 'time' : 'freq',
  };
  ['fsw', 'duty', 'ton', 'toff', 'Ron', 'Roff'].forEach(key => {
    state.fet[key] = settingsNumber(state.fet[key], FET_DEFAULTS[key]);
  });

  const readTransformer = transformer => {
    if (!transformer || typeof transformer !== 'object') return null;
    if (typeof transformer.a !== 'string' || typeof transformer.b !== 'string') return null;
    return { ...TRANSFORMER_DEFAULTS, ...transformer, uid: ++nextTransformerUid };
  };

  state.transformers = Array.isArray(data.transformers)
    ? data.transformers.map(readTransformer).filter(Boolean)
    : [];
  state.transformer = readTransformer(data.transformer);

  if (Array.isArray(data.selected)) {
    state.selected = new Set(data.selected.filter(key => typeof key === 'string'));
  }

  state.elementKey = '';
  updateModeUI();
  refresh();
}

/* ---------- イベント ---------- */
$('pre').innerHTML = PRESETS.map(value => `<button type="button">${value}</button>`).join('')
  + TRANSFORMER_PRESETS.map((preset, index) => (
    `<button type="button" data-transformer-preset="${index}">${preset.label}</button>`
  )).join('');

function applyTransformerPreset(preset) {
  state.mode = 'transformer';
  $('Fp').value = preset.primary;
  $('Fs').value = preset.secondary;
  if (preset.values) {
    state.values = { ...state.values, ...preset.values };
  }
  if (preset.source) {
    $('wf').value = preset.source.waveform;
    $('V').value = preset.source.voltage;
    $('fq').value = preset.source.frequency;
    $('ph').value = preset.source.phase ?? 0;
    $('duty').value = preset.source.duty ?? 50;
  }
  $('tm').value = '';
  $('t0').value = '';
  state.transformer = {
    uid: ++nextTransformerUid,
    ...TRANSFORMER_DEFAULTS,
    ...preset.transformer,
  };
  state.elementKey = '';
  updateModeUI();
  refresh();
}

function applySinglePreset(expression) {
  state.mode = 'single';
  $('F').value = expression;
  state.elementKey = '';
  updateModeUI();
  refresh();
}

$('pre').addEventListener('click', event => {
  if (event.target.tagName !== 'BUTTON') return;
  const transformerPreset = event.target.dataset.transformerPreset;
  if (transformerPreset !== undefined) {
    applyTransformerPreset(TRANSFORMER_PRESETS[+transformerPreset]);
    return;
  }
  applySinglePreset(event.target.textContent);
});

$('saveBtn').addEventListener('click', saveSettings);

$('loadBtn').addEventListener('click', () => {
  $('loadFile').click();
});

$('loadFile').addEventListener('change', async event => {
  const file = event.target.files && event.target.files[0];
  event.target.value = '';
  if (!file) return;
  try {
    const data = JSON.parse(await file.text());
    applySettings(data);
    setIoMessage('設定を読み込みました: ' + file.name);
  } catch (error) {
    setIoMessage('設定を読み込めませんでした: ' + error.message, true);
  }
});

document.querySelectorAll('input[name="mode"]').forEach(input => {
  input.addEventListener('change', () => {
    if (!input.checked) return;
    state.mode = input.value;
    if (state.mode === 'transformer') {
      if (!$('Fp').value.trim()) $('Fp').value = 'L1';
      if (!$('Fs').value.trim()) $('Fs').value = 'L2|R';
    }
    state.elementKey = '';
    updateModeUI();
    refresh();
  });
});

function setFetMode(mode) {
  const fet = state.fet;
  if (mode === fet.mode) return;
  if (mode === 'time') {
    const timing = fetTiming('freq');
    if (timing.fsw > 0) {
      fet.ton = timing.ton;
      fet.toff = timing.toff;
    } else {
      fet.ton = FET_DEFAULTS.ton;
      fet.toff = FET_DEFAULTS.toff;
    }
  } else {
    const timing = fetTiming('time');
    if (timing.period > 0) {
      fet.fsw = timing.fsw;
      fet.duty = timing.duty;
    } else {
      fet.fsw = FET_DEFAULTS.fsw;
      fet.duty = FET_DEFAULTS.duty;
    }
  }
  fet.mode = mode;
}

function handleFetModeChange(event) {
  const target = event.target;
  if (target.name !== 'fetMode' || !target.checked) return;
  if (target.value === state.fet.mode) return;
  setFetMode(target.value);
  renderFetControls();
  refresh();
}

function handleParameterInput(event) {
  if (event.target.type === 'radio') return;
  const data = event.target.dataset;
  if (data.initial !== undefined) {
    state.initial[data.initial] = numberFrom(event.target);
  } else if (data.diode !== undefined) {
    diodeParameters(data.diode)[data.field] = numberFrom(event.target);
  } else if (data.thermistor !== undefined) {
    thermistorParameters(data.thermistor)[data.field] = numberFrom(event.target);
  } else if (data.fet !== undefined) {
    const scale = +data.scale || 1;
    state.fet[data.fet] = numberFrom(event.target) * scale;
    const summary = $('fetParams').querySelector('.fet-summary');
    if (summary) summary.textContent = fetSummaryText(fetTiming());
  } else if (data.value !== undefined) {
    state.values[data.value] = numberFrom(event.target);
  }
  refresh();
}

$('params').addEventListener('input', handleParameterInput);
$('fetParams').addEventListener('input', handleParameterInput);
$('fetParams').addEventListener('change', handleFetModeChange);
$('transformerParams').addEventListener('input', handleTransformerInput);
$('transformerParams').addEventListener('change', handleTransformerChange);
$('transformerParams').addEventListener('click', handleTransformerClick);

$('chk').addEventListener('change', event => {
  const key = event.target.dataset.key;
  if (!key) return;
  if (event.target.checked) state.selected.add(key);
  else state.selected.delete(key);
  drawChart();
});

['F', 'Fp', 'Fs', 'V', 'tm', 't0', 'fq', 'ph', 'duty'].forEach(id => {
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



