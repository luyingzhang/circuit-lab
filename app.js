(function () {
'use strict';

var W = 1000, H = 600;
var HALF = { battery: 60, bulb: 40, 'switch': 45 };
var NAMES = { battery: '電池', bulb: '燈泡', 'switch': '開關' };
var LS_STATE = 'circuit-lab-state-v1';
var LS_STARS = 'circuit-lab-stars-v1';

var state = { comps: [], wires: [], next: 1, sel: null, pending: null, wireMode: false };
var predict = { on: false, choice: null };
var stars = {};
var lastSim = null;
var drag = null;

function $(id) { return document.getElementById(id); }
var svg = $('stage');

/* ---------- 基本工具 ---------- */
function getComp(id) { for (var i = 0; i < state.comps.length; i++) if (state.comps[i].id === id) return state.comps[i]; return null; }
function termPos(c, i) { var d = HALF[c.type]; return { x: c.x + (i ? d : -d), y: c.y }; }
function parseTerm(k) { var p = k.split(':'); return { c: getComp(+p[0]), i: +p[1] }; }
function posOfKey(k) { var t = parseTerm(k); return t.c ? termPos(t.c, t.i) : { x: 0, y: 0 }; }
function toSvg(e) {
  var pt = svg.createSVGPoint(); pt.x = e.clientX; pt.y = e.clientY;
  var m = svg.getScreenCTM();
  return m ? pt.matrixTransform(m.inverse()) : { x: 0, y: 0 };
}
function clamp(v, a, b) { return Math.max(a, Math.min(b, v)); }
function termLabel(c, i) {
  if (c.type === 'battery') { var plus = c.flip ? 0 : 1; return NAMES.battery + (i === plus ? '正極（＋）' : '負極（－）'); }
  return NAMES[c.type] + (i ? '右邊接點' : '左邊接點');
}

/* ---------- 電路模擬（簡化模型：每顆燈泡電阻 1，電池每顆 1.5 伏特＋小內阻） ---------- */
function simulate(o) {
  o = o || {};
  var comps = state.comps, tIdx = {}, n = 0, i, j;
  comps.forEach(function (c) { tIdx[c.id + ':0'] = n++; tIdx[c.id + ':1'] = n++; });
  var par = []; for (i = 0; i < n; i++) par.push(i);
  function find(x) { while (par[x] !== x) { par[x] = par[par[x]]; x = par[x]; } return x; }
  function uni(a, b) { a = find(a); b = find(b); if (a !== b) par[a] = b; }
  state.wires.forEach(function (w) { if (tIdx[w.a] !== undefined && tIdx[w.b] !== undefined) uni(tIdx[w.a], tIdx[w.b]); });
  function closed(c) { return (o.sw && o.sw[c.id] !== undefined) ? o.sw[c.id] : c.on; }
  comps.forEach(function (c) { if (c.type === 'switch' && closed(c)) uni(tIdx[c.id + ':0'], tIdx[c.id + ':1']); });
  var nodeOf = {}, m = 0;
  function node(t) { var r = find(t); if (nodeOf[r] === undefined) nodeOf[r] = m++; return nodeOf[r]; }
  for (i = 0; i < n; i++) node(i);
  var G = [], I = [];
  for (i = 0; i < m; i++) { G.push(new Array(m).fill(0)); I.push(0); G[i][i] += 1e-9; }
  function stamp(a, b, g) { if (a === b) return; G[a][a] += g; G[b][b] += g; G[a][b] -= g; G[b][a] -= g; }
  var bulbs = [], bats = [];
  comps.forEach(function (c) {
    var a = node(tIdx[c.id + ':0']), b = node(tIdx[c.id + ':1']);
    if (c.type === 'bulb') {
      var ok = !c.broken && o.brk !== c.id;
      bulbs.push({ c: c, a: a, b: b, ok: ok });
      if (ok) stamp(a, b, 1);
    } else if (c.type === 'battery') {
      var V = c.cells * 1.5, r = 0.05 * c.cells, g = 1 / r;
      var pn = c.flip ? a : b, mn = c.flip ? b : a;
      bats.push({ c: c, pn: pn, mn: mn, V: V, g: g });
      if (pn !== mn) { stamp(pn, mn, g); I[pn] += V * g; I[mn] -= V * g; }
    }
  });
  // 高斯消去
  var A = G.map(function (row, k) { return row.concat([I[k]]); }), x = new Array(m).fill(0);
  for (i = 0; i < m; i++) {
    var p = i;
    for (j = i + 1; j < m; j++) if (Math.abs(A[j][i]) > Math.abs(A[p][i])) p = j;
    var tmp = A[i]; A[i] = A[p]; A[p] = tmp;
    var d = A[i][i]; if (Math.abs(d) < 1e-14) continue;
    for (j = i + 1; j < m; j++) {
      var f = A[j][i] / d; if (f === 0) continue;
      for (var k = i; k <= m; k++) A[j][k] -= f * A[i][k];
    }
  }
  for (i = m - 1; i >= 0; i--) {
    var s = A[i][m];
    for (j = i + 1; j < m; j++) s -= A[i][j] * x[j];
    x[i] = Math.abs(A[i][i]) < 1e-14 ? 0 : s / A[i][i];
  }
  var res = { bulbs: {}, short: false, live: {}, nodeOf: nodeOf, find: find, tIdx: tIdx };
  bulbs.forEach(function (bl) {
    var cur = bl.ok ? Math.abs(x[bl.a] - x[bl.b]) : 0;
    var P = cur * cur;
    var br = Math.min(1, Math.sqrt(P / 12));
    if (br < 0.05) br = 0;
    res.bulbs[bl.c.id] = br;
    if (cur > 0.02) { res.live[bl.a] = true; res.live[bl.b] = true; }
  });
  bats.forEach(function (bt) {
    if (bt.pn === bt.mn) { res.short = true; return; }
    var vt = x[bt.pn] - x[bt.mn];
    if (vt < 0.3 * bt.V) res.short = true;
    if (Math.abs((bt.V - vt) * bt.g) > 0.02) { res.live[bt.pn] = true; res.live[bt.mn] = true; }
  });
  res.isLive = function (key) { return !!res.live[nodeOf[find(tIdx[key])]]; };
  return res;
}
function litCount(sim) { var n = 0; for (var k in sim.bulbs) if (sim.bulbs[k] > 0) n++; return n; }
function totalB(sim) { var s = 0; for (var k in sim.bulbs) s += sim.bulbs[k]; return s; }

/* ---------- 狀態診斷（給學生看的文字） ---------- */
function levelWord(b) { return b >= 0.85 ? '很亮' : b >= 0.55 ? '亮' : b >= 0.3 ? '有點暗' : '很暗'; }
function danglingCount() {
  var used = {}; state.wires.forEach(function (w) { used[w.a] = 1; used[w.b] = 1; });
  var n = 0;
  state.comps.forEach(function (c) { if (c.type !== 'switch' || true) { if (!used[c.id + ':0']) n++; if (!used[c.id + ':1']) n++; } });
  return n;
}
function diagnose(sim) {
  var bats = state.comps.filter(function (c) { return c.type === 'battery'; });
  var bulbs = state.comps.filter(function (c) { return c.type === 'bulb'; });
  if (!state.comps.length) return ['info', '👋 從左邊的零件區，把零件拖到工作區，或按一下零件，就會放進來。先放電池和燈泡吧！'];
  if (!bats.length) return ['info', '還沒有電池喔！電池是「電的來源」，先放一顆電池。'];
  if (!bulbs.length) return ['info', '再放一顆燈泡，看看電能不能讓它亮起來。'];
  if (sim.short) return ['bad', '⚠️ 短路了！電不經過燈泡，直接從電池繞一小圈回去。電池會發燙，快把那條多餘的導線拆掉！'];
  var lit = litCount(sim), dang = danglingCount();
  var brokenNote = bulbs.some(function (b) { return b.broken; }) ? '（有燈泡壞掉了。）' : '';
  if (lit === 0) {
    if (!state.wires.length) return ['warn', '零件還沒有用導線連起來。點一個圓圈接點，再點另一個圓圈接點，就會接上導線。'];
    var offSw = state.comps.filter(function (c) { return c.type === 'switch' && !c.on; });
    for (var i = 0; i < offSw.length; i++) {
      var t = {}; t[offSw[i].id] = true;
      if (litCount(simulate({ sw: t })) > 0) return ['warn', '開關是打開的，電過不去。按一下開關，把它關上！'];
    }
    var broken = bulbs.filter(function (b) { return b.broken; });
    if (broken.length) {
      var allFixed = true;
      state.comps.forEach(function (c) { if (c.type === 'bulb') c.broken = false; });
      if (litCount(simulate()) === 0) allFixed = false;
      state.comps.forEach(function (c) { if (c.type === 'bulb') c.broken = broken.indexOf(c) >= 0; });
      if (allFixed) return ['warn', '燈泡壞掉了，電過不去。選取壞掉的燈泡，按「修好燈泡」。'];
    }
    return ['warn', '這裡沒有接成完整的圈！電要從電池的「＋」出發，走過燈泡，再回到電池的「－」，中間不能斷掉。' + (dang ? '橘色圓圈的接點還沒接線喔。' : '')];
  }
  var msg = '', unlit = bulbs.length - bulbs.filter(function (b) { return b.broken; }).length - lit;
  if (lit === 1) {
    var b1 = 0; for (var k in sim.bulbs) b1 = Math.max(b1, sim.bulbs[k]);
    msg = '💡 燈泡亮了！亮度 ' + Math.round(b1 * 100) + '%（' + levelWord(b1) + '）。想一想：電池變多，燈泡會怎樣？';
  } else {
    var ids = Object.keys(sim.bulbs).filter(function (k) { return sim.bulbs[k] > 0; });
    var allOff = true, allOn = true;
    ids.forEach(function (k) {
      var s2 = simulate({ brk: +k }), rest = litCount(s2);
      if (rest > 0) allOff = false;
      if (rest !== ids.length - 1) allOn = false;
    });
    if (allOff) msg = '💡 這些燈泡「串聯」：電只有一條路，要排隊通過每顆燈泡，所以燈泡越多越暗。拿掉一顆，其他也會熄。';
    else if (allOn) msg = '💡 這些燈泡「並聯」：每顆燈泡都有自己的路，亮度不會變暗。一顆壞掉，其他還是亮。';
    else msg = '💡 這是串聯加並聯的混合接法，試試弄壞一顆燈泡，看看誰會熄！';
  }
  if (unlit > 0) msg += ' 有燈泡沒亮，檢查它的接線。';
  return ['ok', msg + brokenNote];
}

/* ---------- 挑戰 ---------- */
var CHALLENGES = [
  { id: 'switch', title: '開關小管家', desc: '接一顆燈泡和一個開關：開關關上燈就亮、打開燈就熄。', hint: '把電池、開關、燈泡接成一個圈。', test: function (sim) {
    if (sim.short) return false;
    return state.comps.some(function (c) {
      if (c.type !== 'switch') return false;
      var a = {}, b = {}; a[c.id] = true; b[c.id] = false;
      var sa = simulate({ sw: a }), sb = simulate({ sw: b });
      return !sa.short && litCount(sa) >= 1 && litCount(sb) === 0;
    });
  } },
  { id: 'series', title: '手拉手串聯', desc: '讓兩顆燈泡串在同一條路上，而且兩顆都亮。', hint: '電池 → 燈泡 → 燈泡 → 回電池，排成一個大圈。', test: function (sim) {
    if (sim.short) return false;
    var ids = Object.keys(sim.bulbs).filter(function (k) { return sim.bulbs[k] > 0; });
    return ids.length >= 2 && ids.every(function (k) { return litCount(simulate({ brk: +k })) === 0; });
  } },
  { id: 'parallel', title: '各走各的路', desc: '讓兩顆燈泡都亮，而且其中一顆壞掉，另一顆還亮。', hint: '試試並聯：兩顆燈泡各自接到電池的兩端。用「弄壞燈泡」來測試！', test: function (sim) {
    if (sim.short) return false;
    var ids = Object.keys(sim.bulbs).filter(function (k) { return sim.bulbs[k] > 0; });
    return ids.length >= 2 && ids.every(function (k) { return litCount(simulate({ brk: +k })) === ids.length - 1; });
  } },
  { id: 'bright', title: '最亮的燈', desc: '讓一顆燈泡亮到 100%。', hint: '電池串聯越多越亮。選取電池，把顆數改成 3 顆。', test: function (sim) {
    if (sim.short) return false;
    for (var k in sim.bulbs) if (sim.bulbs[k] >= 0.97) return true;
    return false;
  } }
];
function renderChallenges() {
  var h = '';
  CHALLENGES.forEach(function (c, i) {
    var d = stars[c.id];
    h += '<li class="' + (d ? 'done' : '') + '"><div class="ct">' + (d ? '★' : '☆') + ' 任務 ' + (i + 1) + '：' + c.title + '</div><div>' + c.desc + '</div>' +
      '<details><summary>需要提示嗎？</summary><div>' + c.hint + '</div></details></li>';
  });
  $('challenges').innerHTML = h;
  $('starCount').textContent = Object.keys(stars).length;
}
function checkChallenges(sim) {
  var changed = false;
  CHALLENGES.forEach(function (c) {
    if (!stars[c.id] && c.test(sim)) { stars[c.id] = 1; changed = true; toast('⭐ 過關了！「' + c.title + '」得到一顆星星！'); }
  });
  if (changed) { try { localStorage.setItem(LS_STARS, JSON.stringify(Object.keys(stars))); } catch (e) {} renderChallenges(); }
}
var toastTimer = null;
function toast(t) {
  var el = $('toast'); el.textContent = t; el.classList.remove('show'); void el.offsetWidth; el.classList.add('show');
  clearTimeout(toastTimer); toastTimer = setTimeout(function () { el.classList.remove('show'); }, 3500);
}

/* ---------- 繪圖 ---------- */
function esc(s) { return String(s).replace(/[&<>"]/g, function (c) { return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]; }); }
function drawComp(c, sim) {
  var sel = state.sel && state.sel.kind === 'comp' && state.sel.id === c.id;
  var g = '', label = '', aria = '';
  if (c.type === 'battery') {
    var seg = 88 / c.cells, v = c.cells * 1.5, plusLeft = c.flip;
    g += '<line x1="-60" y1="0" x2="-44" y2="0" stroke="#111827" stroke-width="6"/><line x1="44" y1="0" x2="60" y2="0" stroke="#111827" stroke-width="6"/>';
    g += '<rect x="-44" y="-22" width="88" height="44" rx="8" fill="#1e3a8a"/>';
    for (var k = 0; k < c.cells; k++) g += '<rect x="' + (-44 + k * seg + 3) + '" y="-17" width="' + (seg - 6) + '" height="34" rx="4" fill="#60a5fa"/>';
    g += '<text x="' + (plusLeft ? -52 : 52) + '" y="-26" text-anchor="middle" font-size="26" font-weight="700" fill="#b91c1c">＋</text>';
    g += '<text x="' + (plusLeft ? 52 : -52) + '" y="-26" text-anchor="middle" font-size="26" font-weight="700" fill="#111827">－</text>';
    label = '電池 ' + c.cells + ' 顆（' + v + ' 伏特）';
    aria = label;
  } else if (c.type === 'bulb') {
    var b = sim.bulbs[c.id] || 0;
    if (b > 0) g += '<circle cx="0" cy="-10" r="' + (30 + 40 * b) + '" fill="#fde047" opacity="' + (0.15 + 0.5 * b) + '"/>';
    g += '<polyline points="-40,0 -22,0 -8,22" fill="none" stroke="#111827" stroke-width="6" stroke-linejoin="round"/><polyline points="40,0 22,0 8,22" fill="none" stroke="#111827" stroke-width="6" stroke-linejoin="round"/>';
    g += '<rect x="-14" y="18" width="28" height="14" rx="3" fill="#4b5563"/>';
    g += '<circle cx="0" cy="-10" r="26" fill="' + (c.broken ? '#9ca3af' : b > 0 ? '#fef08a' : '#e5e7eb') + '" stroke="#111827" stroke-width="4"/>';
    g += '<path d="M-8 18 L-8 2 Q0 -14 8 2 L8 18" fill="none" stroke="' + (b > 0 ? '#ea580c' : '#374151') + '" stroke-width="3"/>';
    if (c.broken) g += '<path d="M-14 -24 L14 4 M14 -24 L-14 4" stroke="#b91c1c" stroke-width="5"/>';
    label = c.broken ? '燈泡：壞掉了' : b > 0 ? '燈泡：' + Math.round(b * 100) + '% ' + levelWord(b) : '燈泡：不亮';
    aria = label;
  } else {
    g += '<line x1="-45" y1="0" x2="-22" y2="0" stroke="#111827" stroke-width="6"/><line x1="22" y1="0" x2="45" y2="0" stroke="#111827" stroke-width="6"/>';
    g += '<line x1="-22" y1="0" x2="' + (c.on ? 22 : 14) + '" y2="' + (c.on ? 0 : -30) + '" stroke="' + (c.on ? '#15803d' : '#b91c1c') + '" stroke-width="8" stroke-linecap="round"/>';
    g += '<circle cx="-22" cy="0" r="6" fill="#111827"/><circle cx="22" cy="0" r="6" fill="#111827"/>';
    label = c.on ? '開關：關上（電通了）' : '開關：打開（電斷了）';
    aria = label + '，按 Enter 切換';
  }
  var out = '<g class="comp" data-comp="' + c.id + '" data-key="c' + c.id + '" tabindex="0" role="button" aria-label="' + esc(aria + (sel ? '（已選取）' : '')) + '" transform="translate(' + c.x + ' ' + c.y + ')">';
  out += '<rect class="focusbox" x="-66" y="-42" width="132" height="102" rx="12" fill="transparent" stroke="' + (sel ? '#1d4ed8' : 'none') + '" stroke-width="4" stroke-dasharray="8 6"/>';
  out += g + '<text x="0" y="' + (c.type === 'battery' ? 46 : 54) + '" text-anchor="middle" font-size="19" font-weight="700" fill="#0f172a" stroke="#fffdf5" stroke-width="4" paint-order="stroke">' + esc(label) + '</text></g>';
  return out;
}
function wirePath(a, b) {
  var mx = (a.x + b.x) / 2, my = Math.max(a.y, b.y) + 40 + Math.min(60, Math.abs(a.x - b.x) / 6);
  return 'M' + a.x + ' ' + a.y + ' Q' + mx + ' ' + my + ' ' + b.x + ' ' + b.y;
}
function render() {
  var sim = simulate(); lastSim = sim;
  var act = document.activeElement, key = act && act.getAttribute && act.closest && svg.contains(act) ? act.getAttribute('data-key') : null;
  var used = {}; state.wires.forEach(function (w) { used[w.a] = 1; used[w.b] = 1; });
  var h = '';
  state.comps.forEach(function (c) { h += drawComp(c, sim); });
  state.wires.forEach(function (w) {
    var a = posOfKey(w.a), b = posOfKey(w.b), d = wirePath(a, b);
    var sel = state.sel && state.sel.kind === 'wire' && state.sel.id === w.id;
    var live = sim.isLive(w.a);
    h += '<g data-wire="' + w.id + '"><path d="' + d + '" fill="none" stroke="transparent" stroke-width="30"/>';
    h += '<path d="' + d + '" fill="none" stroke="' + (sel ? '#1d4ed8' : '#111827') + '" stroke-width="' + (sel ? 9 : 6) + '" stroke-linecap="round"/>';
    if (live) h += '<path class="wire live" d="' + d + '" fill="none" stroke="#f59e0b" stroke-width="4" stroke-dasharray="6 18" stroke-linecap="round"/>';
    h += '</g>';
  });
  state.comps.forEach(function (c) {
    for (var i = 0; i < 2; i++) {
      var k = c.id + ':' + i, p = termPos(c, i);
      var cls = 'term' + (state.pending === k ? ' pending' : '') + (!used[k] && state.pending !== k ? ' dangling' : '');
      h += '<g class="' + cls + '" data-term="' + k + '" data-key="t' + k + '" tabindex="0" role="button" aria-label="' + esc(termLabel(c, i) + (used[k] ? '，已接線' : '，還沒接線') + (state.pending === k ? '，已選取，請選另一個接點' : '，按 Enter 開始接線')) + '" transform="translate(' + p.x + ' ' + p.y + ')">' +
        '<circle r="26" fill="transparent"/><circle class="vis" r="' + (state.wireMode ? 14 : 11) + '"/></g>';
    }
  });
  svg.innerHTML = h;
  svg.setAttribute('class', state.wireMode ? 'wiremode' : '');
  if (key) { var el = svg.querySelector('[data-key="' + key + '"]'); if (el) el.focus({ preventScroll: true }); }
  var d = diagnose(sim);
  var st = $('status');
  if (st.textContent !== d[1]) st.textContent = d[1];
  st.className = 'status ' + d[0];
  updateTools();
  checkChallenges(sim);
}
function updateTools() {
  var s = state.sel, c = s && s.kind === 'comp' ? getComp(s.id) : null;
  $('selName').textContent = c ? '已選取：' + NAMES[c.type] : s ? '已選取：一條導線' : '尚未選取零件（點一下零件或導線）';
  $('grpBattery').hidden = !(c && c.type === 'battery');
  $('grpBulb').hidden = !(c && c.type === 'bulb');
  $('grpSwitch').hidden = !(c && c.type === 'switch');
  $('delBtn').disabled = !s;
  if (c && c.type === 'battery') {
    document.querySelectorAll('[data-cells]').forEach(function (b) { b.classList.toggle('on', +b.dataset.cells === c.cells); b.setAttribute('aria-pressed', String(+b.dataset.cells === c.cells)); });
  }
  if (c && c.type === 'bulb') $('breakBtn').textContent = c.broken ? '🔧 修好燈泡' : '💥 弄壞燈泡';
  if (c && c.type === 'switch') $('toggleBtn').textContent = c.on ? '🔘 把開關打開' : '🔘 把開關關上';
}

/* ---------- 儲存 ---------- */
function save() {
  try { localStorage.setItem(LS_STATE, JSON.stringify({ comps: state.comps, wires: state.wires, next: state.next })); } catch (e) {}
}
function load() {
  try {
    var s = JSON.parse(localStorage.getItem(LS_STATE) || 'null');
    if (s && Array.isArray(s.comps) && Array.isArray(s.wires)) {
      state.comps = s.comps.filter(function (c) { return c && HALF[c.type] && isFinite(c.x) && isFinite(c.y); }).map(function (c) {
        return { id: +c.id, type: c.type, x: clamp(+c.x, 70, W - 70), y: clamp(+c.y, 50, H - 70), cells: clamp(Math.round(+c.cells || 1), 1, 3), flip: !!c.flip, on: !!c.on, broken: !!c.broken };
      });
      state.wires = s.wires.filter(function (w) { return w && typeof w.a === 'string' && typeof w.b === 'string' && getComp(+w.a.split(':')[0]) && getComp(+w.b.split(':')[0]); })
        .map(function (w) { return { id: +w.id, a: w.a, b: w.b }; });
      state.next = Math.max(+s.next || 1, 1);
      state.comps.concat(state.wires).forEach(function (x) { if (x.id >= state.next) state.next = x.id + 1; });
    }
    JSON.parse(localStorage.getItem(LS_STARS) || '[]').forEach(function (id) { stars[id] = 1; });
  } catch (e) {}
}

/* ---------- 動作 ---------- */
function commit() { save(); render(); }
function addComp(type, x, y) {
  var c = { id: state.next++, type: type, x: clamp(Math.round(x), 70, W - 70), y: clamp(Math.round(y), 50, H - 70), cells: 1, flip: false, on: false, broken: false };
  state.comps.push(c); state.sel = { kind: 'comp', id: c.id }; commit();
}
function addAuto(type) {
  for (var i = 0; i < 40; i++) {
    var x = 130 + (i % 4) * 245, y = 110 + Math.floor(i / 4) * 150;
    if (y > H - 80) { x = 130 + Math.random() * 700; y = 100 + Math.random() * 400; }
    var free = state.comps.every(function (c) { return Math.abs(c.x - x) > 130 || Math.abs(c.y - y) > 100; });
    if (free) return addComp(type, x, y);
  }
  addComp(type, 500, 300);
}
function addWire(a, b) {
  if (a === b) return;
  var dup = state.wires.some(function (w) { return (w.a === a && w.b === b) || (w.a === b && w.b === a); });
  if (dup) { toast('這兩個接點已經接過了'); return; }
  var wid = state.next++;
  state.wires.push({ id: wid, a: a, b: b }); state.sel = { kind: 'wire', id: wid };
}
function removeSel() {
  var s = state.sel; if (!s) return;
  if (s.kind === 'comp') {
    state.comps = state.comps.filter(function (c) { return c.id !== s.id; });
    state.wires = state.wires.filter(function (w) { return +w.a.split(':')[0] !== s.id && +w.b.split(':')[0] !== s.id; });
  } else state.wires = state.wires.filter(function (w) { return w.id !== s.id; });
  state.sel = null; state.pending = null; commit();
}
function removeWiresAt(k) {
  state.wires = state.wires.filter(function (w) { return w.a !== k && w.b !== k; }); state.sel = null; commit();
}
function termTap(k) {
  if (!state.pending) { state.pending = k; toast('已選好一個接點，再選另一個接點'); }
  else if (state.pending === k) state.pending = null;
  else { addWire(state.pending, k); state.pending = null; }
  commit();
}

/* 預測模式：要改變電路的動作都經過這裡 */
var PL = { up: '變亮', down: '變暗', same: '不變' };
function setPMsg(t, cls) { var m = $('predictMsg'); m.textContent = t; m.className = 'pmsg ' + (cls || ''); }
function requestChange(why, apply) {
  var hasBulb = state.comps.some(function (c) { return c.type === 'bulb'; });
  if (!predict.on || !hasBulb) { apply(); commit(); return; }
  if (!predict.choice) { setPMsg('✋ 先猜猜看！請先選「變亮／變暗／不變」，再動手驗證。', 'bad'); toast('先預測，再動手！'); return; }
  var before = totalB(simulate());
  apply(); commit();
  var after = totalB(lastSim), diff = after - before;
  var actual = diff > 0.03 ? 'up' : diff < -0.03 ? 'down' : 'same';
  var ok = actual === predict.choice;
  setPMsg((ok ? '✅ 預測正確！' : '🤔 差一點，沒關係！') + ' 你猜「' + PL[predict.choice] + '」，結果是「' + PL[actual] + '」（亮度分數 ' + Math.round(before * 100) + ' → ' + Math.round(after * 100) + '）。' + why, ok ? 'good' : 'bad');
  predict.choice = null; updateChoices();
}
function updateChoices() {
  document.querySelectorAll('.choice').forEach(function (b) { var on = b.dataset.p === predict.choice; b.setAttribute('aria-checked', String(on)); });
}
function toggleSwitch(id) {
  var c = getComp(id); if (!c) return;
  requestChange(c.on ? '開關打開，路斷了，電流過不去。' : '開關關上，電路接成完整的圈，電流就通了。', function () { c.on = !c.on; });
}
function setCells(c, n) {
  if (c.cells === n) return;
  requestChange('電池串聯越多顆，推動電的力量越大，燈泡就越亮。', function () { c.cells = n; });
}
function toggleBreak(c) {
  requestChange(c.broken ? '燈泡修好了，電流又能通過。' : '壞掉的燈泡像斷掉的路：串聯時全部熄滅，並聯時只有它熄滅。', function () { c.broken = !c.broken; });
}

/* ---------- 指標互動 ---------- */
svg.addEventListener('pointerdown', function (e) {
  if (e.button > 0) return;
  var t = e.target.closest ? e.target.closest('[data-term]') : null;
  var w = e.target.closest ? e.target.closest('[data-wire]') : null;
  var cEl = e.target.closest ? e.target.closest('[data-comp]') : null;
  if (t) {
    e.preventDefault();
    var k = t.getAttribute('data-term'), line = document.createElementNS('http://www.w3.org/2000/svg', 'path');
    line.setAttribute('fill', 'none'); line.setAttribute('stroke', '#1d4ed8'); line.setAttribute('stroke-width', '6'); line.setAttribute('stroke-dasharray', '10 8'); line.style.pointerEvents = 'none';
    svg.appendChild(line);
    drag = { kind: 'wire', key: k, sx: e.clientX, sy: e.clientY, moved: false, line: line };
  } else if (cEl) {
    e.preventDefault();
    var id = +cEl.getAttribute('data-comp'), c = getComp(id), p = toSvg(e);
    state.sel = { kind: 'comp', id: id };
    drag = { kind: 'comp', id: id, ox: p.x - c.x, oy: p.y - c.y, sx: e.clientX, sy: e.clientY, moved: false };
    render();
  } else if (w) {
    e.preventDefault();
    state.sel = { kind: 'wire', id: +w.getAttribute('data-wire') }; render();
    return;
  } else {
    state.sel = null; state.pending = null; render(); return;
  }
  window.addEventListener('pointermove', onMove);
  window.addEventListener('pointerup', onUp);
  window.addEventListener('pointercancel', onCancel);
});
function onMove(e) {
  if (!drag) return;
  if (!drag.moved && Math.hypot(e.clientX - drag.sx, e.clientY - drag.sy) > 8) drag.moved = true;
  if (!drag.moved) return;
  var p = toSvg(e);
  if (drag.kind === 'comp') {
    var c = getComp(drag.id); if (!c) return;
    c.x = clamp(Math.round(p.x - drag.ox), 70, W - 70); c.y = clamp(Math.round(p.y - drag.oy), 50, H - 70);
    render();
  } else {
    drag.line.setAttribute('d', wirePath(posOfKey(drag.key), p));
  }
}
function endDrag() {
  window.removeEventListener('pointermove', onMove);
  window.removeEventListener('pointerup', onUp);
  window.removeEventListener('pointercancel', onCancel);
}
function onCancel() { if (drag && drag.line && drag.line.parentNode) drag.line.parentNode.removeChild(drag.line); drag = null; endDrag(); render(); }
function onUp(e) {
  var d = drag; drag = null; endDrag(); if (!d) return;
  if (d.kind === 'comp') {
    var c = getComp(d.id);
    if (d.moved) save();
    else if (c && c.type === 'switch') toggleSwitch(c.id);
    render();
  } else {
    if (d.line.parentNode) d.line.parentNode.removeChild(d.line);
    if (!d.moved) { termTap(d.key); return; }
    var el = document.elementFromPoint(e.clientX, e.clientY), t = el && el.closest ? el.closest('[data-term]') : null;
    if (t && t.getAttribute('data-term') !== d.key) { addWire(d.key, t.getAttribute('data-term')); state.pending = null; commit(); }
    else render();
  }
}
svg.addEventListener('keydown', function (e) {
  var t = e.target.closest ? e.target.closest('[data-term]') : null;
  var cEl = e.target.closest ? e.target.closest('[data-comp]') : null;
  var enter = e.key === 'Enter' || e.key === ' ';
  if (t) {
    var k = t.getAttribute('data-term');
    if (enter) { e.preventDefault(); termTap(k); }
    else if (e.key === 'Delete' || e.key === 'Backspace') { e.preventDefault(); removeWiresAt(k); }
  } else if (cEl) {
    var id = +cEl.getAttribute('data-comp'), c = getComp(id); if (!c) return;
    var step = 20;
    if (enter) { e.preventDefault(); state.sel = { kind: 'comp', id: id }; if (c.type === 'switch') toggleSwitch(id); else render(); }
    else if (e.key === 'Delete' || e.key === 'Backspace') { e.preventDefault(); state.sel = { kind: 'comp', id: id }; removeSel(); }
    else if (e.key.indexOf('Arrow') === 0) {
      e.preventDefault();
      c.x = clamp(c.x + (e.key === 'ArrowRight' ? step : e.key === 'ArrowLeft' ? -step : 0), 70, W - 70);
      c.y = clamp(c.y + (e.key === 'ArrowDown' ? step : e.key === 'ArrowUp' ? -step : 0), 50, H - 70);
      state.sel = { kind: 'comp', id: id }; commit();
    }
  }
});

/* ---------- 零件區（拖拉或點選） ---------- */
document.querySelectorAll('[data-add]').forEach(function (btn) {
  var type = btn.dataset.add;
  btn.addEventListener('pointerdown', function (e) {
    if (e.button > 0) return;
    e.preventDefault();
    var sx = e.clientX, sy = e.clientY, ghost = null, moved = false;
    function move(ev) {
      if (!moved && Math.hypot(ev.clientX - sx, ev.clientY - sy) > 8) {
        moved = true; ghost = document.createElement('div'); ghost.className = 'ghost'; ghost.textContent = btn.querySelector('.ico').textContent; document.body.appendChild(ghost);
      }
      if (ghost) { ghost.style.left = ev.clientX + 'px'; ghost.style.top = ev.clientY + 'px'; }
    }
    function done(ev, cancel) {
      window.removeEventListener('pointermove', move); window.removeEventListener('pointerup', up); window.removeEventListener('pointercancel', cn);
      if (ghost) ghost.remove();
      if (cancel) return;
      if (moved) {
        var r = svg.getBoundingClientRect();
        if (ev.clientX >= r.left && ev.clientX <= r.right && ev.clientY >= r.top && ev.clientY <= r.bottom) { var p = toSvg(ev); addComp(type, p.x, p.y); }
        else addAuto(type);
      } else addAuto(type);
    }
    function up(ev) { done(ev, false); }
    function cn(ev) { done(ev, true); }
    window.addEventListener('pointermove', move); window.addEventListener('pointerup', up); window.addEventListener('pointercancel', cn);
  });
  btn.addEventListener('click', function (e) { if (e.detail === 0) addAuto(type); });
});
$('wireBtn').addEventListener('click', function () {
  state.wireMode = !state.wireMode;
  $('wireBtn').setAttribute('aria-pressed', String(state.wireMode));
  $('wireHint').style.fontWeight = state.wireMode ? '700' : '400';
  if (state.wireMode) toast('接線模式：點一個圓圈，再點另一個圓圈');
  render();
});

/* ---------- 工具列與其他按鈕 ---------- */
function selComp() { var s = state.sel; return s && s.kind === 'comp' ? getComp(s.id) : null; }
document.querySelectorAll('[data-cells]').forEach(function (b) {
  b.addEventListener('click', function () { var c = selComp(); if (c && c.type === 'battery') setCells(c, +b.dataset.cells); });
});
$('flipBtn').addEventListener('click', function () { var c = selComp(); if (c) { c.flip = !c.flip; commit(); } });
$('breakBtn').addEventListener('click', function () { var c = selComp(); if (c && c.type === 'bulb') toggleBreak(c); });
$('toggleBtn').addEventListener('click', function () { var c = selComp(); if (c && c.type === 'switch') toggleSwitch(c.id); });
$('delBtn').addEventListener('click', removeSel);
$('clearBtn').addEventListener('click', function () {
  if (!state.comps.length) return;
  if (window.confirm('要把工作區全部清空嗎？')) { state.comps = []; state.wires = []; state.sel = null; state.pending = null; commit(); }
});
$('resetBtn').addEventListener('click', function () {
  if (!window.confirm('要清除這台裝置上儲存的星星和電路嗎？')) return;
  try { localStorage.removeItem(LS_STATE); localStorage.removeItem(LS_STARS); } catch (e) {}
  stars = {}; state.comps = []; state.wires = []; state.sel = null; state.pending = null; state.next = 1;
  renderChallenges(); render(); toast('已清除儲存的資料');
});
function example(parallel) {
  state.comps = []; state.wires = []; state.next = 1; state.sel = null; state.pending = null;
  function mk(type, x, y) { var c = { id: state.next++, type: type, x: x, y: y, cells: 1, flip: false, on: true, broken: false }; state.comps.push(c); return c; }
  function wire(a, b) { state.wires.push({ id: state.next++, a: a, b: b }); }
  var B = mk('battery', 200, 300), L1, L2;
  if (parallel) {
    L1 = mk('bulb', 600, 140); L2 = mk('bulb', 600, 400);
    wire(B.id + ':1', L1.id + ':0'); wire(B.id + ':1', L2.id + ':0');
    wire(L1.id + ':1', B.id + ':0'); wire(L2.id + ':1', B.id + ':0');
  } else {
    L1 = mk('bulb', 500, 150); L2 = mk('bulb', 800, 300);
    wire(B.id + ':1', L1.id + ':0'); wire(L1.id + ':1', L2.id + ':0'); wire(L2.id + ':1', B.id + ':0');
  }
  commit();
}
$('exSeries').addEventListener('click', function () { example(false); });
$('exParallel').addEventListener('click', function () { example(true); });

$('predictOn').addEventListener('change', function () {
  predict.on = this.checked; predict.choice = null; updateChoices();
  $('predictBody').hidden = !predict.on;
  setPMsg(predict.on ? '先選預測，再按開關、換電池顆數或弄壞燈泡來驗證！' : '', '');
});
document.querySelectorAll('.choice').forEach(function (b) {
  b.addEventListener('click', function () { predict.choice = b.dataset.p; updateChoices(); setPMsg('你預測「' + PL[b.dataset.p] + '」。現在動手驗證吧！', ''); });
});

/* ---------- 啟動 ---------- */
load();
renderChallenges();
render();
})();
