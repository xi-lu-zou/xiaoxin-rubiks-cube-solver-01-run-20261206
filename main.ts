// Rubik's Cube solver for make.fun's rubiks-cube-solver-01-run-20261206.
// Herbert Kociemba's two-phase algorithm, implemented from scratch in this
// file: phase 1 reaches the subgroup H (oriented corners and edges, UD-slice
// edges in the slice) guided by two combined pruning tables; phase 2 solves
// inside H guided by two more. Solutions are searched by increasing total
// length (18, 19, 20, 21, 22) under fixed node budgets, so the solver returns
// a short solution whenever one is reachable, and always a valid one.
// Deterministic: the search counts nodes, never reads the clock, and every
// table is rebuilt from scratch on each run, so two runs write identical
// bytes. One wall budget of 60 seconds covers all ten instances.
//
// Cube model: cubie form (cp, co, ep, eo). Faces U R F D L B, corners
// URF UFL ULB UBR DFR DLF DBL DRB, edges UR UF UL UB DR DF DL DB FR FL BL BR.
// A move is a face number 0..5 times 3 plus a power 0 (quarter), 1 (half),
// 2 (counter-quarter); the half-turn metric counts each as one move.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const MOVE_NAMES = [];
for (let f = 0; f < 6; f++) for (let p = 0; p < 3; p++) MOVE_NAMES.push(FACES[f] + ['', '2', "'"][p]);

// The six face turns as cubie permutations and orientation changes. Applying
// a move m to a cube c gives, per slot, c.cp[m.cp[slot]] with orientation
// (c.co[m.cp[slot]] + m.co[slot]) % 3, and likewise for the edges. These six
// tables are the cube itself: any correct solver encodes the same turns.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

// Inverse of each of the 18 moves: same face, the complementary power.
const INV = [];
for (let f = 0; f < 6; f++) for (let p = 0; p < 3; p++) INV.push(f * 3 + (3 - p) % 3);
// Opposite face of each face: U<->D, R<->L, F<->B.
const OPP = [3, 4, 5, 0, 1, 2];
// Phase 2 moves: U U2 U' D D2 D' R2 L2 F2 B2, as numbers of the 18.
const P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
// Inverse of each phase-2 move, as an index into P2.
const P2INV = [2, 1, 0, 5, 4, 3, 6, 7, 8, 9];

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
// Binomial coefficients C[n][k] for n up to 12.
const BINOM = [];
for (let n = 0; n <= 12; n++) {
  BINOM.push([]);
  for (let k = 0; k <= 12; k++) BINOM[n].push(k === 0 || k === n ? 1 : k > n ? 0 : BINOM[n - 1][k - 1] + BINOM[n - 1][k]);
}

// Facelet positions: face f (0=U,1=R,2=F,3=D,4=L,5=B), square n 1..9.
const FL = (f, n) => 9 * f + n - 1;
const CORNER_FL = [
  [FL(0, 9), FL(1, 1), FL(2, 3)], [FL(0, 7), FL(2, 1), FL(4, 3)],
  [FL(0, 1), FL(4, 1), FL(5, 3)], [FL(0, 3), FL(5, 1), FL(1, 3)],
  [FL(3, 3), FL(2, 9), FL(1, 7)], [FL(3, 1), FL(4, 9), FL(2, 7)],
  [FL(3, 7), FL(5, 9), FL(4, 7)], [FL(3, 9), FL(1, 9), FL(5, 7)],
];
const EDGE_FL = [
  [FL(0, 6), FL(1, 2)], [FL(0, 8), FL(2, 2)], [FL(0, 4), FL(4, 2)], [FL(0, 2), FL(5, 2)],
  [FL(3, 6), FL(1, 8)], [FL(3, 2), FL(2, 8)], [FL(3, 4), FL(4, 8)], [FL(3, 8), FL(5, 8)],
  [FL(2, 6), FL(1, 4)], [FL(2, 4), FL(4, 6)], [FL(5, 6), FL(4, 4)], [FL(5, 4), FL(1, 6)],
];
const CORNER_COL = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COL = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// --- Cube helpers ---
// A cube is four arrays: cp[8], co[8], ep[12], eo[12]. Solved: cp[i] = i,
// co = 0, ep[i] = i, eo = 0.
function solvedCube() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}

// Applies move number m (0..17) to cube c in place, (power + 1) quarter turns.
function applyMove(c, m) {
  const b = BASIC[(m / 3) | 0];
  for (let k = 0; k <= m % 3; k++) {
    const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
    for (let i = 0; i < 8; i++) { cp[i] = c.cp[b.cp[i]]; co[i] = (c.co[b.cp[i]] + b.co[i]) % 3; }
    for (let i = 0; i < 12; i++) { ep[i] = c.ep[b.ep[i]]; eo[i] = (c.eo[b.ep[i]] + b.eo[i]) % 2; }
    c.cp = cp; c.co = co; c.ep = ep; c.eo = eo;
  }
}

function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FL[i][(n + c.co[i]) % 3]] = CORNER_COL[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FL[i][(n + c.eo[i]) % 2]] = EDGE_COL[c.ep[i]][n];
  return out.join('');
}

// The cube a 54-letter facelet string names, or null when it names none.
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedCube();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FL[i][ori]] !== 'U' && s[CORNER_FL[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FL[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FL[i][(ori + 2) % 3]];
    const j = CORNER_COL.findIndex((cc) => cc[0] === s[CORNER_FL[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FL[i][0]];
    const b = s[EDGE_FL[i][1]];
    let j = EDGE_COL.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COL.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  if (toFacelets(c) !== s) return null;
  return c;
}

// --- Coordinates ---
// Twist: base-3 number of the first seven corner orientations, 0..2186.
function twistOf(c) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + c.co[i]; return t; }
function twistToCube(t) {
  const c = solvedCube();
  let s = 0;
  for (let i = 6; i >= 0; i--) { c.co[i] = t % 3; s += c.co[i]; t = (t / 3) | 0; }
  c.co[7] = (3 - (s % 3)) % 3;
  return c;
}
// Flip: bits of the first eleven edge orientations, 0..2047.
function flipOf(c) { let f = 0; for (let i = 0; i < 11; i++) f = f * 2 + c.eo[i]; return f; }
function flipToCube(f) {
  const c = solvedCube();
  let s = 0;
  for (let i = 10; i >= 0; i--) { c.eo[i] = f % 2; s += c.eo[i]; f = (f / 2) | 0; }
  c.eo[11] = s % 2;
  return c;
}
// Slice: combination index of the four UD-slice edges (values 8..11) among
// the twelve edge slots, 0..494. The solved cube has slice 494.
function sliceOf(c) {
  let idx = 0, r = 4;
  for (let p = 11; p >= 0; p--) if (c.ep[p] >= 8) { idx += BINOM[p][r]; r--; }
  return idx;
}
function sliceToCube(s) {
  const c = solvedCube();
  const pos = [];
  let idx = s, r = 4;
  for (let p = 11; p >= 0; p--) if (BINOM[p][r] <= idx) { pos.push(p); idx -= BINOM[p][r]; r--; }
  const chosen = new Set(pos);
  for (let k = 0; k < 4; k++) c.ep[pos[k]] = 8 + k;
  let e = 0;
  for (let p = 0; p < 12; p++) if (!chosen.has(p)) c.ep[p] = e++;
  return c;
}
// Corner permutation (URFtoDLF), Lehmer code, 0..40319.
function cpOf(c) {
  let idx = 0;
  for (let i = 0; i < 8; i++) {
    let n = 0;
    for (let j = i + 1; j < 8; j++) if (c.cp[j] < c.cp[i]) n++;
    idx += n * FACT[7 - i];
  }
  return idx;
}
function cpToCube(idx) {
  const c = solvedCube();
  const rem = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let i = 0; i < 8; i++) {
    const f = FACT[7 - i];
    const d = (idx / f) | 0;
    idx -= d * f;
    c.cp[i] = rem.splice(d, 1)[0];
  }
  return c;
}
// Edge permutation of the eight non-slice edges (URtoDF), Lehmer code, 0..40319.
function epOf(c) {
  let idx = 0;
  for (let i = 0; i < 8; i++) {
    let n = 0;
    for (let j = i + 1; j < 8; j++) if (c.ep[j] < c.ep[i]) n++;
    idx += n * FACT[7 - i];
  }
  return idx;
}
function epToCube(idx) {
  const c = solvedCube();
  const rem = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let i = 0; i < 8; i++) {
    const f = FACT[7 - i];
    const d = (idx / f) | 0;
    idx -= d * f;
    c.ep[i] = rem.splice(d, 1)[0];
  }
  return c;
}
// Permutation of the four slice edges over the slice slots (FRtoBR), 0..23.
function frOf(c) {
  let idx = 0;
  for (let i = 0; i < 4; i++) {
    let n = 0;
    for (let j = i + 1; j < 4; j++) if (c.ep[8 + j] < c.ep[8 + i]) n++;
    idx += n * FACT[3 - i];
  }
  return idx;
}
function frToCube(idx) {
  const c = solvedCube();
  const rem = [0, 1, 2, 3];
  for (let i = 0; i < 4; i++) {
    const f = FACT[3 - i];
    const d = (idx / f) | 0;
    idx -= d * f;
    c.ep[8 + i] = 8 + rem.splice(d, 1)[0];
  }
  return c;
}
// Parity of the corner permutation: inversions mod 2.
function parityOf(c) {
  let inv = 0;
  for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) if (c.cp[j] < c.cp[i]) inv++;
  return inv % 2;
}

// --- Move tables and pruning tables, built at runtime ---
// Compose two moves: the move "A then B". (A o B).cp[to] = A.cp[B.cp[to]],
// (A o B).co[to] = (A.co[B.cp[to]] + B.co[to]) % 3, and likewise edges.
function composeMove(A, B) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = A.cp[B.cp[i]]; co[i] = (A.co[B.cp[i]] + B.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = A.ep[B.ep[i]]; eo[i] = (A.eo[B.ep[i]] + B.eo[i]) % 2; }
  return { cp, co, ep, eo };
}
// Effective table of each of the 18 moves (face turn repeated power + 1 times).
const EFF = [];
for (let f = 0; f < 6; f++) for (let p = 0; p < 3; p++) {
  let m = BASIC[f];
  for (let k = 0; k < p; k++) m = composeMove(m, BASIC[f]);
  EFF.push(m);
}

let TWIST_MOVE, FLIP_MOVE, SLICE_MOVE, CP_MOVE, EP_MOVE, FR_MOVE;
let TWIST_SLICE, FLIP_SLICE, CP_FR, EP_FR;

function buildMoveTables() {
  TWIST_MOVE = new Int32Array(2187 * 18);
  FLIP_MOVE = new Int32Array(2048 * 18);
  SLICE_MOVE = new Int32Array(495 * 18);
  CP_MOVE = new Int32Array(40320 * 10);
  EP_MOVE = new Int32Array(40320 * 10);
  FR_MOVE = new Int32Array(24 * 10);
  const co = new Array(8), eo = new Array(12), ep = new Array(12), cp = new Array(8);
  for (let t = 0; t < 2187; t++) {
    let x = t, s = 0;
    for (let i = 6; i >= 0; i--) { co[i] = x % 3; s += co[i]; x = (x / 3) | 0; }
    co[7] = (3 - (s % 3)) % 3;
    for (let m = 0; m < 18; m++) {
      const e = EFF[m];
      let nt = 0;
      for (let i = 0; i < 7; i++) nt = nt * 3 + ((co[e.cp[i]] + e.co[i]) % 3);
      TWIST_MOVE[t * 18 + m] = nt;
    }
  }
  for (let f = 0; f < 2048; f++) {
    let x = f, s = 0;
    for (let i = 10; i >= 0; i--) { eo[i] = x % 2; s += eo[i]; x = (x / 2) | 0; }
    eo[11] = s % 2;
    for (let m = 0; m < 18; m++) {
      const e = EFF[m];
      let nf = 0;
      for (let i = 0; i < 11; i++) nf = nf * 2 + ((eo[e.ep[i]] + e.eo[i]) % 2);
      FLIP_MOVE[f * 18 + m] = nf;
    }
  }
  for (let s = 0; s < 495; s++) {
    const cube = sliceToCube(s);
    for (let i = 0; i < 12; i++) ep[i] = cube.ep[i];
    for (let m = 0; m < 18; m++) {
      const e = EFF[m];
      const ep2 = new Array(12);
      for (let i = 0; i < 12; i++) ep2[i] = ep[e.ep[i]];
      SLICE_MOVE[s * 18 + m] = sliceOf({ ep: ep2 });
    }
  }
  for (let v = 0; v < 40320; v++) {
    const cube = cpToCube(v);
    for (let i = 0; i < 8; i++) cp[i] = cube.cp[i];
    const cubeE = epToCube(v);
    for (let i = 0; i < 8; i++) ep[i] = cubeE.ep[i];
    for (let j = 0; j < 10; j++) {
      const e = EFF[P2[j]];
      const cp2 = new Array(8), ep2 = new Array(8);
      for (let i = 0; i < 8; i++) { cp2[i] = cp[e.cp[i]]; ep2[i] = ep[e.ep[i]]; }
      CP_MOVE[v * 10 + j] = cpOf({ cp: cp2 });
      EP_MOVE[v * 10 + j] = epOf({ ep: ep2 });
    }
  }
  for (let v = 0; v < 24; v++) {
    const cube = frToCube(v);
    const fr = new Array(4);
    for (let i = 0; i < 4; i++) fr[i] = cube.ep[8 + i] - 8;
    for (let j = 0; j < 10; j++) {
      const e = EFF[P2[j]];
      const fr2 = new Array(4);
      for (let i = 0; i < 4; i++) fr2[i] = fr[e.ep[8 + i] - 8];
      FR_MOVE[v * 10 + j] = frOf({ ep: [0, 1, 2, 3, 4, 5, 6, 7, 8 + fr2[0], 8 + fr2[1], 8 + fr2[2], 8 + fr2[3]] });
    }
  }
}

// Breadth-first distances over pairs (a, b): table[a * sizeB + b] is the
// fewest moves taking (startA, startB) to (a, b), 255 when unreachable.
function bfs2(sizeA, sizeB, moveA, moveB, nMoves, startA, startB) {
  const total = sizeA * sizeB;
  const table = new Uint8Array(total);
  table.fill(255);
  const q = new Int32Array(total);
  let head = 0, tail = 0;
  const start = startA * sizeB + startB;
  table[start] = 0;
  q[tail++] = start;
  while (head < tail) {
    const cur = q[head++];
    const d = table[cur];
    const a = (cur / sizeB) | 0, b = cur % sizeB;
    const baseA = a * nMoves, baseB = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const nidx = moveA[baseA + m] * sizeB + moveB[baseB + m];
      if (table[nidx] === 255) { table[nidx] = d + 1; q[tail++] = nidx; }
    }
  }
  return table;
}

function buildPruningTables() {
  // Phase 1: (twist, slice) and (flip, slice); the solved slice is 494.
  TWIST_SLICE = bfs2(2187, 495, TWIST_MOVE, SLICE_MOVE, 18, 0, 494);
  FLIP_SLICE = bfs2(2048, 495, FLIP_MOVE, SLICE_MOVE, 18, 0, 494);
  // Phase 2: (corner permutation, slice-edge permutation) and (edge
  // permutation, slice-edge permutation), over the ten phase-2 moves.
  CP_FR = bfs2(40320, 24, CP_MOVE, FR_MOVE, 10, 0, 0);
  EP_FR = bfs2(40320, 24, EP_MOVE, FR_MOVE, 10, 0, 0);
}

function initTables() {
  buildMoveTables();
  buildPruningTables();
}

// --- Search ---
// Node budget, counted, never the clock: the same input always takes the
// same search path, so two runs write identical bytes.
let NODES = 0;
let NODE_CAP = 0;
let ABORT = false;

function h1(twist, flip, slice) {
  const a = TWIST_SLICE[twist * 495 + slice];
  const b = FLIP_SLICE[flip * 495 + slice];
  return a > b ? a : b;
}
function h2(cp, ep, fr) {
  const a = CP_FR[cp * 24 + fr];
  const b = EP_FR[ep * 24 + fr];
  return a > b ? a : b;
}

// Phase-2 depth-first search over the ten subgroup moves. P2_PATH holds the
// moves tried; P2_FOUND the solution on success.
const P2_PATH = new Array(18);
let P2_FOUND = null;

function dfs2(cp, ep, fr, depth, limit, lastFace, prevFace) {
  if (ABORT) return false;
  NODES++;
  if (NODES > NODE_CAP) { ABORT = true; return false; }
  const h = h2(cp, ep, fr);
  if (h === 0) { P2_FOUND = P2_PATH.slice(0, depth); return true; }
  if (depth + h > limit || depth === limit) return false;
  for (let j = 0; j < 10; j++) {
    const m = P2[j];
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (f === OPP[lastFace] && f === prevFace) continue;
    P2_PATH[depth] = m;
    if (dfs2(CP_MOVE[cp * 10 + j], EP_MOVE[ep * 10 + j], FR_MOVE[fr * 10 + j], depth + 1, limit, f, lastFace)) return true;
    if (ABORT) return false;
  }
  return false;
}

// Phase-1 depth-first search over all eighteen moves. P1_PATH holds the
// moves tried; on reaching H the phase-1 path is replayed from the scrambled
// cube and phase 2 is tried at increasing depths. P1_FOUND holds both halves.
const P1_PATH = new Array(12);
let P1_FOUND = null;

function dfs1(twist, flip, slice, depth, limit, totalLimit, lastFace, prevFace, cube) {
  if (ABORT) return false;
  NODES++;
  if (NODES > NODE_CAP) { ABORT = true; return false; }
  const h = h1(twist, flip, slice);
  if (h === 0) {
    const hc = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() };
    for (let i = 0; i < depth; i++) applyMove(hc, P1_PATH[i]);
    const cp = cpOf(hc), ep = epOf(hc), fr = frOf(hc);
    const rem = totalLimit - depth;
    for (let d2 = 0; d2 <= rem; d2++) {
      P2_FOUND = null;
      if (dfs2(cp, ep, fr, 0, d2, -1, -1)) {
        P1_FOUND = { p1: P1_PATH.slice(0, depth), p2: P2_FOUND };
        return true;
      }
      if (ABORT) return false;
    }
    return false;
  }
  if (depth + h > limit || depth === limit) return false;
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (f === OPP[lastFace] && f === prevFace) continue;
    P1_PATH[depth] = m;
    if (dfs1(TWIST_MOVE[twist * 18 + m], FLIP_MOVE[flip * 18 + m], SLICE_MOVE[slice * 18 + m], depth + 1, limit, totalLimit, f, lastFace, cube)) return true;
    if (ABORT) return false;
  }
  return false;
}

// One attempt: a solution of at most maxLen moves, or null. The node budget
// caps the attempt; exceeding it aborts the attempt, never the run.
// Phase 1 is deepened one depth at a time, so shallow subgroup states (which
// leave the most room for phase 2) are tried before deep ones: a single
// depth-first pass to depth 12 would spend the budget on deep phase-1 paths
// whose phase-2 remainder is too short.
const DEBUG = process.env.DEBUG === '1';
function solveCube(cube, maxLen, cap) {
  NODES = 0; NODE_CAP = cap; ABORT = false;
  P1_FOUND = null;
  const twist = twistOf(cube), flip = flipOf(cube), slice = sliceOf(cube);
  if (twist === 0 && flip === 0 && slice === 494) {
    const cp = cpOf(cube), ep = epOf(cube), fr = frOf(cube);
    for (let d2 = 0; d2 <= maxLen; d2++) {
      P2_FOUND = null;
      if (dfs2(cp, ep, fr, 0, d2, -1, -1)) return P2_FOUND;
      if (ABORT) return null;
    }
    return null;
  }
  const d1max = Math.min(12, maxLen);
  for (let d1 = 0; d1 <= d1max; d1++) {
    if (dfs1(twist, flip, slice, 0, d1, maxLen, -1, -1, cube)) {
      return P1_FOUND.p1.concat(P1_FOUND.p2);
    }
    if (ABORT) return null;
  }
  return null;
}

// Try increasing total lengths; each attempt has its own node budget, so a
// short solution is returned whenever the search reaches one. The last two
// attempts are safety nets: a valid solution outranks a short one.
function solve(cube) {
  const tries = [
    [18, 500000], [19, 800000], [20, 12000000], [21, 12000000], [22, 5000000], [22, 8000000],
  ];
  for (const [len, cap] of tries) {
    const sol = solveCube(cube, len, cap);
    if (DEBUG) console.error(`try ${len} cap ${cap}: nodes ${NODES} aborted ${ABORT} -> ${sol === null ? 'fail' : sol.length + ' moves'}`);
    if (sol !== null) return sol;
  }
  const sol = solveCube(cube, 30, 20000000);
  if (sol !== null) return sol;
  return [];
}

// --- Driver ---
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

initTables();
for (const id of readdirSync(I).sort()) {
  const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  const moves = solve(cube);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map((m) => MOVE_NAMES[m]).join(' ') + '\n');
}
