// Nonogram solver: exact line DP propagation, probing and deterministic DFS; large puzzles
// go through belief propagation over exact line marginals with decimation.
// Deterministic: no clock, no randomness; every cut-off is a work counter (weighted line DP cells).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// Work budget, in line-DP cell-state updates. Fixed per puzzle and in total; a puzzle that
// hits its cap is written as a partial grid so the others still get their share.
const PER = 5e8, TOTAL = 1.5e9, RESERVE = 2e7; // ~90M units/s locally; the hardest practice puzzle uses 1.15e8
const TH = 0.9999, DAMP = 0.5, SWEEPS = 30, TOL = 0.01, RESID = 400, FLIPS = 8, EPS = 1e-9;
const M = 128;
const F = new Uint8Array(M * M), B = new Uint8Array(M * M);
const PE = new Int32Array(M + 1), D = new Int32Array(M + 1), CW = new Uint8Array(M);
const BT = new Float64Array((M + 1) * (M + 1)), G0 = new Float64Array(M + 1), G1 = new Float64Array(M + 1);
let work = 0, limit = 0, branches = 0, bpBranches = 0, decimated = 0;

// Cell values: 0 unknown, 1 filled, 2 empty. Refines line[0..n) in place to the
// intersection of every placement of clue c consistent with it; false if none exists.
function lineSolve(c: number[], line: Int8Array, n: number): boolean {
  const k = c.length, K = k + 1;
  work += n * K;
  F.fill(0, 0, (n + 1) * K);
  B.fill(0, 0, (n + 1) * K);
  PE[0] = 0;
  for (let i = 0; i < n; i++) PE[i + 1] = PE[i] + (line[i] === 2 ? 1 : 0);
  // state (i,j): cells [0,i) hold the first j blocks and cell i is free to start
  F[0] = 1;
  for (let i = 0; i < n; i++)
    for (let j = 0; j <= k; j++) {
      if (!F[i * K + j]) continue;
      if (line[i] !== 1) F[(i + 1) * K + j] = 1;
      if (j < k) {
        const e = i + c[j];
        if (e <= n && PE[e] === PE[i]) {
          if (e === n) F[n * K + j + 1] = 1;
          else if (line[e] !== 1) F[(e + 1) * K + j + 1] = 1;
        }
      }
    }
  if (!F[n * K + k]) return false;
  B[n * K + k] = 1;
  D.fill(0, 0, n + 1);
  CW.fill(0, 0, n);
  for (let i = n - 1; i >= 0; i--)
    for (let j = 0; j <= k; j++) {
      let v = 0;
      const f = F[i * K + j];
      if (line[i] !== 1 && B[(i + 1) * K + j]) {
        v = 1;
        if (f) CW[i] = 1;
      }
      if (j < k) {
        const e = i + c[j];
        if (e <= n && PE[e] === PE[i] && (e === n ? B[n * K + j + 1] : line[e] !== 1 && B[(e + 1) * K + j + 1])) {
          v = 1;
          if (f) {
            D[i]++;
            D[e]--;
            if (e < n) CW[e] = 1;
          }
        }
      }
      B[i * K + j] = v;
    }
  let s = 0;
  for (let i = 0; i < n; i++) {
    s += D[i];
    const cf = s > 0, cw = CW[i] === 1;
    if (!cf && !cw) return false;
    line[i] = cf && cw ? 0 : cf ? 1 : 2;
  }
  return true;
}

// Line pattern automaton for clue c: pat[s] = 1 (filled) or 2 (mandatory gap), end state S;
// bnd[s] marks states that may also loop on an empty cell (block starts and the end).
function automaton(c: number[]): [Uint8Array, Uint8Array, number] {
  const p: number[] = [], b: number[] = [];
  c.forEach((x, j) => {
    for (let t = 0; t < x; t++) { b.push(t ? 0 : 1); p.push(1); }
    if (j < c.length - 1) { p.push(2); b.push(0); }
  });
  p.push(0); b.push(1);
  return [Uint8Array.from(p), Uint8Array.from(b), p.length - 1];
}

// Exact marginals: mu[i] = P(cell i filled) over all placements consistent with the known cells,
// each weighted by the product of independent priors q. Backward pass is normalised per position;
// the forward pass carries the normalised state posterior, so nothing under- or overflows.
function marginals(pat: Uint8Array, bnd: Uint8Array, S: number, line: Int8Array, q: Float64Array, mu: Float64Array, n: number): boolean {
  const T = S + 1;
  work += 2 * n * T;
  BT.fill(0, n * T, n * T + T);
  BT[n * T + S] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const v = line[i], wf = v === 1 ? 1 : v === 2 ? 0 : q[i], we = v === 2 ? 1 : v === 1 ? 0 : 1 - q[i];
    const o = i * T, o1 = o + T;
    let mx = 0;
    for (let s = 0; s <= S; s++) {
      const p = pat[s];
      let x = p === 1 ? wf * BT[o1 + s + 1] : p === 2 ? we * BT[o1 + s + 1] : 0;
      if (bnd[s]) x += we * BT[o1 + s];
      BT[o + s] = x;
      if (x > mx) mx = x;
    }
    if (mx === 0) return false;
    for (let s = 0; s <= S; s++) BT[o + s] /= mx;
  }
  if (BT[0] === 0) return false;
  let g = G0, h = G1;
  g.fill(0, 0, T);
  g[0] = 1;
  for (let i = 0; i < n; i++) {
    const v = line[i], wf = v === 1 ? 1 : v === 2 ? 0 : q[i], we = v === 2 ? 1 : v === 1 ? 0 : 1 - q[i];
    const o = i * T, o1 = o + T;
    h.fill(0, 0, T);
    let tf = 0, te = 0;
    for (let s = 0; s <= S; s++) {
      if (!g[s] || !BT[o + s]) continue;
      const a = g[s] / BT[o + s], p = pat[s];
      if (p === 1) { const t = a * wf * BT[o1 + s + 1]; tf += t; h[s + 1] += t; }
      else if (p === 2) { const t = a * we * BT[o1 + s + 1]; te += t; h[s + 1] += t; }
      if (bnd[s]) { const t = a * we * BT[o1 + s]; te += t; h[s] += t; }
    }
    const z = tf + te;
    if (!z) return false;
    mu[i] = tf / z;
    for (let s = 0; s <= S; s++) h[s] /= z;
    const t = g; g = h; h = t;
  }
  return true;
}

class OutOfWork extends Error {}

function solve(W: number, H: number, R: number[][], C: number[][]): Int8Array {
  const N = W * H, L = H + W;
  const buf = new Int8Array(M);
  const inq = new Uint8Array(L);
  const stack: number[] = [];
  // line l < H is row l, otherwise column l - H
  const cell = (l: number, i: number) => (l < H ? l * W + i : i * W + (l - H));

  function prop(g: Int8Array, seeds: number[]): boolean {
    for (const l of seeds) if (!inq[l]) { inq[l] = 1; stack.push(l); }
    while (stack.length) {
      if (work > limit) { while (stack.length) inq[stack.pop()!] = 0; throw new OutOfWork(); }
      const l = stack.pop()!;
      inq[l] = 0;
      const row = l < H, n = row ? W : H, c = row ? R[l] : C[l - H];
      for (let i = 0; i < n; i++) buf[i] = g[cell(l, i)];
      if (!lineSolve(c, buf, n)) { while (stack.length) inq[stack.pop()!] = 0; return false; }
      for (let i = 0; i < n; i++) {
        const p = cell(l, i);
        if (g[p] !== buf[i]) {
          g[p] = buf[i];
          const x = row ? H + i : i;
          if (!inq[x]) { inq[x] = 1; stack.push(x); }
        }
      }
    }
    return true;
  }
  const linesOf = (p: number) => [(p / W) | 0, H + (p % W)];

  // Probing: assume each unknown cell both ways; a contradiction fixes the opposite,
  // and cells on which both outcomes agree are fixed too. Repeats until nothing changes.
  function probe(g: Int8Array): boolean {
    for (let changed = true; changed; ) {
      changed = false;
      for (let p = 0; p < N; p++) {
        if (g[p]) continue;
        const a = g.slice(), b = g.slice();
        a[p] = 1;
        b[p] = 2;
        const okA = prop(a, linesOf(p)), okB = prop(b, linesOf(p));
        if (!okA && !okB) return false;
        if (!okA || !okB) {
          g.set(okA ? a : b);
          changed = true;
          continue;
        }
        const seeds: number[] = [];
        for (let q = 0; q < N; q++)
          if (!g[q] && a[q] && a[q] === b[q]) { g[q] = a[q]; seeds.push(...linesOf(q)); }
        if (seeds.length) {
          changed = true;
          if (!prop(g, seeds)) return false;
        }
      }
    }
    return true;
  }

  // DFS: branch on the unknown cell with the fewest unknowns in its row plus column,
  // trying filled first, then empty.
  function dfs(g: Int8Array, pref: Float64Array | null): Int8Array | null {
    if (!probe(g)) return null;
    const ru = new Int32Array(H), cu = new Int32Array(W);
    for (let p = 0; p < N; p++) if (!g[p]) { ru[(p / W) | 0]++; cu[p % W]++; }
    let best = -1, bs = 1e9;
    for (let p = 0; p < N; p++)
      if (!g[p]) {
        const s = ru[(p / W) | 0] + cu[p % W];
        if (s < bs) { bs = s; best = p; }
      }
    if (best < 0) return g;
    branches++;
    for (const v of pref && pref[best] < 0.5 ? [2, 1] : [1, 2]) {
      const a = g.slice();
      a[best] = v;
      if (prop(a, linesOf(best))) {
        const r = dfs(a, pref);
        if (r) return r;
      }
    }
    return null;
  }

  // ---- Belief propagation over exact line marginals (two messages per cell) ----
  const AU = Array.from({ length: L }, (_, l) => automaton(l < H ? R[l] : C[l - H]));
  const q = new Float64Array(M), mu = new Float64Array(M), P = new Float64Array(N);
  const clamp = (x: number) => (x < EPS ? EPS : x > 1 - EPS ? 1 - EPS : x);

  // rm: row factor -> cell, cm: column factor -> cell (probability of filled). A row's prior for
  // each cell is the column message, and the row's own message is divided back out of its marginal.
  function bp(g: Int8Array, rm: Float64Array, cm: Float64Array): boolean {
    for (let sw = 0; sw < SWEEPS; sw++) {
      let dmax = 0;
      for (let l = 0; l < L; l++) {
        if (work > limit) throw new OutOfWork();
        const row = l < H, n = row ? W : H, inn = row ? cm : rm, out = row ? rm : cm;
        let u = 0;
        for (let i = 0; i < n; i++) {
          const p = cell(l, i);
          buf[i] = g[p];
          q[i] = inn[p];
          if (!g[p]) u++;
        }
        if (!u) continue;
        const [pat, bnd, S] = AU[l];
        if (!marginals(pat, bnd, S, buf, q, mu, n)) return false;
        for (let i = 0; i < n; i++) {
          if (buf[i]) continue;
          const p = cell(l, i), m = clamp(mu[i]), qi = q[i];
          const a = m * (1 - qi), nw = a / (a + (1 - m) * qi);
          const old = out[p], v = clamp(DAMP * old + (1 - DAMP) * nw), d = Math.abs(v - old);
          out[p] = v;
          if (d > dmax) dmax = d;
        }
      }
      if (dmax < TOL) break;
    }
    for (let p = 0; p < N; p++) {
      const a = rm[p] * cm[p];
      P[p] = a / (a + (1 - rm[p]) * (1 - cm[p]));
    }
    return true;
  }

  // Decimation: fix every cell whose posterior clears TH, then propagate exactly. A contradictory
  // batch is retried with each of its least confident cells flipped; failing that, or when nothing
  // clears TH, branch on the most constrained cell in BP order. Small residuals go to probing.
  function search(g: Int8Array, rm: Float64Array, cm: Float64Array): Int8Array | null {
    for (;;) {
      let u = 0;
      for (let p = 0; p < N; p++) if (!g[p]) u++;
      if (!u) return g;
      if (u <= RESID) return dfs(g, P.slice());
      if (!bp(g, rm, cm)) return null;
      const batch: number[] = [];
      for (let p = 0; p < N; p++) if (!g[p] && (P[p] >= TH || P[p] <= 1 - TH)) batch.push(p);
      let next: Int8Array | null = null;
      if (batch.length) {
        const conf = (p: number) => Math.max(P[p], 1 - P[p]);
        const weak = batch.slice().sort((x, y) => conf(x) - conf(y) || x - y).slice(0, FLIPS);
        for (let f = -1; f < weak.length && !next; f++) {
          const a = g.slice(), seeds: number[] = [];
          for (const p of batch) { a[p] = P[p] >= 0.5 ? 1 : 2; seeds.push(...linesOf(p)); }
          if (f >= 0) a[weak[f]] = 3 - a[weak[f]];
          if (prop(a, seeds)) next = a;
        }
      }
      if (next) { decimated += batch.length; g = next; continue; }
      const ru = new Int32Array(H), cu = new Int32Array(W);
      for (let p = 0; p < N; p++) if (!g[p]) { ru[(p / W) | 0]++; cu[p % W]++; }
      let best = -1, bs = 1e9;
      for (let p = 0; p < N; p++)
        if (!g[p]) {
          const s = ru[(p / W) | 0] + cu[p % W];
          if (s < bs) { bs = s; best = p; }
        }
      bpBranches++;
      for (const v of P[best] >= 0.5 ? [1, 2] : [2, 1]) {
        const a = g.slice();
        a[best] = v;
        if (prop(a, linesOf(best))) {
          const r = search(a, rm.slice(), cm.slice());
          if (r) return r;
        }
      }
      return null;
    }
  }

  const g = new Int8Array(N);
  try {
    const all = Array.from({ length: L }, (_, i) => i);
    if (!prop(g, all)) return g;
    let u = 0;
    for (let p = 0; p < N; p++) if (!g[p]) u++;
    const r = u <= RESID ? dfs(g.slice(), null) : search(g.slice(), new Float64Array(N).fill(0.5), new Float64Array(N).fill(0.5));
    return r ?? g;
  } catch (e) {
    if (e instanceof OutOfWork) return g; // best known partial grid
    throw e;
  }
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
ids.forEach((id, k) => {
  const start = work;
  const left = Math.max(0, TOTAL - start), rest = ids.length - 1 - k; // even share is the floor
  limit = start + Math.min(PER, Math.max(left / (rest + 1), left - RESERVE * rest));
  branches = bpBranches = decimated = 0;
  const lines = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').split('\n').map((s) => s.trim());
  const [W, H] = lines[0].split(/\s+/).map(Number);
  const clue = (s: string) => (s ?? '').split(/\s+/).map(Number).filter((x) => x > 0);
  const R = lines.slice(1, 1 + H).map(clue), C = lines.slice(1 + H, 1 + H + W).map(clue);
  let g: Int8Array;
  try { g = solve(W, H, R, C); } catch { g = new Int8Array(W * H); }
  const rows: string[] = [];
  for (let y = 0; y < H; y++) {
    let s = '';
    for (let x = 0; x < W; x++) s += g[y * W + x] === 1 ? '#' : '.';
    rows.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
  if (process.env.NG_DEBUG) console.error(`${id} work=${work - start} bpBranches=${bpBranches} dfsBranches=${branches} decimated=${decimated}`);
});
