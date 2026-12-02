// Nonogram solver: exact line DP propagation, probing and deterministic DFS.
// Deterministic: no clock, no randomness; search is cut off by a fixed work budget (line solves).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const BUDGET = 2.5e5; // line solves allowed per puzzle (i005 uses ~79k; caps the wall on unsolved large puzzles)
const M = 128;
const F = new Uint8Array(M * M), B = new Uint8Array(M * M);
const PE = new Int32Array(M + 1), D = new Int32Array(M + 1), CW = new Uint8Array(M);
let work = 0;

// Cell values: 0 unknown, 1 filled, 2 empty. Refines line[0..n) in place to the
// intersection of every placement of clue c consistent with it; false if none exists.
function lineSolve(c: number[], line: Int8Array, n: number): boolean {
  work++;
  const k = c.length, K = k + 1;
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
      if (work > BUDGET) { while (stack.length) inq[stack.pop()!] = 0; throw new OutOfWork(); }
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
  function dfs(g: Int8Array): Int8Array | null {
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
    for (const v of [1, 2]) {
      const a = g.slice();
      a[best] = v;
      if (prop(a, linesOf(best))) {
        const r = dfs(a);
        if (r) return r;
      }
    }
    return null;
  }

  const g = new Int8Array(N);
  work = 0;
  try {
    const all = Array.from({ length: L }, (_, i) => i);
    if (!prop(g, all)) return g;
    const r = dfs(g.slice());
    return r ?? g;
  } catch (e) {
    if (e instanceof OutOfWork) return g; // best known partial grid
    throw e;
  }
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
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
}
