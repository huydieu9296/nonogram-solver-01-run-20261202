// Nonogram solver — make.fun competition nonogram-solver-01-run-20261202.
//
// One self-contained program (Node 22, stdlib only: node:fs, node:path).
// Reads /input/<id>/puzzle.txt for every instance, writes
// /output/<id>/solution.txt (one line per row, '#' filled / '.' empty).
// MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR override the directories.
//
// Engine: exact forward/backward DP line solver + queue propagation +
// full probing at the search root + line-branching DFS. All budgets are
// NODE COUNTS / trial counts, never the wall clock, so two runs write
// byte-identical output. No wall-clock reads, no unseeded randomness here.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

class Solver {
  constructor(width, height, rows, cols) {
    this.W = width;
    this.H = height;
    this.rows = rows;
    this.cols = cols;
    this.maxL = Math.max(width, height);
    this.maxK = 0;
    for (const c of rows) if (c.length > this.maxK) this.maxK = c.length;
    for (const c of cols) if (c.length > this.maxK) this.maxK = c.length;
    const L = this.maxL;
    const K = this.maxK;
    // DP scratch, sized for the longest line / most blocks.
    this.fwd = new Uint8Array((K + 1) * (L + 1));
    this.bwd = new Uint8Array((K + 1) * (L + 2));
    this.cnt = new Uint32Array((K + 1) * (L + 1));
    this._pe = new Int32Array(L + 1);
    this._pf = new Int32Array(L + 1);
    this._ce = new Uint8Array(L);
    this._fm = new Int32Array(L + 1);
    this._cur = new Int8Array(L);
    this.rowBuf = new Int8Array(width);
    this.rowOut = new Int8Array(width);
    this.colBuf = new Int8Array(height);
    this.colOut = new Int8Array(height);
    this.lineBuf = new Int8Array(L);
    // Placement enumeration pool: at most 256 placements x maxL cells.
    this.pool = new Int8Array(256 * L);
    this._q = new Int32Array(width + height + width * height);
    this._pdr = new Uint8Array(height);
    this._pdc = new Uint8Array(width);
    this._pgA = new Int8Array(width * height);
    this._pgB = new Int8Array(width * height);
    this._mark = new Uint8Array(width * height);
    this.work = 0; // line solves spent
    this.nodes = 0; // search nodes visited
    this.probeLeft = 0; // remaining probe trials (global budget)
    this.probeTrialsUsed = 0;
  }

  // Grow DP scratch when a line needs more blocks/length than the puzzle's max.
  _ensure(k, L) {
    if (k <= this.maxK && L <= this.maxL) return;
    this.maxK = Math.max(this.maxK, k);
    this.maxL = Math.max(this.maxL, L);
    const K = this.maxK;
    const Mx = this.maxL;
    this.fwd = new Uint8Array((K + 1) * (Mx + 1));
    this.bwd = new Uint8Array((K + 1) * (Mx + 2));
    this.cnt = new Uint32Array((K + 1) * (Mx + 1));
    this._pe = new Int32Array(Mx + 1);
    this._pf = new Int32Array(Mx + 1);
    this._ce = new Uint8Array(Mx);
    this._fm = new Int32Array(Mx + 1);
    this._cur = new Int8Array(Mx);
    this.pool = new Int8Array(256 * Mx);
  }

  // Solve one line exactly: `line` (length L, values 0/1/2) against `clue`.
  // Writes forced cells into `out` (same length). Returns false on contradiction.
  solveLine(line, clue, out) {
    const L = line.length;
    const k = clue.length;
    this._ensure(k, L);
    const fwd = this.fwd;
    const bwd = this.bwd;
    // The DP writes every cell except the boundaries fwd[j][0] (j >= 1) and
    // bwd[j][L] (j < k), which must read 0; the scratch is reused, so zero
    // both arrays on every call (stale 1s at the boundaries under-force).
    fwd.fill(0);
    bwd.fill(0);
    const W1 = L + 1;
    const W2 = L + 2;
    const pe = this._pe;
    const pf = this._pf;
    pe[0] = 0;
    pf[0] = 0;
    for (let i = 0; i < L; i++) {
      pe[i + 1] = pe[i] + (line[i] === EMPTY ? 1 : 0);
      pf[i + 1] = pf[i] + (line[i] === FILLED ? 1 : 0);
    }
    const noEmpty = (a, b) => pe[b] - pe[a] === 0;
    const noFilled = (a, b) => pf[b] - pf[a] === 0;
    // fwd[j][i]: the first j blocks fit in the first i cells.
    for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const prev = (j - 1) * W1;
      for (let i = 1; i <= L; i++) {
        let ok = line[i - 1] !== FILLED && fwd[base + i - 1] === 1;
        if (!ok) {
          const s = i - len;
          if (s >= 0 && noEmpty(s, i)) {
            if (j === 1) ok = fwd[s] === 1;
            else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
          }
        }
        fwd[base + i] = ok ? 1 : 0;
      }
    }
    if (fwd[k * W1 + L] !== 1) return false;
    // bwd[j][i]: blocks j..k-1 fit in cells [i, L).
    for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W2;
      const next = (j + 1) * W2;
      for (let i = L - 1; i >= 0; i--) {
        let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
        if (!ok) {
          const en = i + len;
          if (en <= L && noEmpty(i, en)) {
            if (j === k - 1) ok = bwd[k * W2 + en] === 1;
            else ok = en < L && line[en] !== FILLED && bwd[next + en + 1] === 1;
          }
        }
        bwd[base + i] = ok ? 1 : 0;
      }
    }
    // canEmpty[c]: some placement leaves cell c empty.
    const canEmpty = this._ce;
    canEmpty.fill(0, 0, L);
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) continue;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
          canEmpty[c] = 1;
          break;
        }
      }
    }
    // Difference array over block starts: fm[s]++ / fm[en]-- for every
    // consistent placement of a block starting at s; a cell is fillable
    // exactly where the running sum is > 0.
    const fm = this._fm;
    fm.fill(0, 0, L + 1);
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (!noEmpty(s, s + len)) continue;
        const left = j === 0
          ? fwd[s] === 1
          : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
        if (!left) continue;
        const en = s + len;
        const right = j === k - 1
          ? bwd[k * W2 + en] === 1
          : en < L && line[en] !== FILLED && bwd[(j + 1) * W2 + en + 1] === 1;
        if (!right) continue;
        fm[s]++;
        fm[en]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fm[c];
      const canF = run > 0;
      const canE = canEmpty[c] === 1;
      if (line[c] === FILLED) {
        if (!canF) return false;
        out[c] = FILLED;
      } else if (line[c] === EMPTY) {
        if (!canE) return false;
        out[c] = EMPTY;
      } else {
        if (!canF && !canE) return false;
        out[c] = canF && canE ? UNKNOWN : canF ? FILLED : EMPTY;
      }
    }
    return true;
  }

  // Count consistent placements of a line, capped at cap+1 (so cap+1 means
  // "more than cap"). Cheap branch test, used to pick the branching line.
  countPlacements(line, clue, cap) {
    const L = line.length;
    const k = clue.length;
    this._ensure(k, L);
    const cnt = this.cnt;
    const W1 = L + 1;
    const pe = this._pe;
    const pf = this._pf;
    pe[0] = 0;
    pf[0] = 0;
    for (let i = 0; i < L; i++) {
      pe[i + 1] = pe[i] + (line[i] === EMPTY ? 1 : 0);
      pf[i + 1] = pf[i] + (line[i] === FILLED ? 1 : 0);
    }
    const noEmpty = (a, b) => pe[b] - pe[a] === 0;
    const noFilled = (a, b) => pf[b] - pf[a] === 0;
    const CAP = cap + 1;
    for (let i = 0; i <= L; i++) cnt[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const prev = (j - 1) * W1;
      cnt[base] = 0;
      for (let i = 1; i <= L; i++) {
        let v = line[i - 1] !== FILLED ? cnt[base + i - 1] : 0;
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          let add = 0;
          if (j === 1) add = cnt[s];
          else if (s >= 1 && line[s - 1] !== FILLED) add = cnt[prev + s - 1];
          v += add;
        }
        cnt[base + i] = v > CAP ? CAP : v;
      }
    }
    return cnt[k * W1 + L];
  }

  // Enumerate consistent placements of a line into this.pool (flat,
  // capPlacements x L). Returns the number enumerated (stops at
  // capPlacements). Each placement is a full line of FILLED/EMPTY values.
  enumPlacements(line, clue, capPlacements) {
    const L = line.length;
    const k = clue.length;
    this._ensure(k, L);
    const pool = this.pool;
    capPlacements = Math.min(capPlacements, 256); // the pool holds 256 rows
    let n = 0;
    const cur = this._cur; // Int8Array(L) scratch: placement being built
    const place = (j, pos) => {
      if (n >= capPlacements) return;
      // The separator cell after the previous block.
      if (j > 0 && pos - 1 < L) cur[pos - 1] = EMPTY;
      if (j === k) {
        // Tail after the last block starts at pos-1 (the cell right after
        // it) — pos is s+len+1 from the recursion, so pos-1 is the first
        // tail cell; for an empty clue (k=0, pos=0) the tail is the whole line.
        const tail = k === 0 ? 0 : pos - 1;
        for (let i = tail; i < L; i++) if (line[i] === FILLED) return;
        for (let i = tail; i < L; i++) cur[i] = EMPTY;
        pool.set(cur.subarray(0, L), n * L);
        n++;
        return;
      }
      const len = clue[j];
      // Earliest start: pos; latest start so the remaining blocks still fit.
      let minTail = 0;
      for (let t = j + 1; t < k; t++) minTail += clue[t] + 1;
      const last = L - len - minTail;
      for (let s = pos; s <= last; s++) {
        // Cells [pos, s) must be empty-compatible (no FILLED).
        let ok = true;
        for (let i = pos; i < s; i++) {
          if (line[i] === FILLED) { ok = false; break; }
        }
        // A FILLED at i blocks every s > i too, so stop the whole loop.
        if (!ok) break;
        // Block span [s, s+len) must have no EMPTY.
        for (let i = s; i < s + len; i++) {
          if (line[i] === EMPTY) { ok = false; break; }
        }
        if (!ok) continue;
        // Separator after the block (if not last) must not be FILLED.
        if (j < k - 1 && line[s + len] === FILLED) continue;
        for (let i = pos; i < s; i++) cur[i] = EMPTY;
        for (let i = s; i < s + len; i++) cur[i] = FILLED;
        place(j + 1, s + len + 1);
        if (n >= capPlacements) return;
      }
    };
    place(0, 0);
    return n;
  }

  // Propagate `grid` to a fixed point. dirtyRows/dirtyCols are Uint8Array
  // flags (1 = solve this line). Returns 'solved' | 'stuck' |
  // 'contradiction'. Mutates grid. Dirty flags are cleared on dequeue, so
  // a line can be re-enqueued after it changes a perpendicular cell.
  propagate(grid, dirtyRows, dirtyCols) {
    const { W, H } = this;
    // Queue of dirty lines: row y encodes as y, column x as H+x.
    const q = this._q;
    let qh = 0;
    let qt = 0;
    for (let y = 0; y < H; y++) if (dirtyRows[y]) q[qt++] = y;
    for (let x = 0; x < W; x++) if (dirtyCols[x]) q[qt++] = H + x;
    dirtyRows.fill(0);
    dirtyCols.fill(0);
    while (qh < qt) {
      const id = q[qh++];
      if (id < H) {
        const y = id;
        dirtyRows[y] = 0;
        const base = y * W;
        let unk = 0;
        for (let x = 0; x < W; x++) {
          this.rowBuf[x] = grid[base + x];
          if (grid[base + x] === UNKNOWN) unk++;
        }
        if (unk === 0) continue;
        this.work++;
        if (!this.solveLine(this.rowBuf, this.rows[y], this.rowOut)) {
          return 'contradiction';
        }
        for (let x = 0; x < W; x++) {
          if (this.rowOut[x] !== this.rowBuf[x]) {
            grid[base + x] = this.rowOut[x];
            if (!dirtyCols[x]) {
              dirtyCols[x] = 1;
              q[qt++] = H + x;
            }
          }
        }
      } else {
        const x = id - H;
        dirtyCols[x] = 0;
        let unk = 0;
        for (let y = 0; y < H; y++) {
          this.colBuf[y] = grid[y * W + x];
          if (grid[y * W + x] === UNKNOWN) unk++;
        }
        if (unk === 0) continue;
        this.work++;
        if (!this.solveLine(this.colBuf, this.cols[x], this.colOut)) {
          return 'contradiction';
        }
        for (let y = 0; y < H; y++) {
          if (this.colOut[y] !== this.colBuf[y]) {
            grid[y * W + x] = this.colOut[y];
            if (!dirtyRows[y]) {
              dirtyRows[y] = 1;
              q[qt++] = y;
            }
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === UNKNOWN) return 'stuck';
    }
    return verifyGrid(this, grid) ? 'solved' : 'contradiction';
  }

  // Full initial propagation from a fresh grid (all lines dirty).
  settle(grid) {
    const dr = new Uint8Array(this.H).fill(1);
    const dc = new Uint8Array(this.W).fill(1);
    return this.propagate(grid, dr, dc);
  }

  // Targeted probing on `grid` (changed in place, must already be
  // propagated to a fixed point). Tries unknown cells both ways; a value
  // that contradicts is ruled out (the other trial's propagated grid is
  // kept), and cells both trials agree on are set. opts.full probes ALL
  // unknown cells in index order; otherwise only the unknown cells of the
  // 4 most-constrained lines. Bounded by `trialBudget` (max trials this
  // call) and by this.probeLeft (global remaining trials; 0 disables
  // probing). Pure count budgeting: deterministic, no clock. Returns
  // 'solved' | 'stuck' | 'contradiction'.
  probe(grid, trialBudget, opts) {
    const { W, H } = this;
    const full = opts && opts.full;
    const dr = this._pdr;
    const dc = this._pdc;
    const gA = this._pgA;
    const gB = this._pgB;
    let trials = 0;
    const maxLines = 4; // most-constrained lines probed in targeted mode
    for (let round = 0; round < 100; round++) {
      if (trials >= trialBudget || this.probeLeft <= 0) return 'stuck';
      // Unknowns at the start of this round (full-probe progress check below).
      let unkStart = 0;
      if (full) {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN) unkStart++;
        }
      }
      let cells;
      if (full) {
        cells = [];
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN) cells.push(i);
        }
      } else {
        const lines = [];
        for (let y = 0; y < H; y++) {
          let unk = 0;
          for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) unk++;
          if (unk > 0) {
            this._pushCand(lines, maxLines, { isRow: true, idx: y, unk, first: -1 });
          }
        }
        for (let x = 0; x < W; x++) {
          let unk = 0;
          for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) unk++;
          if (unk > 0) {
            this._pushCand(lines, maxLines, { isRow: false, idx: x, unk, first: -1 });
          }
        }
        if (lines.length === 0) return 'stuck';
        cells = [];
        const seen = this._mark;
        seen.fill(0);
        for (const ln of lines) {
          if (ln.isRow) {
            for (let x = 0; x < W; x++) {
              const c = ln.idx * W + x;
              if (grid[c] === UNKNOWN && !seen[c]) {
                seen[c] = 1;
                cells.push(c);
              }
            }
          } else {
            for (let y = 0; y < H; y++) {
              const c = y * W + ln.idx;
              if (grid[c] === UNKNOWN && !seen[c]) {
                seen[c] = 1;
                cells.push(c);
              }
            }
          }
        }
      }
      if (cells.length === 0) return 'stuck';
      let progress = false;
      for (const cell of cells) {
        if (grid[cell] !== UNKNOWN) continue;
        if (trials >= trialBudget || this.probeLeft <= 0) return 'stuck';
        const cy = (cell / W) | 0;
        const cx = cell % W;
        gA.set(grid);
        gA[cell] = FILLED;
        dr.fill(0);
        dc.fill(0);
        dr[cy] = 1;
        dc[cx] = 1;
        trials++;
        this.probeLeft--;
        const sa = this.propagate(gA, dr, dc);
        if (sa === 'solved') {
          grid.set(gA);
          return 'solved';
        }
        gB.set(grid);
        gB[cell] = EMPTY;
        dr.fill(0);
        dc.fill(0);
        dr[cy] = 1;
        dc[cx] = 1;
        trials++;
        this.probeLeft--;
        const sb = this.propagate(gB, dr, dc);
        if (sb === 'solved') {
          grid.set(gB);
          return 'solved';
        }
        if (sa === 'contradiction' && sb === 'contradiction') return 'contradiction';
        if (sa === 'contradiction') {
          grid.set(gB);
          progress = true;
          continue;
        }
        if (sb === 'contradiction') {
          grid.set(gA);
          progress = true;
          continue;
        }
        // Both stuck: set the cells both trials agree on.
        dr.fill(0);
        dc.fill(0);
        let changed = false;
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && gA[i] !== UNKNOWN && gA[i] === gB[i]) {
            grid[i] = gA[i];
            changed = true;
            dr[(i / W) | 0] = 1;
            dc[i % W] = 1;
          }
        }
        if (changed) {
          progress = true;
          const st = this.propagate(grid, dr, dc);
          if (st !== 'stuck') return st;
        }
      }
      if (!progress) return 'stuck';
      // Full probe only: stop when a whole round settles fewer than 0.5%
      // of the unknowns it started with. Probe-resistant puzzles burn
      // thousands of trials making ~0 progress (i007 round 0: 1 of 4024);
      // puzzles that collapse always start far above the threshold (i005's
      // slowest pre-collapse round settles 5.9%, i006's first round 98.6%),
      // so the cut never touches a collapsing probe.
      if (full && unkStart > 0) {
        let unkNow = 0;
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN) unkNow++;
        }
        if ((unkStart - unkNow) * 200 < unkStart) return 'stuck';
      }
    }
    return 'stuck';
  }

  // Keep `cands` to the best `max` entries by (unk asc, row before col,
  // idx asc).
  _pushCand(cands, max, c) {
    let i = 0;
    while (i < cands.length) {
      const o = cands[i];
      if (
        c.unk < o.unk ||
        (c.unk === o.unk && c.isRow && !o.isRow) ||
        (c.unk === o.unk && c.isRow === o.isRow && c.idx < o.idx)
      ) {
        break;
      }
      i++;
    }
    cands.splice(i, 0, c);
    if (cands.length > max) cands.pop();
  }

  // Order placement indices by perpendicular fill pressure (descending),
  // stable: ties keep enumeration order. pressure[line] = (fills still
  // needed) / (unknown cells) of the perpendicular line.
  _orderPlacements(grid, best, placements, n, L) {
    const { W, H } = this;
    const pressure = new Float64Array(best.isRow ? W : H);
    if (best.isRow) {
      for (let x = 0; x < W; x++) {
        let need = 0;
        let unk = 0;
        let filled = 0;
        for (const v of this.cols[x]) need += v;
        for (let y = 0; y < H; y++) {
          const c = grid[y * W + x];
          if (c === FILLED) filled++;
          else if (c === UNKNOWN) unk++;
        }
        pressure[x] = unk > 0 ? (need - filled) / unk : 0;
      }
    } else {
      for (let y = 0; y < H; y++) {
        let need = 0;
        let unk = 0;
        let filled = 0;
        for (const v of this.rows[y]) need += v;
        for (let x = 0; x < W; x++) {
          const c = grid[y * W + x];
          if (c === FILLED) filled++;
          else if (c === UNKNOWN) unk++;
        }
        pressure[y] = unk > 0 ? (need - filled) / unk : 0;
      }
    }
    const scored = [];
    for (let p = 0; p < n; p++) {
      let s = 0;
      const off = p * L;
      for (let i = 0; i < L; i++) {
        if (placements[off + i] === FILLED) s += pressure[i];
      }
      scored.push([s, p]);
    }
    scored.sort((a, b) => b[0] - a[0] || a[1] - b[1]);
    return scored.map((e) => e[1]);
  }

  // DFS search. budget: {nodes} decremented per visit; sets budget.out=true
  // when exhausted. Returns {status, grid, nodes, work, probeTrialsUsed} —
  // grid is the solved grid when solved, else the (partial) grid at the
  // point of failure/stop. Propagation is incremental: each visit propagates
  // only the lines dirtied by its parent branch (dr/dc are shared scratch,
  // consumed by propagate and left all-zero on return).
  search(startGrid, budget, opts) {
    const maxPlace = opts && opts.maxPlacements !== undefined ? opts.maxPlacements : 64;
    const maxCand = opts && opts.maxCandidates !== undefined ? opts.maxCandidates : 6;
    const probeTrialsPerNode = opts && opts.probeTrialsPerNode ? opts.probeTrialsPerNode : 0;
    const rootProbeTrials = opts && opts.rootProbeTrials ? opts.rootProbeTrials : 0;
    this.probeLeft = opts && opts.probeBudget ? opts.probeBudget : 0;
    this.probeTrialsUsed = 0;
    this.nodes = 0;
    const { W, H } = this;
    const dr = new Uint8Array(H);
    const dc = new Uint8Array(W);
    const visit = (grid, depth) => {
      if (budget.out) return 'out';
      this.nodes++;
      if (this.nodes > budget.nodes) {
        budget.out = true;
        return 'out';
      }
      let st = this.propagate(grid, dr, dc);
      if (st === 'solved') return 'solved';
      if (st === 'contradiction' || budget.out) {
        return st === 'contradiction' ? 'contradiction' : 'out';
      }
      // Root probe (depth 0) draws on its OWN trial budget and runs even
      // when the node-probing budget is 0 — the gate is rootProbeTrials > 0
      // alone. Node probing needs its own budget left.
      if (
        (depth === 0 && rootProbeTrials > 0) ||
        (probeTrialsPerNode > 0 && this.probeLeft > 0)
      ) {
        const before = this.probeLeft;
        let ps;
        if (depth === 0 && rootProbeTrials > 0) {
          // At the root, probe ALL unknown cells (full probe): it collapses
          // probe-friendly puzzles to a handful of unknowns.
          this.probeLeft = rootProbeTrials;
          ps = this.probe(grid, rootProbeTrials, { full: true });
          this.probeTrialsUsed += rootProbeTrials - this.probeLeft;
          this.probeLeft = before;
        } else {
          ps = this.probe(grid, probeTrialsPerNode);
          this.probeTrialsUsed += before - this.probeLeft;
        }
        if (ps === 'solved') return 'solved';
        if (ps === 'contradiction') return 'contradiction';
        // The probe may have changed the grid; re-propagate (dr/dc are
        // empty, so this is just the unknown-scan; the grid is already
        // propagated).
        st = this.propagate(grid, dr, dc);
        if (st === 'solved') return 'solved';
        if (st === 'contradiction') return 'contradiction';
      }
      // Branch candidates: lines with the fewest unknown cells (cheap to
      // find, no DP). Keep the top `maxCand` by (unknowns asc, row before
      // col, index asc).
      const cands = [];
      for (let y = 0; y < H; y++) {
        let unk = 0;
        let first = -1;
        for (let x = 0; x < W; x++) {
          if (grid[y * W + x] === UNKNOWN) {
            unk++;
            if (first < 0) first = y * W + x;
          }
        }
        if (unk > 0) {
          this._pushCand(cands, maxCand, { isRow: true, idx: y, unk, first });
        }
      }
      for (let x = 0; x < W; x++) {
        let unk = 0;
        let first = -1;
        for (let y = 0; y < H; y++) {
          if (grid[y * W + x] === UNKNOWN) {
            unk++;
            if (first < 0) first = y * W + x;
          }
        }
        if (unk > 0) {
          this._pushCand(cands, maxCand, { isRow: false, idx: x, unk, first });
        }
      }
      if (cands.length === 0) return 'stuck';
      // Count placements for the candidates only; branch on the fewest.
      let best = null;
      for (const c of cands) {
        const L = c.isRow ? W : H;
        const clue = c.isRow ? this.rows[c.idx] : this.cols[c.idx];
        if (c.isRow) {
          for (let x = 0; x < W; x++) this.lineBuf[x] = grid[c.idx * W + x];
        } else {
          for (let y = 0; y < H; y++) this.lineBuf[y] = grid[y * W + c.idx];
        }
        const n = this.countPlacements(this.lineBuf.subarray(0, L), clue, maxPlace);
        if (n >= 2 && (!best || n < best.count || (n === best.count && c.unk < best.unk))) {
          best = { isRow: c.isRow, idx: c.idx, unk: c.unk, first: c.first, count: n };
          if (n === 2) break;
        }
      }
      if (best && best.count <= maxPlace) {
        // Branch on whole-line placements.
        const L = best.isRow ? W : H;
        const clue = best.isRow ? this.rows[best.idx] : this.cols[best.idx];
        if (best.isRow) {
          for (let x = 0; x < W; x++) this.lineBuf[x] = grid[best.idx * W + x];
        } else {
          for (let y = 0; y < H; y++) this.lineBuf[y] = grid[y * W + best.idx];
        }
        const n = this.enumPlacements(this.lineBuf.subarray(0, L), clue, maxPlace);
        if (n === 0) return 'contradiction';
        // Snapshot the placements: the pool is shared scratch and the
        // recursive visit below overwrites it (its own enumPlacements), so
        // the parent must not read this.pool after the first recursive call.
        const placements = this.pool.slice(0, n * L);
        const order = this._orderPlacements(grid, best, placements, n, L);
        for (let pi = 0; pi < n; pi++) {
          const p = order[pi];
          const g = grid.slice();
          const off = p * L;
          if (best.isRow) {
            for (let x = 0; x < W; x++) {
              const v = placements[off + x];
              if (g[best.idx * W + x] === UNKNOWN) {
                g[best.idx * W + x] = v;
                dc[x] = 1;
              }
            }
          } else {
            for (let y = 0; y < H; y++) {
              const v = placements[off + y];
              if (g[y * W + best.idx] === UNKNOWN) {
                g[y * W + best.idx] = v;
                dr[y] = 1;
              }
            }
          }
          const r = visit(g, depth + 1);
          if (r === 'solved') {
            grid.set(g);
            return 'solved';
          }
          if (r === 'out') return 'out';
        }
        return 'contradiction';
      }
      // Fallback: single-cell branch on the most-constrained candidate's
      // first unknown cell, FILLED first.
      const cell = cands[0].first;
      for (const v of [FILLED, EMPTY]) {
        const g = grid.slice();
        g[cell] = v;
        dr[(cell / W) | 0] = 1;
        dc[cell % W] = 1;
        const r = visit(g, depth + 1);
        if (r === 'solved') {
          grid.set(g);
          return 'solved';
        }
        if (r === 'out') return 'out';
      }
      return 'contradiction';
    };
    const grid = startGrid.slice();
    dr.fill(1);
    dc.fill(1);
    const status = visit(grid, 0);
    return {
      status,
      grid,
      nodes: this.nodes,
      work: this.work,
      probeTrialsUsed: this.probeTrialsUsed,
    };
  }
}

// Check that a complete grid satisfies every row and column clue.
function verifyGrid(solver, grid) {
  const { W, H, rows, cols } = solver;
  const lineClue = (cells) => {
    const out = [];
    let run = 0;
    for (const c of cells) {
      if (c === FILLED) run++;
      else if (run > 0) {
        out.push(run);
        run = 0;
      }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    const col = [];
    for (let y = 0; y < H; y++) col.push(grid[y * W + x]);
    if (!same(lineClue(col), cols[x])) return false;
  }
  return true;
}

// Parse puzzle.txt: "W H" then H row clues, then W column clues.
// A clue line of "0" means an empty clue.
function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const parts = lines[0].split(' ');
  const width = Number(parts[0]);
  const height = Number(parts[1]);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

function gridText(width, height, grid) {
  const out = [];
  for (let y = 0; y < height; y++) {
    let row = '';
    for (let x = 0; x < width; x++) {
      row += grid[y * width + x] === FILLED ? '#' : '.';
    }
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// ---------------------------------------------------------------------------
// Driver: read /input/<id>/puzzle.txt, write /output/<id>/solution.txt.
// Budgets are NODE COUNTS / trial counts only (never the wall clock), so two
// runs write byte-identical outputs. Per-puzzle budgets by size tier:
//   small  (max side <= 30): root probe 2k trials,  DFS 30k nodes, no node probing
//   medium (max side <= 50): root probe 30k trials, DFS 5k nodes, targeted probe 50/node (10k total)
//   large  (max side >  50): root probe 40k trials, DFS 500 nodes, no node probing
// The root full-probe is what decides the medium/large puzzles: probe-friendly
// ones collapse to a handful of unknowns and finish in a few DFS nodes; a DFS
// that has not solved after its small node budget will not solve within the
// 60 s wall, so the budget is spent on the next puzzle instead. The large root
// probe is 40k trials because a probe-friendly 65x68 puzzle needs ~8 trials
// per unknown cell (~35k) to collapse, like i005's 14.5k for 1874 unknowns.
// Node probing (targeted, per node) is OFF for the large tier: it costs
// ~60-150 us per trial and does not collapse probe-resistant puzzles, so it
// only burns the wall.
// ---------------------------------------------------------------------------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

function budgetsFor(width, height) {
  const side = Math.max(width, height);
  if (side <= 30) {
    return { rootProbeTrials: 2000, probeBudget: 0, probeTrialsPerNode: 0, nodes: 30000 };
  }
  if (side <= 50) {
    return { rootProbeTrials: 30000, probeBudget: 10000, probeTrialsPerNode: 50, nodes: 5000 };
  }
  return { rootProbeTrials: 40000, probeBudget: 0, probeTrialsPerNode: 0, nodes: 500 };
}

for (const id of readdirSync(I).sort()) {
  let puzzle;
  try {
    puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  } catch {
    continue; // unreadable instance: leave it unanswered rather than failing the run
  }
  const solver = new Solver(puzzle.width, puzzle.height, puzzle.rows, puzzle.cols);
  const b = budgetsFor(puzzle.width, puzzle.height);
  const r = solver.search(new Int8Array(puzzle.width * puzzle.height), { nodes: b.nodes, out: false }, {
    maxPlacements: 64,
    maxCandidates: 6,
    probeTrialsPerNode: b.probeTrialsPerNode,
    probeBudget: b.probeBudget,
    rootProbeTrials: b.rootProbeTrials,
  });
  // Always write a valid-format answer: the solved grid when solved (and
  // verified), else the propagated partial grid (unknowns written as '.').
  let outGrid = r.grid;
  if (r.status !== 'solved' || !verifyGrid(solver, outGrid)) {
    const g = new Int8Array(puzzle.width * puzzle.height);
    solver.settle(g);
    outGrid = g;
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle.width, puzzle.height, outGrid));
}
