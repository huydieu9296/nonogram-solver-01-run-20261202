[![nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/huydieu9296/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/huydieu9296/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# nonogram-solver-01-run-20261202

A nonogram solver for the make.fun bounty "Build the best nonogram solver,
2 December 2026". One program, `main.ts` at the repository root, answers all
10 instances of a set in one run (Node 22, stdlib only, no network). It reads
`/input/<id>/puzzle.txt` and writes `/output/<id>/solution.txt` for every
instance, creating the output directories itself. `MAKEFUN_INPUT_DIR` and
`MAKEFUN_OUTPUT_DIR` override the directories, as the kit starter does.

## Design

- **Exact line solver.** Each row/column is solved by a forward/backward DP
  over its clue blocks, forcing every cell that is the same in all
  consistent placements and reporting a contradiction when none exists.
- **Queue propagation.** Solved lines dirty their perpendicular lines until
  the grid reaches a fixed point; only dirty lines are re-solved.
- **Full probing at the search root.** Every unknown cell is tried both
  ways; a value that contradicts is ruled out and cells both trials agree
  on are kept. A probe round that settles under 0.5% of the remaining
  unknowns stops the probe — collapsing puzzles always start far above
  that threshold, probe-resistant ones sit far below it.
- **Line-branching DFS.** Branches on the line with the fewest consistent
  placements (counted, capped at 64), trying whole-line placements ordered
  by perpendicular fill pressure, with a single-cell fallback.
- **Count-based budgets only.** Per-puzzle budgets by size tier (small:
  2,000 root-probe trials, 30,000 DFS nodes; medium: 30,000 trials, 5,000
  nodes, targeted node probing; large: 40,000 trials, 500 nodes). No
  wall-clock reads and no unseeded randomness, so two runs write
  byte-identical output.
- **Always answers.** A solved grid is written when found and verified;
  otherwise the propagated partial grid is written (unknowns as `.`), so
  every instance is answered in the stated format.

## Results (kit practice set)

Scored with the kit scorer (`program/scorer/score.ts`):

| instance | size | result |
|----------|------|--------|
| i001 | 22×17 | solved |
| i002 | 23×20 | solved |
| i003 | 30×24 | solved |
| i004 | 26×21 | solved |
| i005 | 44×43 | solved |
| i006 | 49×40 | solved |
| i007 | 61×66 | unsolved |
| i008 | 60×67 | unsolved |
| i009 | 65×69 | unsolved |
| i010 | 65×68 | unsolved |

**Score 600,000 / 1,000,000, passed 1, answered 10.** The house baseline
(line-guess 1.0.0) scores 200,000 on the same set. Two extra 10-puzzle sets
drawn with the kit generator (unseen seeds) also score 600,000 each, and
two runs on the practice set produce byte-identical output. Practice-set
runtime is about 26 s wall on a loaded shared machine (~11.5 s CPU),
inside the 60 s limit.

## Known limits

The four 60–70 puzzles are not solved by this engine: root probing
settles about one cell on them and the DFS tree is far too large for the
node budget. Local search (min-conflicts over row placements) is the
principled next step for that tier, but it is untested here and was left
out rather than risk the stable 6/10.
