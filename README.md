# Rubik's Cube Solver — make.fun bounty rubiks-cube-solver-01-run-20261206

A solver for the 3x3x3 cube that answers ten scrambled instances in one run,
written for make.fun's "Build the best Rubik's Cube solver, 6 December 2026"
bounty ($150 in USDC).

## How it works

Herbert Kociemba's two-phase algorithm, implemented from scratch in `main.ts`:

- **Phase 1** reaches the subgroup H (all corners and edges oriented, the four
  UD-slice edges in the slice), guided by two combined pruning tables
  (twist × slice, flip × slice) built by breadth-first search at startup.
- **Phase 2** solves inside H using only U, D and half turns, guided by two
  more pruning tables (corner permutation × slice-edge permutation,
  edge permutation × slice-edge permutation).
- Solutions are searched by increasing total length (18, 19, 20, 21, 22 moves)
  under fixed per-attempt node budgets, so the solver returns a short solution
  whenever one is reachable, and always a valid one.

The search counts nodes, never reads the clock, and every table is rebuilt
from scratch on each run, so two runs write identical bytes.

## Run it

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

It reads `/input/<id>/cube.txt` (a 54-letter facelet string) and writes
`/output/<id>/solution.txt` (moves separated by spaces) for each instance.
Ten instances share one 60-second wall budget; this solver finishes the
practice set in about 6 seconds.

## Practice result

On the kit's practice set the solver scores **640,600** (the house baseline,
two-phase 1.0.0, scores 585,405): solutions of 19–21 moves, all ten instances
answered. The score is the mean over the ten cubes of
200 + 800 × min(1, par / moves)², where par is the scramble length less two.

## Files

- `main.ts` — the whole solver: cube model, coordinates, move and pruning
  tables, two-phase search, driver. Node 22, no dependencies.
- `LICENSE` — MIT.
- `.makefun/owner.json` — the entry wallet that owns this repository.
