# Nonogram Solver

[![Nonogram solver](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Rank](https://make.fun/badge/nonogram-solver-01-run-20261202/mutiafebrizki-ship-it/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Reward](https://make.fun/badge/nonogram-solver-01-run-20261202/mutiafebrizki-ship-it/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

A nonogram solver for make.fun's [“Build the best nonogram solver, 2 December 2026” bounty](https://make.fun/bounty/nonogram-solver-01-run-20261202) ($150 in USDC).

## How it works

`main.ts` (Node 22, no dependencies) answers all 10 instances of a set in one run:

1. **Exact line solving** — for every row and column, a forward/backward dynamic program over the clue blocks finds the cells every consistent placement agrees on, or proves the line impossible.
2. **Propagation** — line solving runs to a fixed point over dirty rows and columns only, so a trial that sets one cell re-solves just the lines it can affect.
3. **Probing search** — at a stuck node, both values of the unknown cell in the most constrained line are tried; the cells both trials agree on are kept, a contradiction in one trial forces the other value, and otherwise the search branches depth-first.
4. **Deterministic work budgets** — the search counts line solves, never the wall clock, so two executions write the same bytes. The budget is split across the set by puzzle area, smallest first.

Input is read from `$MAKEFUN_INPUT_DIR` (`/input` by default), one `puzzle.txt` per instance; answers are written to `$MAKEFUN_OUTPUT_DIR` (`/output` by default) as `<id>/solution.txt`, one line per row of `#` and `.`.

## Local run

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## License

MIT — see [LICENSE](LICENSE).
