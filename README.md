# Glucose-in-Rust

A from-scratch reimplementation of the [Glucose](https://www.labri.fr/perso/lsimon/glucose/) CDCL SAT solver in Rust, written as a final-year degree project. The goal was to reproduce Glucose's core solving algorithm — not just a toy DPLL solver — and benchmark it against the reference C/C++ implementation on real DIMACS CNF instances.

## What it implements

- **CDCL (Conflict-Driven Clause Learning) core** — clause database, two-watched-literal propagation, conflict analysis and clause learning (`src/sat/core/search/`).
- **VSIDS-style decision heuristics** with configurable phase saving (none / limited / full) and random-initialisation / random-decision modes (`src/sat/core/search/decision_heuristic.rs`).
- **Simplification / preprocessing**: variable elimination and subsumption (`src/sat/core/search/simplify/`), matching Glucose's `SimpSolver` behaviour.
- **DIMACS CNF parsing**, including gzip-compressed (`.cnf.gz`) input via `flate2`.
- **Budget-limited solving** (conflict/propagation budgets) so a run can be capped rather than left to run indefinitely.
- Two solver front-ends: a bare `core` solver and a `simp` solver (simplification + solving), selectable from the CLI.

## Layout

```
src/
  main.rs              CLI entry point (clap-based argument parsing)
  lib.rs                solve() / solve_with() driver
  sat/
    mod.rs              Solver trait, Statistics, SolveRes
    parser.rs           DIMACS CNF parsing
    Types/               Var, Lit, Clause, Model, IndexMap
    core/
      mod.rs             Core / SimpSolver
      budget.rs          conflict/propagation budgets
      search/
        clause_db.rs, conflict.rs, decision_heuristic.rs,
        watches.rs, util.rs
        simplify/        variable elimination, subsumption
```

## Building and running

```sh
cargo build --release
target/release/glucose --core path/to/file.cnf
```

Useful flags (see `src/main.rs`):

- `--core` — run the bare CDCL core solver (skip simplification)
- `--asymm` — enable asymmetric branching
- `--rnd-init` — randomise initial literal polarity
- `--phase-saving <0|1|2>` — none / limited / full phase saving

## Benchmarking

`Run.sh` drives repeated timed runs across the `CNF/` test set, comparing this solver's `--core`, `--asymm` and `--rnd-init` configurations against each other and against a reference Glucose binary, writing timing results to CSV for analysis in the accompanying dissertation report.

## Background

Written as part of a BSc Computer Science final-year project (University of Sussex, 2018) investigating whether Rust could reproduce the performance characteristics of a state-of-the-art C/C++ SAT solver, using a small number of targeted `unsafe` blocks (bounds-check elision in hot paths) where profiling justified it. The full write-up, including benchmark methodology and results, is included in the project's accompanying report.
