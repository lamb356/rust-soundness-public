# Contributing to `rust-soundness`

## Repository Layout

- `lean/MiniRustTy/` — Core Lean `v4.34.0` formalization (zero Mathlib, zero `sorry`):
  - Layer 1 (Walls A–C): `Soundness/`, `TraitSystem.lean`, `WallB/`, `WallC/`, and `Checker/`
  - Layer 2 (Wall D): `WallD/` (borrowck CFG & Polonius soundness + operational CFG memory semantics)
  - Entrypoints: `MiniRustTy.lean` and `lean/MiniRustTy/Checker/Main.lean` (`minirustty-check`)
- `data/` — Public Green/Red test corpora for Walls A–D (`green_hard.json`, `green_wall_{b,c,d}.json`, `red_wall_{b_extra,c,d}.json`)
- `scripts/check_corpora.py` — Runs `minirustty-check` across all checked-in corpora

## Building & Testing Locally

```sh
cd lean && lake build MiniRustTy minirustty-check
cd .. && python3 scripts/check_corpora.py
```

## Rules

1. Zero Mathlib dependencies; target core Lean `v4.34.0`.
2. Never add `sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, or `Lean.trustCompiler`.
3. Keep the layered structure intact (changes to Wall D should not weaken Walls A–C).
4. Do not commit local absolute paths, secrets, or undisclosed compiler vulnerability reproducers.
