# rust-soundness

Pure core **Lean `v4.34.0`** (zero Mathlib, zero `sorry`) formalization and executable fail-closed verifier (`minirustty-check`) covering four major safe-Rust type-system and borrow-checking soundness walls:

- **Wall A (Implied Bounds, HRTB, WF-Before-Norm, Dropck, Impl-Anchor):** Three-gate calculus (`Use-gate`, `Assume-gate`, `Impl-anchor`) with bottom-free poset semantics (`Pos_top`), downward-closed non-lattice `Ideal(T)`, stack-frame containment (`Elab-Frame-Outlives`), explicit `Bias` bit, and Kleene `K3` polarity-aware cutoffs.
- **Wall B (`min_specialization`, `dyn` Coherence, Negative Impls, `default type`):** Six-invariant erasure-invariant specialization lattice (`W1-PosNeg`..`W6-DynVtable`) with two-tier `SpecLt`, Robinson-MGU diamond lattice-meet uniqueness, transitive cycle-guarded `SpecSafeTrait`, and `SynthDyn` vtable coherence.
- **Wall C (Productive Coinduction & Opaque/Associated-Type Non-Circularity):** Five-invariant calculus (`C1-ProductiveStep`..`C5-WallABCComposition`) with formal `StepKind` productivity classification, guarded recursive ADT auto-trait coinduction, strictly decreasing `AssocDepAcyclic`, and step-indexed `AutoValidGfp`.
- **Wall D (Core NLL / Polonius Borrowck CFG Soundness):** Four-invariant CFG borrow-checking & Polonius calculus (`D1-TwoPhaseReachability`..`D4-PoloniusExactOriginPropagation`) over `rust_cfg_v1` with concrete operational CFG memory semantics (`CfgState`, `evalPlace`, `.stuck`) and multi-step safety.

A 26-module slice of this suite also serves as the `rs26` benchmark for [`lamb-kernel`](https://github.com/lamb356/lamb-kernel-public), a fast Lean 4 type-checking kernel and incremental edit daemon in Rust.

## Quickstart

Requires `elan` with Lean `v4.34.0` (pinned in `lean-toolchain`) and Python 3.11+.

```sh
# 1. Build all 49 Lean modules and the executable checker (zero Mathlib)
cd lean && lake build MiniRustTy minirustty-check && cd ..

# 2. Run minirustty-check across all checked-in Wall A-D Green/Red corpora
python3 scripts/check_corpora.py
```

### Direct CLI Usage

```sh
# Single rust_ir_v1 (Walls A-C) or rust_cfg_v1 (Wall D) JSON file
# Exit codes: 0 = accept, 1 = reject, 2 = input_error, 3 = fuel_exhausted
./lean/.lake/build/bin/minirustty-check [--wall-d] path/to/program.json

# Streaming JSONL batch mode (auto-dispatches rust_ir_v1 and rust_cfg_v1)
printf '{"id":"p1","ir":%s}\n' "$(cat path/to/program.json)" \
  | ./lean/.lake/build/bin/minirustty-check --jsonl --fuel 50000
```

## Public Layout

| Path | Contents |
| --- | --- |
| `lean/MiniRustTy/` | `48` library/checker modules + `lean/MiniRustTy.lean` (`31k+` LOC, zero Mathlib, `0` `sorry`) |
| `data/` | Checked-in Wall A–D Green/Red corpora (`green_hard.json`, `green_wall_{b,c,d}.json`, `red_wall_{b_extra,c,d}.json`) |
| `scripts/check_corpora.py` | End-to-end corpus runner for `minirustty-check` |
| `.github/workflows/ci.yml` | Lean hygiene check, full `lake build`, and corpus verification |

## Scope & Disclosure Note

This public release contains the mechanized Lean `v4.34.0` proofs, executable `minirustty-check` verifier, and public Wall A–D corpora. Internal research harnesses, compiler bug reports, and local machine paths are intentionally excluded.

## License & Security

Licensed under the [Apache License 2.0](LICENSE). See [CONTRIBUTING.md](CONTRIBUTING.md) and [SECURITY.md](SECURITY.md).
