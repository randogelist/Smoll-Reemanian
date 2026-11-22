# Smoll-Reemanian

A focused external-CI Lean witness caller for the Riemann-Hypothesis-Final framework.

The repository keeps the actual Mathlib proposition `_root_.RiemannHypothesis`, the actual xi/zeta moments, and their existing forward implications. It includes the positive-realization-to-flux adapter and the finite-prefix obstruction developed in the cumulative B-tier note.

## Current status

- Source prepared; matching external verification is pending.
- W9 supplies actual Bernstein positivity through degree nine and cancellation through index eight.
- A positive realization of **every ordinary actual moment** implies `FluxGood 0 0`, the uniform successor, and native RH.
- Existence of that realization remains open.
- No globally accepted witness or unconditional RH proof is supplied.

## Focused source extraction

The 108 vendored Lean modules are the transitive import closure of the selected W9 forward caller and Bernstein moment interface: 94 from Hilber-Vector-Resolvent-Theory and 14 from Riemann-Hypothesis-Final. They are preserved byte for byte. `source-manifest.json` records the source repository, commit, path, Git blob identity, and SHA-256 for each.

Pins:

- Lean: `leanprover/lean4:v4.33.0`.
- Mathlib: `db584cd6d46c92f209a44c0f1c829460d327499d`.
- HVR: `29249c8ff158e97b20475320323206a29626e3b5`.
- W9 forward source: `88fef563715938c01ab83a12479039b743746efe`.

The selected legacy finite checker has no accepted packet here. Its soundness theorem is retained as an optional caller, not as evidence that its current grammar can accept a global witness. The actual flux and positive-realization callers remain separate interfaces.

## New Lean modules

| Module | Purpose |
| --- | --- |
| `SmollReemanian/PositiveRealization.lean` | General probability realization, actual Bernstein positivity, zero flux, conditional native RH |
| `SmollReemanian/GridCalibration.lean` | Factorial calibration, exact grid-nine discrepancy, and degree-ten coarsening freedom |
| `SmollReemanian/FiniteObstruction.lean` | An abstract positive degree-nine prefix with negative ordinary variance |
| `SmollReemanian/WitnessCaller.lean` | Exact native RH calls from an accepted raw packet or actual uniform flux |

The abstract counterexample is not the actual xi sequence.

## External CI and admission

Local Lean, Lake invoking Lean, and local kernel audits are forbidden. The workflow is the authorized execution location. Mathematical Mathlib dependencies must come from matching compiled caches; missing dependencies stop the run. There is no local fallback.

Every successful scope run requires compilation, explicit endpoint types, and a fresh transitive axiom audit allowing only `propext`, `Classical.choice`, and `Quot.sound`. Reusable custom objects are admitted only against their recorded source/compiler/dependency identities.

An ordinary successful scope run does **not** prove RH. The independent candidate gate looks for `candidates/Accepted.lean` defining:

```lean
SmollReemanian.Accepted.nativeRH : _root_.RiemannHypothesis
```

There must be no remaining realization, checker-acceptance, successor, or other proof argument. The gate compiles that source, enforces this exact type in a fresh generated file, and freshly audits the declaration's transitive axioms. Only a successful gate can record `RH_PROVED=true` and emit the user's reserved closure signal.

No candidate file is installed by default. Its absence is reported as `WITNESS_ADMISSION=OPEN`.

See [the endpoint register](INDEX-WORTHY.txt), [project state](GPT.txt), and [candidate contract](candidates/README.md).
