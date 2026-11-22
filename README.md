# Smoll-Reemanian

A focused external-CI Lean witness caller for the Riemann-Hypothesis-Final framework.

The repository keeps the actual Mathlib proposition `_root_.RiemannHypothesis`, the actual xi/zeta moments, and their existing forward implications. It includes the positive-realization-to-flux adapter and the finite-prefix obstruction developed in the cumulative B-tier note.

## Current status

**External support verification passes. Native RH admission remains open.**

- The five project/root Lean modules were compiled from source and passed their exact-type and fresh transitive axiom audits on [run 44968887726](https://github.com/randogelist/Smoll-Reemanian/actions/runs/44968887726).
- The hardened canonical `main` runner passed on merge commit [`e601c56`](https://github.com/randogelist/Smoll-Reemanian/commit/e601c56cd7c7938cd3b5646babdf1f0387abffa6), [run 44969453151](https://github.com/randogelist/Smoll-Reemanian/actions/runs/44969453151).
- That run authenticated the `elan` bootstrap archive and the installed Lean 4.33.0 binary before admitting any mathematical cache.
- It reported `SOURCE_INVENTORY=PASS|MODULES=113`, `FOUNDATION_PASS|REUSED=108|RH_PROVED=false`, and `SUPPORT_PASS|REUSED=113|RH_PROVED=false`.
- All twelve contextual endpoint groups are forced through explicit theorem types and freshly audited for transitive axioms.
- W9 supplies actual Bernstein positivity through degree nine and cancellation through index eight.
- A positive realization of **every ordinary actual moment** implies `FluxGood 0 0`, the uniform successor, and native RH.
- Existence of that realization remains open.
- The independent admission gate reports `WITNESS_ADMISSION=OPEN|RH_PROVED=false`; no globally accepted witness or unconditional RH proof is supplied.

The retained evidence artifact for the hardened pass is `14733211892`.

## Focused source extraction

The 108 vendored Lean modules are the transitive import closure of the selected W9 forward caller and Bernstein moment interface: 94 from Hilber-Vector-Resolvent-Theory and 14 from Riemann-Hypothesis-Final. They are preserved byte for byte. `source-manifest.json` records the source repository, commit, path, Git blob identity, and SHA-256 for each. Together with the five project/root modules, the checked source inventory contains 113 Lean modules.

Pins:

- Lean: `leanprover/lean4:v4.33.0`, compiler commit `d8b18978322de05a8f3dba51ef03cf5461676c17`.
- Installed Lean executable SHA-256: `e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550`.
- `elan` v4.1.2 Linux archive SHA-256: `f81c2e48c1588d4612cd2c8851947898a45ac8d72748a07dff3a5694f1cf589b`.
- Mathlib: `db584cd6d46c92f209a44c0f1c829460d327499d`.
- HVR: `29249c8ff158e97b20475320323206a29626e3b5`.
- W9 forward source: `88fef563715938c01ab83a12479039b743746efe`.

The selected legacy finite checker has no accepted global packet here. Its soundness theorem is retained as an optional caller, not as evidence that its current grammar can accept a global witness. The actual flux and positive-realization callers remain separate interfaces.

## New Lean modules

| Module | Purpose |
| --- | --- |
| `SmollReemanian/PositiveRealization.lean` | General probability realization, actual Bernstein positivity, zero flux, conditional native RH |
| `SmollReemanian/GridCalibration.lean` | Factorial calibration, exact grid-nine discrepancy, and degree-ten coarsening freedom |
| `SmollReemanian/FiniteObstruction.lean` | An abstract positive degree-nine prefix with negative ordinary variance |
| `SmollReemanian/WitnessCaller.lean` | Exact native RH calls from an accepted raw packet or actual uniform flux |
| `SmollReemanian.lean` | Root import for the focused support layer |

The abstract counterexample is not the actual xi sequence.

## External CI and admission

Local Lean, Lake invoking Lean, and local kernel audits are forbidden. The workflow is the authorized execution location. Mathematical Mathlib dependencies must come from matching compiled caches; missing dependencies stop the run. There is no local fallback.

The workflow fail-closes on the exact `elan` archive size and SHA-256 and on the exact installed Lean executable SHA-256. It then verifies the committed dependency manifest, the official Mathlib cache, the vendored-source identities, imported object families, output object families, compiler logs, exact endpoint types, and fresh axiom records. Reusable custom objects are admitted only against those recorded identities.

Every successful scope run requires explicit endpoint types and a fresh transitive axiom audit allowing only `propext`, `Classical.choice`, and `Quot.sound`. The expanded `ci/EndpointTypes.lean` covers every one of the twelve registered endpoint groups while keeping every realization, flux, and checked-witness premise visible.

An ordinary successful scope run does **not** prove RH. The independent candidate gate looks for `candidates/Accepted.lean` defining:

```lean
SmollReemanian.Accepted.nativeRH : _root_.RiemannHypothesis
```

There must be no remaining realization, checker-acceptance, successor, or other proof argument. The gate compiles that source, enforces this exact type in a fresh generated file, and freshly audits the declaration's transitive axioms. Only a successful gate can record `RH_PROVED=true` and authorize the reserved closure signal.

No candidate file is installed by default. Its absence is reported as `WITNESS_ADMISSION=OPEN`.

See [the endpoint register](INDEX-WORTHY.txt), [project state](GPT.txt), [runner verification contract](ci/README.md), and [candidate contract](candidates/README.md).
