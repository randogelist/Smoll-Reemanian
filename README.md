# Smoll-Reemanian

An external-CI Lean witness caller and native three-stage source transport for the Riemann-Hypothesis-Final framework.

The repository preserves the literal Mathlib proposition `_root_.RiemannHypothesis`, the actual xi/zeta moment stack, the StrongPNT packet routes, positive-realization and actual-flux routes, and their visible premises. It also provides a deterministic native-C cutout of every Lean source in the branch.

## Current status

**The batched strong-theorem interface and native Lean-source cutout pass. Native RH admission remains open.**

The verified theorem-source commit is [`533fd6a`](https://github.com/randogelist/Smoll-Reemanian/commit/533fd6aa43370a55c1f0f66383267e1216a7d863).

- [External Lean run 45015102148](https://github.com/randogelist/Smoll-Reemanian/actions/runs/45015102148) authenticated the pinned Lean 4.33.0 environment, compiled or identity-admitted the exact-head source inventory, passed the existing exact-type and fresh support audit, compiled all four theorem batches, and passed the 53-entrypoint standard-only axiom gate.
- The support layer contained 163 proof modules: 108 vendored foundation modules and 55 project/root modules. The run freshly compiled eight modules and reused 155 matching verified modules.
- [Native source-cutout run 45015102133](https://github.com/randogelist/Smoll-Reemanian/actions/runs/45015102133) packaged 167 Lean files in three stages, reconstructed all 167 byte-for-byte, and rejected altered internal and outer packages.
- The source-stage counts are `108 / 55 / 4`; the outer package payload is 1,393,214 bytes with SHA-256 `a9dfe4677fec457705a4656d3fee82c9dca7714070a10fefd1d51b428cb2f29c`.
- The candidate gate reports `WITNESS_ADMISSION=OPEN` and `RH_PROVED=false`. No argument-free RH witness is supplied.

## Stable strong-theorem surface

`SmollReemanian/StrongTheorems.lean` keeps the ten core entrypoints:

| Layer | Entry point | Meaning |
| --- | --- | --- |
| StrongPNT | `nativeRH_of_semanticStrongPNT` | Semantic Bernstein contraction implies literal native RH |
| StrongPNT | `nativeRH_of_telescopingStrongPNT` | Quantitative telescoping from degree ten implies RH |
| Spectral | `directSpectralRow` | Exact finite canonical-prefix Bernstein row by direct spectral evaluation |
| Prime/analytic | `primeArchimedeanDerivative` | All-order shifted derivative identity |
| Prime/analytic | `shiftedTaylorRemainder` | Explicit radius-two finite Taylor remainder |
| Packet | `rationalMassPacketVariation` | Checked finite row/mass packet controls one actual variation row under visible soundness premises |
| Cofinality | `cofinalActualVariation_of_discretePackets` | Sound packets at every precision give the cofinal near-one statement |
| Three-stage | `nativeRH_of_threeStageCertificate` | `DiscreteSoundRationalMassPackets` implies literal native RH |
| Realization | `nativeRH_of_actualPositiveRealization` | All-order positive realization implies RH |
| Flux | `nativeRH_of_actualFluxInterface` | Actual cutoff-eight flux successor implies RH |

Four larger facade modules add 43 audited entrypoints:

| Batch module | Count | Included spine |
| --- | ---: | --- |
| `StrongTheoremsFinite.lean` | 10 | factorial/grid calibration, degree-ten kernel freedom, finite-prefix positivity/obstruction, W9 seed acceptance, and the legacy checker no-go |
| `StrongTheoremsEnergy.lean` | 9 | uniform Bernstein energy, W9 windows, StrongPNT fits/contraction, and checked tail-packet transport |
| `StrongTheoremsSpectral.lean` | 14 | exact finite-plus-tail identities, geometric cone prefixes, monotone dual envelopes, and their conditional RH transports |
| `StrongTheoremsPackets.lean` | 10 | rational row/mass checks, semantic soundness handoffs, discrete precision, cofinality, and conditional RH transport |

`SmollReemanian/StrongTheoremsTypes.lean` forces all 53 complete types. `SmollReemanian/StrongTheoremsAudit.lean` prints all 53 transitive axiom records, and `ci/verify_strong_theorems.py` rejects anything beyond `propext`, `Classical.choice`, and `Quot.sound`.

The aliases do not erase hypotheses. In particular:

```lean
SmollReemanian.StrongTheorems.NativeThreeStageCertificate
  = SmollReemanian.DiscreteSoundRationalMassPackets
```

No inhabitant of that proposition is constructed by the transport layer.

## Native three-stage Lean cutout

Two nested native formats are used:

1. `SMOLLSRC1` deterministically records lexically ordered source paths, source lengths, per-file SHA-256 values, and exact source bytes.
2. `SMOLL3PKG1` carries exactly three opaque stage bundles with per-stage and whole-package SHA-256 values.

The fixed source partition is:

- `stage1.spectral-prefix`: 108 vendored analytic, RH, W9, and AngularMaster foundation sources;
- `stage2.row-mass`: 55 files comprising `SmollReemanian.lean` and every `SmollReemanian/**.lean` theorem module;
- `stage3.cofinal-link`: 4 Lean audit and candidate-admission sources.

The C11 programs use OpenSSL EVP SHA-256 and do not invoke Lean, Lake, Python, Docker, tar, a shell, or a network client. The external workflow compiles with `-Wall -Wextra -Werror -pedantic`, verifies both binary layers, reconstructs the repository source paths, compares every `.lean` file byte-for-byte, and tests fail-closed tamper rejection.

Native acceptance proves source identity and framing only. It does not prove that canonical nodes are genuine, interval or mass bounds are sound, `RationalRowPacket.NominalSound`, a cofinal packet schedule, or RH.

## External CI and admission

Local Lean, Lake invoking Lean, and local kernel audits are forbidden. GitHub Actions is the authorized compiler and kernel-audit location; missing matching compiler or dependency evidence stops the run with no local fallback.

The runner authenticates the exact `elan` archive and installed Lean 4.33.0 executable, verifies pinned dependencies and vendored-source identities, compiles or admits only identity-matching object families, checks exact theorem types, and performs fresh transitive-axiom audits.

An ordinary successful support run does **not** prove RH. The independent candidate gate requires `candidates/Accepted.lean` to define exactly:

```lean
SmollReemanian.Accepted.nativeRH : _root_.RiemannHypothesis
```

with no remaining realization, packet-soundness, cofinality, successor, or other proof argument and only standard transitive axioms. No such candidate is installed by default.

See [the strong-theorem register](INDEX-WORTHY.txt), [project state](GPT.txt), [three-stage transport note](COMPRESSION_THREE_STAGE_B_TIER.txt), [native cutout note](STRONG_THEOREM_NATIVE_CUTOUT_B_TIER.txt), [runner contract](ci/README.md), and [candidate contract](candidates/README.md).
