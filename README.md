# Smoll-Reemanian

An external-CI Lean witness caller and native three-stage source transport for the Riemann-Hypothesis-Final framework.

The repository preserves the literal Mathlib proposition `_root_.RiemannHypothesis`, the actual xi/zeta moment stack, the StrongPNT packet routes, positive-realization and actual-flux routes, and their visible premises. It now also provides a deterministic native-C cutout of every Lean source in the branch.

## Current status

**The strong-theorem interface and native Lean-source cutout pass. Native RH admission remains open.**

The verified branch point is [`0ebb8ff`](https://github.com/randogelist/Smoll-Reemanian/commit/0ebb8ff3740ceacfce45d0f078ce04e4aa4af169).

- [External Lean run 45013366172](https://github.com/randogelist/Smoll-Reemanian/actions/runs/45013366172) compiled the exact-head source inventory, passed the existing exact-type and fresh support audit, compiled the dedicated strong-theorem type module, and passed the new ten-target standard-only axiom gate.
- The support layer contained 159 proof modules: 108 vendored foundation modules and 51 project/root modules. The run compiled one changed module and reused 158 matching verified modules.
- [Native source-cutout run 45013366187](https://github.com/randogelist/Smoll-Reemanian/actions/runs/45013366187) packaged 163 Lean files in three stages, reconstructed all 163 byte-for-byte, and rejected altered internal and outer packages.
- The source-stage counts are `108 / 51 / 4`; the outer package payload is 1,365,096 bytes with SHA-256 `a66222dcbb853f1eb9d5bb419627dc53e5e81fe343714e14f8d7a462ee2752cb`.
- The candidate gate reports `WITNESS_ADMISSION=OPEN` and `RH_PROVED=false`. No argument-free RH witness is supplied.

## Stable strong-theorem surface

`SmollReemanian/StrongTheorems.lean` exposes ten stable entrypoints:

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

`SmollReemanian/StrongTheoremsTypes.lean` forces the complete types. `SmollReemanian/StrongTheoremsAudit.lean` prints the transitive axioms, and `ci/verify_strong_theorems.py` rejects anything beyond `propext`, `Classical.choice`, and `Quot.sound`.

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

- `stage1.spectral-prefix`: vendored analytic, RH, W9, and AngularMaster foundation sources;
- `stage2.row-mass`: `SmollReemanian.lean` and every `SmollReemanian/**.lean` theorem module;
- `stage3.cofinal-link`: Lean audit and candidate-admission sources.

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
