# External witness verification

`verify.py` refuses execution outside the configured GitHub Actions job. Do not run Lean, Lake, the verifier, or a kernel audit in an assistant workspace.

The workflow installs the pinned external compiler, materializes the committed dependency manifest, and fetches the official Mathlib object cache. It never uses `lake build`. Missing imported mathematical objects stop verification. Only the cache utility itself may be bootstrapped by `lake exe cache get`.

Before extraction, the workflow checks the exact size and SHA-256 of the `elan` v4.1.2 Linux archive. After installation, it checks the exact SHA-256 of the Lean 4.33.0 executable:

- `elan` archive: `f81c2e48c1588d4612cd2c8851947898a45ac8d72748a07dff3a5694f1cf589b`.
- Lean executable: `e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550`.

Both hashes are retained in `ci-results/`. A mismatch stops the run before mathematical cache admission.

The vendored foundation is compiled and audited first. Its exact W9 and conditional forward endpoints are checked through `FoundationTypes.lean` and `FoundationAudit.lean`. A successful foundation cache is saved before attempting any new project proof, so failure in new code preserves this work.

Project sources are compiled in import order. `source-manifest.json` binds every vendored source to its original repository, commit, path, SHA-256, and Git blob identity. New project sources live under `SmollReemanian/`.

A prior successful project cache is reusable per module only when its compiler context, source, imported object families, output object families, and compiler log match. Missing or mismatched project objects are compiled on the external runner. Exact endpoint types and transitive axiom audits run fresh on every invocation. Foundation and full-project caches use distinct keys. The full-project restore runs after the foundation save and is scoped to the same foundation identity. Each support module is still individually revalidated before reuse. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The support audit compiles `EndpointTypes.lean` and `Audit.lean`. `EndpointTypes.lean` explicitly instantiates every one of the twelve contextual endpoint groups, including the visible realization, flux-step, checker-acceptance, and witness premises. Every `#print axioms Declaration.name` line in `Audit.lean` is also audited in a generated file with unique delimiters. Missing, duplicate, malformed, or unexpected axiom records fail the job. A support pass reports `RH_PROVED=false` and does not supply a global witness.

The optional caller input is `candidates/Accepted.lean`. It must define `SmollReemanian.Accepted.nativeRH`. The runner compiles that module, then separately checks:

```lean
example : _root_.RiemannHypothesis := SmollReemanian.Accepted.nativeRH
```

It then performs a fresh transitive axiom audit of that declaration. Only a successful exact-type check and standard-only axiom audit can set `RH_PROVED=true`. No such candidate is supplied by the default project.

`ci-results/` contains the source inventory, bootstrap and compiler hashes, compiler and dependency records, exact-type logs, generated audit source, axiom records, and result JSON. The workflow uploads these with compiler logs even on failure. Support objects are saved after the support audit, before attempting optional admission, so a failed candidate does not discard valid audited dependencies.

## Last hardened pass

Canonical `main` commit `e601c56cd7c7938cd3b5646babdf1f0387abffa6`, GitHub Actions run `44969453151`:

- `SOURCE_INVENTORY=PASS|MODULES=113`;
- `FOUNDATION_PASS|COMPILED=0|REUSED=108|RH_PROVED=false`;
- `SUPPORT_PASS|COMPILED=0|REUSED=113|RH_PROVED=false`;
- `WITNESS_ADMISSION=OPEN|RH_PROVED=false`;
- evidence artifact `14733211892`.
