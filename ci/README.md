# External witness verification

`verify.py` refuses execution outside the configured GitHub Actions job. Do
not run Lean, Lake, the verifier, or a kernel audit in an assistant workspace.

The workflow installs the pinned external compiler, materializes the committed
dependency manifest, and fetches the official Mathlib object cache. It never
uses `lake build`. Missing imported mathematical objects stop verification.
Only the cache utility itself may be bootstrapped by `lake exe cache get`.

The vendored foundation is compiled and audited first. Its exact W9 and
conditional forward endpoints are checked through `FoundationTypes.lean`
and `FoundationAudit.lean`. A successful foundation cache is saved before
attempting any new project proof, so failure in new code preserves this work.

Project sources are compiled in import order. `source-manifest.json` binds
every vendored source to its original repository, commit, path, SHA-256, and
Git blob identity. New project sources live under `SmollReemanian/`.

A prior successful project cache is reusable per module only when its
compiler context, source, imported object families, output object families,
and compiler log match. Missing or mismatched project objects are compiled
on the external runner. Exact endpoint types and transitive axiom audits run
fresh on every invocation. Foundation and full-project caches use distinct
keys. The full-project restore runs after the foundation save and is scoped
to the same foundation identity. Each support module is still individually
revalidated before reuse. The allowed axioms are `propext`,
`Classical.choice`, and `Quot.sound`.

The support audit compiles `EndpointTypes.lean` and `Audit.lean`. Every
`#print axioms Declaration.name` line in `Audit.lean` is also audited in a
generated file with unique delimiters. Missing, duplicate, malformed, or
unexpected axiom records fail the job. A support pass reports
`RH_PROVED=false` and does not supply a global witness.

The optional caller input is `candidates/Accepted.lean`. It must define
`SmollReemanian.Accepted.nativeRH`. The runner compiles that module, then
separately checks:

```lean
example : _root_.RiemannHypothesis := SmollReemanian.Accepted.nativeRH
```

It then performs a fresh transitive axiom audit of that declaration. Only a
successful exact-type check and standard-only axiom audit can set
`RH_PROVED=true`. No such candidate is supplied by the default project.

`ci-results/` contains the source inventory, compiler and dependency records,
exact-type logs, generated audit source, axiom records, and result JSON. The
workflow uploads these with compiler logs even on failure. Support objects
are saved after the support audit, before attempting optional admission, so
a failed candidate does not discard valid audited dependencies.
