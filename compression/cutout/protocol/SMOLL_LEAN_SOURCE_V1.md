# SMOLLSRC1 native Lean-source bundle

Each of the three outer `SMOLL3PKG1` records contains one `SMOLLSRC1` source bundle.

All integers are unsigned little-endian.

```text
magic                    16 bytes  "SMOLLSRC1" followed by zero bytes
version                   LE32      1
stage_id                  U8        1, 2, or 3
reserved                  U8[3]     all zero
file_count                LE32

repeat file_count times in strict lexical path order:
  path_length             LE16
  source_length           LE64
  source_sha256           U8[32]
  repository_path         bytes
  source_bytes            bytes

bundle_prefix_sha256      U8[32]
```

The final digest covers all preceding bundle bytes.  No trailing bytes are accepted.

## Classification

Stage 1 accepts only paths under `AWPIRH/`, `AngularMaster/`, `RH_HilbertLimit/`, `RiemannHypothesis/`, or `W9Certificate/`, plus `OriginTrace.lean`.

Stage 2 accepts only `SmollReemanian.lean` and paths under `SmollReemanian/`.

Stage 3 accepts only paths under `ci/` or `candidates/`.

Any other `.lean` path causes native construction to fail.  Hidden directories, generated caches, `ci-results`, and `compression-ci` are excluded.  Symlinks, path traversal components, duplicate paths, wrong stage assignments, altered files, truncation, and trailing bytes are rejected.

## Meaning

Successful native verification means that the exact Lean source bytes have a canonical, reconstructible three-stage representation.  It is not a Lean compilation result, theorem proof, or axiom audit.
