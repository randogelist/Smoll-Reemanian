# Compact three-stage native runner

This directory mirrors the established StrongPNT binary-gateway pattern in a form tailored to the Smoll-Reemanian certificate pipeline.

The final transport runner is one stripped native C11 executable. Python is not required for normal operation.

## Software stages

1. **Producer** — authorized external mathematical tooling emits immutable payloads and semantic receipts.
2. **Package** — `smoll-runner` writes one bounded binary container with exactly three ordered records and SHA-256 integrity data.
3. **Consumer** — the same executable verifies or unpacks the container before a later semantic checker sees any bytes.

## Mathematical records

1. `stage1.spectral-prefix` — finite canonical-node boxes, direct spectral-row enclosures, and certified lower mass.
2. `stage2.row-mass` — exact rational row/mass packet fields and finite arithmetic results.
3. `stage3.cofinal-link` — precision, degree, target, predecessor/root hashes, and the link toward a cofinal schedule.

The records remain opaque to the transport. This preserves the distinction between finite binary integrity and mathematical soundness.

## Build

```sh
make -C compression/native clean all
```

The compact executable is installed at:

```text
compression/native/bin/smoll-runner
```

The Makefile uses size-oriented compilation, dead-section elimination, and symbol stripping. External CI also enforces a 128 KiB executable-size ceiling and records the exact binary SHA-256.

## Commands

```sh
smoll-runner describe
smoll-runner pack INPUT_DIRECTORY package.smoll3
smoll-runner verify package.smoll3
smoll-runner unpack package.smoll3 NEW_OUTPUT_DIRECTORY
```

`INPUT_DIRECTORY` must contain exactly the three fixed record names above. The unpack target must not already exist.

A compatibility launcher remains available:

```sh
python3 compression/raw/runner.py verify package.smoll3
```

It immediately replaces itself with the native executable; it contains no parser or checker.

## Trust boundary

The native runner checks fixed record count, names and order; bounded lengths; per-record SHA-256; package-prefix SHA-256; truncation; trailing bytes; and altered-input rejection. It does **not** certify true zeros, interval soundness, mass soundness, `NominalSound`, cofinality, or RH.

See `protocol/SMOLL3_V1.md` and the top-level `COMPRESSION_THREE_STAGE_B_TIER.txt`.
