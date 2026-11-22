# Three-stage native-C package

This directory mirrors the previously established StrongPNT binary-gateway pattern in a form tailored to the Smoll-Reemanian certificate pipeline.

There are two compatible three-stage views.

## Software stages

1. **Producer** — authorized external mathematical tooling emits immutable payloads and semantic receipts.
2. **Package** — `smoll3_package` writes one bounded binary container with exactly three ordered records and SHA-256 integrity data.
3. **Consumer** — the same native C11 program verifies or unpacks the container before a later semantic checker sees any bytes.

## Mathematical records

1. `stage1.spectral-prefix` — finite canonical-node boxes, direct spectral-row enclosures, and certified lower mass.
2. `stage2.row-mass` — exact rational row/mass packet fields and finite arithmetic results.
3. `stage3.cofinal-link` — precision, degree, target, predecessor/root hashes, and the link toward a cofinal schedule.

The records are deliberately opaque to the transport. This prevents binary packaging from erasing the distinction between finite arithmetic and mathematical soundness.

## Build

```sh
make -C compression/native clean all
```

The binary is installed at:

```text
compression/native/bin/smoll3_package
```

## Commands

```sh
smoll3_package describe
smoll3_package pack INPUT_DIRECTORY package.smoll3
smoll3_package verify package.smoll3
smoll3_package unpack package.smoll3 NEW_OUTPUT_DIRECTORY
```

`INPUT_DIRECTORY` must contain exactly the three fixed record names above. The unpack target must not already exist.

The thin launcher is:

```sh
python3 compression/raw/runner.py verify package.smoll3
```

It only replaces itself with the C program; it contains no parser or checker.

## Trust boundary

The native layer checks fixed record count, names and order; bounded lengths; per-record SHA-256; package-prefix SHA-256; truncation; trailing bytes; and altered-input rejection. It does **not** certify true zeros, interval soundness, mass soundness, `NominalSound`, cofinality, or RH.

See `protocol/SMOLL3_V1.md` and the top-level `COMPRESSION_THREE_STAGE_B_TIER.txt`.
