# Native Lean source cutout

This layer places every repository Lean source into one of the three existing `SMOLL3PKG1` records without invoking Lean, Lake, Python, tar, a shell, or a network client from the cutout executable.

The source partition is fixed and fail-closed:

1. `stage1.spectral-prefix` contains the vendored analytic/RH/W9 foundation, including `AngularMaster`.
2. `stage2.row-mass` contains `SmollReemanian.lean` and every project theorem module, including `SmollReemanian.StrongTheorems`.
3. `stage3.cofinal-link` contains Lean audit and candidate-admission sources.

Each stage is an internal `SMOLLSRC1` bundle.  The existing `smoll3_package` tool then wraps the three bundles in the outer `SMOLL3PKG1` transport.

## Build

```sh
make -C compression/cutout/native clean all
make -C compression/native clean all
```

## Create and verify the cutout

```sh
compression/cutout/native/bin/smoll_lean_cutout \
  build . lean-stages
compression/cutout/native/bin/smoll_lean_cutout \
  verify lean-stages
compression/native/bin/smoll3_package \
  pack lean-stages lean-cutout.smoll3
compression/native/bin/smoll3_package \
  verify lean-cutout.smoll3
```

## Reconstruct the sources

```sh
compression/native/bin/smoll3_package \
  unpack lean-cutout.smoll3 recovered-stages
compression/cutout/native/bin/smoll_lean_cutout \
  unpack recovered-stages reconstructed-tree
```

The native workflow compares every reconstructed `.lean` file byte-for-byte with the branch revision.  This is source transport only.  The normal external witness workflow separately compiles and audits the Lean mathematics.
