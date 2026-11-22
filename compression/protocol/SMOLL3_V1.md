# SMOLL3PKG1 wire protocol

`SMOLL3PKG1` is a lossless three-record transport. It is derived from the raw C11 gateway transport used on `randogelist/Methlib:STRONGPNT_SELF_CONTAINED_BINARY_CLOSURE`, but its fixed records are specialized to Smoll-Reemanian.

## Container

All integers are unsigned little-endian.

```text
magic                    16 bytes  "SMOLL3PKG1" followed by zero bytes
version                   LE32      1
record_count              LE32      3

repeat exactly three times:
  stage_id                U8        1, then 2, then 3
  reserved                U8[3]     all zero
  name_length             LE16
  payload_length          LE64
  payload_sha256          U8[32]
  name                     bytes
  payload                  bytes

package_prefix_sha256     U8[32]
```

The final digest covers every byte before the final digest itself. No trailing bytes are accepted.

## Fixed records

| ID | Name | Intended semantic payload |
|---:|---|---|
| 1 | `stage1.spectral-prefix` | canonical-node boxes, direct spectral rows, lower mass, producer receipt |
| 2 | `stage2.row-mass` | exact rational row/mass packet fields, finite arithmetic result, stage-1 hash |
| 3 | `stage3.cofinal-link` | precision/degree/target data, predecessor and root hashes, schedule receipt |

The current transport treats payload bytes as opaque. Their canonical internal encodings are intentionally a later endpoint, because freezing them prematurely could hide unresolved semantic obligations.

## Bounds

- exactly three records;
- each payload at most 256 MiB;
- total payload at most 512 MiB;
- fixed names only;
- input directory contains no additional entries;
- unpack destination must be newly created;
- symlinks and nonregular input files are rejected.

## Acceptance meaning

A successful `verify` means only that the package is a canonical, intact `SMOLL3PKG1` container. It does not mean that the payloads satisfy any Lean proposition or that a rational packet is semantically sound.

The intended later composition is:

```text
externally audited producer receipt
+ SMOLL3PKG1 native transport acceptance
+ Lean-side semantic premise matching
→ existing conditional RH caller
```

The final arrow remains conditional until the actual sound packet schedule is constructed and externally audited.
