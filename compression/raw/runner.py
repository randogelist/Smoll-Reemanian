#!/usr/bin/env python3
"""Thin exec-only launcher for the native SMOLL3PKG1 program."""
from __future__ import annotations

import os
from pathlib import Path
import sys


def main() -> None:
    binary = Path(__file__).resolve().parents[1] / "native" / "bin" / "smoll3_package"
    if not binary.is_file():
        raise SystemExit(
            "native binary is missing; run `make -C compression/native clean all`"
        )
    os.execv(str(binary), [str(binary), *sys.argv[1:]])


if __name__ == "__main__":
    main()
