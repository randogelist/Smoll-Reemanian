#!/usr/bin/env python3
"""Compatibility launcher that immediately replaces itself with smoll-runner."""
from __future__ import annotations

import os
from pathlib import Path
import sys


def main() -> None:
    binary = Path(__file__).resolve().parents[1] / "native" / "bin" / "smoll-runner"
    if not binary.is_file():
        raise SystemExit(
            "compact native runner is missing; run `make -C compression/native clean all`"
        )
    os.execv(str(binary), [str(binary), *sys.argv[1:]])


if __name__ == "__main__":
    main()
