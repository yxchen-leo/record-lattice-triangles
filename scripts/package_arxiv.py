"""Create a reproducible manuscript source ZIP with Lean, C and Python ancillary files."""
from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from zipfile import ZIP_STORED, ZipFile, ZipInfo

import build_paper

ROOT = Path(__file__).resolve().parents[1]
DEFAULT = ROOT / "build" / "RecordLatticeTriangles-arXiv.zip"
ANC = """# Ancillary files for RecordLatticeTriangles

The article is by Chen Yanxi. Copyright 2026 Chen Yanxi. All rights reserved
for the article, its TeX sources and rendered copies. The software in this
directory is under the Apache License, Version 2.0. See LICENSE, NOTICE and
lean/UPSTREAM-NOTICE.txt for attribution, changes and license scope.

The self-contained interface is in lean/Challenge.lean. Its 129 placeholders
belong to the question only. The proof modules are imported by lean/Solution.lean. Each
interface is compiled separately. The scripts need Python 3.10+, Git, and
a C11 compiler and the Lean installation selected by lean/lean-toolchain.

Run from this directory in a shell with Lean available through elan.

    cd lean
    lake exe cache get
    cd ..
    python scripts/check_lean.py --enumerate-through 666 --shapes-through 666
    python scripts/check_computations.py --second-pass

The first check rebuilds the Lean files, reports axioms, compares the
statements, replays the exported proof dependencies and compares the
Lean rows and signature sets with independent Python results. For a short
enumeration omit both range options. The second command checks
the finite calculations described in computations/README.md.

Further documentation and a theorem index are available at
https://github.com/yxchen-leo/record-lattice-triangles
"""


def gather() -> dict[str, bytes]:
    paper = ROOT / "paper"
    parts = {}
    pending = ["main.tex"]
    while pending:
        path = pending.pop()
        if path in parts:
            continue
        source = paper / path
        if not source.is_file() or source.is_symlink() or not source.resolve().is_relative_to(paper):
            raise SystemExit(f"Invalid TeX source {path}")
        parts[path] = source.read_bytes()
        for ref in re.findall(r"\\input\{([a-z0-9/-]+)\}", parts[path].decode("utf-8")):
            pending.append(ref + ".tex")
    tex = {p.relative_to(paper).as_posix() for p in paper.rglob("*.tex")}
    if tex != set(parts):
        raise SystemExit("TeX source inventory mismatch")
    files = ["LICENSE", "NOTICE", "computations/README.md", "lean/UPSTREAM-NOTICE.txt", "lean/lean-toolchain",
             "lean/lakefile.toml", "lean/lake-manifest.json", "lean/comparator.json",
             "lean/audit.json", "scripts/CheckTypes.lean", "scripts/CheckSieve.lean",
             "scripts/check_axioms.py", "scripts/check_enumeration.py", "scripts/check_index.py",
             "scripts/ExportNames.lean", "computations/Enumerate.lean",
             "scripts/check_comparator.py", "scripts/check_lean.py",
             "scripts/check_computations.py", "scripts/sieve_intervals.py", "scripts/test_enumeration.py"]
    files += ["computations/columns.py", "computations/constants.py", "computations/counts-1-666.csv", "computations/divisor_test.py", "computations/generate_trees.py", "computations/independent.py", "computations/lattice_count.py", "computations/range.c", "computations/recount.py", "computations/small_cases.py", "computations/three_polygons.c"]
    files.extend(p.relative_to(ROOT).as_posix() for p in (ROOT / "lean").glob("*.lean"))
    for name in files:
        file = ROOT / name
        if not file.is_file() or file.is_symlink() or not file.resolve().is_relative_to(ROOT):
            raise SystemExit(f"Invalid package source {name}")
        data = file.read_bytes()
        if name.endswith(".lean") and b"\r" in data:
            raise SystemExit(f"Use LF line endings before packaging {name}")
        parts["anc/" + name] = data
    parts["anc/README.md"] = ANC.encode("utf-8")
    return parts


def package(out: Path, test: bool, engine: str, cached: bool, paper_only: bool = False) -> None:
    parts = gather()
    if paper_only:
        parts = {name: data for name, data in parts.items() if not name.startswith("anc/")}
    out.parent.mkdir(parents=True, exist_ok=True)
    with ZipFile(out, "w", compression=ZIP_STORED) as archive:
        for name in sorted(parts):
            info = ZipInfo(name, (2026, 12, 31, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, parts[name])
    with ZipFile(out) as archive:
        if archive.namelist() != sorted(parts) or archive.testzip() is not None:
            raise SystemExit("Archive index or checksum mismatch")
        for name, data in parts.items():
            if archive.read(name) != data:
                raise SystemExit(f"Damaged entry {name}")
        if test:
            with TemporaryDirectory(prefix="tex-archive-") as tmp:
                archive.extractall(tmp)
                build_paper.build(Path(tmp), Path(tmp) / build_paper.PDF, engine, cached)
                print("PASS rebuilt the manuscript from a fresh ZIP extraction")
    print(f"ZIP {out.name} {len(parts)} files SHA256 {sha256(out.read_bytes()).hexdigest()}")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    build_paper.arguments(cli)
    cli.add_argument("--out", type=Path)
    cli.add_argument("--paper-only", action="store_true", help="Create the TeX-only release archive")
    cli.add_argument("--test", action="store_true", help="Also compile after extraction")
    options = cli.parse_args()
    output = options.out or (DEFAULT.with_name("paper-source.zip") if options.paper_only else DEFAULT)
    package(output, options.test, options.engine, options.cached, options.paper_only)
