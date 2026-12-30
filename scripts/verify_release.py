"""Check a versioned repository against its SHA-256 inventory."""
from __future__ import annotations

import csv
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess

import check_axioms
import check_index
import check_lean

ROOT = Path(__file__).resolve().parents[1]
SUMS = "verification/SHA256SUMS"
MANIFEST = "verification/manifest.json"


def need(condition: bool, detail: str) -> None:
    if not condition:
        raise SystemExit(detail)


def check_records(checks: dict, names: list[str], inventory: dict[str, str]) -> None:
    """Check consistency of the archived evidence. Rebuilding is a separate operation."""
    log = (ROOT / "verification/lean.log").read_text("utf-8")
    reports = re.findall(r"^AXIOMS ([\w.]+) \[([^\]]*)\]$", log, re.MULTILINE)
    need([name for name, _ in reports] == names and all(
        set(filter(None, deps.split(", "))) <= check_axioms.STANDARD for _, deps in reports),
        "Missing, reordered or nonstandard axiom report")
    serial, _, later = log.partition("\n\nRegression against the previous edition")
    need(f"Lake.Check matched {len(checks['comparison'])} statements and checked "
         f"{len(names)} theorem dependencies." in serial
         and "REPLAY exported solution in an empty kernel environment\n"
             "Lean default kernel accepts the solution\n" in serial,
         "Incomplete comparison or kernel replay log")
    need(re.search(r"^Independent Lake export SHA-256 [0-9a-f]{64}\n"
                   r"Lean default kernel accepts the solution$", later, re.MULTILINE),
         "Incomplete independent Lake replay log")
    for module in ("Challenge", "Solution"):
        need(re.search(rf"^PASS byte-identical {module}\.export from both builds, "
                       r"SHA-256 [0-9a-f]{64}$", later, re.MULTILINE),
             f"Missing clean-build comparison for {module}")

    need(log.count("PASS rejected changed challenge for ") == checks["comparison_negative_controls"] == 5,
         "Incomplete comparison regression record")

    path = "computations/counts-1-666.csv"
    with (ROOT / path).open(encoding="utf-8", newline="") as source:
        rows = list(csv.reader(source))
    need(rows[0] == ["n", "marked", "h", "isosceles", "oriented", "classes"]
         and len(rows) == 667, "Unexpected reference table")
    total = 0
    for index, row in enumerate(rows[1:], 1):
        n, marked, h, iso, oriented, classes = map(int, row)
        need(n == index and min(marked, h, iso, oriented, classes) >= 0
             and iso <= classes and oriented + iso == 2 * classes
             and marked + 1 == oriented + h,
             f"Inconsistent reference row {index}")
        total += classes
    expected = {"log": "verification/enumeration.log", "signature_indices": [0, 666],
                "indexed_signatures": total, "unreduced_grid_indices": [0, 8],
                "row_indices": [1, 666], "columns": 6, "csv_sha256": inventory[path]}
    need(checks["enumeration"] == expected, "Enumeration coverage differs from the table")
    enum = (ROOT / expected["log"]).read_text("utf-8")
    need(f"PASS full Lean and Python signature sets 0..666, unreduced grids 0..8, "
         f"{total} indexed signatures" in enum and "PASS all six Lean columns 1..666" in enum
         and inventory[path] in enum, "Incomplete enumeration record")
    print(f"PASS {len(reports)} archived axiom reports, {total} indexed signatures and "
          "666 row identities in the release record")


def verify() -> None:
    rows = (ROOT / SUMS).read_text("utf-8").splitlines()
    inventory = {}
    for line in rows:
        match = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9_./-]+)", line)
        need(match is not None, f"Malformed checksum entry {line!r}")
        digest, name = match.groups()
        path = ROOT / name
        need(name not in inventory and name != SUMS and name == PurePosixPath(name).as_posix()
             and ".." not in PurePosixPath(name).parts and not path.is_symlink()
             and path.resolve().is_relative_to(ROOT) and path.is_file(),
             f"Unexpected or missing file {name}")
        need(hashlib.sha256(path.read_bytes()).hexdigest() == digest, f"Changed file {name}")
        inventory[name] = digest
    need(MANIFEST in inventory, "Missing verification manifest")
    data = json.loads((ROOT / MANIFEST).read_text("utf-8"))
    need(data["sha256"] == {k: v for k, v in inventory.items() if k != MANIFEST},
         "Manifest and checksum file disagree")
    needed = {"lean/Challenge.lean", "lean/Solution.lean", "lean/lean-toolchain",
              "lean/lake-manifest.json", "lean/comparator.json", "lean/audit.json",
              "verification/lean.log", "verification/paper.log", "verification/computations.log",
              "verification/enumeration.log", "computations/counts-1-666.csv",
              "scripts/test_enumeration.py", "scripts/check_index.py", "scripts/CheckSieve.lean",
              "scripts/check_comparator_controls.py",
              "scripts/check_enumeration.py", "scripts/ExportNames.lean", "computations/Enumerate.lean",
              "formalization.yaml", "paper/main.tex", "output/pdf/RecordLatticeTriangles.pdf", "LICENSE", "NOTICE"}
    need(needed <= set(inventory), "Incomplete release")
    for name in inventory:
        if name.endswith(".lean"):
            need((ROOT / name).read_bytes().startswith(b"module\n"), f"Missing module header: {name}")
    config = json.loads((ROOT / "lean/comparator.json").read_text("utf-8"))
    audit = json.loads((ROOT / "lean/audit.json").read_text("utf-8"))
    checks = data["checks"]
    targets = config["theorem_names"]
    need(checks["comparison"] == targets and checks["question_placeholders"] == len(targets)
         and checks["proof_placeholders"] == 0
         and checks["lean_modules"] == len(audit["modules"])
         and checks["axiom_reports"] == len(set(targets + audit["additional_theorems"])),
         "Verification totals do not match the proof inventory")
    need(data["distribution_files"]["RecordLatticeTriangles.pdf"] == inventory[data["paper"]],
         "Distribution PDF differs from the manuscript")
    names = check_lean.inspect(audit, config, check_lean.inputs())
    check_records(checks, names, inventory)
    check_index.verify()
    if (ROOT / ".git").exists():
        result = subprocess.run(["git", "ls-files", "-z"], cwd=ROOT, capture_output=True,
                                check=True)
        tracked = set(result.stdout.decode("utf-8").strip("\0").split("\0"))
        need(tracked == set(inventory) | {SUMS},
             f"Difference from Git file set {sorted(tracked ^ (set(inventory) | {SUMS}))}")
    print(f"PASS {len(inventory)} SHA-256 entries and manifest")


if __name__ == "__main__":
    verify()
