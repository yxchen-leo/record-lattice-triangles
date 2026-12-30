"""Check that the comparison rejects altered theorem types and referenced definitions."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import check_lean
from check_lean import PACKAGE, need


# Each edit affects a different selected result. The first three change the
# proposition, the others leave its text intact but change a dependency.
CHANGES = [
    ("1024 * (a:ℝ)", "1023 * (a:ℝ)", "Corner.splitArea_gain",
     "coefficient 1024 changed to 1023", None),
    ("θ < 2/3", "θ ≤ 2/3", "Growing.log_power_divisors",
     "endpoint of the real exponent included", None),
    ("(priorRecordCount (n+1):ℝ) ≤ 3", "(priorRecordCount n:ℝ) ≤ 3",
     "Growing.record_bound", "last index omitted from the count", None),
    (" / L^4", " / L^3", "Growing.growing_lcm",
     "exponent in a transitive definition changed", "Growing.cutoff"),
    ("(n,o+h-1,h,i,o,t)", "(n,o+h-1,h,o,i,t)", "Enumeration.row_correct",
     "oriented and isosceles columns exchanged inside a definition", "Enumeration.row"),
]
PREFIX = "LatticeTriangles."


def verify(build: Path, mathlib: Path | None) -> None:
    snapshot = check_lean.inputs()
    tools_dir = PACKAGE.parent / "scripts"
    checker = build / ("CheckTypes.exe" if os.name == "nt" else "CheckTypes")
    need(checker.is_file() and (build / "CheckTypes.lean").read_bytes()
         == (tools_dir / "CheckTypes.lean").read_bytes(),
         "Use the retained build from scripts/check_lean.py for this revision")
    targets = check_lean.load("comparator.json")["theorem_names"]
    source = (PACKAGE / "Challenge.lean").read_text("utf-8")
    keys = []
    for old, new, theorem, _, _ in CHANGES:
        need(source.count(old) == 1, f"Update the test for {theorem}")
        source = source.replace(old, new)
        keys.append(PREFIX + theorem)
    need(set(keys) <= set(targets), "The control statements must be comparison targets")

    with TemporaryDirectory(prefix="triangle-controls-", dir=build) as td:
        temp = Path(td)
        tools, env = check_lean.environment(temp, mathlib)
        (temp / "Challenge.lean").write_text(source, encoding="utf-8", newline="\n")
        run = subprocess.run([tools["lean"], "-j1", "-DElab.async=false",
                              "-o", "Challenge.olean", "Challenge.lean"],
                             cwd=temp, env=env, capture_output=True, encoding="utf-8")
        need(run.returncode == 0 and run.stdout.count("declaration uses ") == len(targets),
             f"Could not compile the changed question\n{run.stdout[-1000:]}\n{run.stderr[-1000:]}")
        changed = temp / "changed.export"
        with changed.open("xb") as out:
            subprocess.run([tools["lean"], "--run", tools_dir / "ExportNames.lean",
                            "Challenge", build / "Challenge.names"],
                           cwd=temp, env=env, stdout=out, check=True)
        need(changed.stat().st_size > 0, "Empty control export")
        env["LEAN_PATH"] = str(Path(env["LEAN_SYSROOT"]) / "lib" / "lean")
        empty = temp / "empty.txt"
        empty.write_bytes(b"")

        def compare(question: Path, names: list[str]) -> subprocess.CompletedProcess:
            return subprocess.run([checker, question, build / "Solution.export", empty, *names],
                                  cwd=temp, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, encoding="utf-8")

        # Check the unmodified sample first. A missing executable, a bad export
        # or an unrelated diagnostic must never count as a successful control.
        baseline = compare(build / "Challenge.export", keys)
        need(baseline.returncode == 0 and f"matched {len(keys)} statements" in baseline.stdout,
             f"Unmodified comparison failed\n{baseline.stdout[-1000:]}")
        print("PASS unmodified five statements and their referenced definitions", flush=True)
        for _, _, name, description, dependency in CHANGES:
            result = compare(changed, [PREFIX + name])
            message = ("Const does not match between challenge and target" if dependency
                       else "Challenge and solution theorem statement do not match")
            expected = f"{message}{'' if dependency else ':'} '{PREFIX}{dependency or name}'"
            need(result.returncode != 0 and expected in result.stdout,
                 f"Unexpected response for {name}\n{result.stdout[-1000:]}")
            print(f"PASS rejected changed challenge for {PREFIX}{name} ({description})", flush=True)
    need(check_lean.inputs() == snapshot, "The checked project sources changed")
    print("PASS original Lean inputs unchanged. Only disposable negative controls were modified.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True,
                        help="Trusted local output of scripts/check_lean.py --keep-build")
    parser.add_argument("--mathlib", type=Path, help="Same optional checkout as for check_lean.py")
    args = parser.parse_args()
    verify(args.build.resolve(), args.mathlib.resolve() if args.mathlib else None)
