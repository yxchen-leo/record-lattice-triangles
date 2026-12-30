"""Index the explicit public theorem declarations in this project's source style."""
import csv
import io
import json
import re
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


def decls(folder: Path, challenge: bool = False) -> dict[str, tuple[str, int]]:
    rows = {}
    for path in sorted(folder.glob("*.lean")):
        if (path.stem == "Challenge") != challenge:
            continue
        ns = []
        for i, line in enumerate(path.read_text("utf-8").splitlines(), 1):
            opened = re.match(r"^namespace\s+([\w.]+)\s*$", line)
            closed = re.match(r"^end\s+([\w.]+)\s*$", line)
            if opened:
                ns.extend(opened[1].split("."))
            if closed:
                parts = closed[1].split(".")
                if ns[-len(parts):] != parts:
                    raise ValueError(f"{path.name}:{i}: unexpected close {parts} in {ns}")
                del ns[-len(parts):]
            name = re.match(r"^(?:@\[[^\]]+\]\s+)?(?:public\s+)?(?:theorem|lemma)\s+([\w.]+)\b", line)
            if name:
                key = ".".join(ns + [name[1]])
                if key in rows:
                    raise ValueError(f"Duplicate public theorem {key}")
                rows[key] = (path.name, i)
    return rows


def index(folder: Path, targets: list[str], extra: list[str]) -> str:
    """Source navigation and inventory checks. Lean verifies the declarations themselves."""
    statements, proofs = decls(folder, True), decls(folder)
    for names, actual in ((targets, statements), (targets + extra, proofs)):
        if len(names) != len(set(names)) or set(names) != set(actual):
            raise ValueError(f"Theorem inventory mismatch: {sorted(set(names) ^ set(actual))}")
    report = io.StringIO()
    out = csv.writer(report, lineterminator="\n")
    out.writerow(["declaration", "check", "proof_file", "proof_line", "challenge_line"])
    for name in targets + extra:
        path, line = proofs[name]
        if name in statements:
            out.writerow([name, "comparison and audit", "lean/" + path, line, statements[name][1]])
        else:
            out.writerow([name, "audit", "lean/" + path, line, ""])
    return report.getvalue()


def verify(write: bool = False) -> None:
    folder = ROOT / "lean"
    config = json.loads((folder / "comparator.json").read_text("utf-8"))
    audit = json.loads((folder / "audit.json").read_text("utf-8"))
    targets, extra = config["theorem_names"], audit["additional_theorems"]
    data = index(folder, targets, extra)
    path = ROOT / "docs" / "lean-declarations.csv"
    if write:
        path.write_text(data, encoding="utf-8", newline="\n")
    if path.read_bytes() != data.encode("utf-8"):
        raise ValueError("Stale declaration index. Run python scripts/check_index.py --write")
    guide = (ROOT / "docs" / "theorem-map.md").read_text("utf-8")
    refs = re.findall(r"\(\.\./lean/(\w+\.lean)#L(\d+)\) \| `([\w.]+)` \|", guide)
    proofs = decls(folder)
    listed = [name for _, _, name in refs]
    if listed[:len(targets)] != targets or len(listed) != len(set(listed)):
        raise ValueError("Missing or repeated comparison in the theorem map")
    for name, line, decl in refs:
        if proofs.get(decl) != (name, int(line)):
            raise ValueError(f"Stale proof reference: {decl}")
    print(f"PASS {len(targets)} statement locations, {len(proofs)} proof locations and "
          f"{len(refs)} annotated theorem links")


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--write"]):
        raise SystemExit("Use no options to check or --write to regenerate the CSV")
    verify(bool(sys.argv[1:]))
