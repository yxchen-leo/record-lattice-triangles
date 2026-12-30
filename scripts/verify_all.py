"""Reproduce one manuscript, ancillary archive, finite tests and Lean checks."""
import argparse
import hashlib
import json
from pathlib import Path

import build_paper
import check_computations
import check_lean
import package_arxiv
import verify_release


def archives(opts, test: bool) -> None:
    ancillary = package_arxiv.DEFAULT
    paper = ancillary.with_name("paper-source.zip")
    package_arxiv.package(ancillary, test, opts.engine, opts.cached)
    package_arxiv.package(paper, test, opts.engine, opts.cached, paper_only=True)
    if not opts.worktree:
        data = json.loads((build_paper.ROOT / "verification/manifest.json").read_text("utf-8"))
        for path, digest in [(ancillary, data["archive"]["sha256"]),
                             (paper, data["distribution_files"][paper.name])]:
            if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
                raise SystemExit(f"Recreated archive differs: {path.name}")
        print("PASS both rebuilt source archives match the release hashes")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    build_paper.arguments(parser)
    check_lean.arguments(parser)
    parser.add_argument("--paper-only", action="store_true",
                        help="Build the paper, check finite examples and test the ZIP")
    parser.add_argument("--worktree", action="store_true",
                        help="Check edited sources without enforcing the release hashes")
    parser.add_argument("--quick", action="store_true",
                        help="Verify the inventory, recreate the source archive and check the finite calculations")
    parser.add_argument("--lean-llvm", type=Path, help="Windows Lean distribution for clang")
    opts = parser.parse_args()
    if opts.quick:
        if opts.worktree or opts.paper_only or opts.lake_comparator:
            parser.error("--quick requires a release checkout and does not run compilers")
        verify_release.verify()
        check_computations.verify(opts.lean_llvm, not opts.quick)
        archives(opts, False)
        print("PASS quick checks. Lean and TeX compilers were not run.")
        return
    if opts.paper_only and opts.lake_comparator:
        parser.error("The Linux comparator requires the Lean checks")
    if not opts.worktree:
        verify_release.verify()
    root = build_paper.ROOT
    build_paper.build(root / "paper", root / "build" / build_paper.PDF,
                      opts.engine, opts.cached)
    check_computations.verify(opts.lean_llvm, not opts.quick)
    archives(opts, True)
    if not opts.paper_only:
        check_lean.verify(opts)
    print("PASS manuscript and computations" if opts.paper_only else "PASS all checks")


if __name__ == "__main__":
    main()
