#!/usr/bin/env python3
"""Build a clean, bit-for-bit deterministic arXiv submission tarball for Tuza 365/137 (v2.1.1).

Uses only Python standard library modules. Excludes .lake build caches and binaries.
Zeroes both tar member metadata and gzip header timestamp/filename for exact reproducibility.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import io
import tarfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_OUT = Path("/tmp/tuza_365_137_arxiv_v2.1.1.tar.gz")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def collect_entries() -> list[tuple[str, Path]]:
    """Return sorted list of (archive_path, source_path) tuples."""
    entries: list[tuple[str, Path]] = [
        ("tuza_413_155_preprint.tex", ROOT / "docs" / "tuza_413_155_preprint.tex"),
        ("anc/verify_proof_independently.py", ROOT / "certs" / "verify_proof_independently.py"),
        ("anc/unconditional_below_8_3_cert.json", ROOT / "certs" / "unconditional_below_8_3_cert.json"),
        ("anc/lean4_formal_audit.json", ROOT / "audit" / "lean4_formal_audit.json"),
        ("anc/exhaustive_n7_verification.json", ROOT / "audit" / "exhaustive_n7_verification.json"),
        (
            "anc/exhaustive_tuza_365_137.cpp",
            ROOT / "experiments" / "exp_06_exhaustive_n7_cpp" / "exhaustive_tuza_365_137.cpp",
        ),
        ("anc/tuza_lean4/lakefile.toml", ROOT / "formal" / "tuza_lean4" / "lakefile.toml"),
        ("anc/tuza_lean4/lean-toolchain", ROOT / "formal" / "tuza_lean4" / "lean-toolchain"),
        ("anc/tuza_lean4/Tuza413.lean", ROOT / "formal" / "tuza_lean4" / "Tuza413.lean"),
        ("anc/tuza_lean4/AxiomAudit.lean", ROOT / "formal" / "tuza_lean4" / "AxiomAudit.lean"),
    ]
    lean_modules = sorted((ROOT / "formal" / "tuza_lean4" / "Tuza413").glob("*.lean"))
    if not lean_modules:
        raise FileNotFoundError("No Lean 4 modules found under formal/tuza_lean4/Tuza413/")
    for mod in lean_modules:
        entries.append((f"anc/tuza_lean4/Tuza413/{mod.name}", mod))

    for arc_name, src in entries:
        if not src.is_file():
            raise FileNotFoundError(f"Missing required bundle file for {arc_name}: {src}")

    entries.sort(key=lambda item: item[0])
    return entries


def build_manifest(entries: list[tuple[str, Path]]) -> bytes:
    lines = [
        "Ancillary Verification Bundle — Tuza's Conjecture 365/137 Bound (v2.1.1)",
        "Author: Chun Kwok (KWOK Chun / Ginkos)",
        "Zenodo Concept DOI: 10.5281/zenodo.25836122",
        "Repository: https://github.com/ginkos-01/tuza-413-155-bound",
        "",
        "Contents & SHA-256 Checksums:",
    ]
    for arc_name, src in entries:
        digest = sha256_bytes(src.read_bytes())
        lines.append(f"  {digest}  {arc_name}")
    lines.extend(
        [
            "",
            "Reproducibility Commands:",
            "  1. Exact rational Farkas certificate check (Python 3 stdlib only, all 13 blocks + 2 ablations):",
            "       python3 anc/verify_proof_independently.py --anc",
            "       (In the full GitHub/Zenodo repo, omit --anc to also check upstream source SHA-256 digests.)",
            "  2. Lean 4 formal verification (zero Mathlib, -DwarningAsError=true):",
            "       cd anc/tuza_lean4 && lake build && lake env lean AxiomAudit.lean",
            "  3. C++17 exhaustive n <= 7 verification (2,131,019 labeled graphs):",
            "       g++ -O3 -std=c++17 -Wall -Wextra -Werror anc/exhaustive_tuza_365_137.cpp -o /tmp/exhaustive_tuza",
            "       /tmp/exhaustive_tuza --json /tmp/n7_check.json",
            "       diff -u anc/exhaustive_n7_verification.json /tmp/n7_check.json",
            "  4. Compile preprint (2 passes):",
            "       pdflatex -interaction=nonstopmode -halt-on-error tuza_413_155_preprint.tex",
            "       pdflatex -interaction=nonstopmode -halt-on-error tuza_413_155_preprint.tex",
            "",
        ]
    )
    return ("\n".join(lines)).encode("utf-8")


def add_bytes(tf: tarfile.TarFile, arc_name: str, data: bytes) -> None:
    info = tarfile.TarInfo(name=arc_name)
    info.size = len(data)
    info.mode = 0o644
    info.uid = 0
    info.gid = 0
    info.uname = ""
    info.gname = ""
    info.mtime = 0
    tf.addfile(info, io.BytesIO(data))


def build_bundle(out_path: Path) -> None:
    entries = collect_entries()
    manifest = build_manifest(entries)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with out_path.open("wb") as raw_fh:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw_fh, mtime=0) as gz_fh:
            with tarfile.open(fileobj=gz_fh, mode="w", format=tarfile.PAX_FORMAT) as tf:
                for arc_name, src in entries:
                    add_bytes(tf, arc_name, src.read_bytes())
                add_bytes(tf, "anc/README_ANC.txt", manifest)
    size_bytes = out_path.stat().st_size
    digest = sha256_bytes(out_path.read_bytes())
    print(f"ARXIV_BUNDLE_OK path={out_path} files={len(entries) + 1} bytes={size_bytes} sha256={digest}")


def main() -> None:
    parser = argparse.ArgumentParser(description="Build deterministic arXiv submission tarball.")
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT, help="Output .tar.gz path")
    args = parser.parse_args()
    build_bundle(args.out)


if __name__ == "__main__":
    main()
