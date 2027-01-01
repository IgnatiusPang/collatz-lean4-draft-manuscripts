#!/usr/bin/env python3
"""
Loop-free automated manuscript-to-Lean, Python, figure, and style auditor.

Audits all consolidated manuscripts and suite overviews against live disk truth:
1. Exact `.lean` paths and `\\leandeclline` / `\\ptdeclline` declaration line numbers.
2. Principal `#print axioms` counts (`766 + 342 = 1108`) across both Lean v4.36.0 suites.
3. Registered `cbr.py lab <sprint>` subcommands.
4. `DE-XXXX` / `AF-XXXX` IDs against the master catalogues.
5. `\\includegraphics` PNG existence, 300 DPI metadata, and `(A)/(B)/(C)` panel references.
6. Zero Unicode em dashes (`U+2014`), zero prose `---` in `.tex`, British spelling hygiene,
   and APAF watermark footers on Markdown / new Python files.
"""
from __future__ import annotations

import ast
import pathlib
import re
import struct
import subprocess
import sys
from typing import Mapping, Set, Tuple

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
SB_LEAN = REPO_ROOT / "stern-brocot-delta2-cycles" / "lean4"
PT_LEAN = REPO_ROOT / "post-tao-density-bridge" / "lean4"
DOCS_DIR = REPO_ROOT / "stern-brocot-delta2-cycles" / "docs"
NOTES_CATALOGUE = REPO_ROOT.parent / "collatz_lean" / "notes" / "DEAD_ENDS_AND_TREADMILL_CATALOGUE.md"
AF_LEDGER = (
    REPO_ROOT.parent
    / "collatz-lean4-draft-hidden"
    / "invariant-discovery-lab"
    / "AGENT_FAILED_INVARIANT_LEDGER.md"
)

AUDITED_FILES: Tuple[pathlib.Path, ...] = (
    DOCS_DIR / "WALL1_UNCONDITIONAL_MELLIN_CLEARANCE_AND_BARRIER_ATLAS.tex",
    DOCS_DIR / "KIRCHHOFF_PADIC_OPERATORS_AND_SUBSHIFT_OBSTRUCTIONS.tex",
    DOCS_DIR / "STRICT_BALLOT_PHASE_TRANSITIONS_AND_ZERO_AXIOM_BLOCKCOUNT_EXCLUSION.tex",
    REPO_ROOT / "post-tao-density-bridge" / "docs" / "POST_TAO_NATURAL_DENSITY_FINITE_N_AND_ODDC_TRANSFER.tex",
    DOCS_DIR / "COLLATZ_PROOF_GUIDE_FOR_HUMANS.tex",
    DOCS_DIR / "WALL3_Q1_LOCAL_DIMENSION_AND_BELLMAN_FRONTIER_FOR_HUMANS.tex",
    DOCS_DIR / "WALL1_BARRIER_ATLAS_DE0001_DE0247.md",
    DOCS_DIR / "WALL1_POST615_BARRIER_ATLAS_DE0248_DE0289.md",
    DOCS_DIR / "WALL1_OUTSIDE_PARADIGMS_BARRIER_ATLAS_DE0290_DE0318.md",
    DOCS_DIR / "WALL1_WALL3_BARRIER_ATLAS_DE0319_DE0337.md",
    REPO_ROOT / "README.md",
    REPO_ROOT / "stern-brocot-delta2-cycles" / "README.md",
    REPO_ROOT / "post-tao-density-bridge" / "README.md",
    REPO_ROOT / "post-tao-density-bridge" / "PROOF_BLUEPRINT_TAO_REMARK_1_16.md",
)

NEW_PY_FILES: Tuple[pathlib.Path, ...] = (
    REPO_ROOT / "stern-brocot-delta2-cycles" / "simulations" / "generate_wall1_manuscript_figures.py",
    REPO_ROOT / "stern-brocot-delta2-cycles" / "simulations" / "generate_wall3_manuscript_figures.py",
    REPO_ROOT / "stern-brocot-delta2-cycles" / "simulations" / "generate_wall3_odometer_figures.py",
    REPO_ROOT / "stern-brocot-delta2-cycles" / "simulations" / "generate_wall3_post_eljaouhari_figure.py",
    REPO_ROOT / "post-tao-density-bridge" / "simulations" / "generate_posttao_manuscript_figures.py",
    REPO_ROOT / "stern-brocot-delta2-cycles" / "simulations" / "verify_manuscript_claims.py",
    REPO_ROOT / "stern-brocot-delta2-cycles" / "simulations" / "lean4_targets_manifest.py",
    REPO_ROOT / "stern-brocot-delta2-cycles" / "simulations" / "verify_lean4_kernel.py",
    REPO_ROOT / "post-tao-density-bridge" / "simulations" / "verify_lean4_kernel.py",
    REPO_ROOT / "stern-brocot-delta2-cycles" / "simulations" / "verify_lean4_comparator.py",
    REPO_ROOT / "stern-brocot-delta2-cycles" / "tools" / "collatz_cbr" / "wall1_lab" / "disjoint_offcentral_shell_and_fekete.py",
    REPO_ROOT / "stern-brocot-delta2-cycles" / "tools" / "collatz_cbr" / "wall1_lab" / "wall2_maynard_shmerkin_falsifier.py",
)

US_SPELLING_PATTERNS: Tuple[Tuple[str, str], ...] = (
    (r"\bformalization\b", "formalisation"),
    (r"\bnormalization\b", "normalisation"),
    (r"\borganization\b", "organisation"),
    (r"\bsynchronization\b", "synchronisation"),
    (r"\blocalization\b", "localisation"),
    (r"\brenormalization\b", "renormalisation"),
    (r"\bsummarize\b", "summarise"),
    (r"\banalyze\b", "analyse"),
    (r"\boptimize\b", "optimise"),
    (r"\bbehavior\b", "behaviour"),
    (r"\bmodeling\b", "modelling"),
    (r"\bartifact\b", "artefact"),
    (r"\bcataloged\b", "catalogued"),
)


def _png_dpi(path: pathlib.Path) -> Tuple[float, float]:
    data = path.read_bytes()
    idx = data.find(b"pHYs")
    if idx < 0 or idx + 13 > len(data):
        return (0.0, 0.0)
    ppux, ppuy, unit = struct.unpack(">IIB", data[idx + 4 : idx + 13])
    if unit != 1:
        return (0.0, 0.0)
    return (round(ppux * 0.0254, 1), round(ppuy * 0.0254, 1))


def _strip_code_and_urls(text: str) -> str:
    no_fences = re.sub(r"```.*?```", " ", text, flags=re.S)
    no_inline = re.sub(r"`[^`]+`", " ", no_fences)
    no_urls = re.sub(r"https?://\S+", " ", no_inline)
    no_tt = re.sub(r"\\(?:texttt|nolinkurl|url|href|leanfile|ptfile|leandeclline|ptdeclline|cite|ref|label)\{[^{}]*\}", " ", no_urls)
    return no_tt


def _audit_decl_macros(path: pathlib.Path, text: str) -> Tuple[str, ...]:
    macro_specs = (
        (r"\\leandeclline\{([^}]+)\}\{(\d+)\}\{([^}]+)\}", SB_LEAN),
        (r"\\ptdeclline\{([^}]+)\}\{(\d+)\}\{([^}]+)\}", PT_LEAN),
    )

    def _check_spec(spec: Tuple[str, pathlib.Path]) -> Tuple[str, ...]:
        pat, root = spec
        matches = tuple(re.findall(pat, text))

        def _check_one(m: Tuple[str, str, str]) -> Tuple[str, ...]:
            rel, line_s, decl = m
            fpath = root / rel
            if not fpath.exists():
                return (f"{path.name}: missing Lean file {rel}",)
            lines = fpath.read_text(encoding="utf-8").splitlines()
            ln = int(line_s)
            if ln < 1 or ln > len(lines):
                return (f"{path.name}: out-of-range line {rel}:{ln} for {decl}",)
            line_txt = lines[ln - 1]
            clean_decl = decl.replace(r"\_", "_").split(".")[-1]
            if clean_decl not in line_txt:
                return (f"{path.name}: decl mismatch at {rel}:{ln} (expected {clean_decl}, got {line_txt.strip()[:70]})",)
            return ()

        return sum(map(_check_one, matches), ())

    return sum(map(_check_spec, macro_specs), ())


def _audit_de_af_ids(path: pathlib.Path, text: str, valid_de: Set[str], valid_af: Set[str]) -> Tuple[str, ...]:
    de_refs = sorted(set(re.findall(r"\bDE-\d{4}\b", text)))
    af_refs = sorted(set(re.findall(r"\bAF-\d{4}\b", text)))
    bad_de = tuple(map(lambda d: f"{path.name}: unknown DE id {d}", filter(lambda d: d not in valid_de, de_refs)))
    bad_af = tuple(map(lambda a: f"{path.name}: unknown AF id {a}", filter(lambda a: a not in valid_af, af_refs)))
    return bad_de + bad_af


def _audit_lab_cmds(path: pathlib.Path, text: str, valid_cmds: Set[str]) -> Tuple[str, ...]:
    refs = sorted(set(re.findall(r"cbr\.py lab ([a-z0-9-]+)", text)))
    return tuple(
        map(
            lambda c: f"{path.name}: unregistered cbr.py lab subcommand '{c}'",
            filter(lambda c: c not in valid_cmds and c != "<sprint>", refs),
        )
    )


def _audit_graphics(path: pathlib.Path, text: str) -> Tuple[str, ...]:
    if path.suffix != ".tex":
        return ()
    figs = tuple(re.findall(r"\\includegraphics(?:\[[^\]]*\])?\{([^}]+)\}", text))

    def _check_fig(rel: str) -> Tuple[str, ...]:
        fpath = path.parent / rel
        if not fpath.exists():
            return (f"{path.name}: missing figure {rel}",)
        dx, dy = _png_dpi(fpath)
        if dx < 299.0 or dy < 299.0:
            return (f"{path.name}: figure {rel} DPI is ({dx}, {dy}), expected >= 300",)
        return ()

    errs = sum(map(_check_fig, figs), ())
    has_panels = tuple(
        map(
            lambda lbl: f"{path.name}: missing panel reference ({lbl}) in body"
            if (len(figs) > 0 and f"({lbl})" not in text and f"{lbl})" not in text)
            else "",
            ("A", "B", "C"),
        )
    )
    return errs + tuple(filter(None, has_panels))


def _audit_style(path: pathlib.Path, text: str) -> Tuple[str, ...]:
    errs = ()
    if "\u2014" in text:
        errs = errs + (f"{path.name}: contains forbidden Unicode em dash U+2014",)
    if path.suffix == ".tex":
        prose_lines = tuple(filter(lambda ln: not ln.lstrip().startswith("%"), text.splitlines()))
        if any(map(lambda ln: "---" in ln and "-->" not in ln and "<!--" not in ln, prose_lines)):
            errs = errs + (f"{path.name}: contains LaTeX '---' em-dash punctuation",)
    if path.suffix == ".md":
        if "<!-- APAF Bioinformatics |" not in text:
            errs = errs + (f"{path.name}: missing APAF watermark footer",)
    prose = _strip_code_and_urls(text)
    us_hits = tuple(
        map(
            lambda pair: f"{path.name}: US spelling '{re.search(pair[0], prose, re.I).group(0)}' (use '{pair[1]}')"
            if re.search(pair[0], prose, re.I)
            else "",
            US_SPELLING_PATTERNS,
        )
    )
    return errs + tuple(filter(None, us_hits))


def _audit_py_ast(path: pathlib.Path) -> Tuple[str, ...]:
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src)
    nodes = tuple(ast.walk(tree))
    loops = len(tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While)), nodes)))
    bad_c = len(
        tuple(
            filter(
                lambda n: isinstance(n, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp))
                and (len(n.generators) > 1 or any(map(lambda g: bool(g.ifs), n.generators))),
                nodes,
            )
        )
    )
    errs = ()
    if loops > 0:
        errs = errs + (f"{path.name}: AST contains {loops} imperative loops",)
    if bad_c > 0:
        errs = errs + (f"{path.name}: AST contains {bad_c} multi/filtered comprehensions",)
    if "\u2014" in src:
        errs = errs + (f"{path.name}: contains forbidden Unicode em dash U+2014",)
    if "# APAF Bioinformatics |" not in src:
        errs = errs + (f"{path.name}: missing APAF watermark footer",)
    return errs


def _load_valid_lab_cmds() -> Set[str]:
    py = REPO_ROOT / "stern-brocot-delta2-cycles" / "tools" / ".venv" / "bin" / "python"
    cbr = REPO_ROOT / "stern-brocot-delta2-cycles" / "tools" / "cbr.py"
    out = subprocess.check_output((str(py), str(cbr), "lab", "--help"), text=True)
    m = re.search(r"\{([a-z0-9,-]+)\}", out)
    return set(m.group(1).split(",")) if m else set()


def _axiom_count(root: pathlib.Path) -> int:
    part_dir = root / "KernelVerification"
    files = tuple(sorted(part_dir.glob("*.lean"))) if part_dir.exists() else (root / "KernelVerification.lean",)
    return sum(map(lambda f: len(re.findall(r"^#print axioms\s+", f.read_text(encoding="utf-8"), re.M)), files))


def main() -> int:
    cat_txt = NOTES_CATALOGUE.read_text(encoding="utf-8")
    # Trap #1..#15 cover DE-0001..DE-0015
    valid_de = set(re.findall(r"\bDE-\d{4}\b", cat_txt)) | set(
        map(lambda i: f"DE-{i:04d}", range(1, 16))
    )
    valid_af = set(re.findall(r"\bAF-\d{4}\b", AF_LEDGER.read_text(encoding="utf-8")))
    valid_cmds = _load_valid_lab_cmds()

    sb_ax = _axiom_count(SB_LEAN)
    pt_ax = _axiom_count(PT_LEAN)
    ax_errs = ()
    if (sb_ax, pt_ax) != (766, 342):
        ax_errs = (f"Axiom count mismatch: expected (766, 342), got ({sb_ax}, {pt_ax})",)

    def _audit_one(p: pathlib.Path) -> Tuple[str, ...]:
        if not p.exists():
            return (f"Missing audited file: {p}",)
        txt = p.read_text(encoding="utf-8")
        return (
            _audit_decl_macros(p, txt)
            + _audit_de_af_ids(p, txt, valid_de, valid_af)
            + _audit_lab_cmds(p, txt, valid_cmds)
            + _audit_graphics(p, txt)
            + _audit_style(p, txt)
        )

    doc_errs = sum(map(_audit_one, AUDITED_FILES), ())
    py_errs = sum(map(_audit_py_ast, NEW_PY_FILES), ())
    all_errs = ax_errs + doc_errs + py_errs

    print(
        f"Audited {len(AUDITED_FILES)} manuscripts/docs + {len(NEW_PY_FILES)} Python scripts "
        f"| axioms=({sb_ax}+{pt_ax}={sb_ax+pt_ax}) | lab_cmds={len(valid_cmds)} | DE={len(valid_de)} | AF={len(valid_af)}"
    )
    if all_errs:
        print(f"AUDIT FAILED ({len(all_errs)} issue(s)):")
        tuple(map(lambda e: print(f"  - {e}"), all_errs))
        return 1
    print("AUDIT PASSED: 0 errors, 0 em dashes, 0 bad spellings, all Lean lines & 300 DPI figures verified.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

# APAF Bioinformatics | verify_manuscript_claims.py | Approved | 2026-12-31
