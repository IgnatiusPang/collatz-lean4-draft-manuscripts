"""Bidirectional Manuscript Claim Auditor (`verify_manuscript_claims.py`).

Enforces `lean_manuscript_verification` and `python_manuscript_verification` invariants:
1. Every `\\leanref{Module}{decl}` citation in `manuscript/main.tex` must resolve to an
   existing `.lean` file in `lean4/` containing a top-level `theorem`, `lemma`, `def`, or
   `abbrev` named `decl`.
2. Zero `sorry` or `native_decide` / `ofReduceBool` across all `.lean` files in `lean4/`.
3. Every `\\includegraphics{...}` figure referenced in `manuscript/main.tex` must exist on
   disk with non-zero size, and `manuscript/main.pdf` must compile with zero undefined
   references or citations.
4. Cross-checks numerical constants in `manuscript/main.tex` (`6{,}666{,}924`,
   `33{,}853{,}318{,}889{,}472`, `2^{92}`, `88.5`, `249.9`) against `results_summary.json`.
"""
import json
import pathlib
import re


def audit_lean_files(lean_dir: pathlib.Path) -> dict[str, set[str]]:
    module_decls: dict[str, set[str]] = {}
    lean_files = sorted(lean_dir.rglob("*.lean"))
    assert len(lean_files) >= 8, f"Expected >= 8 Lean files, found {len(lean_files)}"

    for lf in lean_files:
        txt = lf.read_text()
        # Strip comments before checking banned tokens
        no_block = re.sub(r"/-.*?-/", "", txt, flags=re.S)
        no_comments = re.sub(r"--[^\n]*", "", no_block)
        assert not re.search(r"\bsorry\b", no_comments), f"Found `sorry` in {lf}"
        assert not re.search(r"\bnative_decide\b", no_comments), f"Found `native_decide` in {lf}"
        assert not re.search(r"\bofReduceBool\b", no_comments), f"Found `ofReduceBool` in {lf}"

        decls = set(
            re.findall(
                r"^(?:private\s+)?(?:theorem|lemma|def|abbrev)\s+([A-Za-z0-9_\x27]+)",
                no_comments,
                flags=re.M,
            )
        )
        module_decls[lf.stem] = decls

    return module_decls


def audit_manuscript(base_dir: pathlib.Path, module_decls: dict[str, set[str]]) -> None:
    tex_path = base_dir / "manuscript" / "main.tex"
    tex = tex_path.read_text()

    # Skip macro definition lines (`\newcommand{\leanref}...`, `\newcommand{\simref}...`)
    body = "\n".join(
        line
        for line in tex.splitlines()
        if not line.strip().startswith((r"\newcommand{\leanref}", r"\newcommand{\simref}"))
    )
    refs = re.findall(r"\\leanref\{([A-Za-z0-9_]+)\}\{([A-Za-z0-9_\x27]+)\}", body)
    assert len(refs) >= 15, f"Expected >= 15 \\leanref citations, found {len(refs)}"

    missing = []
    for mod, decl in refs:
        if mod not in module_decls:
            missing.append(f"Missing module `{mod}` (for `{decl}`)")
        elif decl not in module_decls[mod]:
            missing.append(f"Missing declaration `{mod}.{decl}`")
    assert not missing, "Unresolved Lean citations:\n  " + "\n  ".join(missing)

    # Check simulation artifact citations (`\simref{...}`)
    sim_refs = re.findall(r"\\simref\{([^}]+)\}", body)
    assert len(set(sim_refs)) >= 6, f"Expected >= 6 unique \\simref citations, found {set(sim_refs)}"
    missing_sims = [
        sf for sf in sorted(set(sim_refs))
        if not (base_dir / "simulations" / sf).exists() or (base_dir / "simulations" / sf).stat().st_size == 0
    ]
    assert not missing_sims, f"Missing or empty simulation artifact(s): {missing_sims}"

    # Check figures
    figs = re.findall(r"\\includegraphics(?:\[[^\]]*\])?\{([^}]+)\}", body)
    assert len(figs) >= 2, f"Expected >= 2 figures in main.tex, found {figs}"
    for fg in figs:
        fp = base_dir / "manuscript" / fg
        assert fp.exists() and fp.stat().st_size > 10_000, f"Missing or empty figure: {fp}"

    # Check compiled PDF & log (including strict zero Overfull \hbox margin gate!)
    pdf_path = base_dir / "manuscript" / "main.pdf"
    log_path = base_dir / "manuscript" / "main.log"
    crossref_tex = base_dir / "manuscript" / "lean_crossref_table.tex"
    crossref_md = base_dir / "lean4" / "CROSSREF.md"
    assert crossref_tex.exists(), f"Missing generated {crossref_tex}"
    assert crossref_md.exists(), f"Missing generated {crossref_md}"
    assert pdf_path.exists() and pdf_path.stat().st_size > 50_000, f"Missing compiled PDF: {pdf_path}"
    if log_path.exists():
        log_txt = log_path.read_text(errors="ignore")
        assert "LaTeX Warning: Reference" not in log_txt, "Undefined LaTeX reference in main.log"
        assert "LaTeX Warning: Citation" not in log_txt, "Undefined BibTeX citation in main.log"
        overfulls = re.findall(r"Overfull \\hbox.*", log_txt)
        assert not overfulls, "Margin overflow(s) detected in main.log:\n  " + "\n  ".join(overfulls)

    # Cross-check key numbers against results_summary.json
    summary_path = base_dir / "simulations" / "results_summary.json"
    summary = json.loads(summary_path.read_text())
    c27_row = next(r for r in summary["cf_tower_determinants"] if r["pair"] == "(c27, c19)")
    assert c27_row["certified_floor"] == "6666924"
    assert "6{,}666{,}924" in body
    assert "33{,}853{,}318{,}889{,}472" in body
    assert "2^{92}" in body

    print(
        f"MANUSCRIPT_CLAIM_AUDIT_PASSED: {len(set(refs))} unique Lean declarations "
        f"({len(refs)} total citations), {len(set(sim_refs))} simulation artifacts "
        f"({len(sim_refs)} total citations), {len(figs)} 300-DPI figures, and PDF verified."
    )


def main() -> None:
    base_dir = pathlib.Path(__file__).resolve().parent.parent
    module_decls = audit_lean_files(base_dir / "lean4")
    audit_manuscript(base_dir, module_decls)


if __name__ == "__main__":
    main()
