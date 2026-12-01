"""Automated Bidirectional Lean 4 <-> LaTeX Cross-Reference Synchronizer.

Single-source-of-truth generator (`sync_lean_manuscript.py`):
1. Scans `lean4/**/*.lean` to index every declaration's exact relative path, enclosing
   Lean 4 module section (`/-! ## k. ... -/`), kind (`theorem`, `lemma`, `def`, `abbrev`),
   exact `L<start>--L<end>` span, and reverse `-- [Manuscript: ...]` annotation.
2. Scans `manuscript/main.tex` to collect every `\\leanref{Module}{decl}` citation in
   document order alongside its enclosing LaTeX `\\section` / theorem `\\label`.
3. Emits:
   - `manuscript/lean_crossref_table.tex` (an `xurl` + `longtable` traceability ledger
     `\\input`-ed into Section 8 of `main.tex`, with bidirectional PDF hyperlinks:
     `\\leanref` jumps to the table row, and `\\ref` jumps back to the theorem/section).
   - `lean4/CROSSREF.md` (clickable relative `File#Lstart-Lend` Markdown index with
     exact Lean 4 module sections for GitHub and IDE navigation).
"""
import pathlib
import re
from dataclasses import dataclass


@dataclass(frozen=True)
class LeanDeclInfo:
    module: str
    rel_path: str
    lean_sec_short: str
    lean_sec_full: str
    name: str
    kind: str
    start_line: int
    end_line: int
    manuscript_tag: str | None


DECL_RE = re.compile(r"^(?:private\s+)?(theorem|lemma|def|abbrev)\s+([A-Za-z0-9_\x27]+)\b")
TOP_STOP_RE = re.compile(
    r"^(?:(?:private\s+)?(?:theorem|lemma|def|abbrev|example|section|namespace|end)\b|#print\b|/-!|--\s*\[Manuscript:)"
)
TAG_RE = re.compile(r"^--\s*\[Manuscript:\s*(.+?)\]\s*$")
LEAN_SEC_RE = re.compile(r"^\s*/-!\s*##+\s*(.+?)\s*(?:-/)?\s*$")


def index_lean_declarations(lean_dir: pathlib.Path) -> dict[tuple[str, str], LeanDeclInfo]:
    index: dict[tuple[str, str], LeanDeclInfo] = {}
    for lf in sorted(lean_dir.rglob("*.lean")):
        rel_path = lf.relative_to(lean_dir).as_posix()
        module = lf.stem
        lines = lf.read_text().splitlines()
        pending_tag: str | None = None
        cur_sec_short = "Top"
        cur_sec_full = "Module top-level"
        i = 0
        n = len(lines)
        while i < n:
            m_sec = LEAN_SEC_RE.match(lines[i])
            if m_sec:
                raw_sec = m_sec.group(1).strip()
                m_num = re.match(r"^(\d+)\.", raw_sec)
                cur_sec_short = f"Lean \\S{m_num.group(1)}" if m_num else "Lean Subsec."
                cur_sec_full = raw_sec
                i += 1
                continue
            m_tag = TAG_RE.match(lines[i])
            if m_tag:
                pending_tag = m_tag.group(1).strip()
                i += 1
                continue
            m_decl = DECL_RE.match(lines[i])
            if m_decl:
                kind, name = m_decl.group(1), m_decl.group(2)
                start_line = i + 1
                j = i + 1
                while j < n:
                    if TOP_STOP_RE.match(lines[j]):
                        break
                    j += 1
                end_idx = j - 1
                while end_idx > i and (
                    not lines[end_idx].strip()
                    or lines[end_idx].lstrip().startswith("/--")
                    or lines[end_idx].lstrip().startswith("-/")
                    or lines[end_idx].lstrip().startswith("*")
                ):
                    if lines[end_idx].lstrip().startswith("/--"):
                        end_idx -= 1
                        break
                    if not lines[end_idx].strip():
                        end_idx -= 1
                    else:
                        break
                end_line = max(start_line, end_idx + 1)
                index[(module, name)] = LeanDeclInfo(
                    module=module,
                    rel_path=rel_path,
                    lean_sec_short=cur_sec_short,
                    lean_sec_full=cur_sec_full,
                    name=name,
                    kind=kind,
                    start_line=start_line,
                    end_line=end_line,
                    manuscript_tag=pending_tag,
                )
                pending_tag = None
                i = j
            else:
                if lines[i].strip() and not lines[i].lstrip().startswith(("/--", "--", "-/")) and pending_tag is None:
                    pass
                i += 1
    return index


ENV_DISPLAY = {
    "theorem": "Thm.",
    "proposition": "Prop.",
    "lemma": "Lem.",
    "corollary": "Cor.",
    "definition": "Def.",
}


def parse_manuscript_citations(tex_path: pathlib.Path) -> tuple[list[tuple[str, str, str, str]], set[str]]:
    """Return unique ordered `(module, decl, latex_loc, md_loc)` and set of all LaTeX labels."""
    lines = tex_path.read_text().splitlines()
    all_labels: set[str] = set()
    for ln in lines:
        for lb in re.findall(r"\\label\{([^}]+)\}", ln):
            all_labels.add(lb)

    sec_label = ""
    sec_num = 0

    env_blocks: dict[int, tuple[str, str]] = {}
    cur_env_start: int | None = None
    cur_env_kind: str | None = None
    cur_env_lbl: str | None = None
    for idx, ln in enumerate(lines):
        m_beg = re.search(r"\\begin\{(theorem|proposition|lemma|corollary|definition)\}", ln)
        if m_beg:
            cur_env_start = idx
            cur_env_kind = m_beg.group(1)
            cur_env_lbl = None
        if cur_env_start is not None:
            m_lbl = re.search(r"\\label\{([^}]+)\}", ln)
            if m_lbl and cur_env_lbl is None:
                cur_env_lbl = m_lbl.group(1)
            if re.search(r"\\end\{(theorem|proposition|lemma|corollary|definition)\}", ln):
                if cur_env_kind and cur_env_lbl:
                    for k in range(cur_env_start, idx + 1):
                        env_blocks[k] = (cur_env_kind, cur_env_lbl)
                cur_env_start = None

    seen: set[tuple[str, str]] = set()
    ordered: list[tuple[str, str, str, str]] = []

    for idx, ln in enumerate(lines):
        if ln.strip().startswith(r"\newcommand{\leanref}"):
            continue
        if re.match(r"^\s*\\section\{", ln):
            sec_num += 1
            sec_label = ""
        m_sl = re.search(r"\\label\{(sec:[^}]+)\}", ln)
        if m_sl:
            sec_label = m_sl.group(1)

        for mod, decl in re.findall(r"\\leanref\{([A-Za-z0-9_]+)\}\{([A-Za-z0-9_\x27]+)\}", ln):
            if (mod, decl) in seen:
                continue
            seen.add((mod, decl))
            if idx in env_blocks:
                ekind, elbl = env_blocks[idx]
                prefix = ENV_DISPLAY[ekind]
                latex_loc = (
                    rf"\S\ref{{{sec_label}}}, {prefix}~\ref{{{elbl}}}"
                    if sec_label
                    else rf"{prefix}~\ref{{{elbl}}}"
                )
                md_loc = f"§{sec_num} (`{elbl}`)"
            elif sec_label:
                latex_loc = rf"\S\ref{{{sec_label}}}"
                md_loc = f"§{sec_num} (`{sec_label}`)"
            else:
                latex_loc = r"\S\ref{sec:intro}"
                md_loc = "§1 (`sec:intro`)"
            ordered.append((mod, decl, latex_loc, md_loc))

    return ordered, all_labels


def emit_latex_table(
    out_tex: pathlib.Path,
    ordered: list[tuple[str, str, str, str]],
    decl_index: dict[tuple[str, str], LeanDeclInfo],
) -> None:
    rows = [
        "% Auto-generated by simulations/sync_lean_manuscript.py -- DO NOT EDIT BY HAND",
        r"{\footnotesize",
        r"\setlength{\tabcolsep}{4pt}",
        r"\renewcommand{\arraystretch}{1.18}",
        r"\begin{longtable}{@{} >{\raggedright\arraybackslash}p{0.17\textwidth}"
        r" >{\raggedright\arraybackslash}p{0.38\textwidth}"
        r" >{\raggedright\arraybackslash}p{0.40\textwidth} @{}}",
        r"\caption{Complete bidirectional traceability ledger between manuscript statements and machine-checked Lean~4 (\texttt{v4.36.0}) module sections and line spans in \texttt{lean4/} (auto-generated by \nolinkurl{simulations/sync_lean_manuscript.py}). Clicking any inline Lean citation in the text jumps to its row below; clicking the section or theorem number jumps back to the manuscript statement.}\label{tab:lean-crossref}\\",
        r"\toprule",
        r"\textbf{Manuscript} & \textbf{Lean 4 File, Section \& Lines} & \textbf{Verified Declaration (\texttt{kind})} \\",
        r"\midrule",
        r"\endfirsthead",
        r"\multicolumn{3}{@{}l}{\footnotesize\emph{Table~\ref{tab:lean-crossref} (continued)}} \\",
        r"\toprule",
        r"\textbf{Manuscript} & \textbf{Lean 4 File, Section \& Lines} & \textbf{Verified Declaration (\texttt{kind})} \\",
        r"\midrule",
        r"\endhead",
        r"\midrule",
        r"\multicolumn{3}{r@{}}{\footnotesize\emph{Continued on next page}} \\",
        r"\endfoot",
        r"\bottomrule",
        r"\endlastfoot",
    ]

    for mod, decl, latex_loc, _ in ordered:
        info = decl_index[(mod, decl)]
        line_span = f"L{info.start_line}--L{info.end_line}"
        target_id = f"lean:{mod}.{decl}"
        rows.append(
            rf"{latex_loc} & \nolinkurl{{{info.rel_path}}}, {info.lean_sec_short} (\texttt{{{line_span}}}) & "
            rf"\hypertarget{{{target_id}}}{{\nolinkurl{{{decl}}}}} (\texttt{{{info.kind}}}) \\"
        )

    rows.append(r"\end{longtable}")
    rows.append(r"}")
    out_tex.write_text("\n".join(rows) + "\n")


def emit_markdown_crossref(
    out_md: pathlib.Path,
    ordered: list[tuple[str, str, str, str]],
    decl_index: dict[tuple[str, str], LeanDeclInfo],
) -> None:
    lines = [
        "# Bidirectional Lean 4 ↔ Manuscript Cross-Reference (`CROSSREF.md`)",
        "",
        "Auto-generated by [`../simulations/sync_lean_manuscript.py`](../simulations/sync_lean_manuscript.py).",
        "Every principal Lean 4 declaration in [`lean4/`](.) carries a `-- [Manuscript: ...]` doc-tag",
        "and maps to an exact section/theorem in [`../manuscript/main.tex`](../manuscript/main.tex).",
        "",
        "| Manuscript Location | Lean 4 Module & Exact Lines | Lean 4 Section (`/-! ## ... -/`) | Declaration (`kind`) | Reverse Tag in `.lean` |",
        "| :--- | :--- | :--- | :--- | :--- |",
    ]
    for mod, decl, _, md_loc in ordered:
        info = decl_index[(mod, decl)]
        link = f"[`{info.rel_path}#L{info.start_line}-L{info.end_line}`]({info.rel_path}#L{info.start_line}-L{info.end_line})"
        rtag = info.manuscript_tag if info.manuscript_tag else "*(supporting helper)*"
        lines.append(
            f"| {md_loc} | {link} | {info.lean_sec_full} | `{decl}` (`{info.kind}`) | {rtag} |"
        )

    lines.extend(["", "<!-- APAF Bioinformatics | CROSSREF.md | Approved | 2026-12-01 -->", ""])
    out_md.write_text("\n".join(lines))


def main() -> None:
    base_dir = pathlib.Path(__file__).resolve().parent.parent
    lean_dir = base_dir / "lean4"
    tex_path = base_dir / "manuscript" / "main.tex"

    decl_index = index_lean_declarations(lean_dir)
    ordered, all_labels = parse_manuscript_citations(tex_path)

    missing = [f"{m}.{d}" for m, d, _, _ in ordered if (m, d) not in decl_index]
    assert not missing, f"Unresolved \\leanref in main.tex: {missing}"

    tagged_count = 0
    for info in decl_index.values():
        if info.manuscript_tag:
            tagged_count += 1
            for lbl in re.findall(r"\(([a-z]+:[A-Za-z0-9_-]+)\)", info.manuscript_tag):
                assert lbl in all_labels, (
                    f"Reverse tag in {info.rel_path}:{info.start_line} references unknown LaTeX label `{lbl}`"
                )

    emit_latex_table(base_dir / "manuscript" / "lean_crossref_table.tex", ordered, decl_index)
    emit_markdown_crossref(lean_dir / "CROSSREF.md", ordered, decl_index)
    print(
        f"SYNC_LEAN_MANUSCRIPT_OK: {len(ordered)} cited declarations mapped with Lean sections & line spans; "
        f"{tagged_count} reverse `.lean` tags verified."
    )


if __name__ == "__main__":
    main()
