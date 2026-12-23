#!/usr/bin/env python3
"""Reusable zero-loop runner for Lean 4 `lake comparator --paranoid` audits.

Part of the `lean_comparator_challenge` skill. Python 3.9+, standard library only.
Checks Mathlib-only import isolation on `challenge_module`, verifies `solution_module`
contains zero `sorry` and zero `native_decide`, invokes `lake comparator` with platform-
appropriate sandboxing (`bwrap` on Linux, explicit `--inadvisably-no-sandbox` on macOS),
and parses acceptance verdicts across all six bundled kernels.
"""
from __future__ import annotations

import argparse
import ast
import dataclasses
import datetime
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
from typing import Tuple

ALLOWED_IMPORT_ROOTS: frozenset[str] = frozenset(
    ("Mathlib", "Std", "Init", "Lean", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible")
)
PARANOID_KERNELS: Tuple[str, ...] = (
    "Lean paranoid",
    "lean4lean",
    "nanoda",
    "con-leche",
    "con-ron",
    "Lean default",
)


def strip_lean_comments(text: str) -> str:
    no_lines = re.sub(r"--[^\n]*", "", text)

    def peel(current: str) -> str:
        updated = re.sub(r"/-(?:(?!/-|-/).)*?-/", "", current, flags=re.S)
        return updated if updated == current else peel(updated)

    return peel(no_lines)


def extract_imports(lean_source: str) -> Tuple[str, ...]:
    return tuple(
        re.findall(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)", strip_lean_comments(lean_source), re.M)
    )


@dataclasses.dataclass(frozen=True)
class IsolationResult:
    challenge_imports: Tuple[str, ...]
    non_standard_imports: Tuple[str, ...]
    forbidden_prefix_imports: Tuple[str, ...]
    missing_in_challenge: Tuple[str, ...]
    missing_in_solution: Tuple[str, ...]
    solution_has_sorry: bool
    solution_has_native_decide: bool
    passed: bool


@dataclasses.dataclass(frozen=True)
class ComparatorVerdict:
    config_file: str
    paranoid: bool
    sandboxed: bool
    returncode: int
    verdict_ok: bool
    accepted_kernels: Tuple[str, ...]
    missing_kernels: Tuple[str, ...]
    elapsed_seconds: float
    stdout_tail: str
    stderr_tail: str


class LakeComparatorRunner:
    """Zero-loop OOP wrapper around Lean 4.35+ `lake comparator`."""

    def __init__(self, forbidden_prefixes: Tuple[str, ...] = ()) -> None:
        self._forbidden = frozenset(forbidden_prefixes)

    def audit_isolation_sources(
        self, chal_src: str, sol_src: str, theorem_names: Tuple[str, ...]
    ) -> IsolationResult:
        chal_imports = extract_imports(chal_src)
        non_std = tuple(
            filter(lambda imp: imp.split(".")[0] not in ALLOWED_IMPORT_ROOTS, chal_imports)
        )
        forb = tuple(
            filter(lambda imp: imp.split(".")[0] in self._forbidden, chal_imports)
        )
        chal_clean = strip_lean_comments(chal_src)
        sol_clean = strip_lean_comments(sol_src)
        stems = tuple(map(lambda t: t.split(".")[-1], theorem_names))
        miss_chal = tuple(
            filter(lambda s: re.search(rf"\btheorem\s+{re.escape(s)}\b", chal_clean) is None, stems)
        )
        miss_sol = tuple(
            filter(lambda s: re.search(rf"\btheorem\s+{re.escape(s)}\b", sol_clean) is None, stems)
        )
        has_sorry = re.search(r"\bsorry\b", sol_clean) is not None
        has_nd = re.search(r"\bnative_decide\b", sol_clean) is not None
        passed = not (non_std or forb or miss_chal or miss_sol or has_sorry or has_nd)
        return IsolationResult(
            challenge_imports=chal_imports,
            non_standard_imports=non_std,
            forbidden_prefix_imports=forb,
            missing_in_challenge=miss_chal,
            missing_in_solution=miss_sol,
            solution_has_sorry=has_sorry,
            solution_has_native_decide=has_nd,
            passed=passed,
        )

    def parse_output(self, stdout: str, paranoid: bool) -> Tuple[Tuple[str, ...], Tuple[str, ...], bool]:
        expected = PARANOID_KERNELS if paranoid else ("Lean default",)
        accepted = tuple(filter(lambda k: f"{k} kernel accepts the solution" in stdout, expected))
        missing = tuple(filter(lambda k: k not in accepted, expected))
        return accepted, missing, ("Your solution is okay!" in stdout)

    def run(self, lean_dir: pathlib.Path, config_file: str, paranoid: bool) -> Tuple[IsolationResult, ComparatorVerdict]:
        cfg = json.loads((lean_dir / config_file).read_text(encoding="utf-8"))
        chal_path = lean_dir / (cfg["challenge_module"].replace(".", "/") + ".lean")
        sol_path = lean_dir / (cfg["solution_module"].replace(".", "/") + ".lean")
        iso = self.audit_isolation_sources(
            chal_path.read_text(encoding="utf-8"),
            sol_path.read_text(encoding="utf-8"),
            tuple(cfg["theorem_names"]),
        )
        assert iso.passed, f"Challenge/Solution isolation check failed: {dataclasses.asdict(iso)}"
        sandboxed = bool(sys.platform.startswith("linux") and shutil.which("bwrap"))
        sb_flags = () if sandboxed else ("--inadvisably-no-sandbox",)
        cmd = ("lake", "comparator", "--config", config_file) + (("--paranoid",) if paranoid else ()) + sb_flags
        elan_bin = str(pathlib.Path.home() / ".elan" / "bin")
        env = {**os.environ, "PATH": f"{elan_bin}:{os.environ.get('PATH', '')}"}
        t0 = datetime.datetime.now(datetime.timezone.utc)
        proc = subprocess.run(cmd, cwd=str(lean_dir), env=env, text=True, capture_output=True)
        elapsed = (datetime.datetime.now(datetime.timezone.utc) - t0).total_seconds()
        accepted, missing, ok = self.parse_output(proc.stdout, paranoid)
        verdict = ComparatorVerdict(
            config_file=config_file,
            paranoid=paranoid,
            sandboxed=sandboxed,
            returncode=proc.returncode,
            verdict_ok=ok,
            accepted_kernels=accepted,
            missing_kernels=missing,
            elapsed_seconds=round(elapsed, 2),
            stdout_tail="\n".join(proc.stdout.splitlines()[-25:]),
            stderr_tail="\n".join(proc.stderr.splitlines()[-25:]),
        )
        return iso, verdict

    def format_badge(self, lean_dir: pathlib.Path, cfg: dict, verdict: ComparatorVerdict) -> str:
        tc_path = lean_dir / "lean-toolchain"
        toolchain = tc_path.read_text(encoding="utf-8").strip() if tc_path.exists() else "unknown"
        status = "PASS" if (verdict.returncode == 0 and verdict.verdict_ok and not verdict.missing_kernels) else "FAIL"
        sb = "bwrap" if verdict.sandboxed else "no-sandbox (macOS)"
        kernels = ", ".join(verdict.accepted_kernels) if verdict.accepted_kernels else "none"
        axioms = ", ".join(cfg.get("permitted_axioms", ()))
        return (
            f"- **Comparator (`{verdict.config_file}`):** {status} ({len(cfg['theorem_names'])} theorems, `{toolchain}`)\n"
            f"- **Kernels:** {kernels} ({sb}, {verdict.elapsed_seconds:.1f}s)\n"
            f"- **Permitted axioms:** `[{axioms}]`"
        )


def self_test() -> int:
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    nodes = tuple(ast.walk(tree))
    loops = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While)), nodes))
    bad_comps = tuple(
        filter(
            lambda n: isinstance(n, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp))
            and (len(n.generators) > 1 or any(map(lambda g: bool(g.ifs), n.generators))),
            nodes,
        )
    )
    assert not loops and not bad_comps, f"AST hygiene failed: loops={len(loops)}, bad_comps={len(bad_comps)}"

    runner = LakeComparatorRunner(forbidden_prefixes=("MyLib",))
    clean_chal = "import Mathlib.Tactic\ntheorem demo : 1 = 1 := by sorry\n"
    clean_sol = "import Mathlib.Tactic\nimport MyLib.Core\ntheorem demo : 1 = 1 := rfl\n"
    iso_ok = runner.audit_isolation_sources(clean_chal, clean_sol, ("Ns.demo",))
    assert iso_ok.passed, f"Expected clean isolation pass: {iso_ok}"

    tainted_chal = "import Mathlib.Tactic\nimport MyLib.Core\ntheorem demo : 1 = 1 := by sorry\n"
    iso_bad = runner.audit_isolation_sources(tainted_chal, clean_sol, ("Ns.demo",))
    assert not iso_bad.passed and iso_bad.non_standard_imports == ("MyLib.Core",)
    assert iso_bad.forbidden_prefix_imports == ("MyLib.Core",)

    sorry_sol = "import Mathlib.Tactic\ntheorem demo : 1 = 1 := by sorry\n"
    iso_sorry = runner.audit_isolation_sources(clean_chal, sorry_sol, ("Ns.demo",))
    assert not iso_sorry.passed and iso_sorry.solution_has_sorry

    fake_stdout = "\n".join(
        tuple(map(lambda k: f"{k} kernel accepts the solution", PARANOID_KERNELS))
        + ("Your solution is okay!",)
    )
    acc, miss, ok = runner.parse_output(fake_stdout, paranoid=True)
    assert ok and not miss and len(acc) == 6
    print("self-test: PASS (AST zero-loop, clean/tainted isolation, 6-kernel parser)")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Run Lean 4 lake comparator multi-kernel audit.")
    ap.add_argument("--lean-dir", type=pathlib.Path, help="Directory with lakefile.toml and comparator.json")
    ap.add_argument("--config", default="comparator.json")
    ap.add_argument("--no-paranoid", action="store_true")
    ap.add_argument("--forbid-import-prefix", action="append", default=[])
    ap.add_argument("--json-out", type=pathlib.Path)
    ap.add_argument("--badge-md", action="store_true")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        return self_test()
    if not args.lean_dir:
        ap.error("--lean-dir is required unless --self-test is given")

    lean_dir = args.lean_dir.resolve()
    cfg = json.loads((lean_dir / args.config).read_text(encoding="utf-8"))
    runner = LakeComparatorRunner(tuple(args.forbid_import_prefix))
    iso, verdict = runner.run(lean_dir, args.config, paranoid=not args.no_paranoid)
    if args.json_out:
        payload = {
            "generated_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "isolation": dataclasses.asdict(iso),
            "verdict": dataclasses.asdict(verdict),
        }
        args.json_out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(
        f"comparator={args.config} rc={verdict.returncode} ok={verdict.verdict_ok} "
        f"kernels={len(verdict.accepted_kernels)}/{len(PARANOID_KERNELS) if verdict.paranoid else 1} "
        f"sandboxed={verdict.sandboxed} elapsed={verdict.elapsed_seconds:.2f}s"
    )
    if args.badge_md:
        print(runner.format_badge(lean_dir, cfg, verdict))
    return 0 if (verdict.returncode == 0 and verdict.verdict_ok and not verdict.missing_kernels) else 1


if __name__ == "__main__":
    raise SystemExit(main())

# APAF Bioinformatics | run_lake_comparator.py | Approved | 2026-12-23
