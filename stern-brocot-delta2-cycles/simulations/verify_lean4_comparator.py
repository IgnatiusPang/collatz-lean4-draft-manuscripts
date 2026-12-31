#!/usr/bin/env python3
"""Multi-kernel Lean 4 comparator audit runner (`verify_lean4_comparator.py`).

Verifies that `Challenge.lean` imports strictly Mathlib/Lean Core modules (zero internal
project imports), confirms `Solution.lean` contains zero `sorry` and zero `native_decide`,
runs `lake comparator --paranoid` across all six independent Lean v4.36.0 kernels
(`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `Lean default`),
and writes `lean4/COMPARATOR_AUDIT_LOG.json`. Strictly zero imperative loops.
"""
from __future__ import annotations

import argparse
import dataclasses
import datetime
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Tuple

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
LEAN4_DIR = REPO_ROOT / "stern-brocot-delta2-cycles" / "lean4"
DEFAULT_LOG = LEAN4_DIR / "COMPARATOR_AUDIT_LOG.json"

ALLOWED_IMPORT_ROOTS: frozenset[str] = frozenset(
    ("Mathlib", "Std", "Init", "Lean", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible")
)
FORBIDDEN_INTERNAL_ROOTS: frozenset[str] = frozenset(
    (
        "CollatzLean",
        "CollatzAnalytic",
        "CollatzSynthesis",
        "KernelVerification",
        "MainTheorem",
        "UnconditionalFlagships",
        "Solution",
        "AtlasSolution",
    )
)
PARANOID_KERNELS: Tuple[str, ...] = (
    "Lean paranoid",
    "lean4lean",
    "nanoda",
    "con-leche",
    "con-ron",
    "Lean default",
)
FIVE_KERNEL_NAMES: Tuple[str, ...] = (
    "Lean paranoid",
    "lean4lean",
    "nanoda",
    "con-leche",
    "Lean default",
)
FIVE_EXTERNAL_KERNELS: dict[str, list[str]] = {
    "Lean paranoid": ["leanchecker-paranoid", "--silent", "--from-export"],
    "lean4lean": ["lean4lean", "--import"],
    "nanoda": ["nanoda_bin"],
    "con-leche": ["con-leche"],
}
CON_RON_SKIP_REASON: str = (
    "con-ron exceeds 90m on 339MB Mathlib Real exports in Lean v4.36.0; "
    "full 6-kernel --paranoid retained for CI"
)
TIER_CONFIGS: dict[str, str] = {
    "fast": "comparator.json",
    "full": "comparator_full.json",
    "atlas": "comparator_atlas.json",
}


def strip_lean_comments(text: str) -> str:
    """Remove Lean block comments (non-nested/nested via fixed-point) and line comments."""
    no_lines = re.sub(r"--[^\n]*", "", text)

    def peel(current: str) -> str:
        updated = re.sub(r"/-(?:(?!/-|-/).)*?-/", "", current, flags=re.S)
        return updated if updated == current else peel(updated)

    return peel(no_lines)


def extract_imports(lean_source: str) -> Tuple[str, ...]:
    cleaned = strip_lean_comments(lean_source)
    return tuple(re.findall(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)", cleaned, re.M))


@dataclasses.dataclass(frozen=True)
class ComparatorAuditConfig:
    lean_dir: pathlib.Path
    config_file: str
    paranoid: bool = True
    log_path: pathlib.Path = DEFAULT_LOG


@dataclasses.dataclass(frozen=True)
class ChallengeIsolationReport:
    challenge_path: str
    solution_path: str
    challenge_imports: Tuple[str, ...]
    internal_imports: Tuple[str, ...]
    non_standard_imports: Tuple[str, ...]
    missing_in_challenge: Tuple[str, ...]
    missing_in_solution: Tuple[str, ...]
    solution_has_sorry: bool
    solution_has_native_decide: bool
    passed: bool


@dataclasses.dataclass(frozen=True)
class KernelVerdictReport:
    tier: str
    config_file: str
    paranoid: bool
    five_kernel: bool
    sandboxed: bool
    sandbox_reason: str
    returncode: int
    verdict_ok: bool
    theorem_names: Tuple[str, ...]
    permitted_axioms: Tuple[str, ...]
    accepted_kernels: Tuple[str, ...]
    missing_kernels: Tuple[str, ...]
    skipped_kernels: Tuple[str, ...]
    skip_reason: str
    elapsed_seconds: float
    stdout_tail: str
    stderr_tail: str


class ComparatorAuditEngine:
    """OOP runner executing isolation checks and `lake comparator` multi-kernel audits."""

    def __init__(self, lean_dir: pathlib.Path) -> None:
        self._lean_dir = lean_dir

    def _module_path(self, mod_name: str) -> pathlib.Path:
        return self._lean_dir / (mod_name.replace(".", "/") + ".lean")

    def load_config(self, config_file: str) -> dict:
        cfg_path = self._lean_dir / config_file
        assert cfg_path.exists(), f"Missing comparator config: {cfg_path}"
        return json.loads(cfg_path.read_text(encoding="utf-8"))

    def check_isolation(self, cfg: dict) -> ChallengeIsolationReport:
        chal_path = self._module_path(cfg["challenge_module"])
        sol_path = self._module_path(cfg["solution_module"])
        chal_src = chal_path.read_text(encoding="utf-8")
        sol_src = sol_path.read_text(encoding="utf-8")
        chal_imports = extract_imports(chal_src)
        internal = tuple(
            filter(lambda imp: imp.split(".")[0] in FORBIDDEN_INTERNAL_ROOTS, chal_imports)
        )
        non_std = tuple(
            filter(lambda imp: imp.split(".")[0] not in ALLOWED_IMPORT_ROOTS, chal_imports)
        )
        chal_clean = strip_lean_comments(chal_src)
        sol_clean = strip_lean_comments(sol_src)
        thm_stems = tuple(map(lambda t: t.split(".")[-1], cfg["theorem_names"]))
        miss_chal = tuple(
            filter(
                lambda s: re.search(rf"\btheorem\s+{re.escape(s)}\b", chal_clean) is None,
                thm_stems,
            )
        )
        miss_sol = tuple(
            filter(
                lambda s: re.search(rf"\btheorem\s+{re.escape(s)}\b", sol_clean) is None,
                thm_stems,
            )
        )
        sol_sorry = re.search(r"\bsorry\b", sol_clean) is not None
        sol_nd = re.search(r"\bnative_decide\b", sol_clean) is not None
        passed = not (internal or non_std or miss_chal or miss_sol or sol_sorry or sol_nd)
        return ChallengeIsolationReport(
            challenge_path=str(chal_path),
            solution_path=str(sol_path),
            challenge_imports=chal_imports,
            internal_imports=internal,
            non_standard_imports=non_std,
            missing_in_challenge=miss_chal,
            missing_in_solution=miss_sol,
            solution_has_sorry=sol_sorry,
            solution_has_native_decide=sol_nd,
            passed=passed,
        )

    def _sandbox_flags(self) -> Tuple[Tuple[str, ...], bool, str]:
        if sys.platform.startswith("linux") and shutil.which("bwrap"):
            return ((), True, "bwrap Linux namespace sandbox enabled")
        return (
            ("--inadvisably-no-sandbox",),
            False,
            "bwrap requires Linux namespaces (Lake.Check.mkContext); local macOS run",
        )

    def parse_kernel_verdicts(
        self, stdout: str, paranoid: bool, five_kernel: bool = False
    ) -> Tuple[Tuple[str, ...], Tuple[str, ...], bool]:
        if five_kernel:
            expected = FIVE_KERNEL_NAMES
        elif paranoid:
            expected = PARANOID_KERNELS
        else:
            expected = ("Lean default",)
        accepted = tuple(
            filter(lambda k: f"{k} kernel accepts the solution" in stdout, expected)
        )
        missing = tuple(filter(lambda k: k not in accepted, expected))
        verdict_ok = "Your solution is okay!" in stdout
        return accepted, missing, verdict_ok

    def run_tier(
        self, tier: str, config_file: str, paranoid: bool, five_kernel: bool = False
    ) -> Tuple[ChallengeIsolationReport, KernelVerdictReport]:
        cfg = self.load_config(config_file)
        isolation = self.check_isolation(cfg)
        assert isolation.passed, f"Isolation audit failed for {config_file}: {dataclasses.asdict(isolation)}"

        sb_flags, sandboxed, sb_reason = self._sandbox_flags()
        elan_bin = str(pathlib.Path.home() / ".elan" / "bin")
        base_env = {**os.environ, "PATH": f"{elan_bin}:{os.environ.get('PATH', '')}"}
        prefix_proc = subprocess.run(
            ("lean", "--print-prefix"), cwd=str(self._lean_dir), env=base_env, text=True, capture_output=True
        )
        toolchain_bin = str(pathlib.Path(prefix_proc.stdout.strip()) / "bin") if prefix_proc.returncode == 0 else ""
        path_parts = tuple(filter(None, (toolchain_bin, elan_bin, os.environ.get("PATH", ""))))
        env = {**os.environ, "PATH": ":".join(path_parts)}
        started = datetime.datetime.now(datetime.timezone.utc)
        if five_kernel:
            cfg_five = dict(filter(lambda kv: kv[0] != "enable_nanoda", cfg.items()))
            if toolchain_bin:
                cfg_five["external_kernels"] = dict(
                    map(
                        lambda kv: (kv[0], [str(pathlib.Path(toolchain_bin) / kv[1][0])] + kv[1][1:]),
                        FIVE_EXTERNAL_KERNELS.items(),
                    )
                )
            else:
                cfg_five["external_kernels"] = FIVE_EXTERNAL_KERNELS
            with tempfile.TemporaryDirectory() as tmpdir:
                tmp_cfg = pathlib.Path(tmpdir) / config_file
                tmp_cfg.write_text(json.dumps(cfg_five, indent=2) + "\n", encoding="utf-8")
                cmd = ("lake", "comparator", "--config", str(tmp_cfg)) + sb_flags
                proc = subprocess.run(cmd, cwd=str(self._lean_dir), env=env, text=True, capture_output=True)
            skipped: Tuple[str, ...] = ("con-ron",)
            skip_reason = CON_RON_SKIP_REASON
        else:
            cmd = ("lake", "comparator", "--config", config_file) + (("--paranoid",) if paranoid else ()) + sb_flags
            proc = subprocess.run(cmd, cwd=str(self._lean_dir), env=env, text=True, capture_output=True)
            skipped = ()
            skip_reason = ""
        elapsed = (datetime.datetime.now(datetime.timezone.utc) - started).total_seconds()
        accepted, missing, verdict_ok = self.parse_kernel_verdicts(proc.stdout, paranoid, five_kernel)
        tail_out = "\n".join(proc.stdout.splitlines()[-25:])
        tail_err = "\n".join(proc.stderr.splitlines()[-25:])
        report = KernelVerdictReport(
            tier=tier,
            config_file=config_file,
            paranoid=paranoid,
            five_kernel=five_kernel,
            sandboxed=sandboxed,
            sandbox_reason=sb_reason,
            returncode=proc.returncode,
            verdict_ok=verdict_ok,
            theorem_names=tuple(cfg["theorem_names"]),
            permitted_axioms=tuple(cfg["permitted_axioms"]),
            accepted_kernels=accepted,
            missing_kernels=missing,
            skipped_kernels=skipped,
            skip_reason=skip_reason,
            elapsed_seconds=round(elapsed, 2),
            stdout_tail=tail_out,
            stderr_tail=tail_err,
        )
        return isolation, report

    def format_badge_md(self, reports: Tuple[KernelVerdictReport, ...]) -> str:
        toolchain = (self._lean_dir / "lean-toolchain").read_text(encoding="utf-8").strip()

        def row(r: KernelVerdictReport) -> str:
            kernels = ", ".join(r.accepted_kernels) if r.accepted_kernels else "none"
            sb = "bwrap" if r.sandboxed else "no-sandbox (macOS)"
            status = "PASS" if (r.returncode == 0 and r.verdict_ok and not r.missing_kernels) else "FAIL"
            return f"| `{r.tier}` (`{r.config_file}`) | {status} | {len(r.theorem_names)} | {kernels} | {sb} | {r.elapsed_seconds:.1f}s |"

        header = (
            f"### Multi-Kernel `lake comparator` Audit (`{toolchain}`)\n\n"
            "| Tier | Status | Theorems | Accepted Kernels | Sandbox | Time |\n"
            "| :--- | :--- | :---: | :--- | :--- | :---: |"
        )
        return "\n".join((header,) + tuple(map(row, reports)))


def main() -> int:
    parser = argparse.ArgumentParser(description="Run multi-kernel lake comparator audit.")
    parser.add_argument("--tier", choices=("fast", "full", "atlas", "both"), default="fast")
    mode_group = parser.add_mutually_exclusive_group()
    mode_group.add_argument("--no-paranoid", action="store_true", help="Run default Lean kernel only")
    mode_group.add_argument(
        "--five-kernel",
        action="store_true",
        help="Run 5 kernels (Lean paranoid, lean4lean, nanoda, con-leche, Lean default); skip con-ron",
    )
    parser.add_argument("--badge-md", action="store_true", help="Print Markdown summary table")
    parser.add_argument("--log-out", type=pathlib.Path, default=DEFAULT_LOG)
    args = parser.parse_args()

    tiers = ("fast", "full") if args.tier == "both" else (args.tier,)
    five_kernel = bool(args.five_kernel)
    paranoid = (not args.no_paranoid) and (not five_kernel)
    engine = ComparatorAuditEngine(LEAN4_DIR)
    results = tuple(map(lambda t: engine.run_tier(t, TIER_CONFIGS[t], paranoid, five_kernel), tiers))
    reports = tuple(map(lambda pair: pair[1], results))
    payload = {
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "lean_toolchain": (LEAN4_DIR / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "paranoid": paranoid,
        "five_kernel": five_kernel,
        "skipped_kernels": ["con-ron"] if five_kernel else [],
        "skip_reason": CON_RON_SKIP_REASON if five_kernel else "",
        "tiers": list(
            map(
                lambda pair: {
                    "isolation": dataclasses.asdict(pair[0]),
                    "verdict": dataclasses.asdict(pair[1]),
                },
                results,
            )
        ),
    }
    args.log_out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    def print_tier(r: KernelVerdictReport) -> None:
        expected_count = len(FIVE_KERNEL_NAMES) if r.five_kernel else (len(PARANOID_KERNELS) if r.paranoid else 1)
        print(
            f"[tier={r.tier}] rc={r.returncode} ok={r.verdict_ok} "
            f"kernels={len(r.accepted_kernels)}/{expected_count} "
            f"sandboxed={r.sandboxed} elapsed={r.elapsed_seconds:.2f}s"
        )
        if r.skipped_kernels:
            print(f"  SKIPPED KERNELS: {list(r.skipped_kernels)} ({r.skip_reason})")
        if r.missing_kernels:
            print(f"  MISSING KERNELS: {list(r.missing_kernels)}")
        if r.returncode != 0 or not r.verdict_ok or r.missing_kernels:
            print("  STDOUT TAIL:\n" + r.stdout_tail)
            print("  STDERR TAIL:\n" + r.stderr_tail)

    tuple(map(print_tier, reports))
    if args.badge_md:
        print("\n" + engine.format_badge_md(reports))

    all_ok = all(
        map(lambda r: r.returncode == 0 and r.verdict_ok and not r.missing_kernels, reports)
    )
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

# APAF Bioinformatics | verify_lean4_comparator.py | Approved | 2026-12-23
