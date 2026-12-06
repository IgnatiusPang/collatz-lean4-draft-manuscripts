"""Consolidated fast regression verifier for DE-0024 3-adic Fourier barriers.

Executes all three DE-0024 Python probes plus Rust `three-adic-fourier-gate`
and `treadmill-audit --self-check`, verifying strictly loop-free AST hygiene
and printing `DE0024_FOURIER_BARRIERS_VERIFIED`.
"""

from __future__ import annotations

import ast
import json
from pathlib import Path
import subprocess
import sys


FORBIDDEN_AST_NODES = (
    ast.For,
    ast.AsyncFor,
    ast.While,
    ast.ListComp,
    ast.DictComp,
    ast.SetComp,
    ast.GeneratorExp,
)


def assert_loop_free_python(path: Path) -> None:
    """Verify a Python source file contains zero imperative loop or comprehension AST nodes."""
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    violations = tuple(filter(lambda node: isinstance(node, FORBIDDEN_AST_NODES), ast.walk(tree)))
    if violations:
        raise AssertionError(f"Loop/comprehension AST violation in {path.name}: {violations[0]}")


def run_python_probe(script_path: Path, repo_root: Path) -> dict[str, object]:
    """Run one Python probe script and assert clean exit."""
    assert_loop_free_python(script_path)
    proc = subprocess.run(
        [sys.executable, str(script_path)],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Probe failed ({script_path.name}):\n{proc.stderr}\n{proc.stdout}")
    return {"script": script_path.name, "returncode": proc.returncode}


def run_cargo_cli(manifest_path: Path, repo_root: Path, subargs: tuple[str, ...]) -> dict[str, object]:
    """Run `collatz_invariant_sieve` CLI subcommand offline and parse JSON stdout."""
    proc = subprocess.run(
        ["cargo", "run", "--release", "--offline", "--manifest-path", str(manifest_path), "--", *subargs],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Rust CLI failed ({' '.join(subargs)}):\n{proc.stderr}\n{proc.stdout}")
    return json.loads(proc.stdout)


def main() -> int:
    """Run DE-0024 Python probes, Rust gates, and AST hygiene checks."""
    sim_dir = Path(__file__).resolve().parent
    repo_root = sim_dir.parent.parent
    manifest_path = repo_root / "invariant-discovery-lab" / "rust_sieve" / "Cargo.toml"

    assert_loop_free_python(Path(__file__).resolve())

    probe_scripts = (
        sim_dir / "probe_3adic_lowfreq_fourier_nonconcentration.py",
        sim_dir / "probe_3adic_fft_tower_m14.py",
        sim_dir / "probe_3adic_barrier_and_cramer_rate.py",
    )
    probe_results = tuple(map(lambda p: run_python_probe(p, repo_root), probe_scripts))

    fourier_gate = run_cargo_cli(manifest_path, repo_root, ("three-adic-fourier-gate",))
    if not (
        fourier_gate.get("verified") is True
        and float(fourier_gate["cubic_annihilation_max_err"]) < 1e-12
        and float(fourier_gate["single_wave_low_band_norm"]) > 0.99
        and float(fourier_gate["renewal_op_norm_sq_m4"]) > 1.65
        and fourier_gate.get("b7_tail_weight_exact") == "1/128"
    ):
        raise AssertionError(f"Unexpected three-adic-fourier-gate output: {fourier_gate}")

    treadmill_audit = run_cargo_cli(manifest_path, repo_root, ("treadmill-audit", "--self-check"))
    results = treadmill_audit.get("results", ())
    if not (
        treadmill_audit.get("self_check_passed") is True
        and treadmill_audit.get("version") == "0.7.0"
        and len(results) >= 6
        and results[5].get("verdict") == "BlockedBarrierCataloguing"
    ):
        raise AssertionError(f"Unexpected treadmill-audit output: {treadmill_audit}")

    report = {
        "status": "DE0024_FOURIER_BARRIERS_VERIFIED",
        "probes": probe_results,
        "three_adic_fourier_gate": fourier_gate,
        "treadmill_audit": {
            "version": treadmill_audit["version"],
            "self_check_passed": treadmill_audit["self_check_passed"],
            "blocked_de0024": results[5],
        },
    }
    print(json.dumps(report, indent=2))
    print("DE0024_FOURIER_BARRIERS_VERIFIED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
