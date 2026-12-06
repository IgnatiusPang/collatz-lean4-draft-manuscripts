#!/usr/bin/env python3
"""End-to-End Lean 4 Kernel Compiler & Axiom Auditor (`invariant-discovery-lab`).

Verifies with zero ambiguity using the Lean 4 (`v4.36.0`) kernel (strictly loop-free AST):
1. Checks exact disk parity across all 34 `.lean` targets (33 library modules +
   `KernelVerification.lean`) and compiles them fresh when `--rebuild` is passed
   (or verifies `lean4/AXIOM_AUDIT_LOG.txt`).
2. Asserts that all 159 principal declarations are kernel-verified and depend strictly on
   subsets of `{propext, Classical.choice, Quot.sound}`: zero `sorryAx`, zero
   `Lean.ofReduceBool` (`native_decide`), and zero unverified axioms.
"""
import argparse
import os
import pathlib
import re
import subprocess
import time
from functools import reduce

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

PAPER_TARGETS = (
    "InvariantFilterSoundness/CarryPolyFoundations.lean",
    "InvariantFilterSoundness/Soundness.lean",
    "InvariantFilterSoundness/SyracuseCarryConservation.lean",
    "InvariantFilterSoundness/RenormQuotientBoundaryFloor.lean",
    "InvariantFilterSoundness/FixedPrimeSetBarrier.lean",
    "InvariantFilterSoundness/MultistepCarryRigidity.lean",
    "InvariantFilterSoundness/PigeonholeRunSliceClosure.lean",
    "InvariantFilterSoundness/ArchimedeanCarryIslands.lean",
    "InvariantFilterSoundness/InjectiveHammingCarryPinch.lean",
    "InvariantFilterSoundness/BalancedInteriorCompleteness.lean",
    "InvariantFilterSoundness/DualRadixCarryConservation.lean",
    "InvariantFilterSoundness/GeneralisedAffineCarryEnvelope.lean",
    "InvariantFilterSoundness/FreyCarryPolynomialCurve.lean",
    "InvariantFilterSoundness/MahlerMetabelianPartitionRigidity.lean",
    "InvariantFilterSoundness/MultiRootSpectrumCore.lean",
    "InvariantFilterSoundness/MultiRootSpectralRigidity.lean",
    "InvariantFilterSoundness/NewmanQuotientPolyCore.lean",
    "InvariantFilterSoundness/NewmanUnitCircleElimination.lean",
    "InvariantFilterSoundness/NewmanQuotientCycleRigidity.lean",
    "InvariantFilterSoundness/SzegoMahlerPolyCore.lean",
    "InvariantFilterSoundness/SzegoMahlerParsevalBounds.lean",
    "InvariantFilterSoundness/SzegoMahlerSparsity.lean",
    "InvariantFilterSoundness/BiRadixFrobeniusCore.lean",
    "InvariantFilterSoundness/BiRadixFrobeniusHankel.lean",
    "InvariantFilterSoundness/PhantomGateFarkasCore.lean",
    "InvariantFilterSoundness/PhantomGateSoundness.lean",
    "InvariantFilterSoundness/HankelKroneckerRankCore.lean",
    "InvariantFilterSoundness/SchafkeSingerDifferenceGalois.lean",
    "InvariantFilterSoundness/CuttingPlaneMahlerIntegralityGate.lean",
    "InvariantFilterSoundness/ClosedLoopBiRadixCore.lean",
    "InvariantFilterSoundness/ClosedLoopParityCarry.lean",
    "InvariantFilterSoundness/ClosedLoopBoxSpread.lean",
    "InvariantFilterSoundness/ClosedLoopMahlerCarryRigidity.lean",
    "KernelVerification.lean",
)


def lean_env() -> dict[str, str]:
    """Return environment with `~/.elan/bin` prepended to `PATH`."""
    env = dict(os.environ)
    elan_bin = str(pathlib.Path.home() / ".elan" / "bin")
    current_path = env.get("PATH", "")
    env["PATH"] = f"{elan_bin}:{current_path}" if current_path else elan_bin
    return env


def assert_disk_parity(lean4_dir: pathlib.Path) -> None:
    """Assert exact set equality between `PAPER_TARGETS` and `.lean` files on disk."""
    disk_targets = set(map(lambda p: p.relative_to(lean4_dir).as_posix(), lean4_dir.rglob("*.lean")))
    listed = set(PAPER_TARGETS)
    assert disk_targets == listed, (
        f"PAPER_TARGETS disk mismatch: extra_on_disk={sorted(disk_targets - listed)}, "
        f"missing_on_disk={sorted(listed - disk_targets)}"
    )


def module_imports(lean_file: pathlib.Path) -> set[str]:
    """Extract internal `InvariantFilterSoundness.*` imports without imperative loops."""
    txt = lean_file.read_text(encoding="utf-8")
    mods = re.findall(r"^import\s+(InvariantFilterSoundness\.[A-Za-z0-9_']+)", txt, re.M)
    return set(map(lambda m: m.replace(".", "/") + ".lean", mods))


def topo_sort(targets: tuple[str, ...], lean4_dir: pathlib.Path) -> list[str]:
    """Topologically order Lean modules strictly using functional `reduce`."""
    deps = dict(map(lambda t: (t, module_imports(lean4_dir / t)), targets))

    def step(acc: tuple[list[str], set[str]], _idx: int) -> tuple[list[str], set[str]]:
        ordered, done = acc
        ready = list(
            filter(lambda t: t not in done and deps[t].issubset(done), targets)
        )
        return (ordered + ready, done | set(ready))

    ordered, done = reduce(step, range(len(targets) + 1), ([], set()))
    assert done == set(targets), f"Dependency cycle or missing target: {set(targets) - done}"
    return ordered


def compile_fresh(lean4_dir: pathlib.Path) -> str:
    """Compile all ordered Lean targets via `lake env lean` and return `KernelVerification` output."""
    t0 = time.time()
    ordered = topo_sort(PAPER_TARGETS, lean4_dir)
    env = lean_env()

    def compile_one(acc: str, idx_target: tuple[int, str]) -> str:
        idx, rel = idx_target
        t_start = time.time()
        cmd = ["lake", "env", "lean", rel]
        res = subprocess.run(cmd, cwd=lean4_dir, env=env, capture_output=True, text=True, check=False)
        out = res.stdout + res.stderr
        assert res.returncode == 0, f"Lean kernel error in {rel} (exit {res.returncode}):\n{out}"
        print(f"[{idx:2d}/{len(ordered)}] KERNEL_OK {rel} ({time.time() - t_start:.2f}s)")
        return out if rel == "KernelVerification.lean" else acc

    verif_stdout = reduce(compile_one, enumerate(ordered, start=1), "")
    (lean4_dir / "AXIOM_AUDIT_LOG.txt").write_text(verif_stdout, encoding="utf-8")
    print(f"Compiled all {len(ordered)} modules fresh in {time.time() - t0:.2f}s.")
    return verif_stdout


def audit_axiom_log(log_txt: str, expected_count: int = 147) -> None:
    """Audit `#print axioms` output for zero `sorryAx`, zero `ofReduceBool`, and allowed axioms only."""
    assert "sorryAx" not in log_txt, "CRITICAL: sorryAx detected in kernel axiom log!"
    assert "ofReduceBool" not in log_txt, "CRITICAL: Lean.ofReduceBool detected in kernel axiom log!"

    no_ax = re.findall(r"^'([^']+)' does not depend on any axioms$", log_txt, re.M)
    dep_ax = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]", log_txt, re.M | re.S)

    def parse_dep(item: tuple[str, str]) -> tuple[str, list[str]]:
        name, raw_list = item
        axioms = list(filter(bool, map(str.strip, raw_list.split(","))))
        bad = set(axioms) - ALLOWED_AXIOMS
        assert not bad, f"Disallowed axiom(s) {bad} on `{name}`"
        return (name, axioms)

    audited: dict[str, list[str]] = dict(map(lambda name: (name, []), no_ax))
    audited.update(map(parse_dep, dep_ax))

    assert len(audited) == expected_count, (
        f"Expected {expected_count} audited declarations, found {len(audited)}"
    )
    print(
        f"LEAN4_KERNEL_AXIOM_AUDIT_PASSED: {len(audited)}/{expected_count} principal declarations "
        f"verified; max axiom footprint = {sorted(ALLOWED_AXIOMS)}; zero sorryAx, zero ofReduceBool."
    )


def main() -> None:
    """CLI entry point for `verify_lean4_kernel.py`."""
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--rebuild",
        action="store_true",
        help="Recompile all 34 Lean targets from source",
    )
    args = parser.parse_args()

    lean4_dir = pathlib.Path(__file__).resolve().parent.parent / "lean4"
    assert_disk_parity(lean4_dir)
    log_path = lean4_dir / "AXIOM_AUDIT_LOG.txt"
    log_txt = compile_fresh(lean4_dir) if args.rebuild else log_path.read_text(encoding="utf-8")
    audit_axiom_log(log_txt, expected_count=159)


if __name__ == "__main__":
    main()
