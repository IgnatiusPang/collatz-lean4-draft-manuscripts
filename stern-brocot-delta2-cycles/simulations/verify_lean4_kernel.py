"""End-to-End Lean 4 Kernel Compiler & Axiom Auditor (`verify_lean4_kernel.py`).

Verifies with zero ambiguity using the Lean 4 (`v4.36.0`) kernel (loop-free AST):
1. Checks exact disk parity across all 94 `.lean` targets (93 formalisation modules +
   `KernelVerification.lean`) and compiles them fresh when `--rebuild` is passed
   (or verifies `lean4/AXIOM_AUDIT_LOG.txt`).
2. Parses every `'decl' depends on axioms: [...]` / `'decl' does not depend on any axioms`
   entry emitted by `#print axioms` in `KernelVerification.lean`.
3. Asserts that ALL 280 principal declarations are kernel-verified and depend strictly on
   subsets of `{propext, Classical.choice, Quot.sound}`: zero `sorryAx`, zero
   `Lean.ofReduceBool` (`native_decide`), and zero unverified axioms.
"""
import argparse
import pathlib
import re
import subprocess
import time
from functools import reduce

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

PAPER_TARGETS = (
    "CollatzLean/ChristoffelCycles.lean",
    "CollatzLean/TwoSwapCycles.lean",
    "CollatzAnalytic/LcmBase291Cert.lean",
    "CollatzAnalytic/LcmBound.lean",
    "CollatzAnalytic/LcmBoundChebyshev.lean",
    "CollatzAnalytic/LinearFormBridge.lean",
    "CollatzAnalytic/PadeCriterion.lean",
    "CollatzAnalytic/RhinBridge.lean",
    "CollatzAnalytic/TwoLogBounds.lean",
    "CollatzAnalytic/TwoLogIntegral.lean",
    "CollatzAnalytic/TwoLogMeasure.lean",
    "CollatzAnalytic/TwoLogMeasureSharp.lean",
    "CollatzAnalytic/NoChristoffelCycles.lean",
    "CollatzAnalytic/SturmianDiscrepancyCycles.lean",
    "CollatzAnalytic/TwoSwapCutRotation.lean",
    "CollatzAnalytic/CycleWordFoundations.lean",
    "CollatzAnalytic/MyhillPythagoreanSpread.lean",
    "CollatzAnalytic/PolynomialSpreadBroxMyhill.lean",
    "CollatzAnalytic/MyhillDeltaTwoStructure.lean",
    "CollatzAnalytic/UniformSpreadCycleExclusion.lean",
    "CollatzAnalytic/LowSelfShiftSwapExclusion.lean",
    "CollatzAnalytic/StammeringSubwordCycles.lean",
    "CollatzAnalytic/SynchronousBlockSubshiftClosure.lean",
    "CollatzAnalytic/MultiBlockWeightedPoly.lean",
    "CollatzAnalytic/MultiBlockSynchronousClosure.lean",
    "CollatzAnalytic/QuasiSturmianDeltaTwoStammer.lean",
    "CollatzAnalytic/AsyncSmoothDetCore.lean",
    "CollatzAnalytic/AsyncSmoothDetFloor.lean",
    "CollatzAnalytic/DeltaTwoPhaseTransition.lean",
    "CollatzSynthesis/AsyncSmoothDetEvaderBarrier.lean",
    "CollatzSynthesis/AdjacentShiftEvaderBarrier.lean",
    "CollatzSynthesis/CFTowerRenormBarrier.lean",
    "CollatzAnalytic/DiophantineCycleCore.lean",
    "CollatzAnalytic/DiophantineCycleBounds.lean",
    "CollatzAnalytic/CircularTwoBalancedStructure.lean",
    "CollatzAnalytic/AffineSternBrocotCocycle.lean",
    "CollatzAnalytic/ParameterizedDiophantineCore.lean",
    "CollatzAnalytic/ParameterizedDiophantineTower.lean",
    "CollatzAnalytic/AffineCycleSharpnessCert.lean",
    "CollatzAnalytic/AffineCycleSharpness.lean",
    "CollatzAnalytic/SubshiftFreeSubwordCore.lean",
    "CollatzAnalytic/SubshiftFreeSubwordVise.lean",
    "CollatzAnalytic/BroxMultiRunBlockAlgebra.lean",
    "CollatzAnalytic/BroxCircuitLogCascade.lean",
    "CollatzAnalytic/BroxEffectiveStepBounds.lean",
    "CollatzAnalytic/RenormalizedBroxCascade.lean",
    "CollatzAnalytic/AsyncSelPolyCore.lean",
    "CollatzAnalytic/AsyncPositiveEntropyDensity.lean",
    "CollatzAnalytic/PadicPrimeGrowth.lean",
    "CollatzAnalytic/MultiPrimeTransferExclusion.lean",
    "CollatzAnalytic/PadicLaurentMatrixArchimedean.lean",
    "CollatzAnalytic/PadicMultilinearValLower.lean",
    "CollatzAnalytic/PadicBivariateZeroGrid.lean",
    "CollatzAnalytic/PadicTwoLogParamBound.lean",
    "CollatzAnalytic/PadicTwoLogUnconditional.lean",
    "CollatzAnalytic/LorenzBraidKnotRigidity.lean",
    "CollatzAnalytic/TandemRunHeightStep.lean",
    "CollatzAnalytic/TandemRunAsymptoticBound.lean",
    "CollatzAnalytic/TandemRunWitnessCert.lean",
    "CollatzAnalytic/MultiBlockTandemRunFiniteness.lean",
    "CollatzAnalytic/BidirectionalCrtViseCore.lean",
    "CollatzAnalytic/BidirectionalEntropyHeight.lean",
    "CollatzAnalytic/BidirectionalSubwordCollisionVise.lean",
    "CollatzAnalytic/ExcursionSpreadCore.lean",
    "CollatzAnalytic/ExcursionSpreadReturnPinch.lean",
    "CollatzAnalytic/LacunaryRepulsionCore.lean",
    "CollatzAnalytic/LacunaryDichotomyAndPinskerDeficit.lean",
    "CollatzAnalytic/Tier3AFrontierProblem.lean",
    "CollatzAnalytic/CoupledUnitPinchAndShiftIntegrality.lean",
    "CollatzAnalytic/ChristoffelClosedFormModD.lean",
    "CollatzAnalytic/AdjacentSwapChristoffelReduction.lean",
    "CollatzAnalytic/SturmianSwapTwoThreeValuationSieve.lean",
    "CollatzAnalytic/RunTranspositionChristoffelReduction.lean",
    "CollatzAnalytic/AdjacentSwapEffectiveFiniteness.lean",
    "CollatzAnalytic/RunTranspositionEffectiveFiniteness.lean",
    "CollatzAnalytic/LcmBase2848Cert.lean",
    "CollatzAnalytic/TwoLogPadeBeukersSharp.lean",
    "CollatzAnalytic/LocalizedDefectFoundations.lean",
    "CollatzAnalytic/LocalizedChristoffelDefectFiniteness.lean",
    "CollatzAnalytic/DiscrepancyRepetitionPinchAndMultiDefectCycles.lean",
    "CollatzAnalytic/BeattyStripCounting.lean",
    "CollatzAnalytic/StripEntropySpreadThreshold.lean",
    "CollatzAnalytic/Tier3ASharpenedFrontierAndSyracuseLock.lean",
    "CollatzAnalytic/SyracusePolyBoxDiscrepancyLock.lean",
    "CollatzAnalytic/LinearDefectPolyBoxExclusion.lean",
    "CollatzAnalytic/Tier3CNoSkippingValleyLadder.lean",
    "CollatzAnalytic/SharpEntropyCarryAndTilt.lean",
    "CollatzAnalytic/SharpEntropyValleyAndCarryModes.lean",
    "CollatzAnalytic/TwoBucketPairCarryForcing.lean",
    "CollatzAnalytic/SubExponentialSqrtValleySparsity.lean",
    "CollatzAnalytic/SpitzerBallotCore.lean",
    "CollatzAnalytic/SpitzerBallotRenewalAndMeanderBound.lean",
    "CollatzAnalytic/UnboundedValleySurplusAndExpLock.lean",
    "KernelVerification.lean",
)


def assert_disk_parity(lean4_dir: pathlib.Path) -> None:
    disk_targets = set(map(lambda p: p.relative_to(lean4_dir).as_posix(), lean4_dir.rglob("*.lean")))
    listed = set(PAPER_TARGETS)
    assert disk_targets == listed, (
        f"PAPER_TARGETS disk mismatch: extra_on_disk={sorted(disk_targets - listed)}, "
        f"missing_on_disk={sorted(listed - disk_targets)}"
    )


def _topo_sort(targets: tuple[str, ...], deps: dict[str, tuple[str, ...]]) -> tuple[str, ...]:
    def step(ordered: tuple[str, ...]) -> tuple[str, ...]:
        if len(ordered) == len(targets):
            return ordered
        ordered_set = set(ordered)
        ready = tuple(
            filter(
                lambda t: t not in ordered_set and all(map(lambda d: d in ordered_set, deps[t])),
                targets,
            )
        )
        assert ready, f"Cyclic or unresolved dependencies among {set(targets) - ordered_set}"
        return step(ordered + ready)

    return step(())


def _resolve_lean_env(lean4_dir: pathlib.Path) -> tuple[str, str]:
    env_cmd = (
        "bash",
        "-lc",
        f'export PATH="$HOME/.elan/bin:$PATH"; cd "{lean4_dir}" && lake env printenv LEAN_PATH',
    )
    lean_path = subprocess.check_output(env_cmd, text=True).strip()
    which_cmd = (
        "bash",
        "-lc",
        f'export PATH="$HOME/.elan/bin:$PATH"; cd "{lean4_dir}" && lake env which lean',
    )
    which_res = subprocess.run(which_cmd, text=True, capture_output=True)
    fallback_bin = str(pathlib.Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")
    lean_bin = which_res.stdout.strip() if which_res.returncode == 0 and which_res.stdout.strip() else fallback_bin
    return lean_path, lean_bin


def compile_fresh(lean4_dir: pathlib.Path) -> str:
    assert_disk_parity(lean4_dir)
    lib_dir = lean4_dir / ".lake" / "build" / "lib" / "lean"
    tset = set(PAPER_TARGETS)

    def read_deps(target: str) -> tuple[str, tuple[str, ...]]:
        txt = (lean4_dir / target).read_text()
        imps = map(lambda m: m.replace(".", "/") + ".lean", re.findall(r"^import\s+([A-Za-z0-9_.]+)", txt, re.M))
        return (target, tuple(filter(lambda i: i in tset, imps)))

    deps = dict(map(read_deps, PAPER_TARGETS))
    ordered = _topo_sort(PAPER_TARGETS, deps)
    lean_path, lean_bin = _resolve_lean_env(lean4_dir)

    t0 = time.time()

    def compile_one(acc_stdout: str, item: tuple[int, str]) -> str:
        idx, rel = item
        olean = lib_dir / (rel[:-5] + ".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        ts = time.time()
        proc = subprocess.run(
            [lean_bin, str(lean4_dir / rel), "-o", str(olean)],
            cwd=str(lean4_dir),
            env={"PATH": "/usr/bin:/bin", "LEAN_PATH": lean_path},
            text=True,
            capture_output=True,
        )
        assert proc.returncode == 0, f"Lean kernel error on {rel}:\n{proc.stdout}\n{proc.stderr}"
        print(f"[{idx:2d}/{len(ordered)}] KERNEL_OK {rel} ({time.time() - ts:.2f}s)")
        return proc.stdout if rel == "KernelVerification.lean" else acc_stdout

    verif_stdout = reduce(compile_one, enumerate(ordered, 1), "")
    (lean4_dir / "AXIOM_AUDIT_LOG.txt").write_text(verif_stdout)
    print(f"Compiled all {len(ordered)} modules fresh in {time.time() - t0:.2f}s.")
    return verif_stdout


def audit_axiom_log(log_txt: str, expected_count: int = 220) -> None:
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
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--rebuild",
        action="store_true",
        help="Recompile all 91 Lean targets (90 formalisation modules + KernelVerification.lean) from source",
    )
    args = parser.parse_args()

    lean4_dir = pathlib.Path(__file__).resolve().parent.parent / "lean4"
    assert_disk_parity(lean4_dir)
    log_path = lean4_dir / "AXIOM_AUDIT_LOG.txt"
    log_txt = compile_fresh(lean4_dir) if args.rebuild else log_path.read_text()
    audit_axiom_log(log_txt, expected_count=280)


if __name__ == "__main__":
    main()
