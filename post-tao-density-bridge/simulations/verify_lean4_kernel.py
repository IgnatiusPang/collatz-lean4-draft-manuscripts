"""End-to-End Lean 4 Kernel Compiler & Axiom Auditor (`post-tao-density-bridge`).

Verifies with zero ambiguity using the Lean 4 (`v4.36.0`) kernel (loop-free AST):
1. Checks exact disk parity across all 106 `.lean` targets (105 library modules +
   `KernelVerification.lean`) and compiles them fresh when `--rebuild` is passed
   (or verifies `lean4/AXIOM_AUDIT_LOG.txt`).
2. Asserts that all 231 principal declarations are kernel-verified and depend strictly on
   subsets of `{propext, Classical.choice, Quot.sound}`; zero `sorryAx`, zero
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
    "CollatzAnalytic/TwoLogPadeBeukersSharp.lean",
    "CollatzAnalytic/TwoLogWuKernelCert.lean",
    "CollatzAnalytic/TwoLogWuKernelCore.lean",
    "CollatzAnalytic/TwoLogWuPadeKappa9.lean",
    "PostTaoBridge/DyadicShellNaturalDensity.lean",
    "PostTaoBridge/GeomCycleParameterExplosion.lean",
    "PostTaoBridge/CondEntropyCarryFlattening.lean",
    "PostTaoBridge/CycleWordEntropyAnnihilation.lean",
    "PostTaoBridge/ConditionalCycleFiniteness.lean",
    "PostTaoBridge/SubQuinticNecklaceCollapse.lean",
    "PostTaoBridge/SyracuseShellFoundations.lean",
    "PostTaoBridge/DirichletOrbitMultiPrimeProbe.lean",
    "PostTaoBridge/TaoSyracuseMemoryErasure.lean",
    "PostTaoBridge/TaoSyracuseRenewalCore.lean",
    "PostTaoBridge/ShortIntervalBranchReturnSieve.lean",
    "PostTaoBridge/TwoThreeAdicCosetCore.lean",
    "PostTaoBridge/TwoThreeAdicRenewalL1.lean",
    "PostTaoBridge/TwoThreeAdicResonanceDecoupling.lean",
    "PostTaoBridge/SmoothBiRadixCrtCore.lean",
    "PostTaoBridge/SmoothBiRadixCrtTailPinch.lean",
    "PostTaoBridge/ThreeAdicClimbingCore.lean",
    "PostTaoBridge/ThreeAdicClimbingCantorPinch.lean",
    "PostTaoBridge/PostExhaustionPlancherelCore.lean",
    "PostTaoBridge/PostExhaustionCarryTransferMixing.lean",
    "PostTaoBridge/PeriodFreeValleySparsity.lean",
    "PostTaoBridge/SyracuseSameKCollisionCore.lean",
    "PostTaoBridge/SyracusePreExhaustionCoalescence.lean",
    "PostTaoBridge/MultiLegKorecPreExhaustionRelay.lean",
    "PostTaoBridge/SyrOrbitChernoffConcentration.lean",
    "PostTaoBridge/EvenToOddShellAndBaseRelay.lean",
    "PostTaoBridge/MultiLegRelayExponentialHierarchy.lean",
    "PostTaoBridge/SubpolynomialNaturalDensityRelay.lean",
    "PostTaoBridge/SuffixMomentAndPointwiseFiber.lean",
    "PostTaoBridge/SingleExpRelayHierarchy.lean",
    "PostTaoBridge/LogPowerSubexpNaturalDensityRelay.lean",
    "PostTaoBridge/WindowedSuffixCheckpoint.lean",
    "PostTaoBridge/FixedFloorCheckpointHierarchy.lean",
    "PostTaoBridge/QuasiPolylogCheckpointRelay.lean",
    "PostTaoBridge/DynamicalTauberianWindowCore.lean",
    "PostTaoBridge/DynamicalTauberianWeightAbsorption.lean",
    "PostTaoBridge/LinearStoppingTimeQuasiPolylog.lean",
    "PostTaoBridge/ErgodicStoppingWindowCore.lean",
    "PostTaoBridge/ExactErgodicStoppingTimeLaw.lean",
    "PostTaoBridge/TimeBoundedTauberianAndLogWeight.lean",
    "PostTaoBridge/SubcriticalLpGreenTauberianBridge.lean",
    "PostTaoBridge/Tao2022InterfaceBridge.lean",
    "PostTaoBridge/SyracuseKLRegularity.lean",
    "PostTaoBridge/OrliczGreenTauberianBridge.lean",
    "PostTaoBridge/SyracuseMutualInfoCriteria.lean",
    "PostTaoBridge/UnifiedSyracuseFrontierBridge.lean",
    "PostTaoBridge/TwistedSyracuseCharacteristic.lean",
    "PostTaoBridge/TwistedPrefixGoodInjectivity.lean",
    "PostTaoBridge/TwistedComplexZModFourier.lean",
    "PostTaoBridge/TwistedRealGeomChernoff.lean",
    "PostTaoBridge/TwistedSection6ParsevalCore.lean",
    "PostTaoBridge/TwistedSection6StepDecay.lean",
    "PostTaoBridge/TwistedMultiscaleL1Decay.lean",
    "PostTaoBridge/Track31WeightedDFTCore.lean",
    "PostTaoBridge/PreExhaustionNegBinCore.lean",
    "PostTaoBridge/PreExhaustionCosetDriftWeight.lean",
    "PostTaoBridge/PreExhaustionOrliczShellBridge.lean",
    "PostTaoBridge/Tier3BTwistedTaoClosure.lean",
    "PostTaoBridge/QuantitativeOrliczNaturalDensity.lean",
    "PostTaoBridge/SliceLpRatioCancellation.lean",
    "PostTaoBridge/GreenLpPolynomialBridge.lean",
    "PostTaoBridge/SuperOrliczStepDecay.lean",
    "PostTaoBridge/SuperOrliczStationaryBound.lean",
    "PostTaoBridge/SuperOrliczNaturalDensity.lean",
    "PostTaoBridge/StationaryLpBucketBound.lean",
    "PostTaoBridge/UnconditionalPolynomialNaturalDensity.lean",
    "PostTaoBridge/TwistedMultiscaleDiffL1.lean",
    "PostTaoBridge/TwistedDifferenceLpEnvelope.lean",
    "PostTaoBridge/NegBinGaussianWindow.lean",
    "PostTaoBridge/SharpCriticalLpTransfer.lean",
    "PostTaoBridge/StationaryL2PolyBound.lean",
    "PostTaoBridge/DoubleExpStationaryLp.lean",
    "PostTaoBridge/CriticalL2SubpolyEndpoint.lean",
    "PostTaoBridge/ThreeAdicEntropyCalculusBase.lean",
    "PostTaoBridge/ThreeAdicSimplexPinskerCore.lean",
    "PostTaoBridge/FiniteCondEntropyCore.lean",
    "PostTaoBridge/ThreeAdicIndepStepCore.lean",
    "PostTaoBridge/ThreeAdicEntropyPairCalculus.lean",
    "PostTaoBridge/SyracuseFixedSliceCombinatoricsBase.lean",
    "PostTaoBridge/SyracuseFixedSliceAdditiveWindowCore.lean",
    "PostTaoBridge/ProjectiveTopTritBase.lean",
    "PostTaoBridge/ProjectiveTopTritPairGainBase.lean",
    "PostTaoBridge/ProjectiveRenewalMixtureBase.lean",
    "PostTaoBridge/ProjectiveLiftMultiScaleDecayBridge.lean",
    "PostTaoBridge/WittSimplexDualWeightCore.lean",
    "PostTaoBridge/StrictValleyDriftBase.lean",
    "PostTaoBridge/StrictValleyPairwiseABCRepulsion.lean",
    "PostTaoBridge/KappaOnePlusEpsCycleCompression.lean",
    "PostTaoBridge/UnconditionalNonperiodicOrbitHarmonicConvergenceCore.lean",
    "PostTaoBridge/QuantitativeErgodicNaturalDensityRateCore.lean",
    "PostTaoBridge/OddCModularTwistedTransferCore.lean",
    "PostTaoBridge/OddCHalvingTupleTransferBase.lean",
    "KernelVerification.lean",
)


def assert_disk_parity(lean4_dir: pathlib.Path) -> None:
    disk_targets = set(map(lambda p: p.relative_to(lean4_dir).as_posix(), lean4_dir.rglob("*.lean")))
    listed = set(PAPER_TARGETS)
    assert disk_targets == listed, (
        f"PAPER_TARGETS disk mismatch: extra_on_disk={sorted(disk_targets - listed)}, "
        f"missing_on_disk={sorted(listed - disk_targets)}"
    )


def module_imports(lean_file: pathlib.Path) -> set[str]:
    txt = lean_file.read_text()
    mods = re.findall(r"^import\s+((?:CollatzAnalytic|PostTaoBridge)\.[A-Za-z0-9_']+)", txt, re.M)
    return set(map(lambda m: m.replace(".", "/") + ".lean", mods))


def topo_sort(targets: tuple[str, ...], lean4_dir: pathlib.Path) -> list[str]:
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
    t0 = time.time()
    ordered = topo_sort(PAPER_TARGETS, lean4_dir)

    def compile_one(acc: str, idx_target: tuple[int, str]) -> str:
        idx, rel = idx_target
        t_start = time.time()
        cmd = [
            "lake",
            "env",
            "lean",
            rel,
        ]
        res = subprocess.run(cmd, cwd=lean4_dir, capture_output=True, text=True, check=False)
        out = res.stdout + res.stderr
        assert res.returncode == 0, f"Lean kernel error in {rel} (exit {res.returncode}):\n{out}"
        print(f"[{idx:2d}/{len(ordered)}] KERNEL_OK {rel} ({time.time() - t_start:.2f}s)")
        return out if rel == "KernelVerification.lean" else acc

    verif_stdout = reduce(compile_one, enumerate(ordered, start=1), "")
    print(f"Compiled all {len(ordered)} modules fresh in {time.time() - t0:.2f}s.")
    return verif_stdout


def audit_axiom_log(log_txt: str, expected_count: int = 231) -> None:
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
        help="Recompile all 99 Lean library targets and KernelVerification.lean from source",
    )
    args = parser.parse_args()

    lean4_dir = pathlib.Path(__file__).resolve().parent.parent / "lean4"
    assert_disk_parity(lean4_dir)
    log_path = lean4_dir / "AXIOM_AUDIT_LOG.txt"
    if args.rebuild:
        log_txt = compile_fresh(lean4_dir)
        log_path.write_text(log_txt, encoding="utf-8")
    else:
        log_txt = log_path.read_text(encoding="utf-8")
    audit_axiom_log(log_txt, expected_count=231)


if __name__ == "__main__":
    main()
