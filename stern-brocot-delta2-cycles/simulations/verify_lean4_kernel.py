"""End-to-End Lean 4 Kernel Compiler & Axiom Auditor (`verify_lean4_kernel.py`).

Verifies with zero ambiguity using the Lean 4 (`v4.36.0`) kernel:
1. Compiles all manuscript `.lean` modules and `ManuscriptVerification.lean` fresh from
   `.lean` source (when `--rebuild` is passed, or verifies `lean4/AXIOM_AUDIT_LOG.txt`).
2. Parses every `'decl' depends on axioms: [...]` / `'decl' does not depend on any axioms`
   entry emitted by `#print axioms` in `ManuscriptVerification.lean`.
3. Asserts that ALL 118 manuscript declarations are kernel-verified and depend strictly on
   subsets of `{propext, Classical.choice, Quot.sound}` — zero `sorryAx`, zero
   `Lean.ofReduceBool` (`native_decide`), and zero unverified axioms.
"""
import argparse
import pathlib
import re
import subprocess
import time

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

PAPER_TARGETS = [
    "CollatzAnalytic/LcmBase291Cert.lean",
    "CollatzAnalytic/LcmBound.lean",
    "CollatzAnalytic/LcmBoundChebyshev.lean",
    "CollatzAnalytic/LcmBoundSharp.lean",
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
    "CollatzAnalytic/MyhillPythagoreanSpread.lean",
    "CollatzAnalytic/PolynomialSpreadBroxMyhill.lean",
    "CollatzAnalytic/MyhillDeltaTwoStructure.lean",
    "CollatzAnalytic/UniformSpreadCycleExclusion.lean",
    "CollatzAnalytic/LowSelfShiftSwapExclusion.lean",
    "CollatzAnalytic/StammeringSubwordCycles.lean",
    "CollatzAnalytic/SynchronousBlockSubshiftClosure.lean",
    "CollatzAnalytic/MultiBlockSynchronousClosure.lean",
    "CollatzAnalytic/QuasiSturmianDeltaTwoStammer.lean",
    "CollatzAnalytic/AsyncSmoothDetFloor.lean",
    "CollatzAnalytic/DeltaTwoPhaseTransition.lean",
    "CollatzSynthesis/AsyncSmoothDetEvaderBarrier.lean",
    "CollatzSynthesis/CFTowerRenormBarrier.lean",
    "CollatzAnalytic/DiophantineCycleBounds.lean",
    "CollatzAnalytic/CircularTwoBalancedStructure.lean",
    "CollatzAnalytic/AffineSternBrocotCocycle.lean",
    "CollatzAnalytic/ParameterizedDiophantineTower.lean",
    "CollatzAnalytic/AffineCycleSharpness.lean",
    "CollatzAnalytic/SubshiftFreeSubwordVise.lean",
    "ManuscriptVerification.lean",
]


def compile_fresh(lean4_dir: pathlib.Path) -> str:
    lib_dir = lean4_dir / ".lake" / "build" / "lib" / "lean"
    tset = set(PAPER_TARGETS)
    deps = {}
    for t in PAPER_TARGETS:
        txt = (lean4_dir / t).read_text()
        imps = [m.replace(".", "/") + ".lean" for m in re.findall(r"^import\s+([A-Za-z0-9_.]+)", txt, re.M)]
        deps[t] = [i for i in imps if i in tset]

    ordered: list[str] = []
    while len(ordered) < len(PAPER_TARGETS):
        for t in PAPER_TARGETS:
            if t not in ordered and all(d in ordered for d in deps[t]):
                ordered.append(t)

    env_cmd = ["bash", "-lc", f'export PATH="$HOME/.elan/bin:$PATH"; cd "{lean4_dir}" && lake env printenv LEAN_PATH']
    lean_path = subprocess.check_output(env_cmd, text=True).strip()
    lean_bin = str(pathlib.Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")

    t0 = time.time()
    verif_stdout = ""
    for idx, rel in enumerate(ordered, 1):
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
        if rel == "ManuscriptVerification.lean":
            verif_stdout = proc.stdout

    (lean4_dir / "AXIOM_AUDIT_LOG.txt").write_text(verif_stdout)
    print(f"Compiled all {len(ordered)} modules fresh in {time.time() - t0:.2f}s.")
    return verif_stdout


def audit_axiom_log(log_txt: str, expected_count: int = 118) -> None:
    assert "sorryAx" not in log_txt, "CRITICAL: sorryAx detected in kernel axiom log!"
    assert "ofReduceBool" not in log_txt, "CRITICAL: Lean.ofReduceBool detected in kernel axiom log!"

    no_ax = re.findall(r"^'([^']+)' does not depend on any axioms$", log_txt, re.M)
    dep_ax = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]", log_txt, re.M | re.S)

    audited: dict[str, list[str]] = {name: [] for name in no_ax}
    for name, raw_list in dep_ax:
        axioms = [a.strip() for a in raw_list.split(",") if a.strip()]
        bad = set(axioms) - ALLOWED_AXIOMS
        assert not bad, f"Disallowed axiom(s) {bad} on `{name}`"
        audited[name] = axioms

    assert len(audited) == expected_count, (
        f"Expected {expected_count} audited declarations, found {len(audited)}"
    )
    print(
        f"LEAN4_KERNEL_AXIOM_AUDIT_PASSED: {len(audited)}/{expected_count} manuscript declarations "
        f"verified; max axiom footprint = {sorted(ALLOWED_AXIOMS)}; zero sorryAx, zero ofReduceBool."
    )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--rebuild", action="store_true", help="Recompile all 34 paper targets from source")
    args = parser.parse_args()

    lean4_dir = pathlib.Path(__file__).resolve().parent.parent / "lean4"
    log_path = lean4_dir / "AXIOM_AUDIT_LOG.txt"
    log_txt = compile_fresh(lean4_dir) if args.rebuild else log_path.read_text()
    audit_axiom_log(log_txt, expected_count=118)


if __name__ == "__main__":
    main()
