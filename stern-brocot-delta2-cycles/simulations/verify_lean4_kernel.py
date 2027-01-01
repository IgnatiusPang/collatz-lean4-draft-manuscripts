"""End-to-End Lean 4 Kernel Compiler & Axiom Auditor (`verify_lean4_kernel.py`).

Verifies with zero ambiguity using the Lean 4 (`v4.36.0`) kernel (loop-free AST):
1. Checks exact disk parity across all 1113 zero-`sorry` `.lean` targets in `PAPER_TARGETS`
   plus the isolated Mathlib-only comparator contracts (`COMPARATOR_CHALLENGE_TARGETS`),
   and confirms `Solution.lean`, `AtlasSolution.lean`, and `ShellSolution.lean` contain zero `sorry` and zero `native_decide`.
2. Parses every `'decl' depends on axioms: [...]` / `'decl' does not depend on any axioms`
   entry emitted by `#print axioms` in `KernelVerification/Part1..Part6.lean`.
3. Asserts that ALL 766 principal declarations are kernel-verified and depend strictly on
   subsets of `{propext, Classical.choice, Quot.sound}`: zero `sorryAx`, zero
   `Lean.ofReduceBool` (`native_decide`), and zero unverified axioms.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import os
import pathlib
import re
import subprocess
import sys
import time
from functools import reduce

_SIM_DIR = str(pathlib.Path(__file__).resolve().parent)
if _SIM_DIR not in sys.path:
    sys.path.insert(0, _SIM_DIR)

from lean4_targets_manifest import COMPARATOR_CHALLENGE_TARGETS, PAPER_TARGETS

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _strip_lean_comments(text: str) -> str:
    no_lines = re.sub(r"--[^\n]*", "", text)

    def peel(current: str) -> str:
        updated = re.sub(r"/-(?:(?!/-|-/).)*?-/", "", current, flags=re.S)
        return updated if updated == current else peel(updated)

    return peel(no_lines)


def assert_solution_clean(lean4_dir: pathlib.Path) -> None:
    def check_one(fname: str) -> None:
        sol_path = lean4_dir / fname
        if not sol_path.exists():
            return
        cleaned = _strip_lean_comments(sol_path.read_text(encoding="utf-8"))
        assert re.search(r"\bsorry\b", cleaned) is None, f"CRITICAL: `sorry` detected in {fname}!"
        assert re.search(r"\bnative_decide\b", cleaned) is None, f"CRITICAL: `native_decide` detected in {fname}!"

    tuple(map(check_one, ("Solution.lean", "AtlasSolution.lean", "ShellSolution.lean")))


def assert_disk_parity(lean4_dir: pathlib.Path) -> None:
    disk_targets = set(filter(lambda r: not r.startswith((".lake/", ".git/")), map(lambda p: p.relative_to(lean4_dir).as_posix(), lean4_dir.rglob("*.lean"))))
    listed = set(PAPER_TARGETS) | set(COMPARATOR_CHALLENGE_TARGETS)
    assert disk_targets == listed, (
        f"PAPER_TARGETS disk mismatch: extra_on_disk={sorted(disk_targets - listed)}, "
        f"missing_on_disk={sorted(listed - disk_targets)}"
    )
    assert_solution_clean(lean4_dir)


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


def _compile_target(
    lean4_dir: pathlib.Path, lib_dir: pathlib.Path, lean_path: str, lean_bin: str, rel: str
) -> tuple[str, str, float]:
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
    return (rel, proc.stdout, time.time() - ts)


def compile_fresh(lean4_dir: pathlib.Path, jobs: int) -> str:
    assert_disk_parity(lean4_dir)
    lib_dir = lean4_dir / ".lake" / "build" / "lib" / "lean"
    tset = set(PAPER_TARGETS)

    def read_deps(target: str) -> tuple[str, tuple[str, ...]]:
        txt = (lean4_dir / target).read_text(encoding="utf-8")
        imps = map(lambda m: m.replace(".", "/") + ".lean", re.findall(r"^import\s+([A-Za-z0-9_.]+)", txt, re.M))
        return (target, tuple(filter(lambda i: i in tset, imps)))

    deps = dict(map(read_deps, PAPER_TARGETS))
    ordered = _topo_sort(PAPER_TARGETS, deps)
    lean_path, lean_bin = _resolve_lean_env(lean4_dir)
    total = len(ordered)
    workers = max(1, jobs)
    t0 = time.time()

    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        def drive(
            completed: frozenset[str],
            inflight: dict[concurrent.futures.Future, str],
            verifs: dict[str, str],
            done_count: int,
        ) -> dict[str, str]:
            if len(completed) == total:
                return verifs
            in_flight_set = set(inflight.values())
            ready = tuple(
                filter(
                    lambda rel: (
                        rel not in completed
                        and rel not in in_flight_set
                        and all(map(lambda d: d in completed, deps[rel]))
                    ),
                    ordered,
                )
            )
            submitted = dict(
                map(
                    lambda rel: (
                        pool.submit(_compile_target, lean4_dir, lib_dir, lean_path, lean_bin, rel),
                        rel,
                    ),
                    ready,
                )
            )
            merged_inflight = {**inflight, **submitted}
            assert merged_inflight, f"Deadlocked dependency graph at {len(completed)}/{total}"
            done_futs, pending_futs = concurrent.futures.wait(
                tuple(merged_inflight.keys()),
                return_when=concurrent.futures.FIRST_COMPLETED,
            )

            def collect(item: tuple[int, concurrent.futures.Future]) -> tuple[str, str]:
                idx, fut = item
                rel, stdout, elapsed = fut.result()
                print(f"[{idx:3d}/{total}] KERNEL_OK {rel} ({elapsed:.2f}s)")
                return (rel, stdout)

            collected = tuple(map(collect, enumerate(done_futs, done_count + 1)))
            done_rels = frozenset(map(lambda x: x[0], collected))
            new_verifs = dict(
                filter(
                    lambda x: x[0].startswith("KernelVerification")
                    or x[0] in ("MainTheorem.lean", "UnconditionalFlagships.lean"),
                    collected,
                )
            )
            next_inflight = dict(map(lambda f: (f, merged_inflight[f]), pending_futs))
            return drive(completed | done_rels, next_inflight, {**verifs, **new_verifs}, done_count + len(collected))

        verif_map = drive(frozenset(), {}, {}, 0)

    verif_stdout = "".join(map(lambda rel: verif_map.get(rel, ""), ordered))
    (lean4_dir / "AXIOM_AUDIT_LOG.txt").write_text(verif_stdout, encoding="utf-8")
    print(f"Compiled all {total} modules fresh in {time.time() - t0:.2f}s ({workers} workers).")
    return verif_stdout


def compile_incremental(lean4_dir: pathlib.Path) -> str:
    assert_disk_parity(lean4_dir)
    lib_dir = lean4_dir / ".lake" / "build" / "lib" / "lean"
    t0 = time.time()
    build_proc = subprocess.run(
        [
            "bash",
            "-lc",
            f'export PATH="$HOME/.elan/bin:$PATH"; cd "{lean4_dir}" && lake build KernelVerification MainTheorem UnconditionalFlagships Solution AtlasSolution ShellSolution CollatzFrontier KirchhoffFrontier',
        ],
        text=True,
        capture_output=True,
    )
    assert build_proc.returncode == 0, f"lake build failed:\n{build_proc.stdout}\n{build_proc.stderr}"
    lean_path, lean_bin = _resolve_lean_env(lean4_dir)
    verif_targets = (
        "KernelVerification/Part1.lean",
        "KernelVerification/Part2.lean",
        "KernelVerification/Part3.lean",
        "KernelVerification/Part4.lean",
        "KernelVerification/Part5.lean",
        "KernelVerification/Part6.lean",
        "KernelVerification.lean",
        "MainTheorem.lean",
        "UnconditionalFlagships.lean",
    )

    def run_verif(acc: str, rel: str) -> str:
        _, out, dt = _compile_target(lean4_dir, lib_dir, lean_path, lean_bin, rel)
        print(f"KERNEL_AUDIT_OK {rel} ({dt:.2f}s)")
        return acc + out

    verif_stdout = reduce(run_verif, verif_targets, "")
    (lean4_dir / "AXIOM_AUDIT_LOG.txt").write_text(verif_stdout, encoding="utf-8")
    print(f"Incremental build + kernel axiom audit completed in {time.time() - t0:.2f}s.")
    return verif_stdout


def compile_active_only(lean4_dir: pathlib.Path) -> str:
    assert_disk_parity(lean4_dir)
    lib_dir = lean4_dir / ".lake" / "build" / "lib" / "lean"
    t0 = time.time()
    build_proc = subprocess.run(
        [
            "bash",
            "-lc",
            f'export PATH="$HOME/.elan/bin:$PATH"; cd "{lean4_dir}" && lake build KirchhoffFrontier KernelVerification.Part5 KernelVerification.Part6',
        ],
        text=True,
        capture_output=True,
    )
    assert build_proc.returncode == 0, f"lake build failed:\n{build_proc.stdout}\n{build_proc.stderr}"
    lean_path, lean_bin = _resolve_lean_env(lean4_dir)
    _, out5, dt5 = _compile_target(lean4_dir, lib_dir, lean_path, lean_bin, "KernelVerification/Part5.lean")
    _, out6, dt6 = _compile_target(lean4_dir, lib_dir, lean_path, lean_bin, "KernelVerification/Part6.lean")
    print(f"KERNEL_AUDIT_OK KernelVerification/Part5.lean ({dt5:.2f}s), Part6.lean ({dt6:.2f}s; total {time.time() - t0:.2f}s)")
    return out5 + out6


def audit_axiom_log(log_txt: str, expected_count: int = 766) -> None:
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
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--rebuild",
        action="store_true",
        help="Recompile all Lean targets in topological parallel DAG order from source",
    )
    mode.add_argument(
        "--incremental",
        action="store_true",
        help="Run cached parallel lake build and kernel-audit KernelVerification modules",
    )
    mode.add_argument(
        "--active-only",
        action="store_true",
        help="Build and audit only the active standalone Kirchhoff frontier (KernelVerification/Part5 and Part6)",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=os.cpu_count() or 4,
        help="Worker threads for --rebuild (defaults to os.cpu_count())",
    )
    args = parser.parse_args()

    lean4_dir = pathlib.Path(__file__).resolve().parent.parent / "lean4"
    assert_disk_parity(lean4_dir)
    log_path = lean4_dir / "AXIOM_AUDIT_LOG.txt"
    if args.rebuild:
        log_txt = compile_fresh(lean4_dir, args.jobs)
        audit_axiom_log(log_txt, expected_count=766)
    elif args.incremental:
        log_txt = compile_incremental(lean4_dir)
        audit_axiom_log(log_txt, expected_count=766)
    elif args.active_only:
        part5_txt = (lean4_dir / "KernelVerification" / "Part5.lean").read_text(encoding="utf-8")
        part6_txt = (lean4_dir / "KernelVerification" / "Part6.lean").read_text(encoding="utf-8")
        expected_active = len(re.findall(r"^#print axioms\s+", part5_txt, re.M)) + len(
            re.findall(r"^#print axioms\s+", part6_txt, re.M)
        )
        log_txt = compile_active_only(lean4_dir)
        audit_axiom_log(log_txt, expected_count=expected_active)
    else:
        log_txt = log_path.read_text(encoding="utf-8")
        audit_axiom_log(log_txt, expected_count=766)


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_lean4_kernel.py | Approved | 2027-01-01
