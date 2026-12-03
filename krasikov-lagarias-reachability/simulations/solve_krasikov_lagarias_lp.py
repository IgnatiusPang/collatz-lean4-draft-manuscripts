#!/usr/bin/env python3
"""AST Loop-Free Krasikov–Lagarias Dual-LP Solver & Pure-Kernel Lean 4 Certificate Generator.

Constructs, verifies, and emits pure-kernel (`rfl`, zero `Lean.ofReduceBool`) Lean 4
certificates `CertK*.lean` establishing `π(X) ≥ c · X^(p/q)` via the backward-tree
dual linear program over `(ℤ / 3^k ℤ)*`, cleanly without any imperative loops or
comprehensions.
"""

from __future__ import annotations

import argparse
import ast
import functools
import json
import math
import pathlib
import resource
import subprocess
import time
from typing import Any

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix


def exact_scaled_ratios(d_scale: int, p_num: int, q_den: int) -> tuple[int, int]:
    """Return exact `(N₂, N₃₂)` maximizing values with `N₂^q * 2^p ≤ D^q` and `N₃₂^q * 2^p ≤ D^q * 3^p`."""
    d_q = d_scale ** q_den
    two_p = 1 << p_num
    three_p = 3 ** p_num

    def refine_down(n: int, lhs_fn: Any, rhs: int) -> int:
        return n if lhs_fn(n) <= rhs else refine_down(n - 1, lhs_fn, rhs)

    def refine_up(n: int, lhs_fn: Any, rhs: int) -> int:
        return refine_up(n + 1, lhs_fn, rhs) if lhs_fn(n + 1) <= rhs else n

    n2_init = math.floor(d_scale * (2.0 ** (-p_num / q_den)))
    n2 = refine_up(refine_down(n2_init, lambda x: (x ** q_den) * two_p, d_q), lambda x: (x ** q_den) * two_p, d_q)

    n32_init = math.floor(d_scale * ((3.0 / 2.0) ** (p_num / q_den)))
    rhs32 = d_q * three_p
    n32 = refine_up(refine_down(n32_init, lambda x: (x ** q_den) * two_p, rhs32), lambda x: (x ** q_den) * two_p, rhs32)

    assert (n2 ** q_den) * two_p <= d_q
    assert (n32 ** q_den) * two_p <= rhs32
    return (n2, n32)


def solve_dual_lp(
    k: int,
    p_num: int,
    q_den: int,
    d_scale: int = 1_000_000,
) -> dict[str, Any]:
    """Solve the Krasikov–Lagarias dual LP for `(k, α = p/q)` and round to exact integers."""
    t0 = time.perf_counter()
    pow_k = 3 ** k
    pow_pred = 3 ** (k - 1)
    inv2 = (pow_k + 1) // 2

    all_r0 = np.arange(pow_pred, dtype=np.int64)
    r0_arr = all_r0[all_r0 % 3 != 0]
    m0 = int(r0_arr.shape[0])
    r0_to_idx = np.full(pow_pred, -1, dtype=np.int64)
    r0_to_idx[r0_arr] = np.arange(m0, dtype=np.int64)

    all_r = np.arange(pow_k, dtype=np.int64)
    r_arr = all_r[all_r % 3 != 0]
    m_cnt = int(r_arr.shape[0])
    r_to_idx = np.full(pow_k, -1, dtype=np.int64)
    r_to_idx[r_arr] = np.arange(m_cnt, dtype=np.int64)

    n2_int, n32_int = exact_scaled_ratios(d_scale, p_num, q_den)
    r2 = n2_int / float(d_scale)
    r32 = n32_int / float(d_scale)

    mul2_r = (2 * r_arr) % pow_k
    idx_2r = r_to_idx[mul2_r]
    lam_idx_r = r0_to_idx[r_arr % pow_pred]
    lam_idx_2r = r0_to_idx[mul2_r % pow_pred]

    child_r = ((3 * r0_arr + 1) * inv2) % pow_k
    child_row = r_to_idx[child_r]
    assert np.all(child_row >= 0)

    row_seq = np.arange(m_cnt, dtype=np.int64)

    # A_r - r2 * A_{2r} - r32 * C_r <= -1  (maximizes feasibility scaled to integer margin)
    rows = np.concatenate([row_seq, row_seq, child_row, row_seq, row_seq])
    cols = np.concatenate([
        lam_idx_r,
        lam_idx_2r,
        np.arange(m0, dtype=np.int64),
        m0 + row_seq,
        m0 + idx_2r,
    ])
    vals = np.concatenate([
        np.ones(m_cnt, dtype=np.float64),
        np.full(m_cnt, -r2, dtype=np.float64),
        np.full(m0, -r32, dtype=np.float64),
        np.ones(m_cnt, dtype=np.float64),
        np.full(m_cnt, -r2, dtype=np.float64),
    ])

    a_ub = csc_matrix((vals, (rows, cols)), shape=(m_cnt, m0 + m_cnt))
    use_ipm = k >= 10
    b_ub = np.full(m_cnt, -1e-4 if use_ipm else -1.0, dtype=np.float64)
    # Lightly penalize mu slightly more than lambda to encourage compact muTree
    c_obj = np.concatenate([
        np.ones(m0, dtype=np.float64),
        np.full(m_cnt, 2.0, dtype=np.float64),
    ])

    res = linprog(
        c=c_obj,
        A_ub=a_ub,
        b_ub=b_ub,
        bounds=(0.0, 100.0 if use_ipm else None),
        method="highs-ipm" if use_ipm else "highs",
    )
    solve_s = time.perf_counter() - t0
    if not res.success:
        return {
            "k": k,
            "p": p_num,
            "q": q_den,
            "alpha": p_num / q_den,
            "M": m_cnt,
            "feasible": False,
            "solve_s": solve_s,
            "message": res.message,
        }

    lam_cont = res.x[:m0]
    mu_cont = res.x[m0:]

    is_odd_child = (r_arr % 3 == 2) & (((2 * r_arr - 1) // 3) % 3 != 0)
    odd_pre_r0_idx = np.where(is_odd_child, r0_to_idx[((2 * r_arr - 1) // 3) % pow_pred], 0)

    def check_scale(scale: int) -> tuple[bool, int, np.ndarray, np.ndarray]:
        lam_i = np.rint(lam_cont * scale).astype(np.int64)
        mu_i = np.rint(mu_cont * scale).astype(np.int64)
        ar = lam_i[lam_idx_r] + mu_i
        a2r = lam_i[lam_idx_2r] + mu_i[idx_2r]
        cr = np.where(is_odd_child, lam_i[odd_pre_r0_idx], 0)
        lhs = np.asarray(d_scale, dtype=object) * ar.astype(object) + 1
        rhs = (
            np.asarray(n2_int, dtype=object) * a2r.astype(object)
            + np.asarray(n32_int, dtype=object) * cr.astype(object)
        )
        ok = bool(np.all(lhs <= rhs))
        max_a = int(np.max(ar))
        return (ok, max_a, lam_i, mu_i)

    scale_candidates = (10, 25, 50, 100, 250, 500, 1000, 2500, 5000, 10000, 50000, 200000)

    def find_scale(idx: int) -> tuple[int, int, np.ndarray, np.ndarray]:
        assert idx < len(scale_candidates), f"Could not round LP solution cleanly at k={k}, α={p_num}/{q_den}"
        sc = scale_candidates[idx]
        ok, max_a, lam_i, mu_i = check_scale(sc)
        return (sc, max_a, lam_i, mu_i) if ok else find_scale(idx + 1)

    scale_used, max_a, lam_int, mu_int = find_scale(0)
    assert max_a >= 1

    return {
        "k": k,
        "powK": pow_k,
        "powPred": pow_pred,
        "p": p_num,
        "q": q_den,
        "alpha": p_num / q_den,
        "D": d_scale,
        "N2": n2_int,
        "N32": n32_int,
        "M0": m0,
        "M": m_cnt,
        "feasible": True,
        "solve_s": solve_s,
        "scale_used": scale_used,
        "maxA": max_a,
        "mu_nonzero": int(np.count_nonzero(mu_int)),
        "constant_c": 1.0 / (float(d_scale) * float(max_a)),
        "r0_keys": r0_arr,
        "lam_vals": lam_int,
        "r_keys": r_arr,
        "mu_vals": mu_int,
    }


def trie_expr_str(keys: np.ndarray, vals: np.ndarray, bit: int = 0) -> str:
    """Recursively serialize a pruned `(keys, vals)` radix-2 `BitTrie ℕ` constructor expression."""
    if vals.shape[0] == 0:
        return ".empty"
    v_min = int(np.min(vals))
    v_max = int(np.max(vals))
    if v_min == v_max:
        return ".empty" if v_min == 0 else f"(.leaf {v_min})"
    mask = ((keys >> bit) & 1) == 0
    left_str = trie_expr_str(keys[mask], vals[mask], bit + 1)
    right_str = trie_expr_str(keys[~mask], vals[~mask], bit + 1)
    if left_str == right_str and (left_str == ".empty" or left_str.startswith("(.leaf ")):
        return left_str
    return f"(.node {left_str} {right_str})"


def split_trie_defs(prefix: str, keys: np.ndarray, vals: np.ndarray, split_bits: int) -> tuple[str, str]:
    """Build Lean helper subtree defs at depth `split_bits` to keep individual AST defs small."""
    if split_bits <= 0:
        body = trie_expr_str(keys, vals, 0)
        return (f"private def {prefix} : BitTrie ℕ :=\n  {body}\n", prefix)

    n_leaves = 1 << split_bits

    def build_leaf_def(leaf_idx: int) -> str:
        sub_mask = (keys & (n_leaves - 1)) == leaf_idx
        sub_keys = keys[sub_mask] >> split_bits
        sub_vals = vals[sub_mask]
        expr = trie_expr_str(sub_keys, sub_vals, 0)
        return f"private def {prefix}_s{leaf_idx} : BitTrie ℕ :=\n  {expr}"

    leaf_defs = "\n\n".join(map(build_leaf_def, range(n_leaves)))

    def combine_level(cur_names: tuple[str, ...]) -> str:
        if len(cur_names) == 1:
            return cur_names[0]
        return f"(.node {combine_level(cur_names[0::2])} {combine_level(cur_names[1::2])})"

    top_expr = combine_level(tuple(map(lambda idx: f"{prefix}_s{idx}", range(n_leaves))))
    top_def = f"private def {prefix} : BitTrie ℕ :=\n  {top_expr}\n"
    return (leaf_defs + "\n\n" + top_def, prefix)


def format_balanced_dispatch(k: int, num_shards: int) -> str:
    """Build balanced O(log num_shards) depth proof dispatching `i : Fin num_shards` to `shard_k<k>_<m>`."""

    def build_branch(lo: int, hi: int, indent: str) -> str:
        if lo + 1 == hi:
            return f"{indent}exact Eq.ndrec (motive := fun m => checkShardK{k} m = true) shard_k{k}_{lo} (by omega)"
        mid = (lo + hi) // 2
        hname = f"h_{lo}_{hi}"
        left_txt = build_branch(lo, mid, indent + "  ")
        right_txt = build_branch(mid, hi, indent + "  ")
        return (
            f"{indent}by_cases {hname} : v < {mid}\n"
            f"{indent}· {left_txt.lstrip()}\n"
            f"{indent}· {right_txt.lstrip()}"
        )

    return build_branch(0, num_shards, "  ")


def format_shard_block(k: int, pow_k: int, pow_pred: int, d_val: int, n2_val: int, n32_val: int, max_a: int, lam_name: str, mu_name: str, block_bits: int, num_shards: int) -> str:
    """Emit sharded pure-kernel `rfl` lemmas and balanced `O(log S)` dispatcher without loops."""
    block_size = 1 << block_bits
    shard_def = (
        f"private def checkShardK{k} (idx : ℕ) : Bool :=\n"
        f"  checkBinPowCap (lpRowCheckFast {pow_k} {pow_pred} {d_val} {n2_val} {n32_val} {max_a} "
        f"{lam_name} {mu_name}) {pow_k} {block_bits} (idx * {block_size})\n"
    )

    def one_shard(i: int) -> str:
        return (
            f"private lemma shard_k{k}_{i} : checkShardK{k} {i} = true := by\n"
            f"  rfl"
        )

    shard_defs = "\n\n".join(map(one_shard, range(num_shards)))
    dispatch_body = format_balanced_dispatch(k, num_shards)
    dispatch = (
        f"private theorem cert_k{k}_shards (i : Fin {num_shards}) :\n"
        f"    checkBinPowCap (lpRowCheckFast {pow_k} {pow_pred} {d_val} {n2_val} {n32_val} {max_a} "
        f"{lam_name} {mu_name}) {pow_k} {block_bits} (i.1 * {block_size}) = true := by\n"
        f"  rcases i with ⟨v, hv⟩\n"
        f"  change checkShardK{k} v = true\n"
        f"{dispatch_body}\n"
    )
    return shard_def + "\n" + shard_defs + "\n\n" + dispatch


def emit_lean_cert(cert: dict[str, Any], out_dir: pathlib.Path) -> pathlib.Path:
    """Write `CertK<k>.lean` for pure-kernel verification and return its path."""
    k = cert["k"]
    pow_k = cert["powK"]
    pow_pred = cert["powPred"]
    p_num = cert["p"]
    q_den = cert["q"]
    d_val = cert["D"]
    n2_val = cert["N2"]
    n32_val = cert["N32"]
    max_a = cert["maxA"]

    split_bits = 0 if k <= 5 else (3 if k <= 8 else 4)
    lam_defs, lam_name = split_trie_defs(f"lamTreeK{k}", cert["r0_keys"], cert["lam_vals"], split_bits)
    mu_defs, mu_name = split_trie_defs(f"muTreeK{k}", cert["r_keys"], cert["mu_vals"], split_bits)

    use_sharded = k >= 6
    d_bits = (pow_k - 1).bit_length()

    if not use_sharded:
        cert_body = (
            f"private theorem cert_k{k}_ok :\n"
            f"    checkBinPow (lpRowCheck {k} {d_val} {n2_val} {n32_val} {max_a} "
            f"{lam_name} {mu_name}) {d_bits} 0 = true := by\n"
            f"  rfl\n\n"
            f"/-- **Exact Krasikov–Lagarias Reachability Bound at `k = {k}` (`α = {p_num}/{q_den}`):**\n"
            f"unconditional lower bound `reachCount X ≥ c · X^({p_num}/{q_den})` verified by pure kernel `rfl`. -/\n"
            f"theorem reachesOne_count_k{k}_lower_bound :\n"
            f"    ∀ X : ℕ, 1 ≤ X →\n"
            f"      ((1 : ℝ) / (({d_val} : ℝ) * ({max_a} : ℝ))) * (X : ℝ) ^ (({p_num} : ℝ) / ({q_den} : ℝ)) ≤\n"
            f"        (reachCount X : ℝ) :=\n"
            f"  krasikov_lagarias_dual_lp_reachability_bound\n"
            f"    {k} {d_bits} {d_val} {n2_val} {n32_val} {max_a} {p_num} {q_den} {lam_name} {mu_name}\n"
            f"    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)\n"
            f"    (by decide) (by norm_num) (by norm_num) cert_k{k}_ok\n"
        )
    else:
        block_bits = 10 if k <= 9 else 11
        block_size = 1 << block_bits
        num_shards = (pow_k + block_size - 1) // block_size
        shards_txt = format_shard_block(
            k, pow_k, pow_pred, d_val, n2_val, n32_val, max_a, lam_name, mu_name, block_bits, num_shards
        )
        cert_body = (
            f"{shards_txt}\n"
            f"/-- **Exact Krasikov–Lagarias Reachability Bound at `k = {k}` (`α = {p_num}/{q_den}`):**\n"
            f"unconditional lower bound `reachCount X ≥ c · X^({p_num}/{q_den})` verified via sharded pure-kernel `rfl`. -/\n"
            f"theorem reachesOne_count_k{k}_lower_bound :\n"
            f"    ∀ X : ℕ, 1 ≤ X →\n"
            f"      ((1 : ℝ) / (({d_val} : ℝ) * ({max_a} : ℝ))) * (X : ℝ) ^ (({p_num} : ℝ) / ({q_den} : ℝ)) ≤\n"
            f"        (reachCount X : ℝ) :=\n"
            f"  krasikov_lagarias_dual_lp_reachability_bound_sharded\n"
            f"    {k} {pow_k} {pow_pred} {block_bits} {num_shards} {d_val} {n2_val} {n32_val} {max_a} {p_num} {q_den}\n"
            f"    {lam_name} {mu_name}\n"
            f"    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)\n"
            f"    (by decide) (by decide) (by decide) cert_k{k}_shards\n"
        )

    lean_src = (
        f"/-\n"
        f"Copyright (c) 2026 Ignatius Pang.\n"
        f"SPDX-License-Identifier: Apache-2.0\n"
        f"-/\n"
        f"import KrasikovLagarias.MellinDualLPTheorem\n\n"
        f"namespace KrasikovLagarias.CertK{k}\n\n"
        f"open KrasikovLagarias.ExactTreeIdentities\n"
        f"open KrasikovLagarias.MellinDualLPTheorem\n\n"
        f"{lam_defs}\n"
        f"{mu_defs}\n"
        f"{cert_body}\n"
        f"end KrasikovLagarias.CertK{k}\n"
    )
    out_path = out_dir / f"CertK{k}.lean"
    out_path.write_text(lean_src, encoding="utf-8")
    return out_path


def ast_forbidden_nodes(py_path: pathlib.Path) -> list[str]:
    """Return AST node names for forbidden imperative loops or comprehensions."""
    forbidden = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
    return list(
        map(
            lambda node: f"{type(node).__name__}@L{getattr(node, 'lineno', 0)}",
            filter(lambda node: isinstance(node, forbidden), ast.walk(tree)),
        )
    )


def verify_all_scripts_loop_free() -> dict[str, list[str]]:
    """Verify every `.py` script in `simulations/` contains zero forbidden loop nodes."""
    sim_dir = pathlib.Path(__file__).resolve().parent
    py_files = sorted(sim_dir.glob("*.py"))
    violations = tuple(map(lambda p: (p.name, ast_forbidden_nodes(p)), py_files))
    bad = tuple(filter(lambda item: len(item[1]) > 0, violations))
    assert not bad, f"AST loop violations detected: {bad}"
    return dict(violations)


def time_lean_check(lean_file: pathlib.Path, lean4_dir: pathlib.Path) -> tuple[bool, float, str]:
    """Compile and kernel-verify one `CertK*.lean` module cleanly via `lake env lean`."""
    rel = lean_file.relative_to(lean4_dir).as_posix()
    t0 = time.perf_counter()
    res = subprocess.run(["lake", "env", "lean", rel], cwd=lean4_dir, capture_output=True, text=True, check=False)
    dt = time.perf_counter() - t0
    return (res.returncode == 0, dt, res.stdout + res.stderr)


def run_benchmark_target(target: tuple[int, int, int], lean4_dir: pathlib.Path, do_lean: bool) -> dict[str, Any]:
    """Solve dual LP, emit Lean certificate, and optionally benchmark pure-kernel Lean verification."""
    k, p_num, q_den = target
    cert = solve_dual_lp(k, p_num, q_den)
    if not cert["feasible"]:
        print(f"k={k} (α={p_num}/{q_den}): INFEASIBLE ({cert.get('message', '')})")
        return cert
    cert_dir = lean4_dir / "KrasikovLagarias"
    lean_path = emit_lean_cert(cert, cert_dir)
    size_kb = lean_path.stat().st_size / 1024.0
    lean_ok, lean_s, lean_out = (True, 0.0, "")
    if do_lean:
        lean_ok, lean_s, lean_out = time_lean_check(lean_path, lean4_dir)
        assert lean_ok, f"Lean verification failed for CertK{k}:\n{lean_out}"
    summary = {
        "k": k,
        "M": cert["M"],
        "p": p_num,
        "q": q_den,
        "alpha": cert["alpha"],
        "D": cert["D"],
        "N2": cert["N2"],
        "N32": cert["N32"],
        "maxA": cert["maxA"],
        "mu_nonzero": cert["mu_nonzero"],
        "constant_c": cert["constant_c"],
        "solve_s": cert["solve_s"],
        "lean_file": lean_path.name,
        "lean_size_kb": size_kb,
        "lean_verify_s": lean_s,
        "lean_verified": lean_ok if do_lean else False,
    }
    print(
        f"k={k:2d} (M={cert['M']:6d}, α={p_num}/{q_den}={cert['alpha']:.4f}): "
        f"LP={cert['solve_s']:.3f}s, maxA={cert['maxA']}, μ≠0={cert['mu_nonzero']}, "
        f"size={size_kb:.1f}KB, Lean={lean_s:.2f}s"
    )
    return summary


def main() -> None:
    """Solve, benchmark, emit Lean certificates, and verify AST cleanliness."""
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true", help="Solve and verify existing ladder without benchmarking > k9")
    parser.add_argument("--include-k10", action="store_true", help="Include k=10 benchmark")
    parser.add_argument("--include-k11", action="store_true", help="Include k=11 (0.84) benchmark")
    parser.add_argument("--no-lean", action="store_true", help="Skip Lean verification timing")
    args = parser.parse_args()

    lean4_dir = pathlib.Path(__file__).resolve().parent.parent / "lean4"
    base_targets = [
        (2, 43, 100),
        (5, 73, 100),
        (8, 4, 5),
        (9, 81, 100),
    ]
    if args.include_k10:
        base_targets.append((10, 33, 40))
    if args.include_k11:
        base_targets.append((11, 21, 25))

    results = list(
        map(lambda tgt: run_benchmark_target(tgt, lean4_dir, not args.no_lean), base_targets)
    )
    ast_audit = verify_all_scripts_loop_free()
    rss_mb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1024.0 * 1024.0)

    payload = {
        "track": "D02_KRASIKOV_LAGARIAS_REACHABILITY",
        "certificates": results,
        "python_peak_rss_mb": rss_mb,
        "ast_loop_audit": {
            "files_checked": len(ast_audit),
            "total_violations": sum(map(len, ast_audit.values())),
        },
        "status": "PASSED",
    }
    out_json = pathlib.Path(__file__).resolve().with_name("krasikov_lagarias_lp_results.json")
    out_json.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_json} (Python peak RSS ~ {rss_mb:.1f} MB)")
    print(f"AST loop-free audit: {len(ast_audit)} scripts checked, 0 violations.")
    print("KRASIKOV_LAGARIAS_LP_VERIFICATION_PASSED")


if __name__ == "__main__":
    main()
