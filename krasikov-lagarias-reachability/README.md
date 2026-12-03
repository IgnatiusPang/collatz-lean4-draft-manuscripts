# Krasikov–Lagarias Dual-LP Backward-Tree Reachability Bounds

This directory contains the Lean 4 (`v4.36.0`) formalisation and AST loop-free HiGHS dual-LP certificate generator for the `D02` track (`krasikov-lagarias-reachability/`), establishing unconditional polynomial lower bounds $\pi(X) \ge c \cdot X^{\alpha}$ on positive integers reaching $1$ under the Collatz shortcut map via pure-kernel dual linear-program certificates (`rfl`, zero `Lean.ofReduceBool`).

## Scope & Principal Machine-Checked Results

- **Exact Backward-Tree & Mod-$3^k$ Structure (`ExactTreeIdentities`):** Formalises `collatzShortcut`, `ReachesOne`, doubling closure (`reachesOne_two_mul`), odd backward preimage closure (`reachesOne_preimage_odd`), bijectivity of `mul2Mod k` on $(\mathbb{Z} / 3^k \mathbb{Z})^*$, injectivity and $1 \notin \mathrm{Im}(\mathrm{oddChildMod}\;k)$ (`oddChildMod_mem_and_mod3`, `oddChildMod_injOn`), and exact disjoint injections for even doubling (`even_doubling_subset_reachSet`) and odd preimage contraction (`odd_preimage_subset_reachSetOddFiber`).
- **Universal Dual-LP Reachability Theorem (`MellinDualLPTheorem`):** Formalises exact finite Dirichlet sums (`dirichletSum`) and balanced radix-2 `BitTrie ℕ` lookup verification (`checkBinPow`, `checkBinPowCap`, `krasikov_lagarias_dual_lp_reachability_bound`, `krasikov_lagarias_dual_lp_reachability_bound_sharded`), upgrading any pure-kernel integer dual certificate $D A_r + 1 \le N_2 A_{2r} + N_{32} C_r$ to $\pi(X) \ge (1 / (D \cdot M_A)) \cdot X^{p/q}$ for all $X \ge 1$.
- **Certified Modulus Ladder (`CertK2`, `CertK5`, `CertK8`, `CertK9`):** Pure-kernel `rfl` certificates progressing from $k = 2$ ($\alpha = 43/100 = 0.43$, LP $0.005\text{ s}$, Lean $7.20\text{ s}$), $k = 5$ ($\alpha = 73/100 = 0.73$, LP $0.006\text{ s}$, Lean $5.34\text{ s}$), and $k = 8$ ($\alpha = 4/5 = 0.80$, LP $1.434\text{ s}$, Lean $21.61\text{ s}$) to $k = 9$ ($\alpha = 81/100 = 0.81$, $M = 13{,}122$, LP $22.666\text{ s}$, Lean $57.20\text{ s}$).
- **Higher-Modulus LP Feasibility & Scaling Boundary ($k = 10, 11$):** At $k = 10$ ($M = 39{,}366$), HiGHS interior-point (`highs-ipm`, `b_ub = -1e-4`) finds feasible dual solutions at $\alpha = 41/50 = 0.82$ ($540.50\text{ s}$) and $\alpha = 33/40 = 0.825$ ($591.19\text{ s}$), just under the $10\text{ min}$ solve gate, while $k = 11$ ($M = 118{,}098$, Krasikov–Lagarias $0.84$ regime) exceeds the $10\text{ min}$ practical solve budget. Accordingly, the reproducible Lean-certified ladder is capped at $k = 9$ ($\alpha = 0.81$), with `--include-k10` and `--include-k11` exposed as explicit opt-in flags in [`solve_krasikov_lagarias_lp.py`](simulations/solve_krasikov_lagarias_lp.py).
- **Round 2 (`R2.4`) `ZMod (3^k)` Character Diagonalisation, Spectral Barrier & Symbolic `∀ k` Lifting (`ZModSpectralDual`):** Formalises self-contained DFT and Parseval (`parseval_zmodFT`), exact 0-th Fourier mode conservation across all `k ≥ 2` (`kl_zeroth_mode_conservation`), universal strict convexity of `f(t) = 2^(-t) + (1/3)(3/2)^t` (`kl_mean_field_pos_of_lt_one`, `kl_mean_field_le_one_on_one_two`), the Side B Universal `α ∈ [1, 2]` dual-LP infeasibility barrier (`kl_dual_lp_infeasible_on_one_two`), and symbolic `k₀ → k ≥ k₀` certificate lifting (`kl_cert_lifts_to_all_ge`, `kl_symbolic_all_k_mod9_reachability`).

## Directory Layout

- [`lean4/`](lean4/) — Lean 4 (`v4.36.0`) Lake workspace (`8` files, `58` audited principal declarations across `KrasikovLagarias/`, [`lean4/KernelVerification.lean`](lean4/KernelVerification.lean), [`lean4/MANIFEST.md`](lean4/MANIFEST.md), [`lean4/AXIOM_AUDIT_LOG.txt`](lean4/AXIOM_AUDIT_LOG.txt)).
- [`simulations/`](simulations/) — AST loop-free HiGHS dual-LP solver & certificate generator [`solve_krasikov_lagarias_lp.py`](simulations/solve_krasikov_lagarias_lp.py), spectral verifier [`spectral_krasikov_lagarias.py`](simulations/spectral_krasikov_lagarias.py), and Lean 4 kernel axiom auditor [`verify_lean4_kernel.py`](simulations/verify_lean4_kernel.py).

## Quick Reproduction

```bash
python3 simulations/solve_krasikov_lagarias_lp.py
python3 simulations/spectral_krasikov_lagarias.py
python3 simulations/verify_lean4_kernel.py --rebuild
```

<!-- APAF Bioinformatics | README.md | Approved | 2026-12-03 -->
