# Post-Tao Logarithmic-to-Natural Density Bridge & Padé $\kappa = 14$ Cycle Parameter Explosion

This directory contains the Lean 4 (`v4.36.0`) formalisation and AST loop-free Python verifier for the `B01` track (`post-tao-density-bridge/`), characterising the exact dyadic-shell obstruction separating logarithmic density zero (Tao 2022) from natural density zero and coupling it to the unconditional Padé $\kappa = 14$ two-logarithm measure.

## Scope & Principal Machine-Checked Results

- **Two-Sided Harmonic Comparison (`dyadic_shell_logWeight_bounds`):** For any subset $E \subseteq \mathbb{N}$ and dyadic shell $S_k = E \cap [2^k, 2^{k+1})$, harmonic weight lies in $[d_k / 2, d_k]$ where $d_k = |S_k| / 2^k$, and $K / 2 \le H_{2^K - 1} \le K$.
- **Cesàro Upgrade Barrier (`logDensity_zero_implies_cesaro_dyadic_shell_zero`, `dyadic_shell_decay_implies_natural_density_zero`):** Logarithmic density zero implies Cesàro average decay $(1/K) \sum_{k < K} d_k \to 0$, whereas uniform dyadic-shell decay $d_k \to 0$ upgrades to full **natural density** zero (`natCount E N / N → 0`).
- **Sharp Counterexample (`dyadic_shell_weighted_barrier_sharpness`):** The sparse dyadic-shell union `sparseDyadicUnion` ($\bigcup_{j \ge 0} [2^{2^j}, 2^{2^j+1})$) has logarithmic density $0$ (`HasLogDensityZero`), yet maintains natural density $\ge 1/2$ along $N_j = 2^{2^j + 1} - 1$ (`¬ HasNaturalDensityZero`).
- **Collatz Orbit Criterion (`tao_interface_collatz_orbit_natural_density_criterion`):** Standalone `collatzOrbitMin` interface showing dyadic-shell decay of exceptional sets upgrades almost-everywhere orbit bounds to natural density $1$.
- **Unconditional Padé $\kappa = 14$ Cycle Parameter Explosion (`GeomCycleParameterExplosion`):**
  - Lower denominator bound `2^S / (30 * 10^55 * S^14) ≤ (2^S - 3^A : ℝ)` (`cycleDen_pade_kappa14_lower_bound`).
  - Universal Collatz cycle minimum bound `(n : ℝ) ≤ 5 * 10^55 * S^15` (`collatz_cycle_unconditional_kappa14_min_cap`), forcing dyadic-shell parameter explosion `2^k ≤ 5 * 10^55 * S^15` (`cycle_min_dyadic_shell_parameter_explosion`), natural density $0$ for bounded periods (`bounded_period_cycle_minima_natural_density_zero`), and full asymptotic exclusion of polylogarithmic-period cycle families (`polylog_period_collatz_cycle_shell_exclusion`).
- **Round 2 (`R2.3`) Conditional Entropy Flattening & Base-2/3 Carry Asymmetry (`CondEntropyCarryFlattening`):**
  - Elementary Rényi $H_2 \le H_1$ collision-energy bound (`neg_log_collisionEnergy_le_finEntropy`), `condEntropy3` flattening lower bound (`condEntropy3_ge_of_collisionEnergy`), dyadic-shell upgrade (`hasNatDensityOne_of_shell_energy_flattening`), Korec exponent `log 3 / log 4 < 4 / 5` (`log_three_div_log_four_lt_four_fifths`), and universal base-2 carry-deficit & `3n + 1` vs `3n - 1` valuation complementarity (`popcount2_succ_add_padicValNat`, `popcount2_add_le`, `carries2_three_mul_add_one_eq`, `carry_asymmetry_three_mul_add_vs_sub`, `odd_run_two_pow_sub_one_v2_eq_one`).

## Directory Layout

- [`lean4/`](lean4/) — Lean 4 (`v4.36.0`) Lake workspace (`CollatzAnalytic/`, `PostTaoBridge/`, [`lean4/KernelVerification.lean`](lean4/KernelVerification.lean), [`lean4/MANIFEST.md`](lean4/MANIFEST.md), [`lean4/AXIOM_AUDIT_LOG.txt`](lean4/AXIOM_AUDIT_LOG.txt)).
- [`simulations/`](simulations/) — Exact AST loop-free verifiers [`verify_post_tao_bridge.py`](simulations/verify_post_tao_bridge.py), [`verify_cond_entropy_carry.py`](simulations/verify_cond_entropy_carry.py), and kernel axiom auditor [`verify_lean4_kernel.py`](simulations/verify_lean4_kernel.py).

## Quick Reproduction

```bash
python3 simulations/verify_post_tao_bridge.py
python3 simulations/verify_cond_entropy_carry.py
python3 simulations/verify_lean4_kernel.py --rebuild
```

<!-- APAF Bioinformatics | README.md | Approved | 2026-12-03 -->
