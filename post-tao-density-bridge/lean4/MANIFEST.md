# Lean 4 Formalisation Manifest (`post-tao-density-bridge/lean4/`)

- **Toolchain:** `leanprover/lean4:v4.36.0` ([`lean-toolchain`](lean-toolchain))
- **Kernel Trust Audit:** Every theorem below compiles with **zero** `sorryAx`, **zero** `Lean.ofReduceBool` / `native_decide`, and depends strictly on `[propext, Classical.choice, Quot.sound]`.

## 1. Primary Post-Tao Natural-Density, Carry-Asymmetry & Parameter-Explosion Modules (3 Files)

| Module Path | Mathematical Scope | Principal Machine-Checked Declarations |
| :--- | :--- | :--- |
| [`PostTaoBridge/DyadicShellNaturalDensity.lean`](PostTaoBridge/DyadicShellNaturalDensity.lean) | Exact harmonic comparison on dyadic shells `[2^k, 2^(k+1))`, Cesàro shell decay under logarithmic density zero, uniform dyadic-shell decay -> full natural density zero, sharp counterexample `sparseDyadicUnion` (`logDensity → 0`, `natDensity ≥ 1/2`), and `collatzOrbitMin` criterion | `logWeight`, `logNorm`, `logDensityAt`, `natCount`, `natDensity`, `dyadicShell`, `dyadicShellDensity`, `HasLogDensityZero`, `HasNaturalDensityZero`, `HasDyadicShellDecay`, `sparseDyadicUnion`, `collatzShortcut`, `collatzOrbitMin`, `collatzExceptionalSet`, `dyadic_shell_logWeight_bounds`, `logDensity_zero_implies_cesaro_dyadic_shell_zero`, `dyadic_shell_decay_implies_natural_density_zero`, `dyadic_shell_weighted_barrier_sharpness`, `tao_interface_collatz_orbit_natural_density_criterion` |
| [`PostTaoBridge/GeomCycleParameterExplosion.lean`](PostTaoBridge/GeomCycleParameterExplosion.lean) | Padé `κ = 14` (`K₁₄ = 15 * 10^55`) cycle denominator lower bound, unconditional Collatz cycle minimum cap `(n : ℝ) ≤ 5 * 10^55 * S^15`, dyadic-shell parameter explosion, natural density `0` for bounded periods, and asymptotic polylogarithmic period shell exclusion | `HasCollatzCycleWith`, `cycleDen_pade_kappa14_lower_bound`, `collatz_cycle_unconditional_kappa14_min_cap`, `cycle_min_dyadic_shell_parameter_explosion`, `bounded_period_cycle_minima_natural_density_zero`, `polylog_period_collatz_cycle_shell_exclusion` |
| [`PostTaoBridge/CondEntropyCarryFlattening.lean`](PostTaoBridge/CondEntropyCarryFlattening.lean) | Track `R2.3`: Rényi `H₂ ≤ H₁` collision-energy bound, `condEntropy3` flattening lower bound, `HasNatDensityOne` dyadic-shell theorem, Korec exponent `log 3 / log 4 < 4 / 5`, and universal base-2/3 carry asymmetry (`popcount2` + `3n + 1` vs `3n - 1`) | `finEntropy`, `collisionEnergy`, `marginal3`, `condEntropy3`, `marginal3_prob`, `finEntropy_nonneg`, `finEntropy_le_log_card`, `neg_log_collisionEnergy_le_finEntropy`, `condEntropy3_ge_of_collisionEnergy`, `HasNatDensityOne`, `hasNatDensityOne_of_shell_energy_flattening`, `log_three_div_log_four_lt_four_fifths`, `popcount2`, `popcount2_succ_add_padicValNat`, `popcount2_add_le`, `carries2`, `carries2_three_mul_add_one_eq`, `carry_asymmetry_three_mul_add_vs_sub`, `odd_run_two_pow_sub_one_v2_eq_one` |

## 2. Effective Two-Logarithm Padé Supporting Stack (`CollatzAnalytic/`, 10 Files)

- [`CollatzAnalytic/TwoLogMeasureSharp.lean`](CollatzAnalytic/TwoLogMeasureSharp.lean) (`linear_form_kappa14_tight_small`), [`CollatzAnalytic/LinearFormBridge.lean`](CollatzAnalytic/LinearFormBridge.lean) (`pow_sub_ge_linear_form`), [`CollatzAnalytic/TwoLogMeasure.lean`](CollatzAnalytic/TwoLogMeasure.lean), [`CollatzAnalytic/TwoLogIntegral.lean`](CollatzAnalytic/TwoLogIntegral.lean), [`CollatzAnalytic/TwoLogBounds.lean`](CollatzAnalytic/TwoLogBounds.lean), [`CollatzAnalytic/PadeCriterion.lean`](CollatzAnalytic/PadeCriterion.lean), [`CollatzAnalytic/RhinBridge.lean`](CollatzAnalytic/RhinBridge.lean), [`CollatzAnalytic/LcmBoundChebyshev.lean`](CollatzAnalytic/LcmBoundChebyshev.lean), [`CollatzAnalytic/LcmBound.lean`](CollatzAnalytic/LcmBound.lean), [`CollatzAnalytic/LcmBase291Cert.lean`](CollatzAnalytic/LcmBase291Cert.lean).

## 3. Verification

```bash
python3 ../simulations/verify_lean4_kernel.py --rebuild
python3 ../simulations/verify_post_tao_bridge.py
python3 ../simulations/verify_cond_entropy_carry.py
```

<!-- APAF Bioinformatics | MANIFEST.md | Approved | 2026-12-03 -->
