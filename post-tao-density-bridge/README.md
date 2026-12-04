# Post-Tao Logarithmic-to-Natural Density Bridge, Padé $\kappa = 13 / 14$ Cycle Bounds & Conditional Tier-3 Triad

This directory contains the Lean 4 (`v4.36.0`) formalisation (`24` `.lean` files, `103/103` `#print axioms`-verified declarations) and AST loop-free Python verifiers for `post-tao-density-bridge/`, characterising the exact dyadic-shell obstruction separating logarithmic density zero (Tao 2022) from natural density zero and extending it through unconditional $\kappa = 14 \to 13$ two-logarithm sharpening, cycle-word entropy annihilation, conditional Tier-3 finiteness, sub-sextic necklace bounds, `(65, 41)` bi-radix phantom certification, Dirichlet / multi-prime CRT probes, `ZMod (3^N)` Syracusan renewal memory erasure, and Campaign 4 short-interval branch return, `2/3`-adic resonance decoupling, smooth bi-radix CRT tail-pinch, and `3`-adic climbing Cantor sparsity.

## Scope & Principal Machine-Checked Results

- **Two-Sided Harmonic Comparison (`dyadic_shell_logWeight_bounds`):** For any subset $E \subseteq \mathbb{N}$ and dyadic shell $S_k = E \cap [2^k, 2^{k+1})$, harmonic weight lies in $[d_k / 2, d_k]$ where $d_k = |S_k| / 2^k$, and $K / 2 \le H_{2^K - 1} \le K$.
- **Cesàro Upgrade Barrier (`logDensity_zero_implies_cesaro_dyadic_shell_zero`, `dyadic_shell_decay_implies_natural_density_zero`):** Logarithmic density zero implies Cesàro average decay $(1/K) \sum_{k < K} d_k \to 0$, whereas uniform dyadic-shell decay $d_k \to 0$ upgrades to full **natural density** zero (`natCount E N / N → 0`).
- **Sharp Counterexample (`dyadic_shell_weighted_barrier_sharpness`):** The sparse dyadic-shell union `sparseDyadicUnion` ($\bigcup_{j \ge 0} [2^{2^j}, 2^{2^j+1})$) has logarithmic density $0$ (`HasLogDensityZero`), yet maintains natural density $\ge 1/2$ along $N_j = 2^{2^j + 1} - 1$ (`¬ HasNaturalDensityZero`).
- **Collatz Orbit Criterion (`tao_interface_collatz_orbit_natural_density_criterion`):** Standalone `collatzOrbitMin` interface showing dyadic-shell decay of exceptional sets upgrades almost-everywhere orbit bounds to natural density $1$.
- **Unconditional Padé $\kappa = 14$ Cycle Parameter Explosion (`GeomCycleParameterExplosion`):**
  - Lower denominator bound `2^S / (30 * 10^55 * S^14) ≤ (2^S - 3^A : ℝ)` (`cycleDen_pade_kappa14_lower_bound`), universal cycle minimum bound `(n : ℝ) ≤ 5 * 10^55 * S^15` (`collatz_cycle_unconditional_kappa14_min_cap`), dyadic-shell parameter explosion, and asymptotic polylogarithmic period shell exclusion.
- **Round 2 (`R2.3`) Conditional Entropy Flattening & Base-2/3 Carry Asymmetry (`CondEntropyCarryFlattening`):**
  - Elementary Rényi $H_2 \le H_1$ collision-energy bound, `condEntropy3` flattening lower bound, `HasNatDensityOne` dyadic-shell upgrade, Korec exponent $\log 3 / \log 4 < 4/5$, and universal base-2/3 `3n + 1` vs `3n - 1` carry-deficit complementarity.
- **Track `2.8A + 2.8B` Cycle-Word Entropy Annihilation (`CycleWordEntropyAnnihilation`):**
  - Exact Böhm–Sontacchi shortcut-cycle iff (`shortcut_bohm_sontacchi_iff_collatz_cycle`), deterministic suffix-excess numerator bound, ballot/saddle-point bit saving (`η ≥ 583824 / 1000000`), Everett coin-flip tail (`≤ 2^{0.951 S}`), `O(S^{61/4})` cycle-word compression (`polynomial_cycle_word_entropy_annihilation`), and modular Rényi collision decay modulo `2^S - 3^m`.
- **Conditional Tier-3 Triad & `F1` (`3x - 1`) Sign-Sensitivity Witness (`ConditionalCycleFiniteness`):**
  - Asymptotic `c * S^β` (`β > 15`) period exclusion, Lagarias `δ > 1` exponential stopping-tail cycle finiteness, `F1` (`n = 5, 17`) non-dropping cycle foil proving sign sensitivity, effective `abc` cycle-denominator separation, Horner-fibre `condEntropy3` finiteness bridge, and master triad synthesis (`conditional_tier3_triad_master_synthesis`).
- **Beukers–Rhin 2D Kernel & Unconditional $\kappa = 14 \to 13$ Sharpening (`TwoLogPadeBeukersSharp`):**
  - Gear-3 (`L = 27720`, `2848/1000`) Chebyshev LCM certification and 2D rational kernel estimates proving `∃ C₁₃ > 0, HasTwoLogMeasure 13 C₁₃` (`linear_form_two_log_kappa13_unconditional`) and parametric / `κ = 13` cycle minimum bound `(n : ℝ) ≤ (C₁₃ / 3) * S^14` (`collatz_cycle_kappa13_and_parametric_min_cap`).
- **Terras Bijection, Sub-Sextic Necklaces, Brox Exclusion & `(65, 41)` Bi-Radix Phantom (`SubQuinticNecklaceCollapse`):**
  - Exact `mod 2^S` Terras parity bijection (`terras_parity_vector_bijection_mod_pow2`), `B = 16` non-dropping survival (`58651 / 65536`), `κ = 5` sub-sextic necklace dominance, Brox exponential denominator finiteness (`c_ex > η`), and exact-$\mathbb{Q}$ `41`-step `(65, 41)` coupled binary-ternary convex phantom witness (`coupled_biradix_tight_carry_phantom_evader65`).
- **Dirichlet $\kappa \ge 1$ Barrier, Factorisations, Multi-Prime CRT Sieve & Cramér Open-Glide Probe (`DirichletOrbitMultiPrimeProbe`):**
  - Dirichlet box obstruction forbidding `0 < κ < 1`, direct $\mathbb{N}$ orbit-return elimination, complete factorisation `2^65 - 3^41 = 19 * 29 * 17021 * 44835377399` (kernel Lucas primality on `44835377399`) and `929 ∣ 2^485 - 3^306` composite cofactor, short-interval multi-prime CRT sieve, Cramér open-glide witness `x₀ = 35655` (`t ≤ 128` non-dropping, `= 1` at `t = 204`) with `δ ≤ 1` survival barrier, and power-saving Horner equidistribution bridge.
- **Tao Syracuse Renewal Core & 3-Adic Resonance Isolation (`TaoSyracuseRenewalCore`):**
  - Exact period-folded Markov renewal operator `syracuseRenewalOp` on `ZMod (3^N)` with Fourier `3`-adic valuation shift (`syracuseRenewalOp_fourier_valuation_shift`), exact $N$-step memory erasure to `stationarySyracuseMeasure N` (`syracuseRenewalOp_pow_eq_stationary_pi`), anti-trap coarse mod-`3` collision floor barrier `(5/3) ≤ 3^N * E_2(π_N)` (`coarse_mod_three_collision_floor_barrier`), fine-coset `condEntropy3` saturation with strict negative period-folded drift for all $N \ge 2$ (`tao2019_fine_coset_condEntropy3_saturation_and_log_density`), and `L^2` resonance isolation bridging into `HasNatDensityOne` (`three_adic_resonance_isolation_to_nat_density_bridge`).
- **Campaign 4 Lock A Short-Interval Branch Return & Radical Collapse (`ShortIntervalBranchReturnSieve`):**
  - Global cycle `abc` collapse to `6 * primeRadical (2^S - 3^m)`, squarefree `2^65 - 3^41` & `F1` `7`-step `abc` insufficiency barrier, short-interval seed-to-parity-word injectivity (`X ≤ 2^S`), prefix-branch dyadic affine progression (`r + 2^H * u`), affine preimage non-intersection equivalence, and Lock A Tier-3a cycle finiteness above `2^71` (`lock_a_branch_equidistribution_implies_tier3a`).
- **Campaign 4 Lock B `2`-Adic / `3`-Adic Resonance Decoupling (`TwoThreeAdicResonanceDecoupling`):**
  - Computable Syracuse `syrOddStep` & `3`-adic state locking (`syracuse_halving_tuple_locks_three_adic_state`), exact mod-`2^(K+1)` uniform coset discrepancy (`K ≤ k - 2`), pre-exhaustion `O(k^N * 2^(-k/2))` exponential renewal convergence, absorbing fixed-point `1` bias barrier, stopped Syracuse carry-regeneration coupling, and Lock B post-exhaustion decay dichotomy (`lock_b_post_exhaustion_decay_dichotomy`).
- **Campaign 4 Phase 2 Smooth Bi-Radix CRT Tail-Pinch & Parseval/Signed-Dual Bridge (`SmoothBiRadixCrtTailPinch`):**
  - Unit-slope translation barrier mod `q ∣ (2^S - 3^m)`, exact bi-radix CRT equivalence (`remTwoBohm = remThreeBohm`) with kernel refutation of Sturmian `(65, 41)` & `wEvader65` and acceptance of Foil `F2` (`19, 95`), `3`-adic tail-pinch seed recovery, single-atom grain floor `1 / 2^(B₀ - 2)` vs `m`-shift amplification & scale inversion, Side B (`64/64` at `(10, 4)` + Parseval lower bound) and Side A (twisted Horner + signed dual majorant `< 1`), and synthesis (`phase2_smooth_biradix_open_gap_tier3a_synthesis`).
- **Campaign 4 Phase 5 Strict `3`-Adic Climbing Cantor Pinch & Master Synthesis (`ThreeAdicClimbingCantorPinch`):**
  - Strict climbing Cantor unit property (`strictClimbingCantorSet_mem_units`), binomial bound & universal `(3/2) * 3^(-0.05 N)` exponential sparsity for all `N ≥ 1`, strictly climbing & spread-product cycle membership, memo-free `backwardCantorReachable` equivalence + kernel `decide` certificates (`0` odd hits in `[1, 3^(N/3)]` across `N = 6..14`, exact `6` odd hits `[103, 137, 155, 167, 175, 233]` paired with starters `[27, 73, 41, 91, 47, 31]` at `N = 10`, and minimal odd milestones `13..167` up to `N = 15`), conditional slow-climb exclusion, and 5-phase / 3-gate master synthesis (`campaign4_five_phase_tier3_master_synthesis`).

## Directory Layout

- [`lean4/`](lean4/): Lean 4 (`v4.36.0`) Lake workspace (`CollatzAnalytic/`, `PostTaoBridge/`, [`lean4/KernelVerification.lean`](lean4/KernelVerification.lean), [`lean4/MANIFEST.md`](lean4/MANIFEST.md), [`lean4/AXIOM_AUDIT_LOG.txt`](lean4/AXIOM_AUDIT_LOG.txt)).
- [`simulations/`](simulations/): Exact AST loop-free verifiers [`verify_post_tao_bridge.py`](simulations/verify_post_tao_bridge.py), [`verify_cond_entropy_carry.py`](simulations/verify_cond_entropy_carry.py), [`verify_conditional_tier3_and_necklaces.py`](simulations/verify_conditional_tier3_and_necklaces.py), [`verify_campaign3_padic_tao_mahler.py`](simulations/verify_campaign3_padic_tao_mahler.py), and kernel axiom auditor [`verify_lean4_kernel.py`](simulations/verify_lean4_kernel.py).

## Quick Reproduction

```bash
python3 simulations/verify_post_tao_bridge.py
python3 simulations/verify_cond_entropy_carry.py
python3 simulations/verify_conditional_tier3_and_necklaces.py
python3 simulations/verify_campaign3_padic_tao_mahler.py
python3 simulations/verify_lean4_kernel.py --rebuild
```

<!-- APAF Bioinformatics | README.md | Approved | 2026-12-04 -->
