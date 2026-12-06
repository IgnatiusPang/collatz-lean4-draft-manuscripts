/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PostTaoBridge.TaoSyracuseRenewalCore
import PostTaoBridge.CondEntropyCarryFlattening
import PostTaoBridge.DyadicShellNaturalDensity
import PostTaoBridge.TwoThreeAdicCosetCore
import PostTaoBridge.TwoThreeAdicRenewalL1

/-!
# Campaign 4 Pillar 2: `2`-Adic / `3`-Adic Resonance Decoupling & Pre-Exhaustion Renewal

Formalises Pillar 2 (Declarations 7–12) of Campaign 4:
7. **`syracuse_halving_tuple_locks_three_adic_state`:**
   Computable odd Syracuse map `syrOddStep`, halving tuple `syrHalvingTuple`, exact affine identity
   `2^K * x_t = 3^t * x₀ + syracuseTupleC ks`, and `3`-adic state lock
   `(x_t : ZMod (3^N)) = ((2 : ZMod (3^N))^K)⁻¹ * (syracuseTupleC ks : ZMod (3^N))` for `N ≤ t`.
8. **`dyadic_shell_halving_tuple_uniform_discrepancy`:**
   For `2 ≤ k` and any positive `t`-tuple `ks` with `K = ks.sum ≤ k - 2`, odd seeds in
   `[2^(k-1), 2^k)` realising `ks` form a unique mod-`2^(K+1)` coset of exact cardinality
   `2^(k - 2 - K)` (exact ratio `2^(-K)`, discrepancy `0 ≤ 2^(-(k - 2))`).
9. **`pre_exhaustion_dyadic_shell_exponential_renewal_convergence`:**
   Truncating at `K ≤ k / 2` yields exponential `ℓ₁` convergence
   `∑ y, |shellSyrDist N k y - stationarySyracuseMeasure N y| ≤ 4 * k^N * 2^(-k / 2)`
   for all `1 ≤ N` and `2 ≤ k`.
10. **`absorbing_fixed_point_one_bias_barrier`:**
    Certifies `syrOddStep 1 = 1`, `stationarySyracuseMeasure N 1 < 1` (`1 ≤ N`), and the `ℓ₁`
    bias floor `2 * (α - stationarySyracuseMeasure N 1) ≤ ∑ y, |p y - stationarySyracuseMeasure N y|`.
11. **`stopped_syracuse_carry_regeneration_coupling`:**
    Defines the stopped geometric continuation `stoppedCoupledDist` avoiding `1 → 1`, proving
    simplex preservation, exact deterministic agreement on active (`1 < x_s`) orbits, and exact
    `syracuseRenewalOp N` evolution (reaching `stationarySyracuseMeasure N` in `N` steps) on
    absorbed mass.
12. **`lock_b_post_exhaustion_decay_dichotomy`:**
    Proves active post-exhaustion shell decay `O(2^(-δ k))` (`0 < δ`) yields `HasNatDensityOne`
    (and `three_adic_resonance_isolation_to_nat_density_bridge`), while super-dyadic `δ > 1`
    non-dropping decay forces `0` shell exceptions for `k ≥ k₀` and bounded minimal cycle periods.
-/

namespace PostTaoBridge.TwoThreeAdicResonanceDecoupling

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.ConditionalCycleFiniteness
open PostTaoBridge.DirichletOrbitMultiPrimeProbe
open PostTaoBridge.TaoSyracuseRenewalCore

/-! ## 1. Computable `v₂`, Odd Syracuse Step & `3`-Adic State Locking -/
private lemma shellSyrDist_ge_posTuplesLe (N k : ℕ) (hN : 1 ≤ N) (_hk4 : 4 ≤ k) (_h2N : 2 * N ≤ k)
    (y : ZMod (3 ^ N)) :
    (∑ ks ∈ posTuplesLe N (k / 2), if foldSyrZMod N ks 0 = y then (1 / 2 : ℝ) ^ ks.sum else 0) ≤
      shellSyrDist N k y := by
  have hk2 : 2 ≤ k := by omega
  let M := k / 2
  let T := (posTuplesLe N M).filter (fun ks => foldSyrZMod N ks 0 = y)
  let hits : List ℕ → Finset ℕ := fun ks =>
    (oddDyadicShell k).filter (fun x => syrHalvingTuple N x = ks)
  have hsub : T.biUnion hits ⊆
      (oddDyadicShell k).filter (fun x => ((Nat.iterate syrOddStep N x : ℕ) : ZMod (3 ^ N)) = y) := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨ks, hks, hx_hit⟩ := hx
    rw [Finset.mem_filter, posTuplesLe_mem_iff] at hks
    rw [Finset.mem_filter] at hx_hit
    rw [Finset.mem_filter]
    refine ⟨hx_hit.1, ?_⟩
    have hx_odd := (Finset.mem_filter.mp hx_hit.1)
    have hx_ico := Finset.mem_Ico.mp hx_odd.1
    have hx_pos : 1 ≤ x := le_trans (Nat.one_le_pow _ _ (by decide)) hx_ico.1
    rw [syrOddStep_iter_eq_foldSyrZMod N hN N x hx_pos hx_odd.2, hx_hit.2,
      foldSyrZMod_eq_zero_seed N ks hks.1.1 (x : ZMod (3 ^ N)), hks.2]
  have hdisj : (T : Set (List ℕ)).PairwiseDisjoint hits := by
    intro ks₁ _ ks₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [hits, Finset.mem_filter] at hx₁ hx₂
    exact hne (hx₁.2.symm.trans hx₂.2)
  have hcard_le : ∑ ks ∈ T, (hits ks).card ≤
      ((oddDyadicShell k).filter (fun x => ((Nat.iterate syrOddStep N x : ℕ) : ZMod (3 ^ N)) = y)).card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  have hcard_pos : (0 : ℝ) < ((oddDyadicShell k).card : ℝ) := by
    rw [oddDyadicShell_card hk2]; positivity
  have hdiv_le : (∑ ks ∈ T, ((hits ks).card : ℝ) / ((oddDyadicShell k).card : ℝ)) ≤
      shellSyrDist N k y := by
    unfold shellSyrDist
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hcard_pos.le
    exact_mod_cast hcard_le
  have hterm_eq : ∀ ks ∈ T, ((hits ks).card : ℝ) / ((oddDyadicShell k).card : ℝ) =
      (1 / 2 : ℝ) ^ ks.sum := by
    intro ks hks
    rw [Finset.mem_filter, posTuplesLe_mem_iff] at hks
    have hK_le : ks.sum ≤ k - 2 := by omega
    have hdisc := dyadic_shell_halving_tuple_uniform_discrepancy k hk2 ks hks.1.2.1 hK_le
    have hhit_eq : (oddDyadicShell k).filter (fun x => syrHalvingTuple ks.length x = ks) = hits ks := by
      congr 1
      ext x
      rw [hks.1.1]
    have hrat := hdisc.2.2.1
    rw [hhit_eq] at hrat
    rw [hrat, ← Real.rpow_natCast (1 / 2 : ℝ) ks.sum, one_div, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
  rw [← Finset.sum_filter (p := fun ks => foldSyrZMod N ks 0 = y)
    (f := fun ks => (1 / 2 : ℝ) ^ ks.sum)]
  calc (∑ ks ∈ T, (1 / 2 : ℝ) ^ ks.sum)
      = ∑ ks ∈ T, ((hits ks).card : ℝ) / ((oddDyadicShell k).card : ℝ) :=
        Finset.sum_congr rfl (fun ks hks => (hterm_eq ks hks).symm)
    _ ≤ shellSyrDist N k y := hdiv_le

/-- **Declaration 9 (`pre_exhaustion_dyadic_shell_exponential_renewal_convergence`):**
Pre-exhaustion `ℓ₁` convergence of the exact `N`-step deterministic Syracuse shell distribution
on `[2^(k-1), 2^k)` to `stationarySyracuseMeasure N`: for all `1 ≤ N` and `2 ≤ k`,
`∑ y, |shellSyrDist N k y - stationarySyracuseMeasure N y| ≤ 4 * (k : ℝ) ^ N * (2 : ℝ) ^ (-(k : ℝ) / 2)`. -/
theorem pre_exhaustion_dyadic_shell_exponential_renewal_convergence (N : ℕ) (hN : 1 ≤ N) :
    ∀ k : ℕ, 2 ≤ k →
      ∑ y : ZMod (3 ^ N), |shellSyrDist N k y - stationarySyracuseMeasure N y| ≤
        4 * (k : ℝ) ^ N * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
  intro k hk
  have hp := shellSyrDist_prob N k hk
  have hpi := stationarySyracuseMeasure_prob N
  have htriv : ∑ y : ZMod (3 ^ N), |shellSyrDist N k y - stationarySyracuseMeasure N y| ≤ 2 := by
    calc ∑ y : ZMod (3 ^ N), |shellSyrDist N k y - stationarySyracuseMeasure N y|
        ≤ ∑ y : ZMod (3 ^ N), (shellSyrDist N k y + stationarySyracuseMeasure N y) := by
          refine Finset.sum_le_sum fun y _ => ?_
          exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hp.1 y), abs_of_nonneg (hpi.1 y)])
      _ = (∑ y, shellSyrDist N k y) + (∑ y, stationarySyracuseMeasure N y) := Finset.sum_add_distrib
      _ = 2 := by rw [hp.2, hpi.2]; norm_num
  by_cases hpre : 4 ≤ k ∧ 2 * N ≤ k
  · obtain ⟨hk4, h2N⟩ := hpre
    let M := k / 2
    let q : ZMod (3 ^ N) → ℝ := fun y =>
      ∑ ks ∈ posTuplesLe N M, if foldSyrZMod N ks 0 = y then (1 / 2 : ℝ) ^ ks.sum else 0
    have hq_p : ∀ y, q y ≤ shellSyrDist N k y := shellSyrDist_ge_posTuplesLe N k hN hk4 h2N
    have hq_pi : ∀ y, q y ≤ stationarySyracuseMeasure N y :=
      stationarySyracuseMeasure_ge_posTuplesLe N M hN
    have hq_sum : ∑ y : ZMod (3 ^ N), q y =
        ∑ ks ∈ posTuplesLe N M, (1 / 2 : ℝ) ^ ks.sum := by
      unfold q
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ks _ => ?_
      simp [eq_comm]
    have hl1_le : ∑ y : ZMod (3 ^ N), |shellSyrDist N k y - stationarySyracuseMeasure N y| ≤
        2 * (1 - ∑ ks ∈ posTuplesLe N M, (1 / 2 : ℝ) ^ ks.sum) := by
      have hpt : ∀ y : ZMod (3 ^ N), |shellSyrDist N k y - stationarySyracuseMeasure N y| ≤
          (shellSyrDist N k y - q y) + (stationarySyracuseMeasure N y - q y) := by
        intro y
        have h1 := hq_p y
        have h2 := hq_pi y
        rw [abs_le]
        constructor <;> linarith
      calc ∑ y : ZMod (3 ^ N), |shellSyrDist N k y - stationarySyracuseMeasure N y|
          ≤ ∑ y : ZMod (3 ^ N), ((shellSyrDist N k y - q y) + (stationarySyracuseMeasure N y - q y)) :=
            Finset.sum_le_sum fun y _ => hpt y
        _ = (∑ y, shellSyrDist N k y - ∑ y, q y) + (∑ y, stationarySyracuseMeasure N y - ∑ y, q y) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = 2 * (1 - ∑ ks ∈ posTuplesLe N M, (1 / 2 : ℝ) ^ ks.sum) := by
            rw [hp.2, hpi.2, hq_sum]; ring
    rw [posTuplesLe_sum_weight] at hl1_le
    have hM_ge1 : 1 ≤ M := by dsimp [M]; omega
    have hM_le_k : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.div_le_self k 2
    have hN_le_k : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : N ≤ k)
    have hbinom_le : ∑ j ∈ Finset.range N, (Nat.choose M j : ℝ) ≤ (k : ℝ) ^ N := by
      have hterm : ∀ j ∈ Finset.range N, (Nat.choose M j : ℝ) ≤ (k : ℝ) ^ (N - 1) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hch : (Nat.choose M j : ℝ) ≤ (M : ℝ) ^ j := by exact_mod_cast choose_le_pow_nat M j
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
        have hp1 : (M : ℝ) ^ j ≤ (M : ℝ) ^ (N - 1) := pow_le_pow_right₀ hM1 (by omega)
        have hp2 : (M : ℝ) ^ (N - 1) ≤ (k : ℝ) ^ (N - 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le_k _
        exact hch.trans (hp1.trans hp2)
      have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
      rw [Finset.card_range, nsmul_eq_mul] at hsum
      refine hsum.trans ?_
      have h1 : (N : ℝ) * (k : ℝ) ^ (N - 1) ≤ (k : ℝ) * (k : ℝ) ^ (N - 1) :=
        mul_le_mul_of_nonneg_right hN_le_k (by positivity)
      rwa [← pow_succ', show N - 1 + 1 = N by omega] at h1
    have hhalf_le : (1 / 2 : ℝ) ^ M ≤ 2 * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast 2 M, ← Real.rpow_neg (by norm_num)]
      have h2_eq : (2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) = (2 : ℝ) ^ (1 - (k : ℝ) / 2) := by
        calc (2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2)
            = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) := by rw [Real.rpow_one]
          _ = (2 : ℝ) ^ (1 + -(k : ℝ) / 2) := (Real.rpow_add (by norm_num) 1 (-(k : ℝ) / 2)).symm
          _ = (2 : ℝ) ^ (1 - (k : ℝ) / 2) := by congr 1; ring
      rw [h2_eq]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hk_div : (k : ℝ) / 2 ≤ (M : ℝ) + 1 := by
        have hdm : k ≤ 2 * M + 1 := by dsimp [M]; omega
        have hdmR : (k : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast hdm
        linarith
      linarith
    calc ∑ y : ZMod (3 ^ N), |shellSyrDist N k y - stationarySyracuseMeasure N y|
        ≤ 2 * ((1 / 2 : ℝ) ^ M * ∑ j ∈ Finset.range N, (Nat.choose M j : ℝ)) := hl1_le
      _ ≤ 2 * ((2 * (2 : ℝ) ^ (-(k : ℝ) / 2)) * (k : ℝ) ^ N) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul hhalf_le hbinom_le (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
      _ = 4 * (k : ℝ) ^ N * (2 : ℝ) ^ (-(k : ℝ) / 2) := by ring
  · have hcases : k < 4 ∨ k < 2 * N := by omega
    have hge_half : (1 / 2 : ℝ) ≤ (k : ℝ) ^ N * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
      rcases hcases with hk4 | hk2N
      · have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hk_le4 : (k : ℝ) ≤ 4 := by exact_mod_cast hk4.le
        have hkN : (2 : ℝ) ≤ (k : ℝ) ^ N := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
            _ ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hN
            _ ≤ (k : ℝ) ^ N := pow_le_pow_left₀ (by norm_num) hk_ge2 N
        have h2neg : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(k : ℝ) / 2) := by
          rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          linarith
        nlinarith
      · have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have h2N_ge : (2 : ℝ) ^ (-(k : ℝ) / 2) ≥ (2 : ℝ) ^ (-(N : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hk2N_R : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hk2N.le
          linarith
        have hkN_ge : (2 : ℝ) ^ (N : ℝ) ≤ (k : ℝ) ^ N := by
          rw [Real.rpow_natCast]
          exact pow_le_pow_left₀ (by norm_num) hk_ge2 N
        have hprod1 : (1 : ℝ) ≤ (k : ℝ) ^ N * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
          calc (1 : ℝ) = (2 : ℝ) ^ (N : ℝ) * (2 : ℝ) ^ (-(N : ℝ)) := by
                rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
            _ ≤ (k : ℝ) ^ N * (2 : ℝ) ^ (-(k : ℝ) / 2) :=
                mul_le_mul hkN_ge h2N_ge (by positivity) (by positivity)
        linarith
    linarith

/-- **Declaration 10 (`absorbing_fixed_point_one_bias_barrier`):**
Certifies:
(a) `syrOddStep 1 = 1`;
(b) `stationarySyracuseMeasure N 1 ≤ 1 / 3 < 1` for every `1 ≤ N`;
(c) whenever `∑ y, p y = 1` and `α ≤ p 1`, `2 * (α - stationarySyracuseMeasure N 1) ≤ ∑ y, |p y - stationarySyracuseMeasure N y|`. -/
theorem absorbing_fixed_point_one_bias_barrier (N : ℕ) (hN : 1 ≤ N) :
    syrOddStep 1 = 1 ∧
      stationarySyracuseMeasure N 1 < 1 ∧
      (∀ (p : ZMod (3 ^ N) → ℝ) (α : ℝ), ∑ y, p y = 1 → α ≤ p 1 →
        2 * (α - stationarySyracuseMeasure N 1) ≤
          ∑ y : ZMod (3 ^ N), |p y - stationarySyracuseMeasure N y|) := by
  have hpi := stationarySyracuseMeasure_prob N
  have hm := marginal3_stationary_vals hN
  let φ := ZMod.castHom (Nat.pow_dvd_pow 3 hN) (ZMod (3 ^ 1))
  let F₂ : Finset (ZMod (3 ^ N)) := Finset.univ.filter (fun y => φ y = 2)
  have h1_not_F2 : (1 : ZMod (3 ^ N)) ∉ F₂ := by
    simp only [F₂, Finset.mem_filter, Finset.mem_univ, true_and, map_one]
    decide
  have hF2_sum : ∑ y ∈ F₂, stationarySyracuseMeasure N y = 2 / 3 := by
    have heq : ∑ y ∈ F₂, stationarySyracuseMeasure N y =
        marginal3 N 1 hN (stationarySyracuseMeasure N) 2 := by
      unfold marginal3
      rw [← Finset.sum_filter]
    exact heq.trans hm.2.2
  have hsub_sum : stationarySyracuseMeasure N 1 + ∑ y ∈ F₂, stationarySyracuseMeasure N y ≤
      ∑ y : ZMod (3 ^ N), stationarySyracuseMeasure N y := by
    have hdisj : Disjoint {(1 : ZMod (3 ^ N))} F₂ := by simpa using h1_not_F2
    calc stationarySyracuseMeasure N 1 + ∑ y ∈ F₂, stationarySyracuseMeasure N y
        = ∑ y ∈ insert (1 : ZMod (3 ^ N)) F₂, stationarySyracuseMeasure N y := by
          rw [Finset.sum_insert h1_not_F2]
      _ ≤ ∑ y : ZMod (3 ^ N), stationarySyracuseMeasure N y :=
          Finset.sum_le_univ_sum_of_nonneg hpi.1
  have hpi1_lt : stationarySyracuseMeasure N 1 < 1 := by linarith [hpi.2]
  refine ⟨syrOddStep_one, hpi1_lt, fun p α hpsum hα => ?_⟩
  have hsplit : ∑ y : ZMod (3 ^ N), |p y - stationarySyracuseMeasure N y| =
      |p 1 - stationarySyracuseMeasure N 1| +
        ∑ y ∈ Finset.univ.erase (1 : ZMod (3 ^ N)), |p y - stationarySyracuseMeasure N y| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod (3 ^ N)))]
  have h1_ge : p 1 - stationarySyracuseMeasure N 1 ≤ |p 1 - stationarySyracuseMeasure N 1| :=
    le_abs_self _
  have hrest_ge : (∑ y ∈ Finset.univ.erase (1 : ZMod (3 ^ N)), (stationarySyracuseMeasure N y - p y)) ≤
      ∑ y ∈ Finset.univ.erase (1 : ZMod (3 ^ N)), |p y - stationarySyracuseMeasure N y| := by
    refine Finset.sum_le_sum fun y _ => ?_
    rw [abs_sub_comm (p y) (stationarySyracuseMeasure N y)]
    exact le_abs_self _
  have hrest_eq : ∑ y ∈ Finset.univ.erase (1 : ZMod (3 ^ N)), (stationarySyracuseMeasure N y - p y) =
      p 1 - stationarySyracuseMeasure N 1 := by
    rw [Finset.sum_sub_distrib]
    have hpi_e := Finset.add_sum_erase Finset.univ (stationarySyracuseMeasure N) (Finset.mem_univ (1 : ZMod (3 ^ N)))
    have hp_e := Finset.add_sum_erase Finset.univ p (Finset.mem_univ (1 : ZMod (3 ^ N)))
    linarith [hpi.2, hpsum]
  linarith

/-! ## 4. Stopped Geometric Continuation & Lock B Post-Exhaustion Dichotomy -/

/-- Absorbed mass distribution on `ZMod (3^N)` evolving via `syracuseRenewalOp N` once `x_s = 1`. -/
noncomputable def stoppedAbsorbedMass (N : ℕ) (Ω : Finset ℕ) (w : ℕ → ℝ) :
    ℕ → ZMod (3 ^ N) → ℝ
  | 0, y => ∑ x ∈ Ω, if Nat.iterate syrOddStep 0 x = 1 then (if (1 : ZMod (3 ^ N)) = y then w x else 0) else 0
  | s + 1, y => syracuseRenewalOp N (stoppedAbsorbedMass N Ω w s) y +
      ∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep s x ∧ Nat.iterate syrOddStep (s + 1) x = 1
        then (if (1 : ZMod (3 ^ N)) = y then w x else 0) else 0

/-- Stopped geometric continuation avoiding `1 → 1`: active (`1 < x_s`) orbits follow `syrOddStep`,
while absorbed orbits evolve by `syracuseRenewalOp N`. -/
noncomputable def stoppedCoupledDist (N : ℕ) (Ω : Finset ℕ) (w : ℕ → ℝ) (s : ℕ)
    (y : ZMod (3 ^ N)) : ℝ :=
  (∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep s x ∧
      ((Nat.iterate syrOddStep s x : ℕ) : ZMod (3 ^ N)) = y
      then w x else 0) +
    stoppedAbsorbedMass N Ω w s y

private lemma syrOddStep_iter_one_of_eq_one {x s t : ℕ} (h : Nat.iterate syrOddStep s x = 1) :
    Nat.iterate syrOddStep (s + t) x = 1 := by
  induction t with
  | zero => exact h
  | succ t ih => rw [← add_assoc, Function.iterate_succ_apply', ih, syrOddStep_one]

private lemma stoppedAbsorbedMass_nonneg (N : ℕ) (Ω : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ x ∈ Ω, 0 ≤ w x) : ∀ s y, 0 ≤ stoppedAbsorbedMass N Ω w s y
  | 0, y => Finset.sum_nonneg fun x hx => by
      split_ifs
      · exact hw x hx
      · exact le_rfl
      · exact le_rfl
  | s + 1, y => by
    refine add_nonneg (syracuseRenewalOp_nonneg N _ (stoppedAbsorbedMass_nonneg N Ω w hw s) y) ?_
    exact Finset.sum_nonneg fun x hx => by
      split_ifs
      · exact hw x hx
      · exact le_rfl
      · exact le_rfl

/-- **Declaration 11 (`stopped_syracuse_carry_regeneration_coupling`):**
Stopped geometric continuation `stoppedCoupledDist` avoiding `1 → 1`:
(a) preserves the probability simplex (`0 ≤ p` and `∑ y, p y = 1`) for every step `s`;
(b) agrees identically with the deterministic `syrOddStep` distribution on active (`1 < x_s`) orbits;
(c) once all trajectories are absorbed at step `s`, evolves purely by `syracuseRenewalOp N` and
    equals `stationarySyracuseMeasure N` identically after `N` further steps (`1 ≤ N`). -/
theorem stopped_syracuse_carry_regeneration_coupling (N : ℕ) (hN : 1 ≤ N)
    (Ω : Finset ℕ) (hΩ : ∀ x ∈ Ω, 1 ≤ x)
    (w : ℕ → ℝ) (hw_nn : ∀ x ∈ Ω, 0 ≤ w x) (hw_sum : ∑ x ∈ Ω, w x = 1) :
    (∀ s y, 0 ≤ stoppedCoupledDist N Ω w s y) ∧
    (∀ s, ∑ y : ZMod (3 ^ N), stoppedCoupledDist N Ω w s y = 1) ∧
    (∀ s, (∀ x ∈ Ω, 1 < Nat.iterate syrOddStep s x) →
      ∀ y, stoppedCoupledDist N Ω w s y =
        ∑ x ∈ Ω, if ((Nat.iterate syrOddStep s x : ℕ) : ZMod (3 ^ N)) = y then w x else 0) ∧
    (∀ s, (∀ x ∈ Ω, Nat.iterate syrOddStep s x = 1) →
      (∀ t, stoppedCoupledDist N Ω w (s + t) =
        (syracuseRenewalOp N)^[t] (stoppedCoupledDist N Ω w s)) ∧
      stoppedCoupledDist N Ω w (s + N) = stationarySyracuseMeasure N) := by
  have hnn : ∀ s y, 0 ≤ stoppedCoupledDist N Ω w s y := by
    intro s y
    refine add_nonneg ?_ (stoppedAbsorbedMass_nonneg N Ω w hw_nn s y)
    exact Finset.sum_nonneg fun x hx => by
      split_ifs
      · exact hw_nn x hx
      · exact le_rfl
  have hsum : ∀ s, ∑ y : ZMod (3 ^ N), stoppedCoupledDist N Ω w s y = 1 := by
    intro s
    have : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
    have hsplit_sum : ∀ t, ∑ y : ZMod (3 ^ N), stoppedCoupledDist N Ω w t y =
        (∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep t x then w x else 0) +
          ∑ y : ZMod (3 ^ N), stoppedAbsorbedMass N Ω w t y := by
      intro t
      unfold stoppedCoupledDist
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : 1 < Nat.iterate syrOddStep t x
      · simp [h1, eq_comm]
      · simp [h1]
    have habs_sum : ∀ t, ∑ y : ZMod (3 ^ N), stoppedAbsorbedMass N Ω w t y =
        ∑ x ∈ Ω, if Nat.iterate syrOddStep t x = 1 then w x else 0 := by
      intro t
      induction t with
      | zero =>
        unfold stoppedAbsorbedMass
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h1 : Nat.iterate syrOddStep 0 x = 1
        · simp only [h1, ↓reduceIte]
          simp [eq_comm]
        · simp only [h1, ↓reduceIte, Finset.sum_const_zero]
      | succ t ih =>
        have hstep : stoppedAbsorbedMass N Ω w (t + 1) = fun y =>
            syracuseRenewalOp N (stoppedAbsorbedMass N Ω w t) y +
              ∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep t x ∧ Nat.iterate syrOddStep (t + 1) x = 1
                then (if (1 : ZMod (3 ^ N)) = y then w x else 0) else 0 := by
          funext y; rfl
        rw [hstep, Finset.sum_add_distrib, syracuseRenewalOp_sum_eq, ih, Finset.sum_comm]
        have htail : (∑ x ∈ Ω, ∑ y : ZMod (3 ^ N),
            if 1 < Nat.iterate syrOddStep t x ∧ Nat.iterate syrOddStep (t + 1) x = 1
              then (if (1 : ZMod (3 ^ N)) = y then w x else 0) else 0) =
            ∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep t x ∧ Nat.iterate syrOddStep (t + 1) x = 1
              then w x else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs
          · simp [eq_comm]
          · simp
        rw [htail, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx_pos := syrOddStep_iter_pos (s := t) (hΩ x hx)
        by_cases ht1 : Nat.iterate syrOddStep t x = 1
        · have ht2 : Nat.iterate syrOddStep (t + 1) x = 1 :=
            syrOddStep_iter_one_of_eq_one (t := 1) ht1
          simp only [ht1, ht2, lt_self_iff_false, false_and, ↓reduceIte, add_zero]
        · have hgt : 1 < Nat.iterate syrOddStep t x := by omega
          by_cases hnext : Nat.iterate syrOddStep (t + 1) x = 1
          · simp only [ht1, hgt, hnext, and_self, ↓reduceIte, zero_add]
          · have hgt2 : 1 < Nat.iterate syrOddStep (t + 1) x := by
              have hx_pos2 := syrOddStep_iter_pos (s := t + 1) (hΩ x hx)
              omega
            simp only [ht1, hgt, hnext, and_false, ↓reduceIte, add_zero]
    rw [hsplit_sum s, habs_sum s, ← Finset.sum_add_distrib]
    calc ∑ x ∈ Ω, ((if 1 < Nat.iterate syrOddStep s x then w x else 0) +
            if Nat.iterate syrOddStep s x = 1 then w x else 0)
        = ∑ x ∈ Ω, w x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx_pos := syrOddStep_iter_pos (s := s) (hΩ x hx)
          by_cases h1 : Nat.iterate syrOddStep s x = 1
          · simp [h1]
          · have hgt : 1 < Nat.iterate syrOddStep s x := by omega
            simp [h1, hgt]
      _ = 1 := hw_sum
  refine ⟨hnn, hsum, ?_, ?_⟩
  · intro s hact y
    have habs_zero : ∀ t ≤ s, stoppedAbsorbedMass N Ω w t y = 0 := by
      intro t
      induction t generalizing y with
      | zero =>
        intro _h0
        unfold stoppedAbsorbedMass
        refine Finset.sum_eq_zero fun x hx => ?_
        have hgt : 1 < Nat.iterate syrOddStep 0 x := by
          by_contra hle
          have hx0 := hΩ x hx
          have hx1 : Nat.iterate syrOddStep 0 x = 1 := by simp at hle ⊢; omega
          have := hact x hx
          have h1s := syrOddStep_iter_one_of_eq_one (t := s) hx1
          simp at h1s; omega
        have hne : Nat.iterate syrOddStep 0 x ≠ 1 := by omega
        simp only [hne, ↓reduceIte]
      | succ t ih =>
        intro hts
        have hstep : stoppedAbsorbedMass N Ω w (t + 1) y =
            syracuseRenewalOp N (stoppedAbsorbedMass N Ω w t) y +
              ∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep t x ∧ Nat.iterate syrOddStep (t + 1) x = 1
                then (if (1 : ZMod (3 ^ N)) = y then w x else 0) else 0 := rfl
        rw [hstep]
        have hih_all : ∀ z, stoppedAbsorbedMass N Ω w t z = 0 := fun z => ih z (by omega)
        have hop0 : syracuseRenewalOp N (stoppedAbsorbedMass N Ω w t) y = 0 := by
          unfold syracuseRenewalOp
          exact Finset.sum_eq_zero fun x _ => by rw [hih_all x, zero_mul]
        have hsum0 : (∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep t x ∧ Nat.iterate syrOddStep (t + 1) x = 1
              then (if (1 : ZMod (3 ^ N)) = y then w x else 0) else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hne : Nat.iterate syrOddStep (t + 1) x ≠ 1 := by
            intro h1
            have h1s := syrOddStep_iter_one_of_eq_one (t := s - (t + 1)) h1
            rw [show t + 1 + (s - (t + 1)) = s by omega] at h1s
            have := hact x hx
            omega
          simp only [hne, and_false, ↓reduceIte]
        rw [hop0, hsum0, add_zero]
    unfold stoppedCoupledDist
    rw [habs_zero s le_rfl, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp [hact x hx]
  · intro s habs
    have hact_zero : ∀ t, ∀ y,
        (∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep (s + t) x ∧
            ((Nat.iterate syrOddStep (s + t) x : ℕ) : ZMod (3 ^ N)) = y then w x else 0) = 0 := by
      intro t y
      refine Finset.sum_eq_zero fun x hx => ?_
      have h1 : Nat.iterate syrOddStep (s + t) x = 1 :=
        syrOddStep_iter_one_of_eq_one (habs x hx)
      simp [h1]
    have hevol : ∀ t, stoppedAbsorbedMass N Ω w (s + t) =
        (syracuseRenewalOp N)^[t] (stoppedAbsorbedMass N Ω w s) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        funext y
        rw [← add_assoc, Function.iterate_succ_apply']
        have hstep : stoppedAbsorbedMass N Ω w (s + t + 1) y =
            syracuseRenewalOp N (stoppedAbsorbedMass N Ω w (s + t)) y +
              ∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep (s + t) x ∧
                  Nat.iterate syrOddStep (s + t + 1) x = 1
                then (if (1 : ZMod (3 ^ N)) = y then w x else 0) else 0 := rfl
        have hzero : (∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep (s + t) x ∧
            Nat.iterate syrOddStep (s + t + 1) x = 1
              then (if (1 : ZMod (3 ^ N)) = y then w x else 0) else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have h1 : Nat.iterate syrOddStep (s + t) x = 1 :=
            syrOddStep_iter_one_of_eq_one (habs x hx)
          simp [h1]
        rw [hstep, hzero, add_zero, ih]
    have hcoup_eq : ∀ t, stoppedCoupledDist N Ω w (s + t) =
        (syracuseRenewalOp N)^[t] (stoppedCoupledDist N Ω w s) := by
      intro t
      have hs0 : stoppedCoupledDist N Ω w s = stoppedAbsorbedMass N Ω w s := by
        funext y
        unfold stoppedCoupledDist
        have h0 := hact_zero 0 y
        simp only [add_zero] at h0
        rw [h0, zero_add]
      funext y
      change (∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep (s + t) x ∧
            ((Nat.iterate syrOddStep (s + t) x : ℕ) : ZMod (3 ^ N)) = y then w x else 0) +
          stoppedAbsorbedMass N Ω w (s + t) y =
        (syracuseRenewalOp N)^[t] (stoppedCoupledDist N Ω w s) y
      rw [hact_zero t y, zero_add, hs0, hevol t]
    refine ⟨hcoup_eq, ?_⟩
    rw [hcoup_eq N]
    exact syracuseRenewalOp_pow_eq_stationary_pi hN _ (hnn s) (hsum s)

/-- **Declaration 12 (`lock_b_post_exhaustion_decay_dichotomy`):**
Post-exhaustion dyadic-shell decay dichotomy:
(a) Active decay `dyadicShellDensity {n | ¬ P n} k ≤ C * 2^(-δ * k)` (`0 < C`, `0 < δ`) yields
    `HasDyadicShellDecay {n | ¬ P n} ∧ HasNatDensityOne P` (and bridges into
    `three_adic_resonance_isolation_to_nat_density_bridge` under power-saving `collisionEnergy`).
(b) Super-dyadic `δ > 1` non-dropping decay `card ≤ C * 2^((1 - δ) * k)` forces `0` shell
    exceptions for all `k ≥ k₀`, `HasNatDensityOne`, and bounded minimal shortcut cycle periods
    `minimalShortcutPeriod n ≤ S_max`. -/
theorem lock_b_post_exhaustion_decay_dichotomy :
    (∀ (P : ℕ → Prop) (C δ : ℝ) (k₁ : ℕ), 0 < C → 0 < δ →
      (∀ k ≥ k₁, dyadicShellDensity {n : ℕ | ¬ P n} k ≤ C * (2 : ℝ) ^ (-δ * (k : ℝ))) →
      HasDyadicShellDecay {n : ℕ | ¬ P n} ∧ HasNatDensityOne P) ∧
    (∀ (C δ : ℝ) (k₁ : ℕ), 0 < C → 1 < δ →
      (∀ k ≥ k₁,
        (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)).card : ℝ) ≤
          C * (2 : ℝ) ^ ((1 - δ) * (k : ℝ))) →
      (∃ k₀ ≥ k₁, ∀ k ≥ k₀,
        ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)).card = 0) ∧
      HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)) ∧
      ∃ S_max : ℕ, ∀ n S : ℕ, 1 ≤ n → 1 ≤ S →
        Nat.iterate collatzShortcut S n = n →
        (∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n) →
        minimalShortcutPeriod n ≤ S_max) := by
  constructor
  · intro P C δ k₁ hC hδ hshell
    let err : ℕ → ℝ := fun k => if k < k₁ then 1 else C * (2 : ℝ) ^ (-δ * (k : ℝ))
    have htend : Filter.Tendsto (fun k : ℕ => C * (2 : ℝ) ^ (-δ * (k : ℝ))) Filter.atTop (nhds 0) := by
      have hbase_lt : (2 : ℝ) ^ (-δ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _) hbase_lt
      have hmul := hpow.const_mul C
      rw [mul_zero] at hmul
      refine hmul.congr fun k => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have herr_tend : Filter.Tendsto err Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop] at htend ⊢
      intro r hr
      obtain ⟨M, hM⟩ := htend r hr
      refine ⟨max M k₁, fun k hk => ?_⟩
      have hk1 : ¬ (k < k₁) := by have := le_trans (le_max_right M k₁) hk; omega
      dsimp [err]
      simp only [hk1, ↓reduceIte]
      exact hM k (le_trans (le_max_left M k₁) hk)
    refine hasNatDensityOne_of_shell_energy_flattening P err herr_tend fun k => ?_
    generalize hE : ({n : ℕ | ¬ P n} : Set ℕ) = E
    dsimp [err]
    by_cases hk : k < k₁
    · simp only [hk, ↓reduceIte]
      unfold dyadicShellDensity
      rw [div_le_one (by positivity)]
      have hcard : (dyadicShell E k).card ≤ 2 ^ k := by
        calc (dyadicShell E k).card
            ≤ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card := Finset.card_filter_le _ _
          _ = 2 ^ k := by simp [Nat.pow_succ, Nat.mul_two]
      exact_mod_cast hcard
    · simp only [hk, ↓reduceIte]
      rw [← hE]
      exact hshell k (by omega)
  · intro C δ k₁ hC hδ hflat
    have hdiff_neg : 1 - δ < 0 := by linarith
    have htend : Filter.Tendsto (fun k : ℕ => C * (2 : ℝ) ^ ((1 - δ) * (k : ℝ)))
        Filter.atTop (nhds 0) := by
      have hbase_lt : (2 : ℝ) ^ (1 - δ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hdiff_neg
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _) hbase_lt
      have hmul := hpow.const_mul C
      rw [mul_zero] at hmul
      refine hmul.congr fun k => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨M, hM⟩ := htend 1 (by norm_num)
    let k₀ := max k₁ M
    have hzero : ∀ k ≥ k₀,
        ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)).card = 0 := by
      intro k hk
      have hk1 : k₁ ≤ k := le_trans (le_max_left k₁ M) hk
      have hkM : M ≤ k := le_trans (le_max_right k₁ M) hk
      have hbound := hflat k hk1
      have hlt1 := hM k hkM
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt1
      have hcard_lt : (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)).card : ℝ) < 1 :=
        lt_of_le_of_lt hbound hlt1
      have hnat : ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)).card < 1 := by
        exact_mod_cast hcard_lt
      omega
    have htail0 : ∀ k ≥ k₀,
        (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)).card : ℝ) ≤
          (2 : ℝ) ^ ((1 - δ) * (k : ℝ)) := by
      intro k hk
      rw [hzero k hk, Nat.cast_zero]
      positivity
    have hbridge := three_adic_resonance_isolation_to_nat_density_bridge 1 0 (by decide)
      (stationarySyracuseMeasure 1) (stationarySyracuseMeasure_prob 1).1
      (stationarySyracuseMeasure_prob 1).2 0
      (by
        have h1 := stationarySyracuseMeasure_one_vals
        unfold collisionEnergy
        have hu : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
        rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
          h1.1, h1.2.1, h1.2.2]
        norm_num)
      (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n))
      (fun k => if k < k₀ then 1 else 0)
      (by
        rw [Metric.tendsto_atTop]
        intro r hr
        exact ⟨k₀, fun k hk => by simp [show ¬ (k < k₀) by omega, hr]⟩)
      (fun k => by
        generalize hE : ({n : ℕ | ¬ ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)} : Set ℕ) = E
        by_cases hk : k < k₀
        · simp only [hk, ↓reduceIte]
          unfold dyadicShellDensity
          rw [div_le_one (by positivity)]
          have hcard : (dyadicShell E k).card ≤ 2 ^ k := by
            calc (dyadicShell E k).card
                ≤ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card := Finset.card_filter_le _ _
              _ = 2 ^ k := by simp [Nat.pow_succ, Nat.mul_two]
          exact_mod_cast hcard
        · simp only [hk, ↓reduceIte]
          unfold dyadicShellDensity
          have hsub : dyadicShell E k ⊆
              (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
                (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n) := by
            intro x hx
            rw [dyadicShell, Finset.mem_filter] at hx
            rw [Finset.mem_filter]
            refine ⟨hx.1, ?_⟩
            have hx2 := hx.2
            rw [← hE] at hx2
            dsimp at hx2
            push Not at hx2
            exact hx2.2
          have hc0 : (dyadicShell E k).card = 0 := by
            have hle := Finset.card_le_card hsub
            rw [hzero k (by omega)] at hle
            omega
          rw [hc0, Nat.cast_zero, zero_div])
      k₀ δ hδ htail0
    exact ⟨⟨k₀, le_max_left _ _, hzero⟩, hbridge.2.2.2.1, hbridge.2.2.2.2⟩

end PostTaoBridge.TwoThreeAdicResonanceDecoupling

