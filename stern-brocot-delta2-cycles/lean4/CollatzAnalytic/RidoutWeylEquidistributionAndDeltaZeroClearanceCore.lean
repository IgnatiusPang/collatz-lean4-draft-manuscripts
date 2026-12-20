/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.PascalPhysicalSupermartingaleAndQuietForcingBase
import CollatzAnalytic.QuietStreakDriftAndRidoutCapBase
import CollatzAnalytic.SchlickeweiOrderedSlackBase

/-!
# Ridout `100.000%` `δ = 0` Clearance & Weyl Equidistribution (`#601` Core)

Breaks `#595`'s `99.632%` `δ = 0` Mellin Cauchy-Schwarz ceiling cleanly to **`100.000%`** under
textbook 1957 Ridout (`n = 1` instantiation of `#598`'s existing `SchlickeweiSAdicSubspaceProp`
over `S = {∞, 2, 3}`):
- `ridout_pascalU2_tendsto_zero_odd`
- `ridout_muTwisted_tendsto_zero_all_nonzero`
- `ridout_cramer_collatz_weyl_equidistribution`
- `ridout_fixed_window_clearance_tendsto_zero` (`100.000%` fixed-window `[1, 2^K)` clearance)
- Principal declaration `#601`:
  `pascal_supermartingale_ridout_delta_zero_clearance_and_weyl_equidistribution_core`

Scientific scope: `Side A` conditional (`n = 1` Ridout) breakthrough at `δ = 0` (`99.632% → 100%`)
uniformly over `p ∈ (0, 1)`, `θ ∈ ℝ`, all odd `c ≠ 0`, and all fixed `r ≠ 0`. Explicitly **NOT**
a crossing of `#595`'s linear `δ = 0.06` `96.693%` ceiling (`DE-0257`) or a closure of the open
aperiodic Collatz core (`#596` / `#599`).
-/

namespace CollatzAnalytic.RidoutWeylEquidistributionAndDeltaZeroClearanceCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.TwistedL4ParallelogramAndSliceMomentBase
open CollatzAnalytic.SchlickeweiOrderedSlackBase
open CollatzAnalytic.PascalPhysicalSupermartingaleAndQuietForcingBase
open CollatzAnalytic.QuietStreakDriftAndRidoutCapBase

/-! ## 1. Finite-Sum Limit Helper -/

lemma finset_sum_tendsto_nhds {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (S : Finset α) (f : α → ℕ → β) (l : α → β)
    (h : ∀ a ∈ S, Filter.Tendsto (f a) Filter.atTop (nhds (l a))) :
    Filter.Tendsto (fun n => ∑ a ∈ S, f a n) Filter.atTop (nhds (∑ a ∈ S, l a)) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

/-! ## 2. Pointwise `U_B^{(2)} → 0`, Uniform `sup_θ |μ_{B,θ}(r)| → 0`, & Weyl Equidistribution -/

/-- **Ridout `100.000%` `δ = 0` Clearance on `pascalU2`:**
For every `p ∈ (0, 1)` and every odd `r : ℕ`, `pascalU2 p B 0 r → 0` as `B → ∞`. -/
theorem ridout_pascalU2_tendsto_zero_odd
    (hSch : SchlickeweiSAdicSubspaceProp)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {r : ℕ} (hr_odd : Odd r) :
    Filter.Tendsto (fun B : ℕ => pascalU2 p B 0 r) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hlam_pos : 0 < lamLoud p := lamLoud_pos hp0 hp1
  have hlam_lt : lamLoud p < 1 := lamLoud_lt_one hp0 hp1
  have hlog_lam_neg : Real.log (lamLoud p) < 0 := Real.log_neg hlam_pos hlam_lt
  set c_lam : ℝ := -Real.log (lamLoud p)
  have hclam_pos : 0 < c_lam := by linarith
  set T_need : ℝ := max 1 (Real.log (3 / η) / c_lam)
  have hTneed_pos : 0 < T_need := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set ε : ℝ := min (1 / 4 : ℝ) (1 / (32 * T_need))
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < 1 / 2 := by
    have : ε ≤ 1 / 4 := min_le_left _ _
    linarith
  obtain ⟨J_max, C_rad, hC_nn, hcap_all⟩ :=
    ridout_caps_quiet4_streaks_of_schlickewei hSch hr_odd hε_pos hε_lt
  set β : ℝ := 1 - p + p * Real.exp (-1)
  have hβ_pos : 0 < β := by dsimp only [β]; linarith [mul_pos hp0 (Real.exp_pos (-1))]
  have hβ_lt1 : β < 1 := by
    dsimp only [β]
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    nlinarith
  have htail_lim : Filter.Tendsto
      (fun B : ℕ => Real.exp (J_max : ℝ) * β ^ (2 * ((B - 9) / 4)))
      Filter.atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hβ_pos.le hβ_lt1
    have hsub : Filter.Tendsto (fun B : ℕ => 2 * ((B - 9) / 4)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop.mpr fun m => Filter.eventually_atTop.mpr ⟨2 * m + 12, fun B hB => ?_⟩
      omega
    simpa [mul_zero] using (hpow.comp hsub).const_mul (Real.exp (J_max : ℝ))
  have htail_ev : ∃ B₁ : ℕ, ∀ B ≥ B₁, Real.exp (J_max : ℝ) * β ^ (2 * ((B - 9) / 4)) < η / 2 := by
    rw [Metric.tendsto_atTop] at htail_lim
    obtain ⟨B₁, hB₁⟩ := htail_lim (η / 2) (by linarith)
    refine ⟨B₁, fun B hB => ?_⟩
    have := hB₁ B hB
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  obtain ⟨B₁, hB₁⟩ := htail_ev
  set B₂ : ℕ := max B₁ (max 64 (Nat.ceil (max (4 * (C_rad + 2) / ε) (32 * T_need))))
  refine ⟨B₂, fun B hB => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pascalU2_nonneg hp0.le hp1.le B 0 r)]
  set n_bot : ℕ := 8 + B % 2
  set T_tot : ℕ := (B - n_bot) / 2
  have hB_eq : B = 2 * T_tot + n_bot := by omega
  set s₀ : ℕ := T_tot / 2
  set T_rem : ℕ := T_tot - s₀
  set n_rem : ℕ := 2 * T_rem + n_bot
  have hB_split : B = 2 * s₀ + n_rem := by omega
  set d_max : ℕ := Nat.floor ((3 / 2 : ℝ) * ε * (B : ℝ) + C_rad)
  set γ : ℝ := (lamLoud p) ^ ((1 : ℝ) / ((d_max + 1 : ℕ) : ℝ))
  set M : ℝ := γ ^ ((T_rem : ℝ) - (d_max : ℝ))
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hlam_pos _
  have hγ_le1 : γ ≤ 1 := Real.rpow_le_one hlam_pos.le hlam_lt.le (by positivity)
  have hM_nn : 0 ≤ M := Real.rpow_nonneg hγ_pos.le _
  have hbase : ∀ j : ℕ, J_max < j → j ≤ 0 + 2 * s₀ → pascalU2 p n_rem j r ≤ M := by
    intro j hj_gt hj_ub
    have hdec := pascalU2_bounded_streak_decay hp0 hp1 r n_bot d_max (by omega) T_rem j
      (fun rem' hle j' hj1 hj2 => by
        have hfl := hcap_all B n_bot rem' j' (by omega) (by omega) (by omega) (by omega)
        exact Nat.le_floor hfl)
    refine hdec.trans ?_
    refine Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_le1 ?_
    have hfl := hcap_all B n_bot T_rem j (by omega) (by omega) hj_gt (by omega)
    have : (qAh r n_bot T_rem j : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast (Nat.le_floor hfl)
    linarith
  have hA := pascalU2_drift_tail_bound hp0.le hp1.le n_rem r J_max M hM_nn s₀ 0 hbase
  rw [← hB_split, Nat.cast_zero, sub_zero] at hA
  have htail_lt : Real.exp (J_max : ℝ) * β ^ (2 * s₀) < η / 2 := by
    have hle_s : 2 * ((B - 9) / 4) ≤ 2 * s₀ := by omega
    have hpow_le : β ^ (2 * s₀) ≤ β ^ (2 * ((B - 9) / 4)) :=
      pow_le_pow_of_le_one hβ_pos.le hβ_lt1.le hle_s
    have h1 := mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos (J_max : ℝ)).le
    exact h1.trans_lt (hB₁ B (le_trans (le_max_left _ _) hB))
  have hM_lt : M < η / 2 := by
    have hB_r : (4 * (C_rad + 2) / ε) ≤ (B : ℝ) := by
      have : Nat.ceil (max (4 * (C_rad + 2) / ε) (32 * T_need)) ≤ B :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hB)
      exact le_trans (le_max_left _ _) (le_trans (Nat.le_ceil _) (by exact_mod_cast this))
    have hd_ub : ((d_max + 1 : ℕ) : ℝ) ≤ 2 * ε * (B : ℝ) := by
      have hfl_le : (d_max : ℝ) ≤ (3 / 2 : ℝ) * ε * (B : ℝ) + C_rad := Nat.floor_le (by positivity)
      have hC_le : C_rad + 1 ≤ (1 / 2 : ℝ) * ε * (B : ℝ) := by
        have := (div_le_iff₀ hε_pos).mp hB_r; linarith
      push_cast; linarith
    have hT_lb : (B : ℝ) / 8 ≤ (T_rem : ℝ) - (d_max : ℝ) := by
      have hB64 : (64 : ℝ) ≤ (B : ℝ) := by
        exact_mod_cast (le_trans (le_max_left 64 _) (le_trans (le_max_right B₁ _) hB))
      have hT_nat : (B : ℝ) / 4 - 3 ≤ (T_rem : ℝ) := by
        have : B ≤ 4 * T_rem + 12 := by omega
        have : (B : ℝ) ≤ 4 * (T_rem : ℝ) + 12 := by exact_mod_cast this
        linarith
      have hε_t : ε ≤ 1 / (32 * T_need) := min_le_right _ _
      have hε_small : 2 * ε ≤ 1 / 16 := by
        have hT1 : (1 : ℝ) ≤ T_need := le_max_left _ _
        have : 1 / (32 * T_need) ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      have hd_le_ub : (d_max : ℝ) ≤ 2 * ε * (B : ℝ) := by
        have : (d_max : ℝ) ≤ ((d_max + 1 : ℕ) : ℝ) := by push_cast; linarith
        linarith
      have hd_small : (d_max : ℝ) ≤ (B : ℝ) / 16 := by nlinarith
      linarith
    have hexp_ge : T_need ≤ ((T_rem : ℝ) - (d_max : ℝ)) / ((d_max + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((d_max + 1 : ℕ) : ℝ))]
      have hε_t : ε ≤ 1 / (32 * T_need) := min_le_right _ _
      have hmul : T_need * (2 * ε * (B : ℝ)) ≤ (B : ℝ) / 16 := by
        have h1 : T_need * ε ≤ 1 / 32 := by
          have := mul_le_mul_of_nonneg_left hε_t hTneed_pos.le
          have hsimp : T_need * (1 / (32 * T_need)) = 1 / 32 := by
            field_simp [ne_of_gt hTneed_pos]
          linarith
        nlinarith
      have hmul2 := mul_le_mul_of_nonneg_left hd_ub hTneed_pos.le
      linarith
    have hlog_M : Real.log M ≤ -Real.log (3 / η) := by
      have hM_eq : M = (lamLoud p) ^ (((T_rem : ℝ) - (d_max : ℝ)) / ((d_max + 1 : ℕ) : ℝ)) := by
        dsimp only [M, γ]
        rw [← Real.rpow_mul hlam_pos.le]; congr 1; ring
      rw [hM_eq, Real.log_rpow hlam_pos]
      have hT_ge : Real.log (3 / η) / c_lam ≤ T_need := le_max_right _ _
      have := mul_le_mul_of_nonneg_right (hT_ge.trans hexp_ge) hclam_pos.le
      have hsimp : Real.log (3 / η) / c_lam * c_lam = Real.log (3 / η) :=
        div_mul_cancel₀ _ (ne_of_gt hclam_pos)
      rw [hsimp] at this
      dsimp only [c_lam] at this; linarith
    have hM_pos : 0 < M := Real.rpow_pos_of_pos hγ_pos _
    have hlog_lt : Real.log M < Real.log (η / 2) := by
      have h32 : Real.log (2 / η) < Real.log (3 / η) :=
        Real.log_lt_log (by positivity) (div_lt_div_of_pos_right (by norm_num) hη)
      have hinv : Real.log (η / 2) = -Real.log (2 / η) := by
        rw [show η / 2 = (2 / η)⁻¹ by field_simp [ne_of_gt hη], Real.log_inv]
      linarith
    exact (Real.log_lt_log_iff hM_pos (by linarith)).mp hlog_lt
  linarith

/-- **Ridout Uniform-in-`θ` Vanishing for All Non-Zero `r : ℤ`:**
For every `p ∈ (0, 1)` and `r : ℤ` with `r ≠ 0`, `sup_θ ‖muTwisted p B θ r‖ → 0` as `B → ∞`. -/
theorem ridout_muTwisted_tendsto_zero_all_nonzero
    (hSch : SchlickeweiSAdicSubspaceProp)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {r : ℤ} (hr : r ≠ 0) :
    ∀ η : ℝ, 0 < η → ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
      ∀ θ : ℝ, ‖muTwisted p B θ (r : ZMod (2 ^ B))‖ < η := by
  set n : ℕ := r.natAbs
  have hn_ne : n ≠ 0 := Int.natAbs_ne_zero.mpr hr
  set v : ℕ := n.factorization 2
  set r_odd : ℕ := n / 2 ^ v
  have hfac : n = 2 ^ v * r_odd := (Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)).symm
  have hr_odd : Odd r_odd := by
    have hnot2 : ¬ 2 ∣ r_odd := by
      intro hd
      have h2v1 : 2 ^ (v + 1) ∣ n := by
        rw [hfac, pow_succ]
        exact mul_dvd_mul_left _ hd
      have hle := (Nat.factorization_le_iff_dvd (by positivity) hn_ne).mpr h2v1 2
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.Prime.factorization_self (by decide : Nat.Prime 2), mul_one] at hle
      omega
    exact Nat.odd_iff.mpr (by omega)
  have hlim := ridout_pascalU2_tendsto_zero_odd hSch hp0 hp1 hr_odd
  intro η hη
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨B₁, hB₁⟩ := hlim η hη
  refine ⟨B₁ + v, fun B hB θ => ?_⟩
  have hred : ∃ θ' : ℝ,
      ‖muTwisted p B θ (r : ZMod (2 ^ B))‖ = ‖muTwisted p B θ' (n : ZMod (2 ^ B))‖ := by
    rcases Int.natAbs_eq r with hpos | hneg
    · refine ⟨θ, ?_⟩; congr 2
      have h' : r = (n : ℤ) := hpos
      rw [h', Int.cast_natCast]
    · refine ⟨-θ, ?_⟩
      have : (r : ZMod (2 ^ B)) = -(n : ZMod (2 ^ B)) := by
        have h' : r = -(n : ℤ) := hneg
        rw [h', Int.cast_neg, Int.cast_natCast]
      rw [this, norm_muTwisted_neg_eq]
  obtain ⟨θ', hθ'⟩ := hred
  rw [hθ']
  have hBeq : B = (B - v) + v := by omega
  rw [hBeq, hfac]
  have hle1 := norm_muTwisted_two_pow_mul_le hp0.le hp1.le (B - v) v θ' r_odd
  have hle2 := norm_muTwisted_le_pascalU2 hp0.le hp1.le (B - v) 0 r_odd θ'
  simp only [pow_zero, one_mul] at hle2
  have hlt := hB₁ (B - v) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pascalU2_nonneg hp0.le hp1.le (B - v) 0 r_odd)] at hlt
  exact (hle1.trans hle2).trans_lt hlt

/-- **Ridout Weyl Equidistribution of the Cramér-Tilted Collatz Preimage Measure:**
For every `p ∈ (0, 1)`, every odd offset `c : ℤ` (`c ≠ 0`), every finite frequency set `S : Finset ℤ`,
and every coefficient map `a : ℤ → ℂ`, the Cramér-tilted average of `∑_{r ∈ S} a_r e(r c z_B(w) / 2^B)`
converges to `a_0` (or `0` if `0 ∉ S`). -/
theorem ridout_cramer_collatz_weyl_equidistribution
    (hSch : SchlickeweiSAdicSubspaceProp)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {c : ℤ} (hc : c ≠ 0) (S : Finset ℤ) (a : ℤ → ℂ) :
    Filter.Tendsto
      (fun B : ℕ =>
        ∑ w : Fin B → Bool,
          ((p ^ finOnes B w * (1 - p) ^ (B - finOnes B w) : ℝ) : ℂ) *
            ∑ r ∈ S, a r * addCharB B (((r * c : ℤ) : ZMod (2 ^ B)) * zPreimage B w))
      Filter.atTop (nhds (if 0 ∈ S then a 0 else 0)) := by
  have hswap : ∀ B : ℕ,
      (∑ w : Fin B → Bool,
          ((p ^ finOnes B w * (1 - p) ^ (B - finOnes B w) : ℝ) : ℂ) *
            ∑ r ∈ S, a r * addCharB B (((r * c : ℤ) : ZMod (2 ^ B)) * zPreimage B w)) =
        ∑ r ∈ S, a r * muTwoAdic p B ((r * c : ℤ) : ZMod (2 ^ B)) := fun B => by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold muTwoAdic
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  simp_rw [hswap]
  have hterm : ∀ r ∈ S,
      Filter.Tendsto (fun B : ℕ => a r * muTwoAdic p B ((r * c : ℤ) : ZMod (2 ^ B)))
        Filter.atTop (nhds (if r = 0 then a 0 else 0)) := by
    intro r _
    by_cases hr0 : r = 0
    · subst hr0
      simp only [zero_mul, Int.cast_zero, ↓reduceIte]
      have hone : ∀ B : ℕ, muTwoAdic p B (0 : ZMod (2 ^ B)) = 1 := fun B => by
        rw [← muTwisted_zero_angle]
        induction B with
        | zero => simp
        | succ B ih =>
            rw [muTwisted_succ]
            simp only [map_zero, mul_zero, neg_zero, addCharB_zero, ih, mul_one,
              Complex.ofReal_zero, zero_mul, Complex.exp_zero]
            push_cast; ring
      simp_rw [hone, mul_one]
      exact tendsto_const_nhds
    · simp only [hr0, ↓reduceIte]
      have hrc : r * c ≠ 0 := mul_ne_zero hr0 hc
      have hmu_lim : Filter.Tendsto
          (fun B : ℕ => muTwoAdic p B ((r * c : ℤ) : ZMod (2 ^ B))) Filter.atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨B₀, hB₀⟩ := ridout_muTwisted_tendsto_zero_all_nonzero hSch hp0 hp1 hrc η hη
        refine ⟨B₀, fun B hB => ?_⟩
        rw [dist_zero_right, ← muTwisted_zero_angle]
        exact hB₀ B hB 0
      simpa [mul_zero] using hmu_lim.const_mul (a r)
  have hsum := finset_sum_tendsto_nhds S
    (fun r B => a r * muTwoAdic p B ((r * c : ℤ) : ZMod (2 ^ B)))
    (fun r => if r = 0 then a 0 else 0) hterm
  simpa [Finset.sum_ite_eq'] using hsum

/-- **`100.000%` Fixed-Window Physical Clearance (`δ = 0`):**
For every `p ∈ (0, 1)` and every fixed window width `K ≥ 1`,
`∑_{1 ≤ r < 2^K, 2 ∤ r} ‖μ_B(r)‖^2 → 0` as `B → ∞`. -/
theorem ridout_fixed_window_clearance_tendsto_zero
    (hSch : SchlickeweiSAdicSubspaceProp)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {K : ℕ} (_hK : 1 ≤ K) :
    Filter.Tendsto
      (fun B : ℕ =>
        ∑ j ∈ Finset.range (2 ^ (K - 1)),
          ‖muTwoAdic p B ((2 * j + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 2)
      Filter.atTop (nhds 0) := by
  have hterm : ∀ j ∈ Finset.range (2 ^ (K - 1)),
      Filter.Tendsto
        (fun B : ℕ => ‖muTwoAdic p B ((2 * j + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 2)
        Filter.atTop (nhds 0) := fun j _ => by
    have hlim : Filter.Tendsto
        (fun B : ℕ => ‖muTwoAdic p B ((2 * j + 1 : ℕ) : ZMod (2 ^ B))‖)
        Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨B₀, hB₀⟩ := ridout_muTwisted_tendsto_zero_all_nonzero hSch hp0 hp1
        (r := ((2 * j + 1 : ℕ) : ℤ)) (by omega) η hη
      refine ⟨B₀, fun B hB => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← muTwisted_zero_angle]
      simpa using hB₀ B hB 0
    simpa using hlim.pow 2
  simpa using finset_sum_tendsto_nhds (Finset.range (2 ^ (K - 1)))
    (fun j B => ‖muTwoAdic p B ((2 * j + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 2)
    (fun _ => (0 : ℝ)) hterm

/-! ## 3. Principal Declaration (`#601`) -/

/-- **Principal Declaration (`#601`):**
Bundles the unconditional `0`-axiom `D = 2` `θ`-invariant coherent Pascal physical supermartingale,
`muTwisted` `2^v` collapse, `h = 4` quiet-chain integer forcing & `86.4%` sibling ejection, and
(under `n = 1` Ridout via `#598`'s `SchlickeweiSAdicSubspaceProp`) uniform `sup_θ |μ_{B,θ}(r)| → 0`
for all `p ∈ (0, 1)` and `r ≠ 0`, full Weyl equidistribution for all odd `c ≠ 0`, and `100.000%`
fixed-window `[1, 2^K)` clearance at `δ = 0` (breaking `#595`'s `99.632%` `δ = 0` ceiling). -/
theorem pascal_supermartingale_ridout_delta_zero_clearance_and_weyl_equidistribution_core :
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ (n j r : ℕ) (θ : ℝ),
      0 ≤ pascalU2 p n j r ∧ pascalU2 p n j r ≤ 1 ∧
      ‖muTwisted p n θ ((3 : ZMod (2 ^ n))⁻¹ ^ j * (r : ZMod (2 ^ n)))‖ ≤ pascalU2 p n j r) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ (B v : ℕ) (θ : ℝ) (r : ℕ),
      ‖muTwisted p (B + v) θ (((2 ^ v * r : ℕ) : ZMod (2 ^ (B + v))))‖ ≤
        ‖muTwisted p B θ (r : ZMod (2 ^ B))‖) ∧
    (∀ (n j m r : ℕ), 6 ≤ n → m ≤ 2 →
      isQuiet4 (n + 2) j r = true → isQuiet4 n (j + m) r = true →
      signedRes (n + 2) j r = (3 : ℤ) ^ m * signedRes n (j + m) r) ∧
    (∀ (n j r : ℕ), 6 ≤ n → isQuiet4 (n + 2) j r = true →
      ¬ ((3 : ℤ) ∣ signedRes (n + 2) j r) →
      isQuiet4 n (j + 1) r = false ∧ isQuiet4 n (j + 2) r = false) ∧
    (SchlickeweiSAdicSubspaceProp →
      (∀ (p : ℝ), 0 < p → p < 1 → ∀ (r : ℤ), r ≠ 0 →
        ∀ η : ℝ, 0 < η → ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
          ∀ θ : ℝ, ‖muTwisted p B θ (r : ZMod (2 ^ B))‖ < η) ∧
      (∀ (p : ℝ), 0 < p → p < 1 → ∀ (c : ℤ), c ≠ 0 →
        ∀ (S : Finset ℤ) (a : ℤ → ℂ),
          Filter.Tendsto
            (fun B : ℕ =>
              ∑ w : Fin B → Bool,
                ((p ^ finOnes B w * (1 - p) ^ (B - finOnes B w) : ℝ) : ℂ) *
                  ∑ r ∈ S, a r * addCharB B (((r * c : ℤ) : ZMod (2 ^ B)) * zPreimage B w))
            Filter.atTop (nhds (if 0 ∈ S then a 0 else 0))) ∧
      (∀ (p : ℝ), 0 < p → p < 1 → ∀ (K : ℕ), 1 ≤ K →
        Filter.Tendsto
          (fun B : ℕ =>
            ∑ j ∈ Finset.range (2 ^ (K - 1)),
              ‖muTwoAdic p B ((2 * j + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 2)
          Filter.atTop (nhds 0))) :=
  ⟨fun _ hp0 hp1 n j r θ =>
     ⟨pascalU2_nonneg hp0 hp1 n j r,
      pascalU2_le_one hp0 hp1 n j r,
      norm_muTwisted_le_pascalU2 hp0 hp1 n j r θ⟩,
   fun _ hp0 hp1 B v θ r => norm_muTwisted_two_pow_mul_le hp0 hp1 B v θ r,
   fun _ _ _ _ hn hm hpar hchi => h4_parent_child_integer_forcing hn hm hpar hchi,
   fun _ _ _ hn hpar hndvd => h4_sibling_ejection_of_not_dvd_three hn hpar hndvd,
   fun hSch =>
     ⟨fun _ hp0 hp1 _ hr => ridout_muTwisted_tendsto_zero_all_nonzero hSch hp0 hp1 hr,
      fun _ hp0 hp1 _ hc S a => ridout_cramer_collatz_weyl_equidistribution hSch hp0 hp1 hc S a,
      fun _ hp0 hp1 _ hK => ridout_fixed_window_clearance_tendsto_zero hSch hp0 hp1 hK⟩⟩

end

end CollatzAnalytic.RidoutWeylEquidistributionAndDeltaZeroClearanceCore

/- APAF Bioinformatics | RidoutWeylEquidistributionAndDeltaZeroClearanceCore.lean | Approved | 2026-12-20 -/
