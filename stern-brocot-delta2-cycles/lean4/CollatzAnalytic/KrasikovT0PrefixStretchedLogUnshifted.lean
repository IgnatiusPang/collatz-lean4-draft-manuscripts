/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovT0PrefixStretchedLogHighShell
import CollatzAnalytic.KrasikovSubBudgetMprefLqBase
import CollatzAnalytic.KrasikovT0PrefixFlatteningUnshifted

/-!
# `CollatzAnalytic.KrasikovT0PrefixStretchedLogUnshifted`

Unconditional stretched-logarithmic (`C_q * exp(-c_q * (log b)^(5/3))`) and arbitrary
sublinear (`d ≤ c_ε * b^(1 - ε)`) upgrade of `T0-prefix-unshifted` on `p = 3`,
all `3 ∤ c`, `α = 1`, all `1 ≤ q < 2`, and all `ε > 0` (`SB #728`).

Exports:
- `p3_a1_t0_prefix_unshifted_subdouble_exp_sublinear`
- `p3_a1_t0_prefix_unshifted_stretched_log_sublinear`
- `p3_a1_t0_prefix_unshifted_stretched_log_nonvacuity_witness`
- `krasikov_t0_prefix_stretched_log_and_sublinear_core`

Scope limit: `collatz_conjecture_closed = false`, `wall3_q1_closed = false`.
Non-closing Side-A Category `L-A` milestone. Does not prove linear `d = θ * b`,
`p = 5` unfrozen flattening, `T2`, `Q1`, or the Collatz conjecture.

Zero `MeasureTheory`, zero `sorryAx`, zero `native_decide`/`Lean.ofReduceBool`,
zero `set_option maxHeartbeats`, and zero legacy hub imports (`#613`/`#614`/`#689`).
-/

namespace CollatzAnalytic.KrasikovT0PrefixStretchedLogUnshifted

noncomputable section

open scoped BigOperators Classical
open Complex Real CollatzLean CollatzAnalytic CollatzSynthesis CollatzSynthesis.Tier3BClosure
open CollatzAnalytic.KrasikovRawCarryMartingaleFlatteningBase
open CollatzAnalytic.KrasikovT0PrefixFlatteningBase
open CollatzAnalytic.KrasikovT0PrefixFlatteningShifted
open CollatzAnalytic.KrasikovT0PrefixFlatteningUnshifted
open CollatzAnalytic.KrasikovSubBudgetMprefLqBase
open CollatzAnalytic.KrasikovT0PrefixStretchedLogHighShell

/-! ## 1. Reusable `L^q`, Budget, and Sublinear Helpers -/

private lemma sl_stationary_lp_uniform_on_unit {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    ∃ C_hb : ℝ, 0 < C_hb ∧ ∀ b : ℕ, 1 ≤ b → lpNorm q (p3HbOnUnit c b) ≤ C_hb := by
  obtain ⟨C_stat, hCs_pos, hst⟩ := unconditional_stationary_lp_uniform_bound q hq1 hq2
  refine ⟨(2 / 3 : ℝ) ^ ((q - 1) / q) * C_stat ^ (1 / q), by positivity, fun b hb => ?_⟩
  have hmean : lpMean q (p3HbOnUnit c b) ≤ (2 / 3 : ℝ) ^ (q - 1) * C_stat := by
    have hφ := totient_three_pow_eq_two_thirds b hb
    have hsum_le : ∑ x : P3Unit b, |p3HbOnUnit c b x| ^ q ≤
        (2 / 3 : ℝ) ^ q * ∑ w : ZMod (3 ^ b), ((3 : ℝ) ^ b * syracIterDist b b w) ^ q := by
      refine (core_sum_p3Unit_le b
        (fun w => |(Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * w)| ^ q)
        fun _ => Real.rpow_nonneg (abs_nonneg _) q).trans_eq ?_
      have hreidx : ∑ w : ZMod (3 ^ b), |(Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * w)| ^ q =
          ∑ w : ZMod (3 ^ b), |(Nat.totient (3 ^ b) : ℝ) * syracIterDist b b w| ^ q :=
        Fintype.sum_equiv (shMulEquiv hc b) _ _ fun _ => rfl
      rw [hreidx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (syracIterDist_nonneg b b w)), hφ, mul_assoc,
          Real.mul_rpow (by norm_num) (mul_nonneg (by positivity) (syracIterDist_nonneg b b w))]
    unfold lpMean; rw [card_p3Unit b hb, hφ]
    calc _ ≤ ((2 / 3 : ℝ) ^ q * ∑ w : ZMod (3 ^ b), ((3 : ℝ) ^ b * syracIterDist b b w) ^ q) / ((2 / 3 : ℝ) * (3 : ℝ) ^ b) :=
            div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = (2 / 3 : ℝ) ^ (q - 1) * ((1 / (3 : ℝ) ^ b) * ∑ w : ZMod (3 ^ b), ((3 : ℝ) ^ b * syracIterDist b b w) ^ q) := by
            rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2 / 3), Real.rpow_one]; ring
      _ ≤ (2 / 3 : ℝ) ^ (q - 1) * C_stat := mul_le_mul_of_nonneg_left (hst b hb) (by positivity)
  exact (Real.rpow_le_rpow (lpMean_nonneg q _) hmean (by positivity)).trans_eq (by
    rw [Real.mul_rpow (by positivity) hCs_pos.le, ← Real.rpow_mul (by norm_num)]; congr 2; ring)

private lemma sl_lpNorm_le_of_lt {α : Type*} [Fintype α] [Nonempty α]
    {q q' : ℝ} (hq_pos : 0 < q) (hqq' : q < q') (f : α → ℝ) : lpNorm q f ≤ lpNorm q' f := by
  have hk : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hj := (convexOn_rpow ((one_le_div hq_pos).mpr hqq'.le)).map_sum_le
    (t := Finset.univ) (w := fun _ => (Fintype.card α : ℝ)⁻¹) (p := fun y => |f y| ^ q)
    (fun _ _ => inv_nonneg.mpr hk.le) (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hk.ne'])
    (fun _ _ => Set.mem_Ici.mpr (Real.rpow_nonneg (abs_nonneg _) q))
  simp only [smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div] at hj
  have hrew : (∑ y, (|f y| ^ q) ^ (q' / q)) = ∑ y, |f y| ^ q' :=
    Finset.sum_congr rfl fun _ _ => by rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hq_pos.ne']
  rw [hrew] at hj
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (lpMean_nonneg q f) _) hj (div_nonneg zero_le_one (by linarith : 0 ≤ q'))
  rwa [← Real.rpow_mul (lpMean_nonneg q f), show q' / q * (1 / q') = 1 / q by field_simp [(by linarith : q' ≠ 0), hq_pos.ne']] at h1

private lemma sl_budget_of_mdiv_gap {M_div : ℕ} (hM : 16 ≤ M_div) {q' s_gap δ : ℝ} (hs_pos : 0 < s_gap)
    (hsgap_eq : s_gap = ((2 : ℝ) ^ q' - 1) / (3 : ℝ) ^ (q' - 1))
    (hδ_eq : δ = Real.log s_gap / ((q' - 1) * Real.log 3)) (hδ_pos : 0 < δ) (hq'1 : 1 < q')
    {b d : ℕ} (hgap : (2 ^ (M_div - 7) * d) ^ M_div ≤ (b / 20) ^ (M_div - 7))
    (hb_ge : (1 / δ) ^ M_div ≤ (b : ℝ)) : (3 : ℝ) ^ ((q' - 1) * ((b + d : ℕ) : ℝ)) ≤ ((2 : ℝ) ^ q' - 1) ^ b := by
  have hb1 : 1 ≤ b := by
    by_contra h0; push Not at h0
    have : (b : ℝ) = 0 := by exact_mod_cast (by omega : b = 0)
    linarith [pow_pos (div_pos one_pos hδ_pos) M_div]
  have h1 : (d : ℝ) ^ M_div ≤ (b : ℝ) ^ (M_div - 7) := by
    exact_mod_cast ((Nat.pow_le_pow_left
      (by have := Nat.one_le_pow (M_div - 7) 2 (by decide); nlinarith : d ≤ 2 ^ (M_div - 7) * d) M_div).trans hgap).trans
      (Nat.pow_le_pow_left (Nat.div_le_self b 20) (M_div - 7))
  have hM_mul : (1 : ℝ) ≤ δ ^ M_div * (b : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hb_ge (pow_nonneg hδ_pos.le M_div)
    have hlhs : δ ^ M_div * (1 / δ) ^ M_div = 1 := by rw [one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero M_div hδ_pos.ne')]
    linarith [hmul, hlhs]
  have hδb7 : (1 : ℝ) ≤ δ ^ M_div * (b : ℝ) ^ 7 :=
    hM_mul.trans (mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ (by exact_mod_cast hb1 : (1 : ℝ) ≤ b) (by decide : 1 ≤ 7))
      (pow_nonneg hδ_pos.le M_div))
  have h2 : (d : ℝ) ^ M_div ≤ (δ * (b : ℝ)) ^ M_div := by
    rw [mul_pow]; calc (d : ℝ) ^ M_div ≤ 1 * (b : ℝ) ^ (M_div - 7) := by linarith
      _ ≤ (δ ^ M_div * (b : ℝ) ^ 7) * (b : ℝ) ^ (M_div - 7) := mul_le_mul_of_nonneg_right hδb7 (by positivity)
      _ = δ ^ M_div * (b : ℝ) ^ M_div := by rw [mul_assoc, ← pow_add, show 7 + (M_div - 7) = M_div by omega]
  have hd_le_δb : (d : ℝ) ≤ δ * (b : ℝ) := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : M_div ≠ 0)).mp h2
  have hlog_le : (d : ℝ) * ((q' - 1) * Real.log 3) ≤ (b : ℝ) * Real.log s_gap := by
    have hmul := mul_le_mul_of_nonneg_right hd_le_δb (mul_pos (by linarith : 0 < q' - 1) (Real.log_pos (by norm_num : (1 : ℝ) < 3))).le
    rw [hδ_eq] at hmul; field_simp [(by linarith : q' - 1 ≠ 0), (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'] at hmul ⊢; linarith
  have h3d : (3 : ℝ) ^ ((q' - 1) * (d : ℝ)) ≤ s_gap ^ b := by
    have h := Real.exp_le_exp.mpr hlog_le
    rwa [show (d : ℝ) * ((q' - 1) * Real.log 3) = Real.log 3 * ((q' - 1) * (d : ℝ)) by ring,
      show (b : ℝ) * Real.log s_gap = Real.log s_gap * (b : ℝ) by ring,
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), ← Real.rpow_def_of_pos hs_pos, Real.rpow_natCast] at h
  have hm := mul_le_mul_of_nonneg_left h3d (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) ((q' - 1) * (b : ℝ)))
  have hl : (3 : ℝ) ^ ((q' - 1) * (b : ℝ)) * (3 : ℝ) ^ ((q' - 1) * (d : ℝ)) = (3 : ℝ) ^ ((q' - 1) * ((b + d : ℕ) : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
  have hr : (3 : ℝ) ^ ((q' - 1) * (b : ℝ)) * s_gap ^ b = ((2 : ℝ) ^ q' - 1) ^ b := by
    rw [show (3 : ℝ) ^ ((q' - 1) * (b : ℝ)) = ((3 : ℝ) ^ (q' - 1)) ^ b by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ (q' - 1)) b, ← Real.rpow_mul (by norm_num)], ← mul_pow]
    congr 1; rw [hsgap_eq]; field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (q' - 1)).ne']
  linarith [hm, hl, hr]

private lemma sl_sublinear_implies_mdiv_gap {ε : ℝ} (hε : 0 < ε) :
    let M_div : ℕ := max 16 (Nat.ceil (7 / ε)); let c_ε : ℝ := 1 / (40 * (2 : ℝ) ^ (M_div - 7))
    ∀ b d : ℕ, 1 ≤ b → (d : ℝ) ≤ c_ε * (b : ℝ) ^ (1 - ε) → (2 ^ (M_div - 7) * d) ^ M_div ≤ (b / 20) ^ (M_div - 7) := by
  intro M_div c_ε b d hb hd
  have hM16 : 16 ≤ M_div := le_max_left _ _; have hM_pos : (0 : ℝ) < (M_div : ℝ) := by exact_mod_cast (by omega : 0 < M_div)
  have h7M_le : 7 / (M_div : ℝ) ≤ ε := by
    have hceil : 7 / ε ≤ (M_div : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 16 (Nat.ceil (7 / ε)))
    rw [div_le_iff₀ hM_pos]; linarith [(div_le_iff₀ hε).mp hceil]
  have hexp_eq : 1 - 7 / (M_div : ℝ) = ((M_div - 7 : ℕ) : ℝ) / (M_div : ℝ) := by
    rw [Nat.cast_sub (by omega : 7 ≤ M_div)]; field_simp [hM_pos.ne']; push_cast; ring
  have hexp_nn : 0 ≤ 1 - 7 / (M_div : ℝ) := by rw [hexp_eq]; positivity
  by_cases hb40 : b < 40
  · have hd0 : d = 0 := by
      have hb_r : (b : ℝ) ^ (1 - ε) ≤ (b : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hb : (1 : ℝ) ≤ b) (by linarith : 1 - ε ≤ 1)
      have h2_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (M_div - 7) := by
        exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) (by omega))
      have h1 : (d : ℝ) ≤ (b : ℝ) / (40 * (2 : ℝ) ^ (M_div - 7)) := by
        have h0 := hd.trans (mul_le_mul_of_nonneg_left hb_r (by positivity)); rwa [one_div_mul_eq_div] at h0
      have hd_lt : d < 1 := by exact_mod_cast lt_of_le_of_lt h1 ((div_lt_one (by positivity)).mpr
        ((by exact_mod_cast hb40 : (b : ℝ) < 40).trans (by linarith : (40 : ℝ) < 40 * (2 : ℝ) ^ (M_div - 7))))
      omega
    subst hd0; simp [zero_pow (by omega : M_div ≠ 0)]
  · have hb_div : (b : ℝ) / 40 ≤ ((b / 20 : ℕ) : ℝ) := by
      have hcast : (b : ℝ) ≤ 40 * ((b / 20 : ℕ) : ℝ) := by exact_mod_cast (by omega : b ≤ 40 * (b / 20))
      linarith
    have hbase : ((2 ^ (M_div - 7) * d : ℕ) : ℝ) ≤ ((b / 20 : ℕ) : ℝ) ^ (1 - 7 / (M_div : ℝ)) := by
      have h1 : ((2 ^ (M_div - 7) * d : ℕ) : ℝ) ≤ (1 / 40 : ℝ) * (b : ℝ) ^ (1 - 7 / (M_div : ℝ)) := by
        have hc : (2 : ℝ) ^ (M_div - 7) * c_ε = 1 / 40 := by dsimp [c_ε]; field_simp [pow_ne_zero (M_div - 7) (by norm_num : (2 : ℝ) ≠ 0)]
        push_cast; calc (2 : ℝ) ^ (M_div - 7) * (d : ℝ) ≤ (2 : ℝ) ^ (M_div - 7) * (c_ε * (b : ℝ) ^ (1 - ε)) :=
            mul_le_mul_of_nonneg_left hd (by positivity)
          _ = (1 / 40 : ℝ) * (b : ℝ) ^ (1 - ε) := by rw [← mul_assoc, hc]
          _ ≤ (1 / 40 : ℝ) * (b : ℝ) ^ (1 - 7 / (M_div : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hb : (1 : ℝ) ≤ b) (by linarith)) (by norm_num)
      have h40_rpow : (1 / 40 : ℝ) ≤ ((1 / 40 : ℝ)) ^ (1 - 7 / (M_div : ℝ)) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 40) (by norm_num)
          (by linarith [div_pos (by norm_num : (0 : ℝ) < 7) hM_pos] : 1 - 7 / (M_div : ℝ) ≤ 1)
      calc _ ≤ (1 / 40 : ℝ) * (b : ℝ) ^ (1 - 7 / (M_div : ℝ)) := h1
        _ ≤ (1 / 40 : ℝ) ^ (1 - 7 / (M_div : ℝ)) * (b : ℝ) ^ (1 - 7 / (M_div : ℝ)) := mul_le_mul_of_nonneg_right h40_rpow (by positivity)
        _ = ((b : ℝ) / 40) ^ (1 - 7 / (M_div : ℝ)) := by rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg b)]; congr 1; ring
        _ ≤ ((b / 20 : ℕ) : ℝ) ^ (1 - 7 / (M_div : ℝ)) := Real.rpow_le_rpow (by positivity) hb_div hexp_nn
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase M_div
    have hrhs : (((b / 20 : ℕ) : ℝ) ^ (1 - 7 / (M_div : ℝ))) ^ M_div = ((b / 20 : ℕ) : ℝ) ^ (M_div - 7) := by
      rw [← Real.rpow_natCast _ M_div, ← Real.rpow_mul (Nat.cast_nonneg _), hexp_eq, div_mul_cancel₀ _ hM_pos.ne', Real.rpow_natCast]
    rw [hrhs] at hpow; exact_mod_cast hpow

private lemma sl_mart_ok {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (b d : ℕ) (hb : 1 ≤ b) (x : P3Unit b) :
    (∑ c' : ZMod (3 ^ d), p3PrefDensityOnUnit c b d hb (x, c')) / (Fintype.card (ZMod (3 ^ d)) : ℝ) = p3HbOnUnit c b x := by
  unfold p3PrefDensityOnUnit p3HbOnUnit p3PrefDensity
  rw [← Finset.mul_sum, sh_pref_sum_eq hc b d hb x, ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
    totient_three_pow_eq_two_thirds (b + d) (by omega), totient_three_pow_eq_two_thirds b hb, pow_add]
  field_simp [pow_ne_zero d (by norm_num : (3 : ℝ) ≠ 0)]

private lemma sl_l1_eq_high_shell {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (b d : ℕ) (hb : 1 ≤ b) :
    (∑ y : P3Unit b × ZMod (3 ^ d), |p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1|) /
      (Fintype.card (P3Unit b × ZMod (3 ^ d)) : ℝ) ≤ ∑ w : ZMod (3 ^ (b + d)), ‖highShellProj b d (p3TwistedDist 1 b d 0) w‖ := by
  rw [sh_card_p3Unit_prod b d hb]
  have hsum_eq : ∑ y : P3Unit b × ZMod (3 ^ d), |p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1| ≤
      ∑ w : ZMod (3 ^ (b + d)), ‖p3TwistedDensity c b d 0 w - (Nat.totient (3 ^ b) : ℂ) *
        (syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w)) : ℂ)‖ := by
    rw [Fintype.sum_equiv (p3UnitLiftEquiv b d hb) _ (fun z => ‖p3TwistedDensity c b d 0 z.val - (Nat.totient (3 ^ b) : ℂ) *
        (syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * z.val)) : ℂ)‖) (fun y => by
      have hp_eq : projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * (p3UnitLiftEquiv b d hb y).val) =
          (c : ZMod (3 ^ b))⁻¹ * y.1.val := by
        rw [map_mul, sh_proj_inv_c hc b d]; congr 1; exact congrArg (fun p => p.1.val) ((p3UnitLiftEquiv b d hb).left_inv y)
      unfold p3PrefDensityOnUnit p3HbOnUnit p3TwistedDensity
      rw [hp_eq, p3TwistedDist_zero, show (Nat.totient (3 ^ (b + d)) : ℂ) * (p3PrefDist c b d _ : ℂ) -
          (Nat.totient (3 ^ b) : ℂ) * (syracIterDist b b _ : ℂ) = ((p3PrefDensity c b d _ -
          (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b _ : ℝ) : ℂ) by unfold p3PrefDensity; push_cast; ring, Complex.norm_real, Real.norm_eq_abs])]
    exact core_sum_p3Unit_le (b + d) _ fun _ => norm_nonneg _
  exact (div_le_div_of_nonneg_right hsum_eq (Nat.cast_nonneg _)).trans_eq (sh_avg_over_units_eq c hc b d hb).2

private lemma sl_d_eq_zero_of_lt_60 {M_div b d : ℕ} (hM : 16 ≤ M_div) (hb : b < 60)
    (hgap : (2 ^ (M_div - 7) * d) ^ M_div ≤ (b / 20) ^ (M_div - 7)) : d = 0 := by
  by_contra hd_ne
  have h1 : 512 ^ M_div ≤ (b / 20) ^ (M_div - 7) :=
    (Nat.pow_le_pow_left (le_trans (by decide : 512 ≤ 2 ^ 9)
      ((Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hd_ne)))) M_div).trans hgap
  have h2 := Nat.pow_le_pow_left (by omega : b / 20 ≤ 2) (M_div - 7)
  have h3 := Nat.pow_le_pow_left (by decide : 2 ≤ 512) M_div
  have h4 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : M_div - 7 < M_div); omega

private lemma sl_diff_d_zero {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (b : ℕ) (hb : 1 ≤ b) (y : P3Unit b × ZMod (3 ^ 0)) :
    p3PrefDensityOnUnit c b 0 hb y - p3HbOnUnit c b y.1 = 0 := by
  have hm := sl_mart_ok hc b 0 hb y.1
  have hss : Subsingleton (ZMod (3 ^ 0)) := by change Subsingleton (ZMod 1); infer_instance
  have huniv : (Finset.univ : Finset (ZMod (3 ^ 0))) = {y.2} := by
    ext z; exact ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim z y.2), fun _ => Finset.mem_univ _⟩
  rw [huniv, Finset.sum_singleton, ZMod.card, show ((3 ^ 0 : ℕ) : ℝ) = 1 by norm_num, div_one] at hm; linarith

private lemma sl_lpNorm_pref_q1 {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (b d : ℕ) (hb : 1 ≤ b) :
    lpNorm 1 (p3PrefDensityOnUnit c b d hb) ≤ 1 := by
  have : Nonempty (P3Unit b) := core_p3Unit_nonempty b hb; unfold lpNorm lpMean; simp only [one_div_one, Real.rpow_one]
  have hsum : ∑ y : P3Unit b × ZMod (3 ^ d), |p3PrefDensityOnUnit c b d hb y| = (Fintype.card (P3Unit b × ZMod (3 ^ d)) : ℝ) := by
    rw [Fintype.sum_prod_type]
    calc _ = ∑ x : P3Unit b, ∑ c' : ZMod (3 ^ d), p3PrefDensityOnUnit c b d hb (x, c') :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => abs_of_nonneg (p3PrefDensity_nonneg c b d _)
      _ = ∑ x : P3Unit b, (Fintype.card (ZMod (3 ^ d)) : ℝ) * p3HbOnUnit c b x := Finset.sum_congr rfl fun x _ => by
          have hm := sl_mart_ok hc b d hb x
          field_simp [show (Fintype.card (ZMod (3 ^ d)) : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero] at hm; linarith
      _ = (Fintype.card (ZMod (3 ^ d)) : ℝ) * ∑ x : P3Unit b, p3HbOnUnit c b x := by rw [← Finset.mul_sum]
      _ = _ := by rw [show ∑ x : P3Unit b, p3HbOnUnit c b x = (Fintype.card (P3Unit b) : ℝ) from sh_unit_Hb_avg_eq_one hc b hb, Fintype.card_prod]; push_cast; ring
  rw [hsum, div_self (by exact_mod_cast (Fintype.card_pos (α := P3Unit b × ZMod (3 ^ d))).ne')]

private lemma sl_pull_hb_eq_pref0 {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) {q' : ℝ} (b d : ℕ) (hb : 1 ≤ b) :
    lpNorm q' (fun y : P3Unit b × ZMod (3 ^ d) => p3HbOnUnit c b y.1) = lpNorm q' (p3PrefDensityOnUnit c b 0 hb) := by
  apply congrArg (· ^ (1 / q'))
  change (∑ y : P3Unit b × ZMod (3 ^ d), |p3HbOnUnit c b y.1| ^ q') / (Fintype.card (P3Unit b × ZMod (3 ^ d)) : ℝ) =
    (∑ y : P3Unit b × ZMod (3 ^ 0), |p3PrefDensityOnUnit c b 0 hb y| ^ q') / (Fintype.card (P3Unit b × ZMod (3 ^ 0)) : ℝ)
  have h0_eq : ∀ x : P3Unit b, ∀ z : ZMod (3 ^ 0), p3PrefDensityOnUnit c b 0 hb (x, z) = p3HbOnUnit c b x :=
    fun x z => sub_eq_zero.mp (sl_diff_d_zero hc b hb (x, z))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]
  simp_rw [h0_eq, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
  push_cast; field_simp [pow_ne_zero d (by norm_num : (3 : ℝ) ≠ 0)]

private lemma sl_nuExpect_carry_le {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) {q R : ℝ} (hq_gt : 1 < q) (hR : 0 ≤ R) (b d : ℕ) (hb : 1 ≤ b)
    (hdiff : lpNorm q (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) ≤ R) :
    nuExpect (p3HbOnUnit c b) (fun x => (d : ℝ) * condGamma 3 d q (rawCarry (p3HbOnUnit c b) (p3PrefDensityOnUnit c b d hb) x)) ≤
      (q / ((q - 1) * Real.log 3)) * R := by
  have : Nonempty (P3Unit b) := core_p3Unit_nonempty b hb
  by_cases hd0 : d = 0
  · subst hd0
    have hl0 : nuExpect (p3HbOnUnit c b) (fun x => ((0 : ℕ) : ℝ) * condGamma 3 0 q (rawCarry (p3HbOnUnit c b) (p3PrefDensityOnUnit c b 0 hb) x)) = 0 := by
      simp [nuExpect]
    rw [hl0]; exact mul_nonneg (div_nonneg (by linarith) (mul_nonneg (sub_nonneg.mpr hq_gt.le) (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le)) hR
  · exact (pref_carry_minkowski_jensen_c0_free (κ := P3Unit b) (γ := ZMod (3 ^ d)) (p := 3) (d := d) (by decide)
      (Nat.pos_of_ne_zero hd0) hq_gt (p3_unit_Hb_pos hc b hb) (fun y => p3PrefDensity_nonneg c b d (p3UnitLiftEquiv b d hb y).val)
      (sl_mart_ok hc b d hb)).trans (mul_le_mul_of_nonneg_left hdiff
        (div_nonneg (by linarith) (mul_nonneg (sub_nonneg.mpr hq_gt.le) (Real.log_pos (by norm_num)).le)))

private lemma sl_diff_lqp_le_of_budget {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) {q' : ℝ} (hq'1 : 1 < q') (hq'_hi : q' < 2)
    {b d : ℕ} (hb : 1 ≤ b) (hd_le_b : d ≤ b) (hbud_d : (3 : ℝ) ^ ((q' - 1) * ((b + d : ℕ) : ℝ)) ≤ ((2 : ℝ) ^ q' - 1) ^ b) :
    lpNorm q' (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) ≤ 2 * subBudgetConst q' * ((b + 1 : ℕ) : ℝ) ^ 2 := by
  have : Nonempty (P3Unit b) := core_p3Unit_nonempty b hb
  have hden_pos : 0 < ((2 : ℝ) ^ q' - 1) ^ b := pow_pos
    (by linarith [sb_two_rpow_sub_one_gt_three_rpow hq'1 hq'_hi, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (q' - 1)]) b
  have hbud_0 : (3 : ℝ) ^ ((q' - 1) * ((b + 0 : ℕ) : ℝ)) ≤ ((2 : ℝ) ^ q' - 1) ^ b := by
    rw [add_zero, show (3 : ℝ) ^ ((q' - 1) * (b : ℝ)) = ((3 : ℝ) ^ (q' - 1)) ^ b by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ (q' - 1)) b, ← Real.rpow_mul (by norm_num)]]
    exact pow_le_pow_left₀ (by positivity) (sb_two_rpow_sub_one_gt_three_rpow hq'1 hq'_hi).le b
  have hpref_lqp : lpNorm q' (p3PrefDensityOnUnit c b d hb) ≤ subBudgetConst q' * ((b + 1 : ℕ) : ℝ) ^ 2 := by
    have hd_d := (Real.rpow_le_rpow (by positivity) ((div_le_one hden_pos).mpr hbud_d) (by positivity)).trans_eq (Real.one_rpow (1 / q'))
    have hres := p3_a1_pref_subbudget_lq_poly_bound_with_factor hc hq'1 hq'_hi b d hb hd_le_b
    rwa [max_eq_left hd_d, mul_one] at hres
  have hhb_lqp : lpNorm q' (p3PrefDensityOnUnit c b 0 hb) ≤ subBudgetConst q' * ((b + 1 : ℕ) : ℝ) ^ 2 := by
    have hd_0 := (Real.rpow_le_rpow (by positivity) ((div_le_one hden_pos).mpr hbud_0) (by positivity)).trans_eq (Real.one_rpow (1 / q'))
    have hres := p3_a1_pref_subbudget_lq_poly_bound_with_factor hc hq'1 hq'_hi b 0 hb (Nat.zero_le b)
    rwa [max_eq_left hd_0, mul_one] at hres
  have hneg_eq : lpNorm q' (fun y : P3Unit b × ZMod (3 ^ d) => -p3HbOnUnit c b y.1) =
      lpNorm q' (fun y : P3Unit b × ZMod (3 ^ d) => p3HbOnUnit c b y.1) := by
    unfold lpNorm lpMean; congr 2; exact Finset.sum_congr rfl fun _ _ => by rw [abs_neg]
  calc lpNorm q' (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1)
      = lpNorm q' (fun y => p3PrefDensityOnUnit c b d hb y + (-p3HbOnUnit c b y.1)) := by simp_rw [sub_eq_add_neg]
    _ ≤ lpNorm q' (p3PrefDensityOnUnit c b d hb) + lpNorm q' (p3PrefDensityOnUnit c b 0 hb) :=
        (core_lpNorm_triangle hq'1.le _ _).trans_eq (by rw [hneg_eq, sl_pull_hb_eq_pref0 hc b d hb])
    _ ≤ 2 * subBudgetConst q' * ((b + 1 : ℕ) : ℝ) ^ 2 := by linarith [hpref_lqp, hhb_lqp]

private lemma sl_small_b_lqp_le {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) {q' : ℝ} (hq'1 : 1 < q') (hq'_hi : q' < 2)
    {B₀ b d : ℕ} (hb : 1 ≤ b) (hb_le : b ≤ B₀) (hd_le_b : d ≤ b) :
    lpNorm q' (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) ≤
      subBudgetConst q' * ((B₀ + 1 : ℕ) : ℝ) ^ 2 * ((3 : ℝ) ^ (2 * B₀) + 1) := by
  have : Nonempty (P3Unit b) := core_p3Unit_nonempty b hb
  let C_sub : ℝ := subBudgetConst q'; have hCsub_pos : 0 < C_sub := subBudgetConst_pos hq'1 hq'_hi
  have hneg_eq : lpNorm q' (fun y : P3Unit b × ZMod (3 ^ d) => -p3HbOnUnit c b y.1) =
      lpNorm q' (fun y : P3Unit b × ZMod (3 ^ d) => p3HbOnUnit c b y.1) := by
    unfold lpNorm lpMean; congr 2; exact Finset.sum_congr rfl fun _ _ => by rw [abs_neg]
  have hden_ge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ q' - 1) ^ b := one_le_pow₀
    (by linarith [sb_two_rpow_sub_one_gt_three_rpow hq'1 hq'_hi, Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 3) (by linarith : 0 ≤ q' - 1)])
  have hbud_0 : (3 : ℝ) ^ ((q' - 1) * ((b + 0 : ℕ) : ℝ)) ≤ ((2 : ℝ) ^ q' - 1) ^ b := by
    rw [add_zero, show (3 : ℝ) ^ ((q' - 1) * (b : ℝ)) = ((3 : ℝ) ^ (q' - 1)) ^ b by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ (q' - 1)) b, ← Real.rpow_mul (by norm_num)]]
    exact pow_le_pow_left₀ (by positivity) (sb_two_rpow_sub_one_gt_three_rpow hq'1 hq'_hi).le b
  have hhb_lqp : lpNorm q' (p3PrefDensityOnUnit c b 0 hb) ≤ C_sub * ((b + 1 : ℕ) : ℝ) ^ 2 := by
    have hd0 := (Real.rpow_le_rpow (by positivity) ((div_le_one (lt_of_lt_of_le zero_lt_one hden_ge1)).mpr hbud_0) (by positivity)).trans_eq (Real.one_rpow (1 / q'))
    have hres := p3_a1_pref_subbudget_lq_poly_bound_with_factor hc hq'1 hq'_hi b 0 hb (Nat.zero_le b)
    rwa [max_eq_left hd0, mul_one] at hres
  have hdiag_le : ((3 : ℝ) ^ ((q' - 1) * ((b + d : ℕ) : ℝ)) / ((2 : ℝ) ^ q' - 1) ^ b) ^ (1 / q') ≤ (3 : ℝ) ^ (2 * B₀) := by
    have hnum_le : (3 : ℝ) ^ ((q' - 1) * ((b + d : ℕ) : ℝ)) ≤ (3 : ℝ) ^ ((2 * B₀ : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : ((b + d : ℕ) : ℝ) ≤ ((2 * B₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : b + d ≤ 2 * B₀)
        nlinarith [show q' - 1 ≤ 1 by linarith])
    exact (Real.rpow_le_rpow (by positivity) ((div_le_self (by positivity) hden_ge1).trans hnum_le) (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by rw [Real.rpow_natCast]; exact one_le_pow₀ (by norm_num))
        (by rw [div_le_one (by linarith)]; linarith)).trans_eq (by rw [Real.rpow_one, Real.rpow_natCast]))
  have hqp_bd : lpNorm q' (p3PrefDensityOnUnit c b d hb) ≤ C_sub * ((b + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ (2 * B₀) :=
    (p3_a1_pref_subbudget_lq_poly_bound_with_factor hc hq'1 hq'_hi b d hb hd_le_b).trans
      (mul_le_mul_of_nonneg_left (max_le (one_le_pow₀ (by norm_num)) hdiag_le) (by positivity))
  have hbl2 : ((b + 1 : ℕ) : ℝ) ^ 2 ≤ ((B₀ + 1 : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : b + 1 ≤ B₀ + 1)) 2
  calc lpNorm q' (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1)
      = lpNorm q' (fun y => p3PrefDensityOnUnit c b d hb y + (-p3HbOnUnit c b y.1)) := by simp_rw [sub_eq_add_neg]
    _ ≤ lpNorm q' (p3PrefDensityOnUnit c b d hb) + lpNorm q' (p3PrefDensityOnUnit c b 0 hb) :=
        (core_lpNorm_triangle hq'1.le _ _).trans_eq (by rw [hneg_eq, sl_pull_hb_eq_pref0 hc b d hb])
    _ ≤ C_sub * ((b + 1 : ℕ) : ℝ) ^ 2 * ((3 : ℝ) ^ (2 * B₀) + 1) := by linarith [hqp_bd, hhb_lqp]
    _ ≤ C_sub * ((B₀ + 1 : ℕ) : ℝ) ^ 2 * ((3 : ℝ) ^ (2 * B₀) + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbl2 hCsub_pos.le) (by positivity)

private lemma sl_big_const_le_exp {c₁ kβ Csub β p A : ℝ} (hc1 : 0 < c₁) (hkβ : 0 ≤ kβ) (hCs : 0 < Csub)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hp0 : 0 ≤ p) (hA1 : 1 ≤ A) (hp : p ≤ kβ * A) :
    (2 : ℝ) ^ (p * (1 - β)) * (Real.exp (c₁ * p ^ ((5 : ℝ) / 2))) ^ (1 - β) * (2 * Csub) ^ β ≤
      Real.exp ((kβ + c₁ * kβ ^ ((5 : ℝ) / 2) + 2 * Csub) * A ^ ((5 : ℝ) / 2)) := by
  have hA_le : A ≤ A ^ ((5 : ℝ) / 2) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num : (1 : ℝ) ≤ 5 / 2)
  have h1_le : 1 ≤ A ^ ((5 : ℝ) / 2) := le_trans hA1 hA_le
  have h1m_pos : 0 < 1 - β := by linarith
  have hp2 : (2 : ℝ) ^ (p * (1 - β)) ≤ Real.exp (kβ * A ^ ((5 : ℝ) / 2)) := calc
    _ ≤ (Real.exp 1) ^ (p * (1 - β)) := Real.rpow_le_rpow (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) (mul_nonneg hp0 h1m_pos.le)
    _ = Real.exp (p * (1 - β)) := by rw [← Real.exp_mul, one_mul]
    _ ≤ Real.exp (kβ * A ^ ((5 : ℝ) / 2)) := Real.exp_le_exp.mpr <|
        (mul_le_of_le_one_right hp0 (by linarith)).trans (hp.trans (mul_le_mul_of_nonneg_left hA_le hkβ))
  have hChi : (Real.exp (c₁ * p ^ ((5 : ℝ) / 2))) ^ (1 - β) ≤ Real.exp (c₁ * kβ ^ ((5 : ℝ) / 2) * A ^ ((5 : ℝ) / 2)) := by
    rw [← Real.exp_mul]; apply Real.exp_le_exp.mpr
    have hp52 := (Real.rpow_le_rpow hp0 hp (by norm_num : (0 : ℝ) ≤ 5 / 2)).trans_eq (Real.mul_rpow hkβ (by linarith))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hp52 hc1.le) (by linarith : 1 - β ≤ 1) h1m_pos.le (by positivity)).trans_eq (by ring)
  have h2Cs : (2 * Csub) ^ β ≤ Real.exp (2 * Csub * A ^ ((5 : ℝ) / 2)) := calc
    _ ≤ (Real.exp (2 * Csub)) ^ β := Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp (2 * Csub)]) hβ0.le
    _ = Real.exp (2 * Csub * β) := by rw [← Real.exp_mul]
    _ ≤ Real.exp (2 * Csub * A ^ ((5 : ℝ) / 2)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hβ1.le.trans h1_le) (by positivity))
  calc _ ≤ Real.exp (kβ * A ^ ((5 : ℝ) / 2)) * Real.exp (c₁ * kβ ^ ((5 : ℝ) / 2) * A ^ ((5 : ℝ) / 2)) * Real.exp (2 * Csub * A ^ ((5 : ℝ) / 2)) :=
        mul_le_mul (mul_le_mul hp2 hChi (by positivity) (by positivity)) h2Cs (by positivity) (by positivity)
    _ = Real.exp ((kβ + c₁ * kβ ^ ((5 : ℝ) / 2) + 2 * Csub) * A ^ ((5 : ℝ) / 2)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-! ## 2. Sub-Doubly-Exponential Arbitrary-Sublinear `T0-prefix-unshifted` -/

/-- **Sub-doubly-exponential polynomial-in-`A` arbitrary-sublinear `T0-prefix-unshifted` (`SB #728`).** -/
theorem p3_a1_t0_prefix_unshifted_subdouble_exp_sublinear
    {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) {q ε : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) (_hε : 0 < ε) :
    let M_div : ℕ := max 16 (Nat.ceil (7 / ε))
    ∃ c_exp C_unif : ℝ, 0 < c_exp ∧ 0 < C_unif ∧
      (∀ A : ℕ, 1 ≤ A → ∀ b d : ℕ, ∀ hb : 1 ≤ b, (2 ^ (M_div - 7) * d) ^ M_div ≤ (b / 20) ^ (M_div - 7) →
        lpNorm q (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) ≤
          Real.exp (c_exp * (A : ℝ) ^ ((5 : ℝ) / 2)) / ((b + 1 : ℕ) : ℝ) ^ A ∧
        (1 < q → nuExpect (p3HbOnUnit c b) (fun x => (d : ℝ) * condGamma 3 d q (rawCarry (p3HbOnUnit c b) (p3PrefDensityOnUnit c b d hb) x)) ≤
          (q / ((q - 1) * Real.log 3)) * Real.exp (c_exp * (A : ℝ) ^ ((5 : ℝ) / 2)) / ((b + 1 : ℕ) : ℝ) ^ A)) ∧
      (∀ b d : ℕ, ∀ hb : 1 ≤ b, (2 ^ (M_div - 7) * d) ^ M_div ≤ (b / 20) ^ (M_div - 7) →
        lpNorm q (p3PrefDensityOnUnit c b d hb) ≤ C_unif) := by
  intro M_div; have hM16 : 16 ≤ M_div := le_max_left _ _
  obtain ⟨c₁, hc1_pos, hhi⟩ := p3_a1_pref_high_shell_twisted_l1_subdouble_exp_mdiv M_div hM16
  by_cases hqe : q = 1
  · subst hqe
    refine ⟨c₁ + 1, 1, by positivity, by norm_num, fun A hA1 b d hb hgap => ?_, fun b d hb _ => sl_lpNorm_pref_q1 hc b d hb⟩
    have : Nonempty (P3Unit b) := core_p3Unit_nonempty b hb
    refine ⟨?_, fun h => absurd rfl (ne_of_gt h)⟩
    by_cases h60 : 60 ≤ b
    · have hnorm1 : lpNorm 1 (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) =
          (∑ y : P3Unit b × ZMod (3 ^ d), |p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1|) /
            (Fintype.card (P3Unit b × ZMod (3 ^ d)) : ℝ) := by unfold lpNorm lpMean; simp [Real.rpow_one]
      have hbp : ((b + 1 : ℕ) : ℝ) ^ A ≤ (2 : ℝ) ^ A * (b : ℝ) ^ A :=
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : b + 1 ≤ 2 * b)) A).trans_eq (mul_pow _ _ _)
      have h2e : (2 : ℝ) ^ A ≤ Real.exp ((A : ℝ) ^ ((5 : ℝ) / 2)) :=
        (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) A).trans
          (by rw [← Real.exp_nat_mul, mul_one]; exact Real.exp_le_exp.mpr
                (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hA1 : (1 : ℝ) ≤ A) (by norm_num : (1 : ℝ) ≤ 5 / 2)))
      rw [hnorm1]; refine ((sl_l1_eq_high_shell hc b d hb).trans (hhi A hA1 b d h60 hgap 0)).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc Real.exp (c₁ * (A : ℝ) ^ ((5 : ℝ) / 2)) * ((b + 1 : ℕ) : ℝ) ^ A
          ≤ Real.exp (c₁ * (A : ℝ) ^ ((5 : ℝ) / 2)) * ((2 : ℝ) ^ A * (b : ℝ) ^ A) := mul_le_mul_of_nonneg_left hbp (by positivity)
        _ ≤ (Real.exp (c₁ * (A : ℝ) ^ ((5 : ℝ) / 2)) * Real.exp ((A : ℝ) ^ ((5 : ℝ) / 2))) * (b : ℝ) ^ A := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2e (by positivity)) (by positivity)
        _ = Real.exp ((c₁ + 1) * (A : ℝ) ^ ((5 : ℝ) / 2)) * (b : ℝ) ^ A := by rw [← Real.exp_add]; congr 2; ring
    · have hd0 : d = 0 := sl_d_eq_zero_of_lt_60 hM16 (Nat.lt_of_not_ge h60) hgap
      subst hd0; simp [lpNorm, lpMean, sl_diff_d_zero hc b hb]; positivity
  · have hq_gt1 : 1 < q := lt_of_le_of_ne hq1 (Ne.symm hqe)
    set q' : ℝ := (q + 2) / 2
    have hq'_lo : q < q' := by dsimp [q']; linarith
    have hq'_hi : q' < 2 := by dsimp [q']; linarith
    have hq'1 : 1 < q' := by dsimp [q']; linarith
    let C_sub : ℝ := subBudgetConst q'
    have hCsub_pos : 0 < C_sub := subBudgetConst_pos hq'1 hq'_hi
    obtain ⟨C_hb, hChb_pos, hhb_bd⟩ := sl_stationary_lp_uniform_on_unit hc hq_gt1 hq2
    set β : ℝ := q' * (q - 1) / (q * (q' - 1))
    have hβ_pos : 0 < β := div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
    have h1mβ_pos : 0 < 1 - β := by
      dsimp [β]; rw [show 1 - q' * (q - 1) / (q * (q' - 1)) = (q' - q) / (q * (q' - 1)) by
        field_simp [(by linarith : q ≠ 0), (by linarith : q' - 1 ≠ 0)]; ring]
      exact div_pos (by linarith) (mul_pos (by linarith) (by linarith))
    have hβ_lt1 : β < 1 := by linarith
    set s_gap : ℝ := ((2 : ℝ) ^ q' - 1) / (3 : ℝ) ^ (q' - 1)
    have hsgap_gt1 : 1 < s_gap := (one_lt_div (Real.rpow_pos_of_pos (by norm_num) _)).mpr (sb_two_rpow_sub_one_gt_three_rpow hq'1 hq'_hi)
    set δ : ℝ := Real.log s_gap / ((q' - 1) * Real.log 3)
    have hδ_pos : 0 < δ := div_pos (Real.log_pos hsgap_gt1) (mul_pos (by linarith) (Real.log_pos (by norm_num)))
    let B₀ : ℕ := max 60 (Nat.ceil ((1 / δ) ^ M_div) + 1); let k_β : ℕ := Nat.ceil (3 / (1 - β)) + 2
    let c_big : ℝ := (k_β : ℝ) + c₁ * (k_β : ℝ) ^ ((5 : ℝ) / 2) + 2 * C_sub
    let c_small : ℝ := ((B₀ + 1 : ℕ) : ℝ) + C_sub * ((B₀ + 1 : ℕ) : ℝ) ^ 2 * ((3 : ℝ) ^ (2 * B₀) + 1)
    let c_exp : ℝ := max c_big c_small; let C_unif : ℝ := Real.exp c_exp + C_hb
    have hdiff_all : ∀ A : ℕ, 1 ≤ A → ∀ b d : ℕ, ∀ hb : 1 ≤ b, (2 ^ (M_div - 7) * d) ^ M_div ≤ (b / 20) ^ (M_div - 7) →
        lpNorm q (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) ≤
          Real.exp (c_exp * (A : ℝ) ^ ((5 : ℝ) / 2)) / ((b + 1 : ℕ) : ℝ) ^ A := fun A hA1 b d hb hgap => by
      have : Nonempty (P3Unit b) := core_p3Unit_nonempty b hb
      have hA_r1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
      have hA_le_52 : (A : ℝ) ≤ (A : ℝ) ^ ((5 : ℝ) / 2) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hA_r1 (by norm_num : (1 : ℝ) ≤ 5 / 2)
      have h1_le_52 : (1 : ℝ) ≤ (A : ℝ) ^ ((5 : ℝ) / 2) := le_trans hA_r1 hA_le_52
      let p_deg : ℕ := Nat.ceil (((A : ℝ) + 2 * β) / (1 - β)) + 1; have hp1 : 1 ≤ p_deg := by omega
      have hexp_ok : 2 * β - (p_deg : ℝ) * (1 - β) ≤ -(A : ℝ) := by
        linarith [(div_le_iff₀ h1mβ_pos).mp ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _ : _ ≤ (p_deg : ℝ)))]
      have hp_le_kA : (p_deg : ℝ) ≤ (k_β : ℝ) * (A : ℝ) := by
        have h1 : ((A : ℝ) + 2 * β) / (1 - β) ≤ (3 / (1 - β)) * (A : ℝ) := by
          rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) h1mβ_pos.le
        have h2 : (Nat.ceil (((A : ℝ) + 2 * β) / (1 - β)) : ℝ) ≤ (Nat.ceil (3 / (1 - β)) : ℝ) * (A : ℝ) + 1 := by
          have hc1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ ((A : ℝ) + 2 * β) / (1 - β))
          have h3 : 3 / (1 - β) ≤ (Nat.ceil (3 / (1 - β)) : ℝ) := Nat.le_ceil _; nlinarith [h1, h3, hA_r1]
        dsimp [p_deg, k_β]; push_cast; nlinarith [h2, hA_r1]
      let f : P3Unit b × ZMod (3 ^ d) → ℝ := fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1
      have hd_le_b : d ≤ b := by have := sl_gap_implies_40d_le_b hM16 hgap; omega
      by_cases hbig : B₀ ≤ b
      · have hb60 : 60 ≤ b := le_trans (le_max_left _ _) hbig
        have hb_ge_δ : (1 / δ) ^ M_div ≤ (b : ℝ) := (Nat.le_ceil _).trans (by
          exact_mod_cast (by have := le_trans (le_max_right _ _) hbig; omega : Nat.ceil ((1 / δ) ^ M_div) ≤ b))
        have hbud_d := sl_budget_of_mdiv_gap hM16 (by linarith) rfl rfl hδ_pos hq'1 hgap hb_ge_δ
        have hLqp := sl_diff_lqp_le_of_budget hc hq'1 hq'_hi hb hd_le_b hbud_d
        let C_hi : ℝ := Real.exp (c₁ * (p_deg : ℝ) ^ ((5 : ℝ) / 2))
        have hint := sb_holder_interp_l1_lqp (fun y => |f y|) (fun _ => abs_nonneg _) hq_gt1 hq'_lo (by positivity)
          (Mqp := 2 * C_sub * ((b + 1 : ℕ) : ℝ) ^ 2) (by positivity)
          ((sl_l1_eq_high_shell hc b d hb).trans (hhi p_deg hp1 b d hb60 hgap 0)) (by simpa [lpNorm, lpMean, abs_abs] using hLqp)
        have hb1_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
        have h1 : (C_hi / (b : ℝ) ^ p_deg) ^ (1 - β) = C_hi ^ (1 - β) * (b : ℝ) ^ (-(p_deg : ℝ) * (1 - β)) := by
          rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast (b : ℝ) p_deg,
            ← Real.rpow_mul (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity)]; ring_nf
        have h2 : (2 * C_sub * ((b + 1 : ℕ) : ℝ) ^ 2) ^ β = (2 * C_sub) ^ β * ((b + 1 : ℕ) : ℝ) ^ (2 * β) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((b + 1 : ℕ) : ℝ) 2, ← Real.rpow_mul hb1_pos.le]; push_cast; rfl
        have hle_b : (b : ℝ) ^ (-(p_deg : ℝ) * (1 - β)) ≤ (2 : ℝ) ^ ((p_deg : ℝ) * (1 - β)) * ((b + 1 : ℕ) : ℝ) ^ (-(p_deg : ℝ) * (1 - β)) :=
          (Real.rpow_le_rpow_of_nonpos (div_pos hb1_pos (by norm_num : (0 : ℝ) < 2))
            ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by exact_mod_cast (by omega : b + 1 ≤ b * 2)))
            (by nlinarith : -(p_deg : ℝ) * (1 - β) ≤ 0)).trans_eq (by
              rw [Real.div_rpow hb1_pos.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
                show -(-(p_deg : ℝ) * (1 - β)) = (p_deg : ℝ) * (1 - β) by ring, mul_comm])
        have hcomb : ((b + 1 : ℕ) : ℝ) ^ (-(p_deg : ℝ) * (1 - β)) * ((b + 1 : ℕ) : ℝ) ^ (2 * β) ≤ 1 / ((b + 1 : ℕ) : ℝ) ^ A := by
          rw [← Real.rpow_add hb1_pos, one_div, ← Real.rpow_natCast ((b + 1 : ℕ) : ℝ) A, ← Real.rpow_neg hb1_pos.le]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos b) (by linarith)
        have hC_big_le : (2 : ℝ) ^ ((p_deg : ℝ) * (1 - β)) * C_hi ^ (1 - β) * (2 * C_sub) ^ β ≤
            Real.exp (c_exp * (A : ℝ) ^ ((5 : ℝ) / 2)) :=
          (sl_big_const_le_exp hc1_pos (Nat.cast_nonneg k_β) hCsub_pos hβ_pos hβ_lt1 (Nat.cast_nonneg p_deg) hA_r1 hp_le_kA).trans
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left c_big c_small) (by positivity)))
        have h0 : lpNorm q f ≤ C_hi ^ (1 - β) * (2 * C_sub) ^ β * ((b : ℝ) ^ (-(p_deg : ℝ) * (1 - β)) * ((b + 1 : ℕ) : ℝ) ^ (2 * β)) :=
          hint.trans_eq (by change (C_hi / (b : ℝ) ^ p_deg) ^ (1 - β) * (2 * C_sub * ((b + 1 : ℕ) : ℝ) ^ 2) ^ β = _; rw [h1, h2]; ring)
        calc lpNorm q f
            ≤ ((2 : ℝ) ^ ((p_deg : ℝ) * (1 - β)) * C_hi ^ (1 - β) * (2 * C_sub) ^ β) *
                (((b + 1 : ℕ) : ℝ) ^ (-(p_deg : ℝ) * (1 - β)) * ((b + 1 : ℕ) : ℝ) ^ (2 * β)) :=
              (h0.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle_b (by positivity)) (by positivity))).trans_eq (by ring)
          _ ≤ Real.exp (c_exp * (A : ℝ) ^ ((5 : ℝ) / 2)) * (1 / ((b + 1 : ℕ) : ℝ) ^ A) := mul_le_mul hC_big_le hcomb (by positivity) (by positivity)
          _ = _ := by ring
      · have hb_le : b ≤ B₀ := Nat.le_of_lt (Nat.lt_of_not_ge hbig)
        have hsm := (sl_lpNorm_le_of_lt (by linarith) hq'_lo f).trans (sl_small_b_lqp_le hc hq'1 hq'_hi hb hb_le hd_le_b)
        have hblA := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : b + 1 ≤ B₀ + 1) : ((b + 1 : ℕ) : ℝ) ≤ (B₀ + 1 : ℕ)) A
        have hB1e : ((B₀ + 1 : ℕ) : ℝ) ^ A ≤ Real.exp (((B₀ + 1 : ℕ) : ℝ) * (A : ℝ)) :=
          (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((B₀ + 1 : ℕ) : ℝ)] : ((B₀ + 1 : ℕ) : ℝ) ≤ Real.exp ((B₀ + 1 : ℕ) : ℝ)) A).trans_eq
            (by rw [← Real.exp_nat_mul, mul_comm])
        set K_sm : ℝ := C_sub * ((B₀ + 1 : ℕ) : ℝ) ^ 2 * ((3 : ℝ) ^ (2 * B₀) + 1)
        refine hsm.trans ((le_div_iff₀ (by positivity)).mpr ?_)
        calc K_sm * ((b + 1 : ℕ) : ℝ) ^ A ≤ K_sm * ((B₀ + 1 : ℕ) : ℝ) ^ A := mul_le_mul_of_nonneg_left hblA (by dsimp [K_sm]; positivity)
          _ ≤ Real.exp K_sm * Real.exp (((B₀ + 1 : ℕ) : ℝ) * (A : ℝ)) := mul_le_mul (by linarith [Real.add_one_le_exp K_sm]) hB1e (by positivity) (by positivity)
          _ = Real.exp (K_sm + ((B₀ + 1 : ℕ) : ℝ) * (A : ℝ)) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (c_small * (A : ℝ) ^ ((5 : ℝ) / 2)) := Real.exp_le_exp.mpr <| by
              dsimp [c_small, K_sm]; rw [add_mul, add_comm]
              exact add_le_add (mul_le_mul_of_nonneg_left hA_le_52 (by positivity)) (le_mul_of_one_le_right (by positivity) h1_le_52)
          _ ≤ Real.exp (c_exp * (A : ℝ) ^ ((5 : ℝ) / 2)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    refine ⟨c_exp, C_unif, lt_of_lt_of_le (by dsimp [c_big]; positivity) (le_max_left _ _), by dsimp [C_unif]; positivity,
      fun A hA1 b d hb hgap => ⟨hdiff_all A hA1 b d hb hgap, fun hq_gt => (sl_nuExpect_carry_le hc hq_gt (by positivity) b d hb (hdiff_all A hA1 b d hb hgap)).trans_eq (by ring)⟩,
      fun b d hb hgap => ?_⟩
    have : Nonempty (P3Unit b) := core_p3Unit_nonempty b hb
    have hpull : lpNorm q (fun y : P3Unit b × ZMod (3 ^ d) => p3HbOnUnit c b y.1) = lpNorm q (p3HbOnUnit c b) := by
      apply congrArg (· ^ (1 / q))
      change (∑ y : P3Unit b × ZMod (3 ^ d), |p3HbOnUnit c b y.1| ^ q) / (Fintype.card (P3Unit b × ZMod (3 ^ d)) : ℝ) =
        (∑ x : P3Unit b, |p3HbOnUnit c b x| ^ q) / (Fintype.card (P3Unit b) : ℝ)
      rw [Fintype.sum_prod_type, Fintype.card_prod, ZMod.card]; simp_rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
      push_cast; field_simp [pow_ne_zero d (by norm_num : (3 : ℝ) ≠ 0)]
    have h1 := (hdiff_all 1 le_rfl b d hb hgap).trans (by
      simp only [Nat.cast_one, Real.one_rpow, mul_one, pow_one]; exact div_le_self (Real.exp_pos _).le (by exact_mod_cast (by omega : 1 ≤ b + 1)))
    rw [show p3PrefDensityOnUnit c b d hb = fun y => (p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) + p3HbOnUnit c b y.1 from funext fun _ => by ring]
    exact (core_lpNorm_triangle hq1 _ _).trans (by rw [hpull]; dsimp [C_unif]; linarith [h1, hhb_bd b hb])

/-! ## 3. Stretched-Logarithmic Arbitrary-Sublinear `T0-prefix-unshifted` -/

/-- **Unconditional stretched-logarithmic arbitrary-sublinear `T0-prefix-unshifted` (`SB #728`).** -/
theorem p3_a1_t0_prefix_unshifted_stretched_log_sublinear
    {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) {q ε : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) (hε : 0 < ε) :
    ∃ c_ε C_q c_q C_unif : ℝ, 0 < c_ε ∧ 0 < C_q ∧ 0 < c_q ∧ 0 < C_unif ∧
      ∀ b d : ℕ, ∀ hb : 2 ≤ b, (d : ℝ) ≤ c_ε * (b : ℝ) ^ (1 - ε) →
      lpNorm q (fun y => p3PrefDensityOnUnit c b d (by omega) y - p3HbOnUnit c b y.1) ≤
        C_q * Real.exp (-c_q * (Real.log (b : ℝ)) ^ ((5 : ℝ) / 3)) ∧
      lpNorm q (p3PrefDensityOnUnit c b d (by omega)) ≤ C_unif ∧
      (1 < q → nuExpect (p3HbOnUnit c b) (fun x => (d : ℝ) * condGamma 3 d q (rawCarry (p3HbOnUnit c b) (p3PrefDensityOnUnit c b d (by omega)) x)) ≤
        C_q * Real.exp (-c_q * (Real.log (b : ℝ)) ^ ((5 : ℝ) / 3))) := by
  let M_div : ℕ := max 16 (Nat.ceil (7 / ε)); have hM16 : 16 ≤ M_div := le_max_left _ _
  let c_ε : ℝ := 1 / (40 * (2 : ℝ) ^ (M_div - 7))
  obtain ⟨C_hi, c_hi, hChi_pos, hchi_pos, hhi⟩ := p3_a1_pref_high_shell_twisted_l1_stretched_log_mdiv M_div hM16
  obtain ⟨_, C_unif, _, hCunif_pos, _, hunif⟩ := p3_a1_t0_prefix_unshifted_subdouble_exp_sublinear hc hq1 hq2 hε
  by_cases hqe : q = 1
  · subst hqe
    refine ⟨c_ε, C_hi, c_hi, C_unif, by positivity, hChi_pos, hchi_pos, hCunif_pos, fun b d hb hd => ?_⟩
    have hgap := sl_sublinear_implies_mdiv_gap hε b d (by omega) hd; have : Nonempty (P3Unit b) := core_p3Unit_nonempty b (by omega)
    refine ⟨?_, hunif b d (by omega) hgap, fun h => absurd rfl (ne_of_gt h)⟩
    by_cases h60 : 60 ≤ b
    · have hnorm1 : lpNorm 1 (fun y => p3PrefDensityOnUnit c b d (by omega) y - p3HbOnUnit c b y.1) =
          (∑ y : P3Unit b × ZMod (3 ^ d), |p3PrefDensityOnUnit c b d (by omega) y - p3HbOnUnit c b y.1|) /
            (Fintype.card (P3Unit b × ZMod (3 ^ d)) : ℝ) := by unfold lpNorm lpMean; simp [Real.rpow_one]
      rw [hnorm1]; exact (sl_l1_eq_high_shell hc b d (by omega)).trans (hhi b d h60 hgap 0)
    · have hd0 : d = 0 := sl_d_eq_zero_of_lt_60 hM16 (Nat.lt_of_not_ge h60) hgap
      subst hd0; simp [lpNorm, lpMean, sl_diff_d_zero hc b (by omega)]; positivity
  · have hq_gt1 : 1 < q := lt_of_le_of_ne hq1 (Ne.symm hqe)
    set q' : ℝ := (q + 2) / 2
    have hq'_lo : q < q' := by dsimp [q']; linarith
    have hq'_hi : q' < 2 := by dsimp [q']; linarith
    have hq'1 : 1 < q' := by dsimp [q']; linarith
    let C_sub : ℝ := subBudgetConst q'
    have hCsub_pos : 0 < C_sub := subBudgetConst_pos hq'1 hq'_hi
    set β : ℝ := q' * (q - 1) / (q * (q' - 1))
    have hβ_pos : 0 < β := div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
    have h1mβ_pos : 0 < 1 - β := by
      dsimp [β]; rw [show 1 - q' * (q - 1) / (q * (q' - 1)) = (q' - q) / (q * (q' - 1)) by
        field_simp [(by linarith : q ≠ 0), (by linarith : q' - 1 ≠ 0)]; ring]
      exact div_pos (by linarith) (mul_pos (by linarith) (by linarith))
    set s_gap : ℝ := ((2 : ℝ) ^ q' - 1) / (3 : ℝ) ^ (q' - 1)
    have hsgap_gt1 : 1 < s_gap := (one_lt_div (Real.rpow_pos_of_pos (by norm_num) _)).mpr (sb_two_rpow_sub_one_gt_three_rpow hq'1 hq'_hi)
    set δ : ℝ := Real.log s_gap / ((q' - 1) * Real.log 3)
    have hδ_pos : 0 < δ := div_pos (Real.log_pos hsgap_gt1) (mul_pos (by linarith) (Real.log_pos (by norm_num)))
    let c_q : ℝ := ((1 - β) / 2) * c_hi; have hc_q_pos : 0 < c_q := by dsimp [c_q]; positivity
    let L_abs : ℝ := (8 * β / ((1 - β) * c_hi)) ^ ((3 : ℝ) / 2)
    let B₁ : ℕ := max (max 60 (Nat.ceil ((1 / δ) ^ M_div) + 1)) (Nat.ceil (Real.exp L_abs) + 2)
    let C_base : ℝ := max (C_hi ^ (1 - β) * (2 * C_sub) ^ β)
      (C_sub * ((B₁ + 1 : ℕ) : ℝ) ^ 2 * ((3 : ℝ) ^ (2 * B₁) + 1) * Real.exp (c_q * (Real.log (B₁ : ℝ)) ^ ((5 : ℝ) / 3)))
    have hCbase_pos : 0 < C_base := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    let fac : ℝ := max 1 (q / ((q - 1) * Real.log 3)); let C_q : ℝ := fac * C_base
    refine ⟨c_ε, C_q, c_q, C_unif, by positivity, by dsimp [C_q, fac]; positivity, hc_q_pos, hCunif_pos, fun b d hb hd => ?_⟩
    have hb1 : 1 ≤ b := by omega
    have hgap := sl_sublinear_implies_mdiv_gap hε b d hb1 hd
    have : Nonempty (P3Unit b) := core_p3Unit_nonempty b hb1
    have hd_le_b : d ≤ b := by have := sl_gap_implies_40d_le_b hM16 hgap; omega
    have hdiff_base : lpNorm q (fun y => p3PrefDensityOnUnit c b d hb1 y - p3HbOnUnit c b y.1) ≤
        C_base * Real.exp (-c_q * (Real.log (b : ℝ)) ^ ((5 : ℝ) / 3)) := by
      let f : P3Unit b × ZMod (3 ^ d) → ℝ := fun y => p3PrefDensityOnUnit c b d hb1 y - p3HbOnUnit c b y.1
      by_cases hbig : B₁ ≤ b
      · have hb60 : 60 ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hbig
        have hb_ge_δ : (1 / δ) ^ M_div ≤ (b : ℝ) := (Nat.le_ceil _).trans (by
          exact_mod_cast (by have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hbig; omega : Nat.ceil ((1 / δ) ^ M_div) ≤ b))
        have hbud_d := sl_budget_of_mdiv_gap hM16 (by linarith) rfl rfl hδ_pos hq'1 hgap hb_ge_δ
        have hLqp := sl_diff_lqp_le_of_budget hc hq'1 hq'_hi hb1 hd_le_b hbud_d
        have hint := sb_holder_interp_l1_lqp (fun y => |f y|) (fun _ => abs_nonneg _) hq_gt1 hq'_lo (by positivity)
          (Mqp := 2 * C_sub * ((b + 1 : ℕ) : ℝ) ^ 2) (by positivity)
          ((sl_l1_eq_high_shell hc b d hb1).trans (hhi b d hb60 hgap 0)) (by simpa [lpNorm, lpMean, abs_abs] using hLqp)
        have hlog_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
        have hlog_ge : L_abs ≤ Real.log (b : ℝ) := by
          have hexp_le : Real.exp L_abs ≤ (b : ℝ) := (Nat.le_ceil _).trans (by
            exact_mod_cast (by have := le_trans (le_max_right _ _) hbig; omega : Nat.ceil (Real.exp L_abs) ≤ b))
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos L_abs) hexp_le
        have hlog23 : 8 * β / ((1 - β) * c_hi) ≤ (Real.log (b : ℝ)) ^ ((2 : ℝ) / 3) := by
          have hp := Real.rpow_le_rpow (by dsimp [L_abs]; positivity) hlog_ge (by norm_num : (0 : ℝ) ≤ 2 / 3)
          dsimp [L_abs] at hp; rw [← Real.rpow_mul (by positivity)] at hp; norm_num at hp; exact hp
        have habs : 2 * β * Real.log ((b + 1 : ℕ) : ℝ) ≤ ((1 - β) / 2) * c_hi * (Real.log (b : ℝ)) ^ ((5 : ℝ) / 3) := by
          have hb1_sq : ((b + 1 : ℕ) : ℝ) ≤ (b : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : b + 1 ≤ b ^ 2)
          have hlog_b1 : Real.log ((b + 1 : ℕ) : ℝ) ≤ 2 * Real.log (b : ℝ) :=
            (Real.log_le_log (by positivity) hb1_sq).trans_eq (by rw [Real.log_pow]; norm_num)
          have hmul : 8 * β ≤ (1 - β) * c_hi * (Real.log (b : ℝ)) ^ ((2 : ℝ) / 3) :=
            ((div_le_iff₀ (mul_pos h1mβ_pos hchi_pos)).mp hlog23).trans_eq (by ring)
          rw [show (Real.log (b : ℝ)) ^ ((5 : ℝ) / 3) = (Real.log (b : ℝ)) ^ ((2 : ℝ) / 3) * Real.log (b : ℝ) by
            rw [← Real.rpow_add_one hlog_pos.ne']; norm_num]; nlinarith [hlog_b1, hmul, hlog_pos, hβ_pos]
        have hrew_b1 : ((b + 1 : ℕ) : ℝ) ^ (2 * β) = Real.exp (2 * β * Real.log ((b + 1 : ℕ) : ℝ)) := by
          rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < ((b + 1 : ℕ) : ℝ))]; congr 1; ring
        have hrew_tot : (C_hi * Real.exp (-c_hi * (Real.log (b : ℝ)) ^ ((5 : ℝ) / 3))) ^ (1 - β) *
            (2 * C_sub * ((b + 1 : ℕ) : ℝ) ^ 2) ^ β =
            (C_hi ^ (1 - β) * (2 * C_sub) ^ β) *
              Real.exp (2 * β * Real.log ((b + 1 : ℕ) : ℝ) - (1 - β) * c_hi * (Real.log (b : ℝ)) ^ ((5 : ℝ) / 3)) := by
          rw [Real.mul_rpow hChi_pos.le (Real.exp_pos _).le, ← Real.exp_mul, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast ((b + 1 : ℕ) : ℝ) 2, ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * β = 2 * β by norm_num, hrew_b1]
          calc _ = (C_hi ^ (1 - β) * (2 * C_sub) ^ β) *
                  (Real.exp (2 * β * Real.log ((b + 1 : ℕ) : ℝ)) * Real.exp (-c_hi * (Real.log (b : ℝ)) ^ ((5 : ℝ) / 3) * (1 - β))) := by ring
            _ = _ := by rw [← Real.exp_add]; congr 2; ring
        exact (hint.trans_eq hrew_tot).trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by dsimp [c_q]; linarith [habs]))
          (Real.exp_pos _).le (by positivity))
      · have hb_le : b ≤ B₁ := Nat.le_of_lt (Nat.lt_of_not_ge hbig)
        have hsm := (sl_lpNorm_le_of_lt (by linarith) hq'_lo f).trans (sl_small_b_lqp_le hc hq'1 hq'_hi hb1 hb_le hd_le_b)
        have hexp_ge : 1 ≤ Real.exp (c_q * (Real.log (B₁ : ℝ)) ^ ((5 : ℝ) / 3)) * Real.exp (-c_q * (Real.log (b : ℝ)) ^ ((5 : ℝ) / 3)) := by
          rw [← Real.exp_add]; apply Real.one_le_exp
          have hlog_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
          have hlog_le : Real.log (b : ℝ) ≤ Real.log (B₁ : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hb_le)
          have hp := Real.rpow_le_rpow hlog_nn hlog_le (by norm_num : (0 : ℝ) ≤ 5 / 3)
          nlinarith [hc_q_pos]
        exact (hsm.trans (le_mul_of_one_le_right (by positivity) hexp_ge)).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    refine ⟨hdiff_base.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hCbase_pos.le (le_max_left _ _)) (Real.exp_pos _).le),
      hunif b d hb1 hgap, fun hq_gt => (sl_nuExpect_carry_le hc hq_gt (by positivity) b d hb1 hdiff_base).trans
        (by dsimp [C_q, fac]; rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hCbase_pos.le) (Real.exp_pos _).le)⟩

/-! ## 4. Concrete Non-Vacuity Witness & Principal Bundled Theorem (`SB #728`) -/

/-- Explicit concrete non-vacuity witnesses at `M_div = 16` (`b = 20 * 2^16`, `d = 1`)
and `M_div = 20` (`b = 20 * 2^20`, `d = 1`). -/
theorem p3_a1_t0_prefix_unshifted_stretched_log_nonvacuity_witness :
    (¬ ((3 : ℤ) ∣ (1 : ℤ))) ∧
    (∃ b d : ℕ, 60 ≤ b ∧ 1 ≤ d ∧ (2 ^ (16 - 7) * d) ^ 16 ≤ (b / 20) ^ (16 - 7)) ∧
    (∃ b d : ℕ, 60 ≤ b ∧ 1 ≤ d ∧ (2 ^ (20 - 7) * d) ^ 20 ≤ (b / 20) ^ (20 - 7)) :=
  ⟨by decide, ⟨20 * 2 ^ 16, 1, by norm_num, by decide, by norm_num⟩, ⟨20 * 2 ^ 20, 1, by norm_num, by decide, by norm_num⟩⟩

/-- **Principal `SB #728` theorem (`collatz_conjecture_closed = false`, `wall3_q1_closed = false`).** -/
theorem krasikov_t0_prefix_stretched_log_and_sublinear_core :
    (∀ M_div N : ℕ, 16 ≤ M_div → 1 ≤ N →
      2 ^ ((M_div - 7) * ((Nat.log 2 N) / M_div)) ≤ stageK N ((Nat.log 2 N) / M_div) ∧
      (N : ℝ) ^ (1 - 7 / (M_div : ℝ)) / (2 : ℝ) ^ (M_div - 7) ≤ (stageK N ((Nat.log 2 N) / M_div) : ℝ)) ∧
    (∀ M_div : ℕ, 16 ≤ M_div → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ A : ℕ, 1 ≤ A → ∀ N m : ℕ, 1 ≤ N →
      N - m ≤ stageK N ((Nat.log 2 N) / M_div) → ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val → ∀ θ : ℝ,
        ‖syracTwistedCharAt θ N m ξ‖ ≤ Real.exp (c₀ * (A : ℝ) ^ ((5 : ℝ) / 2)) * (N : ℝ) ^ (-(A : ℝ))) ∧
    (∀ M_div : ℕ, 16 ≤ M_div → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ b d : ℕ, 60 ≤ b →
      (2 ^ (M_div - 7) * d) ^ M_div ≤ (b / 20) ^ (M_div - 7) → ∀ θ : ℝ,
        ∑ w : ZMod (3 ^ (b + d)), ‖highShellProj b d (p3TwistedDist 1 b d θ) w‖ ≤
          C * Real.exp (-c * (Real.log (b : ℝ)) ^ ((5 : ℝ) / 3))) ∧
    (∀ {c : ℤ} {q ε : ℝ}, ¬ ((3 : ℤ) ∣ c) → 1 ≤ q → q < 2 → 0 < ε →
      let M_div : ℕ := max 16 (Nat.ceil (7 / ε))
      ∃ c_exp C_unif : ℝ, 0 < c_exp ∧ 0 < C_unif ∧
        (∀ A : ℕ, 1 ≤ A → ∀ b d : ℕ, ∀ hb : 1 ≤ b, (2 ^ (M_div - 7) * d) ^ M_div ≤ (b / 20) ^ (M_div - 7) →
          lpNorm q (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) ≤
            Real.exp (c_exp * (A : ℝ) ^ ((5 : ℝ) / 2)) / ((b + 1 : ℕ) : ℝ) ^ A ∧
          (1 < q → nuExpect (p3HbOnUnit c b) (fun x => (d : ℝ) * condGamma 3 d q (rawCarry (p3HbOnUnit c b) (p3PrefDensityOnUnit c b d hb) x)) ≤
            (q / ((q - 1) * Real.log 3)) * Real.exp (c_exp * (A : ℝ) ^ ((5 : ℝ) / 2)) / ((b + 1 : ℕ) : ℝ) ^ A)) ∧
        (∀ b d : ℕ, ∀ hb : 1 ≤ b, (2 ^ (M_div - 7) * d) ^ M_div ≤ (b / 20) ^ (M_div - 7) →
          lpNorm q (p3PrefDensityOnUnit c b d hb) ≤ C_unif)) ∧
    (∀ {c : ℤ} {q ε : ℝ}, ¬ ((3 : ℤ) ∣ c) → 1 ≤ q → q < 2 → 0 < ε →
      ∃ c_ε C_q c_q C_unif : ℝ, 0 < c_ε ∧ 0 < C_q ∧ 0 < c_q ∧ 0 < C_unif ∧
        ∀ b d : ℕ, ∀ hb : 2 ≤ b, (d : ℝ) ≤ c_ε * (b : ℝ) ^ (1 - ε) →
        lpNorm q (fun y => p3PrefDensityOnUnit c b d (by omega) y - p3HbOnUnit c b y.1) ≤
          C_q * Real.exp (-c_q * (Real.log (b : ℝ)) ^ ((5 : ℝ) / 3)) ∧
        lpNorm q (p3PrefDensityOnUnit c b d (by omega)) ≤ C_unif ∧
        (1 < q → nuExpect (p3HbOnUnit c b) (fun x => (d : ℝ) * condGamma 3 d q (rawCarry (p3HbOnUnit c b) (p3PrefDensityOnUnit c b d (by omega)) x)) ≤
          C_q * Real.exp (-c_q * (Real.log (b : ℝ)) ^ ((5 : ℝ) / 3)))) ∧
    ((¬ ((3 : ℤ) ∣ (1 : ℤ))) ∧
      (∃ b d : ℕ, 60 ≤ b ∧ 1 ≤ d ∧ (2 ^ (16 - 7) * d) ^ 16 ≤ (b / 20) ^ (16 - 7)) ∧
      (∃ b d : ℕ, 60 ≤ b ∧ 1 ≤ d ∧ (2 ^ (20 - 7) * d) ^ 20 ≤ (b / 20) ^ (20 - 7))) :=
  ⟨fun _ _ hM hN => stageK_mdiv_lower_bound hM hN,
   fun M_div hM => tao_twisted_proposition_1_17_subdouble_exp_subgap_mdiv M_div hM,
   fun M_div hM => p3_a1_pref_high_shell_twisted_l1_stretched_log_mdiv M_div hM,
   fun hc hq1 hq2 hε => p3_a1_t0_prefix_unshifted_subdouble_exp_sublinear hc hq1 hq2 hε,
   fun hc hq1 hq2 hε => p3_a1_t0_prefix_unshifted_stretched_log_sublinear hc hq1 hq2 hε,
   p3_a1_t0_prefix_unshifted_stretched_log_nonvacuity_witness⟩

end

end CollatzAnalytic.KrasikovT0PrefixStretchedLogUnshifted

/- APAF Bioinformatics | KrasikovT0PrefixStretchedLogUnshifted.lean | Approved | 2026-12-28 -/
