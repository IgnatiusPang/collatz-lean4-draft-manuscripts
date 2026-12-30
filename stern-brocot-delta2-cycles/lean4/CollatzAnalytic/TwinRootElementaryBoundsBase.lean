/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KirchhoffHolderJacobianDichotomyAndP5TwinCore
import CollatzAnalytic.OddPrimeLqCollisionTrichotomyBase
import CollatzAnalytic.PadicMellinFactorisationBase
/-!
# Elementary Pure-`Real` Twin-Root Bounds (`SB-734` Pillar B Base)
Pure-`Real` calculus bounds for `s_*(p) ∈ (0, 1)` solving `2^s - 1 = p^(s - 1)` (`p ≥ 5`),
`w_*(p) = 2^(-s_*(p))`, `u(p) = p * s_*(p) * log 2`, `C_2(p, w_*(p))`, and
`twinBoundD p d = C_2(p, w_*(p)) * (1 + w_*(p)^d) / (1 - w_*(p)^d)`.
Reuses `exists_unique_twin_root_p_ge_five`, `omegaStep`, `gammaAlpha`, `gammaAlpha_strictAntiOn`,
`orderOfTwoModP`, `cTwoConst`, and `ordTwoModPow`.
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
Zero `MeasureTheory`, zero `Padic`, zero legacy hubs, zero `sorryAx`, zero `native_decide`.
-/

namespace CollatzAnalytic.TwinRootElementaryBoundsBase
noncomputable section

open Real Set Filter
open CollatzAnalytic.KirchhoffHolderJacobianDichotomyAndP5TwinCore
open CollatzAnalytic.OddPrimeLqCollisionTrichotomyBase
open CollatzAnalytic.PadicMellinFactorisationBase
private abbrev kGamma : ℝ → ℝ := CollatzAnalytic.KirchhoffHolderJacobianDichotomyAndP5TwinCore.gammaAlpha

/-! ## 1. Definitions and Twin-Root Sign Criteria -/
/-- Unique twin root `s_*(p) ∈ (0, 1)` solving `2^s - 1 = p^(s - 1)` for `p ≥ 5`. -/
def twinRootS (p : ℕ) : ℝ := if hp : 5 ≤ p then (exists_unique_twin_root_p_ge_five hp).choose else 0
/-- Twin-root geometric weight `w_*(p) = 2^(-s_*(p))`. -/
def twinWeightW (p : ℕ) : ℝ := (2 : ℝ) ^ (-twinRootS p)
/-- Normalised twin-root parameter `u(p) = p * s_*(p) * log 2`. -/
def twinU (p : ℕ) : ℝ := (p : ℝ) * twinRootS p * Real.log 2
/-- Orbit-average envelope `C_2(p, w_*(p)) * (1 + w_*(p)^d) / (1 - w_*(p)^d)`. -/
def twinBoundD (p d : ℕ) : ℝ := cTwoConst p (twinWeightW p) * ((1 + (twinWeightW p) ^ d) / (1 - (twinWeightW p) ^ d))
/-- Asymptotic primitive-root floor `(1/2) coth(1/2) = (e + 1) / (2 * (e - 1))`. -/
def cothHalfOverTwo : ℝ := (Real.exp 1 + 1) / (2 * (Real.exp 1 - 1))
private lemma coth_pos : 0 < cothHalfOverTwo :=
  div_pos (by linarith [Real.exp_pos 1]) (by linarith [Real.one_lt_exp_iff.mpr one_pos])
private lemma coth_b : (108 : ℝ) / 100 < cothHalfOverTwo ∧ cothHalfOverTwo < (11 : ℝ) / 10 := by
  have hd : 0 < 2 * (Real.exp 1 - 1) := by linarith [Real.one_lt_exp_iff.mpr one_pos]
  exact ⟨by unfold cothHalfOverTwo; rw [lt_div_iff₀ hd]; linarith [Real.exp_one_lt_d9],
    by unfold cothHalfOverTwo; rw [div_lt_iff₀ hd]; linarith [Real.exp_one_gt_d9]⟩
/-- Fundamental specification of `twinRootS p` and `twinWeightW p` for all `p ≥ 5`. -/
theorem twinRoot_spec {p : ℕ} (hp : 5 ≤ p) :
    0 < twinRootS p ∧ twinRootS p < 1 ∧ (2 : ℝ) ^ twinRootS p - 1 = (p : ℝ) ^ (twinRootS p - 1) ∧
    omegaStep (p : ℝ) (twinRootS p) < 1 ∧ (1 : ℝ) / 2 < twinWeightW p ∧ twinWeightW p < 1 := by
  have hdef : twinRootS p = (exists_unique_twin_root_p_ge_five hp).choose := by unfold twinRootS; exact dite_eq_left hp
  have hs := (exists_unique_twin_root_p_ge_five hp).choose_spec.1; rw [← hdef] at hs
  refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, ?_, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hs.1])⟩
  have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith [hs.2.1] : -1 < -twinRootS p); rw [Real.rpow_neg_one, ← one_div] at h; exact h
private def tPhi (p x : ℝ) : ℝ := Real.log ((2 : ℝ) ^ x - 1) + (1 - x) * Real.log p
private def tDPhi (p x : ℝ) : ℝ := kGamma x * Real.log 2 - Real.log p
private lemma hDeriv_tPhi {p x : ℝ} (hx : 0 < x) : HasDerivAt (tPhi p) (tDPhi p x) x := by
  have h2x : 0 < (2 : ℝ) ^ x - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hx); have hpow : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ t - 1) ((2 : ℝ) ^ x * Real.log 2) x := by
    have h' : HasDerivAt (fun t : ℝ => Real.exp (Real.log 2 * t) - 1) (Real.exp (Real.log 2 * x) * Real.log 2) x := by
      simpa using ((Real.hasDerivAt_exp (Real.log 2 * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul (Real.log 2))).sub_const 1
    have hfeq : (fun t : ℝ => Real.exp (Real.log 2 * t) - 1) = (fun t : ℝ => (2 : ℝ) ^ t - 1) := by funext t; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hfeq, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h'; exact h'
  have hlin : HasDerivAt (fun t : ℝ => (1 - t) * Real.log p) (-Real.log p) x := by simpa using ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).mul_const (Real.log p)
  exact ((hpow.log h2x.ne').fun_add hlin).congr_deriv (by unfold tDPhi kGamma CollatzAnalytic.KirchhoffHolderJacobianDichotomyAndP5TwinCore.gammaAlpha; ring)
private lemma tDPhi_anti (p : ℝ) : StrictAntiOn (tDPhi p) (Set.Ioi 0) := fun _ hx _ hy hxy => by unfold tDPhi kGamma; nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2), gammaAlpha_strictAntiOn hx hy hxy]
private lemma tPhi_root {p : ℕ} (hp : 5 ≤ p) : tPhi (p : ℝ) (twinRootS p) = 0 := by unfold tPhi; rw [(twinRoot_spec hp).2.2.1, Real.log_rpow (by exact_mod_cast (by omega : 0 < p))]; ring
lemma twinRoot_eq_of_spec {p : ℕ} (hp : 5 ≤ p) {s : ℝ} (h0 : 0 < s) (h1 : s < 1)
    (heq : (2 : ℝ) ^ s - 1 = (p : ℝ) ^ (s - 1)) : s = twinRootS p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hφs : tPhi (p : ℝ) s = 0 := by unfold tPhi; rw [heq, Real.log_rpow hp_pos]; ring
  obtain ⟨c, ⟨hsc, _⟩, hdc⟩ := exists_hasDerivAt_eq_zero h1
    (fun z hz => (hDeriv_tPhi (lt_of_lt_of_le h0 hz.1)).continuousAt.continuousWithinAt)
    (hφs.trans (by unfold tPhi; norm_num : (0 : ℝ) = tPhi (p : ℝ) 1)) (fun z hz => hDeriv_tPhi (lt_trans h0 hz.1))
  have hd_pos : 0 < tDPhi (p : ℝ) s := by linarith [tDPhi_anti (p : ℝ) h0 (lt_trans h0 hsc) hsc]
  have hω : omegaStep (p : ℝ) s < 1 := by
    unfold omegaStep; rw [div_lt_one (Real.rpow_pos_of_pos (by norm_num) _),
      ← Real.log_lt_log_iff hp_pos (Real.rpow_pos_of_pos (by norm_num) _), Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    unfold tDPhi kGamma at hd_pos; linarith
  rw [show twinRootS p = _ by unfold twinRootS; exact dite_eq_left hp]
  exact (exists_unique_twin_root_p_ge_five hp).choose_spec.2 s ⟨h0, h1, heq, hω⟩
private lemma tRoot_gt {p : ℕ} (hp : 5 ≤ p) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (h : (p : ℝ) * ((2 : ℝ) ^ x - 1) < (p : ℝ) ^ x) : x < twinRootS p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have h2x : 0 < (2 : ℝ) ^ x - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hx0); have hfx : tPhi (p : ℝ) x < 0 := by
    have := (Real.log_lt_log_iff (mul_pos hp_pos h2x) (Real.rpow_pos_of_pos hp_pos x)).mpr h; rw [Real.log_mul hp_pos.ne' h2x.ne', Real.log_rpow hp_pos] at this; unfold tPhi; linarith
  have hfs := tPhi_root hp; have hf1 : tPhi (p : ℝ) 1 = 0 := by unfold tPhi; norm_num
  have hs0 := (twinRoot_spec hp).1; by_contra hle; push Not at hle; have hlt : twinRootS p < x := lt_of_le_of_ne hle (fun he => by rw [he] at hfs; linarith)
  obtain ⟨c1, ⟨h1l, h1h⟩, hd1⟩ := exists_hasDerivAt_eq_slope (tPhi (p : ℝ)) (tDPhi (p : ℝ)) hlt
    (fun z hz => (hDeriv_tPhi (lt_of_lt_of_le hs0 hz.1)).continuousAt.continuousWithinAt) (fun z hz => hDeriv_tPhi (lt_trans hs0 hz.1))
  obtain ⟨c2, ⟨h2l, _⟩, hd2⟩ := exists_hasDerivAt_eq_slope (tPhi (p : ℝ)) (tDPhi (p : ℝ)) hx1
    (fun z hz => (hDeriv_tPhi (lt_of_lt_of_le hx0 hz.1)).continuousAt.continuousWithinAt) (fun z hz => hDeriv_tPhi (lt_trans hx0 hz.1))
  rw [hfs, sub_zero] at hd1; rw [hf1, zero_sub] at hd2; linarith [tDPhi_anti (p : ℝ) (lt_trans hs0 h1l) (lt_trans hx0 h2l) (lt_trans h1h h2l),
    hd1 ▸ div_neg_of_neg_of_pos hfx (sub_pos.mpr hlt), hd2 ▸ div_pos (neg_pos.mpr hfx) (sub_pos.mpr hx1)]
private lemma tRoot_lt {p : ℕ} (hp : 5 ≤ p) {x : ℝ} (hx0 : 0 < x)
    (h : (p : ℝ) ^ x < (p : ℝ) * ((2 : ℝ) ^ x - 1)) : twinRootS p < x := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have h2x : 0 < (2 : ℝ) ^ x - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hx0); have hfx : 0 < tPhi (p : ℝ) x := by
    have := (Real.log_lt_log_iff (Real.rpow_pos_of_pos hp_pos x) (mul_pos hp_pos h2x)).mpr h; rw [Real.log_mul hp_pos.ne' h2x.ne', Real.log_rpow hp_pos] at this; unfold tPhi; linarith
  have hfs := tPhi_root hp; have hf1 : tPhi (p : ℝ) 1 = 0 := by unfold tPhi; norm_num
  have hs1 := (twinRoot_spec hp).2.1; by_contra hle; push Not at hle; have hlt : x < twinRootS p := lt_of_le_of_ne hle (fun he => by rw [← he] at hfs; linarith)
  obtain ⟨c1, ⟨h1l, h1h⟩, hd1⟩ := exists_hasDerivAt_eq_slope (tPhi (p : ℝ)) (tDPhi (p : ℝ)) hlt
    (fun z hz => (hDeriv_tPhi (lt_of_lt_of_le hx0 hz.1)).continuousAt.continuousWithinAt) (fun z hz => hDeriv_tPhi (lt_trans hx0 hz.1))
  obtain ⟨c2, ⟨h2l, _⟩, hd2⟩ := exists_hasDerivAt_eq_slope (tPhi (p : ℝ)) (tDPhi (p : ℝ)) hs1
    (fun z hz => (hDeriv_tPhi (lt_of_lt_of_le (lt_trans hx0 hlt) hz.1)).continuousAt.continuousWithinAt) (fun z hz => hDeriv_tPhi (lt_trans (lt_trans hx0 hlt) hz.1))
  rw [hfs, zero_sub] at hd1; rw [hf1, hfs, sub_self, zero_div] at hd2; linarith [tDPhi_anti (p : ℝ) (lt_trans hx0 h1l) (lt_trans (lt_trans hx0 hlt) h2l) (lt_trans h1h h2l),
    hd1 ▸ div_neg_of_neg_of_pos (neg_lt_zero.mpr hfx) (sub_pos.mpr hlt)]

/-! ## 2. `C_2` Reparametrisation and Elementary Calculus Helpers -/
/-- Exact twin-root reparametrisation `C_2(p, w_*(p)) = p^s / (2^s + 1)`. -/
theorem cTwoConst_twin_eq {p : ℕ} (hp : 5 ≤ p) :
    cTwoConst p (twinWeightW p) = (p : ℝ) ^ twinRootS p / ((2 : ℝ) ^ twinRootS p + 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have h2s_pos : 0 < (2 : ℝ) ^ twinRootS p := Real.rpow_pos_of_pos (by norm_num) _; have hw : twinWeightW p = ((2 : ℝ) ^ twinRootS p)⁻¹ := by unfold twinWeightW; rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have hps : (p : ℝ) * ((2 : ℝ) ^ twinRootS p - 1) = (p : ℝ) ^ twinRootS p := by rw [(twinRoot_spec hp).2.2.1, Real.rpow_sub hp_pos, Real.rpow_one]; field_simp [hp_pos.ne']
  unfold cTwoConst; rw [hw, ← hps]; field_simp [h2s_pos.ne']
private lemma cTwoConst_twin_exp {p : ℕ} (hp : 5 ≤ p) :
    cTwoConst p (twinWeightW p) = (p : ℝ) * (Real.exp (twinU p / (p : ℝ)) - 1) / (Real.exp (twinU p / (p : ℝ)) + 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have h2s : (2 : ℝ) ^ twinRootS p = Real.exp (twinU p / (p : ℝ)) := by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; unfold twinU; field_simp [hp_pos.ne']
  have hps : (p : ℝ) * ((2 : ℝ) ^ twinRootS p - 1) = (p : ℝ) ^ twinRootS p := by rw [(twinRoot_spec hp).2.2.1, Real.rpow_sub hp_pos, Real.rpow_one]; field_simp [hp_pos.ne']
  rw [cTwoConst_twin_eq hp, ← hps, h2s]
private lemma exp_le_quad {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) : Real.exp t ≤ 1 + t + (3 / 5 : ℝ) * t ^ 2 := by
  have hb := Real.exp_bound (show |t| ≤ 1 by rw [abs_of_nonneg ht0]; linarith) (n := 3) (by decide); rw [abs_of_nonneg ht0, show ((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ)) = (2 : ℝ) / 9 by norm_num [Nat.factorial]] at hb
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
  norm_num at hb; nlinarith [(abs_le.mp hb).2, sq_nonneg t]
private lemma eHi6 {y r : ℝ} (hy : 0 ≤ y) (h1 : y ≤ 1)
    (hr : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 * (7 / 4320) < r) : Real.exp y < r := by
  have hb := Real.exp_bound (show |y| ≤ 1 by rw [abs_of_nonneg hy]; exact h1) (n := 6) (by decide); rw [abs_of_nonneg hy, show ((6 : ℕ).succ : ℝ) / ((6 : ℕ).factorial * (6 : ℕ)) = (7 : ℝ) / 4320 by norm_num [Nat.factorial]] at hb
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
  norm_num at hb; linarith [(abs_le.mp hb).2]
private lemma eLo6 {y r : ℝ} (hy : 0 ≤ y) (hr : r < 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120) : r < Real.exp y := by
  have hb := Real.sum_le_exp_of_nonneg hy 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
  norm_num at hb; linarith
private lemma log_ratio_lt {t : ℝ} (ht : 1 < t) : Real.log ((t + 1) / (t - 1)) < 2 / (t - 1) := by
  have htm : 0 < t - 1 := by linarith
  have h := Real.log_lt_sub_one_of_pos (div_pos (by linarith : 0 < t + 1) htm)
    (fun he => by linarith [(div_eq_one_iff_eq htm.ne').mp he])
  linarith [show (t + 1) / (t - 1) - 1 = 2 / (t - 1) by field_simp [htm.ne']; ring]
private lemma hDeriv_artanh {u : ℝ} (h1p : 0 < 1 + u) (h1m : 0 < 1 - u) :
    HasDerivAt (fun v : ℝ => Real.log ((1 + v) / (1 - v))) (2 / (1 - u ^ 2)) u := by
  have hq : HasDerivAt (fun v : ℝ => (1 + v) / (1 - v)) (2 / (1 - u) ^ 2) u :=
    (((hasDerivAt_id u).const_add 1).fun_div ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)) h1m.ne').congr_deriv (by dsimp [id]; ring)
  exact (hq.log (div_pos h1p h1m).ne').congr_deriv (by field_simp [h1p.ne', h1m.ne', (by nlinarith : 1 - u ^ 2 ≠ 0)]; ring)
private lemma artanh_hi {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5) + 2 * t ^ 7 / (7 * (1 - t ^ 2)) := by
  let g : ℝ → ℝ := fun u => Real.log ((1 + u) / (1 - u)) - (2 * (u + u ^ 3 / 3 + u ^ 5 / 5) + 2 * u ^ 7 / (7 * (1 - t ^ 2))); have hd : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (2 * u ^ 6 / (1 - u ^ 2) - 2 * u ^ 6 / (1 - t ^ 2)) u := fun u hu => by
    have hP : HasDerivAt (fun v : ℝ => 2 * (v + v ^ 3 / 3 + v ^ 5 / 5)) (2 * (1 + u ^ 2 + u ^ 4)) u :=
      ((((hasDerivAt_id u).fun_add ((hasDerivAt_pow 3 u).div_const 3)).fun_add
        ((hasDerivAt_pow 5 u).div_const 5)).const_mul 2).congr_deriv (by ring)
    have hR : HasDerivAt (fun v : ℝ => 2 * v ^ 7 / (7 * (1 - t ^ 2))) (2 * u ^ 6 / (1 - t ^ 2)) u :=
      (((hasDerivAt_pow 7 u).const_mul 2).div_const (7 * (1 - t ^ 2))).congr_deriv
        (by field_simp [(by nlinarith : 1 - t ^ 2 ≠ 0)]; ring)
    exact ((hDeriv_artanh (by linarith [hu.1]) (by linarith [hu.2, ht1])).fun_sub (hP.fun_add hR)).congr_deriv
      (by field_simp [(by nlinarith [hu.1, hu.2, ht1] : 1 - u ^ 2 ≠ 0), (by nlinarith : 1 - t ^ 2 ≠ 0)]; ring)
  have h := (antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by rw [(hd u (interior_subset hu)).deriv]
                    linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * u ^ 6) (by nlinarith : 0 < 1 - t ^ 2)
                      (by nlinarith [(interior_subset hu).1, (interior_subset hu).2] : 1 - t ^ 2 ≤ 1 - u ^ 2)]))
    ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  dsimp [g] at h; simp at h; linarith
private lemma artanh_lo {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : 2 * (t + t ^ 3 / 3) ≤ Real.log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := fun u => Real.log ((1 + u) / (1 - u)) - 2 * (u + u ^ 3 / 3); have hd : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (2 * u ^ 4 / (1 - u ^ 2)) u := fun u hu => by
    have hQ : HasDerivAt (fun v : ℝ => 2 * (v + v ^ 3 / 3)) (2 * (1 + u ^ 2)) u :=
      (((hasDerivAt_id u).fun_add ((hasDerivAt_pow 3 u).div_const 3)).const_mul 2).congr_deriv (by ring)
    exact ((hDeriv_artanh (by linarith [hu.1]) (by linarith [hu.2, ht1])).fun_sub hQ).congr_deriv
      (by field_simp [(by nlinarith [hu.1, hu.2, ht1] : 1 - u ^ 2 ≠ 0)]; ring)
  have h := (monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by rw [(hd u (interior_subset hu)).deriv]; exact div_nonneg (by positivity) (by nlinarith [(interior_subset hu).1, (interior_subset hu).2, ht1])))
    ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  dsimp [g] at h; simp at h; linarith
private lemma log7_b : (19459 : ℝ) / 10000 < Real.log 7 ∧ Real.log 7 < (194592 : ℝ) / 100000 := by
  have hhi := artanh_hi (t := 1 / 15) (by norm_num) (by norm_num); have hlo := artanh_lo (t := 1 / 15) (by norm_num) (by norm_num); rw [show (1 + (1 : ℝ) / 15) / (1 - 1 / 15) = 8 / 7 by norm_num] at hhi hlo; norm_num at hhi hlo
  have h7 : Real.log 7 = 3 * Real.log 2 - Real.log (8 / 7) := by rw [show (7 : ℝ) = (2 : ℝ) ^ (3 : ℕ) / (8 / 7) by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow]; norm_num
  exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩
private lemma log11_hi : Real.log 11 < (239790 : ℝ) / 100000 := by
  have h := artanh_hi (t := 3 / 19) (by norm_num) (by norm_num); rw [show (1 + (3 : ℝ) / 19) / (1 - 3 / 19) = 11 / 8 by norm_num] at h; norm_num at h
  rw [show (11 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (11 / 8) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  linarith [Real.log_two_lt_d9]
private lemma two_log_p_lt_pm1_l2sq {p : ℕ} (hp : 11 ≤ p) : 2 * Real.log (p : ℝ) < ((p : ℝ) - 1) * (Real.log 2) ^ 2 := by
  let g : ℝ → ℝ := fun x => (x - 1) * (Real.log 2) ^ 2 - 2 * Real.log x; have hdg : ∀ x : ℝ, 0 < x → HasDerivAt g ((Real.log 2) ^ 2 - 2 / x) x := fun x hx =>
    ((((hasDerivAt_id x).sub_const 1).mul_const ((Real.log 2) ^ 2)).fun_sub ((Real.hasDerivAt_log hx.ne').const_mul 2)).congr_deriv (by ring)
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici 11)
    (fun x hx => (hdg x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt)
    (fun x hx => (hdg x (by linarith [interior_subset hx |> Set.mem_Ici.mp])).differentiableAt.differentiableWithinAt)
    (fun x hx => by have hx' : (11 : ℝ) < x := by simpa [interior_Ici] using hx
                    rw [(hdg x (by linarith)).deriv]; nlinarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by norm_num) hx', Real.log_two_gt_d9])
  have hp_le : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h11 : 0 < g 11 := by dsimp [g]; nlinarith [log11_hi, Real.log_two_gt_d9]
  have hpg := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hp_le) hp_le; dsimp [g] at h11 hpg; linarith
private lemma tendsto_log_div_p : Tendsto (fun p : ℕ => Real.log (p : ℝ) / (p : ℝ)) atTop (nhds 0) :=
  (show Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) by simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop (r := (1 : ℝ)) one_pos).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

/-! ## 3. Brackets and Asymptotic Limit for `u(p)` -/
/-- Universal lower bound `1 < u(p)` for all `p ≥ 5`. -/
theorem twinRoot_u_lower_gt_one {p : ℕ} (hp : 5 ≤ p) : 1 < twinU p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ge5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num); let x : ℝ := 1 / ((p : ℝ) * Real.log 2); have hx0 : 0 < x := div_pos one_pos (mul_pos hp_pos hlog2); have hlhs : (p : ℝ) * ((2 : ℝ) ^ x - 1) ≤ 1 + 1 / (p : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), show Real.log 2 * x = 1 / (p : ℝ) by dsimp [x]; field_simp [hp_pos.ne', hlog2.ne']]
    have hmul : (p : ℝ) * (Real.exp (1 / (p : ℝ)) - 1) ≤ (p : ℝ) * (1 / (p : ℝ)) + (3 / 5) * ((p : ℝ) * (1 / (p : ℝ)) ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left (exp_le_quad (div_nonneg zero_le_one hp_pos.le) (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))) hp_pos.le]
    rw [show (p : ℝ) * (1 / (p : ℝ)) = 1 by field_simp [hp_pos.ne'], show (p : ℝ) * (1 / (p : ℝ)) ^ 2 = 1 / (p : ℝ) by field_simp [hp_pos.ne']] at hmul
    linarith [div_nonneg zero_le_one hp_pos.le]
  have hrhs : 1 + 1 / (p : ℝ) < (p : ℝ) ^ x := by
    rw [Real.rpow_def_of_pos hp_pos]; have hlt : 1 / (p : ℝ) < Real.log (p : ℝ) * x := by
      dsimp [x]; rw [show 1 / (p : ℝ) = Real.log 2 / ((p : ℝ) * Real.log 2) by field_simp [hp_pos.ne', hlog2.ne'], mul_one_div]
      exact div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by linarith)) (mul_pos hp_pos hlog2)
    linarith [Real.add_one_lt_exp (mul_pos (Real.log_pos (by linarith : (1 : ℝ) < (p : ℝ))) hx0).ne']
  have := (div_lt_iff₀ (mul_pos hp_pos hlog2)).mp (tRoot_gt hp hx0 ((div_lt_one (mul_pos hp_pos hlog2)).mpr (by nlinarith [Real.log_two_gt_d9])) (lt_of_le_of_lt hlhs hrhs)); unfold twinU; linarith
/-- Sharper universal lower bound `1 + 1 / p ≤ u(p)` for all `p ≥ 5`. -/
theorem twinRoot_u_lower_ge_one_add_inv_p {p : ℕ} (hp : 5 ≤ p) : 1 + 1 / (p : ℝ) ≤ twinU p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ge5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num); let t : ℝ := (1 + 1 / (p : ℝ)) / (p : ℝ); let x : ℝ := t / Real.log 2
  have hinv_le : 1 / (p : ℝ) ≤ 1 / 5 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hp_ge5; have ht0 : 0 < t := div_pos (by linarith [div_pos one_pos hp_pos]) hp_pos; have ht_le : t ≤ 6 / 25 := by dsimp [t]; rw [div_le_iff₀ hp_pos]; nlinarith
  have hx0 : 0 < x := div_pos ht0 hlog2; have hlhs : (p : ℝ) * ((2 : ℝ) ^ x - 1) ≤ 1 + 2 / (p : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), show Real.log 2 * x = t by dsimp [x]; field_simp [hlog2.ne']]
    have hpt : (p : ℝ) * t = 1 + 1 / (p : ℝ) := by dsimp [t]; field_simp [hp_pos.ne']
    have hsq : (p : ℝ) * t ^ 2 ≤ (36 / 25 : ℝ) / (p : ℝ) := by
      rw [show (p : ℝ) * t ^ 2 = ((p : ℝ) * t) ^ 2 / (p : ℝ) by field_simp [hp_pos.ne'], hpt]
      exact div_le_div_of_nonneg_right (by nlinarith [div_nonneg zero_le_one hp_pos.le]) hp_pos.le
    have hmul : (p : ℝ) * (Real.exp t - 1) ≤ (p : ℝ) * t + (3 / 5) * ((p : ℝ) * t ^ 2) := by nlinarith [mul_le_mul_of_nonneg_left (exp_le_quad ht0.le (by linarith)) hp_pos.le]
    have h2 : 1 + 1 / (p : ℝ) + (3 / 5 : ℝ) * ((36 / 25 : ℝ) / (p : ℝ)) ≤ 1 + 2 / (p : ℝ) := by
      rw [show (1 : ℝ) + 1 / (p : ℝ) + (3 / 5 : ℝ) * ((36 / 25 : ℝ) / (p : ℝ)) = 1 + (233 / 125 : ℝ) / (p : ℝ) by ring]
      linarith [div_le_div_of_nonneg_right (by norm_num : (233 / 125 : ℝ) ≤ 2) hp_pos.le]
    linarith
  have hrhs : 1 + 2 / (p : ℝ) < (p : ℝ) ^ x := by
    rw [Real.rpow_def_of_pos hp_pos]; have hlp : 2 * Real.log 2 < Real.log (p : ℝ) := by
      rw [show 2 * Real.log 2 = Real.log 4 by rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num]
      exact Real.log_lt_log (by norm_num) (by linarith)
    have : 2 / (p : ℝ) < (Real.log (p : ℝ) / Real.log 2) * t := by
      nlinarith [(lt_div_iff₀ hlog2).mpr hlp, div_lt_div_of_pos_right (by linarith [div_pos one_pos hp_pos] : (1 : ℝ) < 1 + 1 / (p : ℝ)) hp_pos,
        div_pos one_pos hp_pos, show 2 * (1 / (p : ℝ)) = 2 / (p : ℝ) by ring]
    linarith [Real.add_one_lt_exp (mul_pos (Real.log_pos (by linarith : (1 : ℝ) < (p : ℝ))) hx0).ne',
      show Real.log (p : ℝ) * x = (Real.log (p : ℝ) / Real.log 2) * t by dsimp [x]; ring]
  have hmul := mul_lt_mul_of_pos_left ((div_lt_iff₀ hlog2).mp (tRoot_gt hp hx0 ((div_lt_one hlog2).mpr (by linarith [Real.log_two_gt_d9])) (lt_of_le_of_lt hlhs hrhs))) hp_pos
  dsimp [t] at hmul; rw [mul_div_cancel₀ _ hp_pos.ne'] at hmul; unfold twinU; linarith
/-- Universal upper bound `u(p) < 2` for all `p ≥ 11`. -/
theorem twinRoot_u_upper_lt_two {p : ℕ} (hp : 11 ≤ p) : twinU p < 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num); let x : ℝ := 2 / ((p : ℝ) * Real.log 2); have hlhs : 2 < (p : ℝ) * ((2 : ℝ) ^ x - 1) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), show Real.log 2 * x = 2 / (p : ℝ) by dsimp [x]; field_simp [hp_pos.ne', hlog2.ne']]
    nlinarith [Real.add_one_lt_exp (div_pos (by norm_num : (0 : ℝ) < 2) hp_pos).ne', show (p : ℝ) * (2 / (p : ℝ)) = 2 by field_simp [hp_pos.ne']]
  have hrhs : (p : ℝ) ^ x < 2 := by
    rw [Real.rpow_def_of_pos hp_pos, ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_lt_exp.mpr <| by dsimp [x]; rw [mul_div_assoc', div_lt_iff₀ (mul_pos hp_pos hlog2)]; nlinarith [two_log_p_lt_pm1_l2sq hp, sq_nonneg (Real.log 2)]
  have := (lt_div_iff₀ (mul_pos hp_pos hlog2)).mp (tRoot_lt (by omega) (div_pos (by norm_num) (mul_pos hp_pos hlog2)) (lt_trans hrhs hlhs)); unfold twinU; linarith
/-- Asymptotic convergence `u(p) → 1` as `p → ∞`. -/
theorem twinRoot_tendsto_u_one : Tendsto twinU atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num); have ht0 : Tendsto (fun p : ℕ => (1 + ε) * (Real.log (p : ℝ) / (p : ℝ)) / Real.log 2) atTop (nhds 0) := by simpa using (tendsto_log_div_p.const_mul (1 + ε)).div_const (Real.log 2)
  have hexp_t : Tendsto (fun p : ℕ => Real.exp ((1 + ε) * (Real.log (p : ℝ) / (p : ℝ)) / Real.log 2)) atTop (nhds 1) := by have h := Real.continuous_exp.continuousAt.tendsto.comp ht0; simpa [Function.comp_def, Real.exp_zero] using h
  have hev : ∀ᶠ p : ℕ in atTop, Real.exp ((1 + ε) * (Real.log (p : ℝ) / (p : ℝ)) / Real.log 2) < 1 + ε :=
    hexp_t.eventually (gt_mem_nhds (by linarith))
  rcases Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop 5).and hev) with ⟨N, hN⟩
  refine ⟨N, fun p hpN => ?_⟩; rcases hN p hpN with ⟨hp5, hexp_lt⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlo := twinRoot_u_lower_gt_one hp5; let x : ℝ := (1 + ε) / ((p : ℝ) * Real.log 2); have hlhs : 1 + ε < (p : ℝ) * ((2 : ℝ) ^ x - 1) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), show Real.log 2 * x = (1 + ε) / (p : ℝ) by dsimp [x]; field_simp [hp_pos.ne', hlog2.ne']]
    nlinarith [Real.add_one_lt_exp (div_pos (by linarith : 0 < 1 + ε) hp_pos).ne', show (p : ℝ) * ((1 + ε) / (p : ℝ)) = 1 + ε by field_simp [hp_pos.ne']]
  have hrhs : (p : ℝ) ^ x < 1 + ε := by rw [Real.rpow_def_of_pos hp_pos]; convert hexp_lt using 2; dsimp [x]; ring
  have := (lt_div_iff₀ (mul_pos hp_pos hlog2)).mp (tRoot_lt hp5 (div_pos (by linarith) (mul_pos hp_pos hlog2)) (lt_trans hrhs hlhs)); rw [Real.dist_eq, abs_lt]; unfold twinU at hlo ⊢; exact ⟨by linarith, by linarith⟩

/-! ## 4. Bounds and Limit for `C_2(p, w_*(p))` -/
private lemma c2_lt_ratio {p : ℕ} (hp : 5 ≤ p) {c : ℝ} (hc0 : 0 < c) (hc_hi : c < (p : ℝ) / 3)
    (hlog : Real.log (p : ℝ) * Real.log (((p : ℝ) + c) / ((p : ℝ) - c)) <
      Real.log 2 * Real.log (2 * c * (p : ℝ) / ((p : ℝ) - c))) : cTwoConst p (twinWeightW p) < c := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_mc : 0 < (p : ℝ) - c := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num); let s0 : ℝ := Real.log (((p : ℝ) + c) / ((p : ℝ) - c)) / Real.log 2; have h2s0 : (2 : ℝ) ^ s0 = ((p : ℝ) + c) / ((p : ℝ) - c) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), show Real.log 2 * s0 = Real.log (((p : ℝ) + c) / ((p : ℝ) - c)) by dsimp [s0]; field_simp [hlog2.ne'],
      Real.exp_log (div_pos (by linarith) hp_mc)]
  have hlhs : (p : ℝ) * ((2 : ℝ) ^ s0 - 1) = 2 * c * (p : ℝ) / ((p : ℝ) - c) := by rw [h2s0]; field_simp [hp_mc.ne']; ring
  have hrhs : (p : ℝ) ^ s0 < 2 * c * (p : ℝ) / ((p : ℝ) - c) := by
    rw [Real.rpow_def_of_pos hp_pos, ← Real.exp_log (div_pos (by positivity) hp_mc)]
    exact Real.exp_lt_exp.mpr <| by dsimp [s0]; rw [mul_div_assoc', div_lt_iff₀ hlog2]; linarith
  have h2s_lt := h2s0 ▸ Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (tRoot_lt hp (div_pos (Real.log_pos ((one_lt_div hp_mc).mpr (by linarith))) hlog2) (by linarith)); have hps : (p : ℝ) ^ twinRootS p = (p : ℝ) * ((2 : ℝ) ^ twinRootS p - 1) := by
    rw [(twinRoot_spec hp).2.2.1, Real.rpow_sub hp_pos, Real.rpow_one]; field_simp [hp_pos.ne']
  rw [cTwoConst_twin_eq hp, hps, div_lt_iff₀ (by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (twinRootS p)])]; nlinarith [(lt_div_iff₀ hp_mc).mp h2s_lt]
/-- Strict contraction `C_2(p, w_*(p)) < 1` for every odd prime `p ≥ 7`. -/
theorem cTwoConst_twin_lt_one_all_p_ge_seven {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) : cTwoConst p (twinWeightW p) < 1 := by
  by_cases hp11 : 11 ≤ p
  · have hpr : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11
    refine c2_lt_ratio (by omega) one_pos (by linarith) ?_
    have h1 := mul_lt_mul_of_pos_left (log_ratio_lt (by linarith : (1 : ℝ) < (p : ℝ))) (Real.log_pos (by linarith))
    have h2 : Real.log (p : ℝ) * (2 / ((p : ℝ) - 1)) < (Real.log 2) ^ 2 := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; linarith [two_log_p_lt_pm1_l2sq hp11]
    have hgt := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) ((lt_div_iff₀ (by linarith)).mpr (by linarith : 2 * ((p : ℝ) - 1) < 2 * 1 * (p : ℝ))); nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  · have : p = 7 := by interval_cases p <;> first | rfl | exact absurd hp (by decide)
    subst this; refine c2_lt_ratio (by decide) one_pos (by norm_num) ?_
    have h43 := artanh_hi (t := 1 / 7) (by norm_num) (by norm_num); have h32 := artanh_hi (t := 1 / 5) (by norm_num) (by norm_num); rw [show (1 + (1 : ℝ) / 7) / (1 - 1 / 7) = 4 / 3 by norm_num] at h43
    rw [show (1 + (1 : ℝ) / 5) / (1 - 1 / 5) = 3 / 2 by norm_num] at h32; norm_num at h43 h32
    have h73 : Real.log (7 / 3) = Real.log 7 - (Real.log 2 + Real.log (3 / 2)) := by rw [show (7 : ℝ) / 3 = 7 / (2 * (3 / 2)) by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    norm_num; nlinarith [log7_b.1, log7_b.2, Real.log_two_gt_d9, Real.log_two_lt_d9]
/-- Asymptotic convergence `C_2(p, w_*(p)) → 1/2` as `p → ∞`. -/
theorem cTwoConst_twin_tendsto_half : Tendsto (fun p : ℕ => cTwoConst p (twinWeightW p)) atTop (nhds ((1 : ℝ) / 2)) := by
  have hup : Tendsto (fun p : ℕ => twinU p / (p : ℝ)) atTop (nhds 0) := by simpa using twinRoot_tendsto_u_one.div_atTop tendsto_natCast_atTop_atTop
  have hexp0 : Tendsto (fun p : ℕ => Real.exp (twinU p / (p : ℝ))) atTop (nhds 1) := by have h := Real.continuous_exp.continuousAt.tendsto.comp hup; simpa [Function.comp_def, Real.exp_zero] using h
  have hlo_t : Tendsto (fun p : ℕ => 1 / (Real.exp (twinU p / (p : ℝ)) + 1)) atTop (nhds ((1 : ℝ) / 2)) := by simpa [one_div, one_add_one_eq_two] using (hexp0.add tendsto_const_nhds (b := (1 : ℝ))).inv₀ (by norm_num)
  have hhi_t : Tendsto (fun p : ℕ => Real.exp (twinU p * (Real.log (p : ℝ) / (p : ℝ)) / Real.log 2) / 2) atTop (nhds ((1 : ℝ) / 2)) := by
    simpa [Real.exp_zero] using (Real.continuous_exp.continuousAt.tendsto.comp
      ((twinRoot_tendsto_u_one.mul tendsto_log_div_p).div_const (Real.log 2))).div_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 5] with p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have h2s : (2 : ℝ) ^ twinRootS p = Real.exp (twinU p / (p : ℝ)) := by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; unfold twinU; field_simp [hp_pos.ne']
    rw [cTwoConst_twin_eq hp, h2s]; exact div_le_div_of_nonneg_right (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ p)) (twinRoot_spec hp).1.le) (by linarith [Real.exp_pos (twinU p / (p : ℝ))])
  · filter_upwards [Filter.eventually_ge_atTop 5] with p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hps : (p : ℝ) ^ twinRootS p = Real.exp (twinU p * (Real.log (p : ℝ) / (p : ℝ)) / Real.log 2) := by rw [Real.rpow_def_of_pos hp_pos]; congr 1; unfold twinU; field_simp [hp_pos.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    rw [cTwoConst_twin_eq hp, hps]; exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (twinRoot_spec hp).1])

/-! ## 5. Universal `twinBoundD1 > cothHalfOverTwo` and Primitive-Root Limit -/
private def xCoth (x : ℝ) : ℝ := x * (Real.exp (2 * x) + 1) / (Real.exp (2 * x) - 1)
private lemma xCoth_sub_half_ge {x : ℝ} (hx0 : (1 : ℝ) / 2 ≤ x) : (1 : ℝ) / 5 * (x - 1 / 2) ≤ xCoth x - cothHalfOverTwo := by
  let hh : ℝ → ℝ := fun s => 2 * Real.exp s - 3 * Real.exp (-s) - 5 * s + 1; let dhh : ℝ → ℝ := fun s => 2 * Real.exp s + 3 * Real.exp (-s) - 5; have hdhh_d : ∀ s : ℝ, HasDerivAt dhh (2 * Real.exp s - 3 * Real.exp (-s)) s := fun s =>
    ((((Real.hasDerivAt_exp s).const_mul 2).fun_add (((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).const_mul 3)).sub_const 5).congr_deriv (by ring)
  have hdhh_m := monotoneOn_of_deriv_nonneg (convex_Ici 1)
    (fun s _ => (hdhh_d s).continuousAt.continuousWithinAt) (fun s _ => (hdhh_d s).differentiableAt.differentiableWithinAt)
    (fun s hs => by have hs' : 1 ≤ s := interior_subset hs; rw [(hdhh_d s).deriv]
                    linarith [lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1) (Real.exp_le_exp.mpr hs'), Real.exp_le_one_iff.mpr (by linarith : -s ≤ 0)])
  have hdhh1 : 0 ≤ dhh 1 := by dsimp [dhh]; rw [Real.exp_neg]; nlinarith [Real.exp_one_gt_d9, mul_inv_cancel₀ (Real.exp_pos 1).ne', inv_pos.mpr (Real.exp_pos 1)]
  have hhh_d : ∀ s : ℝ, HasDerivAt hh (dhh s) s := fun s =>
    (((((Real.hasDerivAt_exp s).const_mul 2).fun_sub (((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).const_mul 3)).fun_sub
      ((hasDerivAt_id s).const_mul 5)).add_const 1).congr_deriv (by dsimp [dhh]; ring)
  have hhh_m := monotoneOn_of_deriv_nonneg (convex_Ici 1)
    (fun s _ => (hhh_d s).continuousAt.continuousWithinAt) (fun s _ => (hhh_d s).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hhh_d s).deriv]; exact hdhh1.trans (hdhh_m (Set.mem_Ici.mpr le_rfl) (interior_subset hs) (interior_subset hs)))
  have hhh1 : 0 ≤ hh 1 := by dsimp [hh]; rw [Real.exp_neg]; nlinarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9, mul_inv_cancel₀ (Real.exp_pos 1).ne', inv_pos.mpr (Real.exp_pos 1)]
  let F : ℝ → ℝ := fun s => (s / 2) * (Real.exp s + 1) / (Real.exp s - 1) - s / 10; have hF_d : ∀ t : ℝ, 1 ≤ t → HasDerivAt F (2 * Real.exp t * hh t / (10 * (Real.exp t - 1) ^ 2)) t := fun t ht => by
    have het : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)); have hnum : HasDerivAt (fun s : ℝ => (s / 2) * (Real.exp s + 1)) ((1 / 2) * (Real.exp t + 1) + (t / 2) * Real.exp t) t :=
      (((hasDerivAt_id' t).div_const 2).mul ((Real.hasDerivAt_exp t).add_const 1)).congr_deriv (by ring)
    refine ((hnum.fun_div ((Real.hasDerivAt_exp t).sub_const 1) het.ne').fun_sub ((hasDerivAt_id t).div_const 10)).congr_deriv ?_
    dsimp [hh]; have hinv : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [het.ne']
    have hmul : 2 ^ 2 * Real.exp t * (2 * Real.exp t - 3 * Real.exp (-t) - t * 5 + 1) =
        8 * Real.exp t ^ 2 + 4 * Real.exp t - 20 * t * Real.exp t - 12 * (Real.exp t * Real.exp (-t)) := by ring
    rw [hmul, hinv]; ring
  have hm := (monotoneOn_of_deriv_nonneg (convex_Ici 1) (fun t ht => (hF_d t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hF_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hF_d t (interior_subset ht)).deriv]
                    exact div_nonneg (mul_nonneg (by positivity) (hhh1.trans (hhh_m (Set.mem_Ici.mpr le_rfl) (interior_subset ht) (interior_subset ht)))) (by positivity)))
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith : 1 ≤ 2 * x)) (by linarith : 1 ≤ 2 * x)
  dsimp [F] at hm; unfold xCoth cothHalfOverTwo
  have h1 : (1 : ℝ) / 2 * (Real.exp 1 + 1) / (Real.exp 1 - 1) = (Real.exp 1 + 1) / (2 * (Real.exp 1 - 1)) := by field_simp [(sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)).ne']
  rw [h1, show 2 * x / 2 = x by ring] at hm; linarith
private lemma tanh_div_gt {y : ℝ} (hy : 0 < y) : 1 - y ^ 2 / 3 < (Real.exp (2 * y) - 1) / (y * (Real.exp (2 * y) + 1)) := by
  let g : ℝ → ℝ := fun u => 3 * (Real.exp u - Real.exp (-u)) - u * (3 - u ^ 2) * (Real.exp u + Real.exp (-u)); let g1 : ℝ → ℝ := fun u => 3 * u * (Real.exp u + Real.exp (-u)) - (3 - u ^ 2) * (Real.exp u - Real.exp (-u))
  have hem : ∀ s : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-s)) s := fun s =>
    ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
  have hg1_d : ∀ s : ℝ, HasDerivAt g1 (s * (s * (Real.exp s + Real.exp (-s)) + 5 * (Real.exp s - Real.exp (-s)))) s := fun s =>
    ((((hasDerivAt_id s).const_mul 3).mul ((Real.hasDerivAt_exp s).fun_add (hem s))).fun_sub
      (((hasDerivAt_const s (3 : ℝ)).fun_sub (hasDerivAt_pow 2 s)).mul ((Real.hasDerivAt_exp s).fun_sub (hem s)))).congr_deriv (by dsimp [id]; ring)
  have hg1_pos : ∀ u : ℝ, 0 < u → 0 < g1 u := fun u hu => by
    have hm := (strictMonoOn_of_deriv_pos (convex_Ici 0) (fun s _ => (hg1_d s).continuousAt.continuousWithinAt)
      (fun s hs => by have hs' : 0 < s := by simpa [interior_Ici] using hs
                      rw [(hg1_d s).deriv]; have : Real.exp (-s) < Real.exp s := Real.exp_lt_exp.mpr (by linarith); exact mul_pos hs' (by nlinarith [Real.exp_pos s, Real.exp_pos (-s)])))
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.le) hu
    dsimp [g1] at hm; norm_num at hm; linarith
  have hg_d : ∀ s : ℝ, HasDerivAt g (s * g1 s) s := fun s =>
    ((((Real.hasDerivAt_exp s).fun_sub (hem s)).const_mul 3).fun_sub
      (((hasDerivAt_id s).mul ((hasDerivAt_const s (3 : ℝ)).fun_sub (hasDerivAt_pow 2 s))).mul
        ((Real.hasDerivAt_exp s).fun_add (hem s)))).congr_deriv (by dsimp [g1, id]; ring)
  have hm := (strictMonoOn_of_deriv_pos (convex_Ici 0) (fun s _ => (hg_d s).continuousAt.continuousWithinAt)
    (fun s hs => by have hs' : 0 < s := by simpa [interior_Ici] using hs
                    rw [(hg_d s).deriv]; exact mul_pos hs' (hg1_pos s hs')))
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy.le) hy
  dsimp [g] at hm; norm_num at hm
  have hmul : Real.exp y * (Real.exp y - Real.exp (-y)) = Real.exp (2 * y) - 1 := by rw [mul_sub, ← Real.exp_add, ← Real.exp_add, show y + y = 2 * y by ring, add_neg_cancel, Real.exp_zero]
  have hadd : Real.exp y * (Real.exp y + Real.exp (-y)) = Real.exp (2 * y) + 1 := by rw [mul_add, ← Real.exp_add, ← Real.exp_add, show y + y = 2 * y by ring, add_neg_cancel, Real.exp_zero]
  rw [lt_div_iff₀ (mul_pos hy (by linarith [Real.exp_pos (2 * y)]))]; have hpos : 0 < Real.exp y * (3 * (Real.exp y - Real.exp (-y)) - y * (3 - y ^ 2) * (Real.exp y + Real.exp (-y))) :=
    mul_pos (Real.exp_pos y) (by linarith)
  have hrew : Real.exp y * (3 * (Real.exp y - Real.exp (-y)) - y * (3 - y ^ 2) * (Real.exp y + Real.exp (-y))) =
      3 * (Real.exp (2 * y) - 1) - y * (3 - y ^ 2) * (Real.exp (2 * y) + 1) := by
    rw [← hmul, ← hadd]; ring
  rw [hrew] at hpos; linarith
private lemma twinBoundD_self_eq {p : ℕ} (hp : 5 ≤ p) :
    twinBoundD p p = xCoth (twinU p / 2) *
      ((Real.exp (2 * (twinU p / (2 * (p : ℝ)))) - 1) / ((twinU p / (2 * (p : ℝ))) * (Real.exp (2 * (twinU p / (2 * (p : ℝ)))) + 1))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hu_pos : 0 < twinU p := lt_trans zero_lt_one (twinRoot_u_lower_gt_one hp); have hwp : (twinWeightW p) ^ p = (Real.exp (twinU p))⁻¹ := by
    unfold twinWeightW; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]; congr 1; unfold twinU; ring
  unfold twinBoundD xCoth; rw [cTwoConst_twin_exp hp, hwp, show 2 * (twinU p / 2) = twinU p by ring,
    show 2 * (twinU p / (2 * (p : ℝ))) = twinU p / (p : ℝ) by field_simp [hp_pos.ne']]
  field_simp [(Real.exp_pos (twinU p)).ne', (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu_pos)).ne',
    (by linarith [Real.exp_pos (twinU p / (p : ℝ))] : Real.exp (twinU p / (p : ℝ)) + 1 ≠ 0), hu_pos.ne', hp_pos.ne']
private lemma twinBoundD_anti {p d₁ d₂ : ℕ} (hp : 5 ≤ p) (hd₁ : 1 ≤ d₁) (hle : d₁ ≤ d₂) : twinBoundD p d₂ ≤ twinBoundD p d₁ := by
  have hw0 : 0 < twinWeightW p := by linarith [(twinRoot_spec hp).2.2.2.2.1]
  have hw1 : twinWeightW p < 1 := (twinRoot_spec hp).2.2.2.2.2; have hc2 : 0 < cTwoConst p (twinWeightW p) := div_pos (mul_pos (by exact_mod_cast (by omega : 0 < p)) (by linarith)) (by linarith)
  have h1 := pow_le_pow_of_le_one hw0.le hw1.le hle; have h2 := pow_lt_one₀ hw0.le hw1 (by omega : d₁ ≠ 0); have h3 := pow_lt_one₀ hw0.le hw1 (by omega : d₂ ≠ 0)
  unfold twinBoundD; refine mul_le_mul_of_nonneg_left ?_ hc2.le; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
/-- Universal lower bound `twinBoundD p d_1 > (e + 1) / (2 * (e - 1))` for all odd primes `p ≥ 5`. -/
theorem twinBoundD1_gt_coth_half_all_odd_p_ge_five {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hp5 : 5 ≤ p) :
    let _ : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.pos.ne'⟩; cothHalfOverTwo < twinBoundD p (ordTwoModPow p 1 hp_odd) := by
  have _ : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.pos.ne'⟩; have hd_le_p : ordTwoModPow p 1 hp_odd ≤ p := by
    have hdvd : orderOf (twoUnit p 1 hp_odd) ∣ Fintype.card (ZMod (p ^ 1))ˣ := orderOf_dvd_card; have hcard : Fintype.card (ZMod (p ^ 1))ˣ = p - 1 := by rw [ZMod.card_units_eq_totient, pow_one, Nat.totient_prime hp]
    rw [hcard] at hdvd; exact le_trans (Nat.le_of_dvd (by omega) hdvd) (Nat.sub_le p 1)
  refine lt_of_lt_of_le ?_ (twinBoundD_anti hp5 (ordTwoModPow_pos p 1 hp_odd) hd_le_p)
  rw [twinBoundD_self_eq hp5]; have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hu_gt1 := twinRoot_u_lower_gt_one hp5; have hy_pos : 0 < twinU p / (2 * (p : ℝ)) := by positivity
  by_cases hp11 : 11 ≤ p
  · have hu_lo := twinRoot_u_lower_ge_one_add_inv_p hp5; have hu_hi := twinRoot_u_upper_lt_two hp11
    have hf_lo : cothHalfOverTwo * (1 + 1 / (11 * (p : ℝ))) ≤ xCoth (twinU p / 2) := by
      have h1 := xCoth_sub_half_ge (x := twinU p / 2) (by linarith); have h2 := mul_le_mul_of_nonneg_right coth_b.2.le (div_nonneg zero_le_one (by positivity : 0 ≤ 11 * (p : ℝ)))
      rw [show ((11 : ℝ) / 10) * (1 / (11 * (p : ℝ))) = 1 / (10 * (p : ℝ)) by field_simp [hp_pos.ne']] at h2
      linarith [show 1 / (10 * (p : ℝ)) ≤ (1 : ℝ) / 5 * (twinU p / 2 - 1 / 2) by linarith [show (1 : ℝ) / 5 * (1 / (p : ℝ) / 2) = 1 / (10 * (p : ℝ)) by ring]]
    have hysq : (twinU p / (2 * (p : ℝ))) ^ 2 < 1 / (p : ℝ) ^ 2 := by
      rw [div_pow, show (2 * (p : ℝ)) ^ 2 = 4 * (p : ℝ) ^ 2 by ring, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hlt4 : twinU p ^ 2 < 4 := by nlinarith
      linarith [mul_lt_mul_of_pos_right hlt4 (sq_pos_of_pos hp_pos)]
    have ht_lo := (by linarith [show (1 : ℝ) / (p : ℝ) ^ 2 / 3 = 1 / (3 * (p : ℝ) ^ 2) by ring] :
      1 - 1 / (3 * (p : ℝ) ^ 2) < 1 - (twinU p / (2 * (p : ℝ))) ^ 2 / 3).trans (tanh_div_gt hy_pos)
    have hp11r : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11
    have hprod : 1 < (1 + 1 / (11 * (p : ℝ))) * (1 - 1 / (3 * (p : ℝ) ^ 2)) := by
      have hrew : (1 + 1 / (11 * (p : ℝ))) * (1 - 1 / (3 * (p : ℝ) ^ 2)) - 1 = (3 * (p : ℝ) ^ 2 - 11 * (p : ℝ) - 1) / (33 * (p : ℝ) ^ 3) := by field_simp [hp_pos.ne']; ring
      linarith [div_pos (by nlinarith : 0 < 3 * (p : ℝ) ^ 2 - 11 * (p : ℝ) - 1) (by positivity : 0 < 33 * (p : ℝ) ^ 3)]
    have h1m_nn : 0 ≤ 1 - 1 / (3 * (p : ℝ) ^ 2) := by rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
    exact ((lt_mul_of_one_lt_right coth_pos hprod).trans_le (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hf_lo h1m_nn)).trans
      (mul_lt_mul_of_pos_left ht_lo (lt_of_lt_of_le (mul_pos coth_pos (by positivity)) hf_lo))
  · have h57 : p = 5 ∨ p = 7 := by interval_cases p <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hp (by decide)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rcases h57 with rfl | rfl
    · have h5 : (1609 : ℝ) / 1000 < Real.log 5 ∧ Real.log 5 < (1610 : ℝ) / 1000 := by
        have hlo := artanh_lo (t := 1 / 9) (by norm_num) (by norm_num); have hhi := artanh_hi (t := 1 / 9) (by norm_num) (by norm_num); rw [show (1 + (1 : ℝ) / 9) / (1 - 1 / 9) = 5 / 4 by norm_num] at hlo hhi; norm_num at hlo hhi
        rw [show (5 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
        exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩
      have hu_lo : (2 : ℝ) < twinU 5 := by
        let x5l : ℝ := 2 / (5 * Real.log 2); have hlt := tRoot_gt (p := 5) (x := x5l) (by decide) (by dsimp [x5l]; positivity)
          (by dsimp [x5l]; exact (div_lt_one (by positivity)).mpr (by linarith [Real.log_two_gt_d9])) <| by
          push_cast; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5),
            show Real.log 2 * x5l = 2 / 5 by dsimp [x5l]; field_simp [hlog2.ne']]
          linarith [eHi6 (y := 2 / 5) (r := 1492 / 1000) (by norm_num) (by norm_num) (by norm_num), eLo6 (y := 928 / 1000) (r := 250 / 100) (by norm_num) (by norm_num),
            Real.exp_lt_exp.mpr (by dsimp [x5l]; rw [mul_div_assoc', lt_div_iff₀ (by positivity)]; nlinarith [h5.1, Real.log_two_lt_d9] : (928 : ℝ) / 1000 < Real.log 5 * x5l)]
        unfold twinU; push_cast; linarith [(div_lt_iff₀ (by positivity : 0 < 5 * Real.log 2)).mp hlt]
      have hu_hi : twinU 5 < (5 : ℝ) / 2 := by
        let x5h : ℝ := (5 / 2 : ℝ) / (5 * Real.log 2); have hlt := tRoot_lt (p := 5) (x := x5h) (by decide) (by dsimp [x5h]; positivity) <| by
          push_cast; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5),
            show Real.log 2 * x5h = 1 / 2 by dsimp [x5h]; field_simp [hlog2.ne']]
          have hhi := eHi6 (y := 581 / 1000) (r := 1788 / 1000) (by norm_num) (by norm_num) (by norm_num); have he2 : Real.exp (2 * (581 / 1000 : ℝ)) = Real.exp (581 / 1000) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
          nlinarith [eLo6 (y := 1 / 2) (r := 1648 / 1000) (by norm_num) (by norm_num),
            Real.exp_lt_exp.mpr (by dsimp [x5h]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [h5.2, Real.log_two_gt_d9] : Real.log 5 * x5h < 2 * (581 / 1000)), Real.exp_pos (581 / 1000 : ℝ)]
        unfold twinU; push_cast; linarith [(lt_div_iff₀ (by positivity : 0 < 5 * Real.log 2)).mp hlt]
      have hf : (118 : ℝ) / 100 < xCoth (twinU 5 / 2) := by linarith [xCoth_sub_half_ge (x := twinU 5 / 2) (by linarith), coth_b.1]
      have ht : (47 : ℝ) / 48 < _ := (by nlinarith : (47 : ℝ) / 48 < 1 - (twinU 5 / (2 * (5 : ℝ))) ^ 2 / 3).trans (tanh_div_gt hy_pos)
      calc cothHalfOverTwo < (11 : ℝ) / 10 := coth_b.2
        _ < (118 / 100) * (47 / 48) := by norm_num
        _ < xCoth (twinU 5 / 2) * _ := mul_lt_mul'' hf ht (by norm_num) (by norm_num)
    · have hu_lo : (3 / 2 : ℝ) < twinU 7 := by
        let x7l : ℝ := (3 / 2 : ℝ) / (7 * Real.log 2); have hlt := tRoot_gt (p := 7) (x := x7l) (by decide) (by dsimp [x7l]; positivity)
          (by dsimp [x7l]; exact (div_lt_one (by positivity)).mpr (by linarith [Real.log_two_gt_d9])) <| by
          push_cast; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 7),
            show Real.log 2 * x7l = 3 / 14 by dsimp [x7l]; field_simp [hlog2.ne']; norm_num]
          have hhi := exp_le_quad (by norm_num : (0 : ℝ) ≤ 3 / 14) (by norm_num); norm_num at hhi; linarith [eLo6 (y := 59 / 100) (r := 180 / 100) (by norm_num) (by norm_num),
            Real.exp_lt_exp.mpr (by dsimp [x7l]; rw [mul_div_assoc', lt_div_iff₀ (by positivity)]; nlinarith [log7_b.1, Real.log_two_lt_d9] : (59 / 100 : ℝ) < Real.log 7 * x7l)]
        unfold twinU; push_cast; linarith [(div_lt_iff₀ (by positivity : 0 < 7 * Real.log 2)).mp hlt]
      have hu_hi : twinU 7 < 2 := by
        let x7h : ℝ := 2 / (7 * Real.log 2); have hlt := tRoot_lt (p := 7) (x := x7h) (by decide) (by dsimp [x7h]; positivity) <| by
          push_cast; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 7),
            show Real.log 2 * x7h = 2 / 7 by dsimp [x7h]; field_simp [hlog2.ne']]
          linarith [eLo6 (y := 2 / 7) (r := 133 / 100) (by norm_num) (by norm_num), eHi6 (y := 803 / 1000) (r := 224 / 100) (by norm_num) (by norm_num) (by norm_num),
            Real.exp_lt_exp.mpr (by dsimp [x7h]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [log7_b.2, Real.log_two_gt_d9] : Real.log 7 * x7h < 803 / 1000)]
        unfold twinU; push_cast; linarith [(lt_div_iff₀ (by positivity : 0 < 7 * Real.log 2)).mp hlt]
      have hf : (112 : ℝ) / 100 < xCoth (twinU 7 / 2) := by linarith [xCoth_sub_half_ge (x := twinU 7 / 2) (by linarith), coth_b.1]
      have ht : (146 : ℝ) / 147 < _ := (by nlinarith : (146 : ℝ) / 147 < 1 - (twinU 7 / (2 * (7 : ℝ))) ^ 2 / 3).trans (tanh_div_gt hy_pos)
      calc cothHalfOverTwo < (11 : ℝ) / 10 := coth_b.2
        _ < (112 / 100) * (146 / 147) := by norm_num
        _ < xCoth (twinU 7 / 2) * _ := mul_lt_mul'' hf ht (by norm_num) (by norm_num)
/-- Asymptotic limit `twinBoundD p (p - 1) → (e + 1) / (2 * (e - 1))`. -/
theorem twinBoundD1_prim_root_tendsto_coth_half : Tendsto (fun p : ℕ => twinBoundD p (p - 1)) atTop (nhds cothHalfOverTwo) := by
  have hup : Tendsto (fun p : ℕ => twinU p / (p : ℝ)) atTop (nhds 0) := by simpa using twinRoot_tendsto_u_one.div_atTop tendsto_natCast_atTop_atTop
  have hexp0 : Tendsto (fun p : ℕ => Real.exp (twinU p / (p : ℝ))) atTop (nhds 1) := by have h := Real.continuous_exp.continuousAt.tendsto.comp hup; simpa [Function.comp_def, Real.exp_zero] using h
  have hslope : Tendsto (fun p : ℕ => (Real.exp (twinU p / (p : ℝ)) - 1) / (twinU p / (p : ℝ))) atTop (nhds 1) :=
    (show Tendsto (fun x : ℝ => (Real.exp x - 1) / x) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) by
      simpa [slope_def_field, div_eq_inv_mul] using (Real.hasDerivAt_exp 0).tendsto_slope_zero).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hup <| by
        filter_upwards [Filter.eventually_ge_atTop 5] with p hp
        exact (div_pos (lt_trans zero_lt_one (twinRoot_u_lower_gt_one hp)) (by exact_mod_cast (by omega : 0 < p))).ne')
  have hu_pm1 : Tendsto (fun p : ℕ => twinU p * (((p : ℝ) - 1) / (p : ℝ))) atTop (nhds 1) := by
    have h1p : Tendsto (fun p : ℕ => (1 : ℝ) - 1 / (p : ℝ)) atTop (nhds 1) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have hrat : Tendsto (fun p : ℕ => ((p : ℝ) - 1) / (p : ℝ)) atTop (nhds 1) := h1p.congr' <| by filter_upwards [Filter.eventually_ge_atTop 1] with p hp; field_simp [(by exact_mod_cast (by omega : p ≠ 0) : (p : ℝ) ≠ 0)]
    simpa using twinRoot_tendsto_u_one.mul hrat
  have hfac2 : Tendsto (fun p : ℕ => 2 / (Real.exp (twinU p / (p : ℝ)) + 1)) atTop (nhds 1) := by simpa [div_eq_mul_inv, one_add_one_eq_two] using ((hexp0.add tendsto_const_nhds (b := (1 : ℝ))).inv₀ (by norm_num)).const_mul 2
  have hfac3 : Tendsto (fun p : ℕ => (Real.exp (twinU p * (((p : ℝ) - 1) / (p : ℝ))) + 1) /
      (Real.exp (twinU p * (((p : ℝ) - 1) / (p : ℝ))) - 1)) atTop (nhds ((Real.exp 1 + 1) / (Real.exp 1 - 1))) := by
    have he1 := Real.continuous_exp.continuousAt.tendsto.comp hu_pm1; exact (he1.add tendsto_const_nhds).div (he1.sub tendsto_const_nhds) (sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)).ne'
  have hcomb := (((twinRoot_tendsto_u_one.div_const 2).mul hslope).mul hfac2).mul hfac3; have hlim : (1 : ℝ) / 2 * 1 * 1 * ((Real.exp 1 + 1) / (Real.exp 1 - 1)) = cothHalfOverTwo := by
    unfold cothHalfOverTwo; field_simp [(sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)).ne']
  rw [hlim] at hcomb; refine hcomb.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 5] with p hp; have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hu_pos : 0 < twinU p := lt_trans zero_lt_one (twinRoot_u_lower_gt_one hp); have hwpm1 : (twinWeightW p) ^ (p - 1) = (Real.exp (twinU p * (((p : ℝ) - 1) / (p : ℝ))))⁻¹ := by
    unfold twinWeightW; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    congr 1; unfold twinU; field_simp [hp_pos.ne']
  unfold twinBoundD; rw [cTwoConst_twin_exp hp, hwpm1]; have heu_pos : 0 < twinU p * (((p : ℝ) - 1) / (p : ℝ)) := mul_pos hu_pos (div_pos (by linarith [show (5 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp]) hp_pos)
  field_simp [hp_pos.ne', hu_pos.ne', (by linarith [Real.exp_pos (twinU p / (p : ℝ))] : Real.exp (twinU p / (p : ℝ)) + 1 ≠ 0),
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr heu_pos)).ne', (Real.exp_pos (twinU p * (((p : ℝ) - 1) / (p : ℝ)))).ne']

/-! ## 6. Non-Wieferich `d_2` Contraction Criterion (`p ≥ 7`) -/
private lemma c2_lt_three_fourths_17 {p : ℕ} (hp : 17 ≤ p) : cTwoConst p (twinWeightW p) < (3 : ℝ) / 4 := by
  have hp17 : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  refine c2_lt_ratio (by omega) (by norm_num) (by linarith) ?_
  have hratio : Real.log (((p : ℝ) + 3 / 4) / ((p : ℝ) - 3 / 4)) < 6 / (4 * (p : ℝ) - 3) := by
    have h := log_ratio_lt (show (1 : ℝ) < (4 * (p : ℝ)) / 3 by linarith); rw [show ((4 * (p : ℝ)) / 3 + 1) / ((4 * (p : ℝ)) / 3 - 1) = ((p : ℝ) + 3 / 4) / ((p : ℝ) - 3 / 4) by field_simp [(by linarith : 4 * (p : ℝ) - 3 ≠ 0)],
      show (2 : ℝ) / ((4 * (p : ℝ)) / 3 - 1) = 6 / (4 * (p : ℝ) - 3) by field_simp [(by linarith : 4 * (p : ℝ) - 3 ≠ 0)]; ring] at h; exact h
  have hlhs_gt : Real.log (3 / 2) < Real.log (2 * (3 / 4 : ℝ) * (p : ℝ) / ((p : ℝ) - 3 / 4)) :=
    Real.log_lt_log (by norm_num) ((lt_div_iff₀ (by linarith)).mpr (by linarith))
  have hl32 : (405 / 1000 : ℝ) < Real.log (3 / 2) := by have h := artanh_lo (t := 1 / 5) (by norm_num) (by norm_num); rw [show (1 + (1 : ℝ) / 5) / (1 - 1 / 5) = 3 / 2 by norm_num] at h; norm_num at h; linarith
  let g : ℝ → ℝ := fun x => (4 * x - 3) * (Real.log 2 * Real.log (3 / 2)) - 6 * Real.log x; have hdg : ∀ x : ℝ, 0 < x → HasDerivAt g (4 * (Real.log 2 * Real.log (3 / 2)) - 6 / x) x := fun x hx =>
    (((((hasDerivAt_id x).const_mul 4).sub_const 3).mul_const (Real.log 2 * Real.log (3 / 2))).fun_sub ((Real.hasDerivAt_log hx.ne').const_mul 6)).congr_deriv (by ring)
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici 17)
    (fun x hx => (hdg x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt)
    (fun x hx => (hdg x (by linarith [interior_subset hx |> Set.mem_Ici.mp])).differentiableAt.differentiableWithinAt)
    (fun x hx => by have hx' : (17 : ℝ) < x := by simpa [interior_Ici] using hx
                    rw [(hdg x (by linarith)).deriv]; nlinarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 6) (by norm_num) hx', Real.log_two_gt_d9])
  have h17 : 0 < g 17 := by
    have hl17 : Real.log 17 < (284 / 100 : ℝ) := by
      have h := artanh_hi (t := 1 / 33) (by norm_num) (by norm_num); rw [show (1 + (1 : ℝ) / 33) / (1 - 1 / 33) = 17 / 16 by norm_num] at h; norm_num at h
      rw [show (17 : ℝ) = (2 : ℝ) ^ (4 : ℕ) * (17 / 16) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
    dsimp [g]; nlinarith [Real.log_two_gt_d9]
  have hpg := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hp17) hp17; dsimp [g] at h17 hpg; nlinarith [mul_lt_mul_of_pos_left hratio (Real.log_pos (by linarith : (1 : ℝ) < p)),
    (by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; linarith : Real.log (p : ℝ) * (6 / (4 * (p : ℝ) - 3)) < Real.log 2 * Real.log (3 / 2)),
    Real.log_pos (by norm_num : (1 : ℝ) < 2)]
private lemma two_p_le_ord2_of_nw {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hp5 : 5 ≤ p)
    (hnw : ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)) : let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.pos.ne'⟩; 2 * p ≤ ordTwoModPow p 2 hp_odd := by
  have _ : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.pos.ne'⟩; have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.pos.ne'⟩; have hd1_ge2 : 2 ≤ ordTwoModPow p 1 hp_odd := by
    have hpos := ordTwoModPow_pos p 1 hp_odd; by_contra hlt; have hord1 : orderOf (twoUnit p 1 hp_odd) = 1 := by change ordTwoModPow p 1 hp_odd = 1; omega
    have hpow : twoUnit p 1 hp_odd = 1 := by have h := pow_orderOf_eq_one (twoUnit p 1 hp_odd); rw [hord1] at h; simpa using h
    have hval : ((2 : ℕ) : ZMod (p ^ 1)) = ((1 : ℕ) : ZMod (p ^ 1)) := by simpa [twoUnit] using congrArg Units.val hpow
    rw [pow_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hd1_dvd_d2 : ordTwoModPow p 1 hp_odd ∣ ordTwoModPow p 2 hp_odd := by
    let φ : (ZMod (p ^ 2))ˣ →* (ZMod (p ^ 1))ˣ := Units.map (ZMod.castHom (pow_dvd_pow p (by decide : 1 ≤ 2)) (ZMod (p ^ 1))).toMonoidHom; have hφ2 : φ (twoUnit p 2 hp_odd) = twoUnit p 1 hp_odd := Units.ext <| by
      change ZMod.castHom (pow_dvd_pow p (by decide)) (ZMod (p ^ 1)) ((2 : ℕ) : ZMod (p ^ 2)) = ((2 : ℕ) : ZMod (p ^ 1))
      rw [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow p (by decide))]
    refine orderOf_dvd_of_pow_eq_one ?_; rw [← hφ2, ← map_pow]; change φ (twoUnit p 2 hp_odd ^ orderOf (twoUnit p 2 hp_odd)) = 1
    rw [pow_orderOf_eq_one, map_one]
  have hp_dvd_d2 : p ∣ ordTwoModPow p 2 hp_odd := by
    have hc : Fintype.card (ZMod (p ^ 2))ˣ = p * (p - 1) := by rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by decide : 0 < 2)]; simp [pow_one]
    by_contra hnp
    have hpow := orderOf_dvd_iff_pow_eq_one.mp ((hp.coprime_iff_not_dvd.mpr hnp).symm.dvd_of_dvd_mul_left (hc ▸ orderOf_dvd_card)); have hmod : ((2 ^ (p - 1) : ℕ) : ZMod (p ^ 2)) = ((1 : ℕ) : ZMod (p ^ 2)) := by simpa [twoUnit, Units.val_pow_eq_pow_val] using congrArg Units.val hpow
    exact hnw ((ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), hmod, Nat.cast_one, sub_self]))
  have hcop : Nat.Coprime p (ordTwoModPow p 1 hp_odd) := by
    have hc : Fintype.card (ZMod (p ^ 1))ˣ = p - 1 := by rw [ZMod.card_units_eq_totient, pow_one, Nat.totient_prime hp]
    exact hp.coprime_iff_not_dvd.mpr fun hd => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hd.trans (hc ▸ orderOf_dvd_card))
  nlinarith [Nat.le_of_dvd (ordTwoModPow_pos p 2 hp_odd) (hcop.mul_dvd_of_dvd_of_dvd hp_dvd_d2 hd1_dvd_d2)]
private lemma bd2p_lt1_of_c2 {p : ℕ} (hp5 : 5 ≤ p) (hc2 : cTwoConst p (twinWeightW p) < (3 : ℝ) / 4) : twinBoundD p (2 * p) < 1 := by
  have hw2p : (twinWeightW p) ^ (2 * p) < Real.exp (-2) := by
    unfold twinWeightW; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_lt_exp.mpr <| by have hu := twinRoot_u_lower_gt_one hp5; unfold twinU at hu; push_cast; linarith
  have he2 : (7 : ℝ) < Real.exp 2 := by rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]; nlinarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp (-2) < 1 / 7 := by rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]; linarith
  have hw0 : 0 < (twinWeightW p) ^ (2 * p) := pow_pos (by linarith [(twinRoot_spec hp5).2.2.2.2.1]) _
  unfold twinBoundD; nlinarith [(by rw [div_lt_iff₀ (by linarith)]; linarith : (1 + (twinWeightW p) ^ (2 * p)) / (1 - (twinWeightW p) ^ (2 * p)) < (4 : ℝ) / 3),
    div_pos (by linarith : 0 < 1 + (twinWeightW p) ^ (2 * p)) (by linarith : 0 < 1 - (twinWeightW p) ^ (2 * p))]
/-- For every non-Wieferich odd prime `p ≥ 7`, `twinBoundD p d_2 < 1`. -/
theorem nonWieferich_boundD2_lt_one_all_p_ge_seven {p : ℕ} (hp : p.Prime)
    (hp_odd : p % 2 = 1) (hp7 : 7 ≤ p) (hnw : ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)) :
    let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.pos.ne'⟩; twinBoundD p (ordTwoModPow p 2 hp_odd) < 1 := by
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.pos.ne'⟩
  refine lt_of_le_of_lt (twinBoundD_anti (by omega) (by omega) (two_p_le_ord2_of_nw hp hp_odd (by omega) hnw)) ?_
  by_cases hp17 : 17 ≤ p
  · exact bd2p_lt1_of_c2 (by omega) (c2_lt_three_fourths_17 hp17)
  · have hcases : p = 7 ∨ p = 11 ∨ p = 13 := by interval_cases p <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd hp (by decide)
    rcases hcases with rfl | rfl | rfl
    · have hs_hi : twinRootS 7 < (374 : ℝ) / 1000 := tRoot_lt (p := 7) (by decide) (by norm_num) <| by
        push_cast; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 7)]
        linarith [eLo6 (y := 2592 / 10000) (r := 12958 / 10000) (by norm_num) (by norm_num), eHi6 (y := 7278 / 10000) (r := 20706 / 10000) (by norm_num) (by norm_num) (by norm_num),
          Real.exp_lt_exp.mpr (by nlinarith [Real.log_two_gt_d9] : (2592 : ℝ) / 10000 < Real.log 2 * (374 / 1000)),
          Real.exp_lt_exp.mpr (by nlinarith [log7_b.2] : Real.log 7 * (374 / 1000) < (7278 : ℝ) / 10000)]
      have hs_lo : (372 : ℝ) / 1000 < twinRootS 7 := tRoot_gt (p := 7) (by decide) (by norm_num) (by norm_num) <| by
        push_cast; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 7)]
        linarith [eHi6 (y := 2579 / 10000) (r := 12943 / 10000) (by norm_num) (by norm_num) (by norm_num), eLo6 (y := 7238 / 10000) (r := 2062 / 1000) (by norm_num) (by norm_num),
          Real.exp_lt_exp.mpr (by nlinarith [Real.log_two_lt_d9] : Real.log 2 * (372 / 1000) < (2579 : ℝ) / 10000),
          Real.exp_lt_exp.mpr (by nlinarith [log7_b.1] : (7238 : ℝ) / 10000 < Real.log 7 * (372 / 1000))]
      have hw14_lt : (twinWeightW 7) ^ 14 < (3 : ℝ) / 100 := by
        unfold twinWeightW; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; have h36 : (34 : ℝ) < Real.exp ((36 : ℝ) / 10) := by
          rw [show Real.exp ((36 : ℝ) / 10) = Real.exp ((9 : ℝ) / 10) ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
          exact lt_trans (by norm_num : (34 : ℝ) < (245 / 100 : ℝ) ^ 4) (pow_lt_pow_left₀ (eLo6 (y := 9 / 10) (r := 245 / 100) (by norm_num) (by norm_num)) (by norm_num) (by decide))
        have he : Real.exp (-(36 : ℝ) / 10) < 3 / 100 := by rw [show -(36 : ℝ) / 10 = -((36 : ℝ) / 10) by ring, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
        linarith [Real.exp_lt_exp.mpr (by norm_num; nlinarith [Real.log_two_gt_d9] : Real.log 2 * (-twinRootS 7 * ((14 : ℕ) : ℝ)) < -(36 : ℝ) / 10)]
      have hc2_lt : cTwoConst 7 (twinWeightW 7) < (91 : ℝ) / 100 := by
        have h2gt : (129 : ℝ) / 100 < (2 : ℝ) ^ twinRootS 7 := by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [eLo6 (y := 2578 / 10000) (r := 129 / 100) (by norm_num) (by norm_num), Real.exp_lt_exp.mpr (by nlinarith [Real.log_two_gt_d9] : (2578 : ℝ) / 10000 < Real.log 2 * twinRootS 7)]
        have h7lt : (7 : ℝ) ^ twinRootS 7 < (208 : ℝ) / 100 := by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 7)]; linarith [eHi6 (y := 7278 / 10000) (r := 208 / 100) (by norm_num) (by norm_num) (by norm_num), Real.exp_lt_exp.mpr (by nlinarith [log7_b.2] : Real.log 7 * twinRootS 7 < (7278 : ℝ) / 10000)]
        rw [cTwoConst_twin_eq (by decide), div_lt_iff₀ (by linarith)]; linarith
      have hw0 : 0 < (twinWeightW 7) ^ 14 := pow_pos (by linarith [(twinRoot_spec (by decide : 5 ≤ 7)).2.2.2.2.1]) _
      unfold twinBoundD; nlinarith [(by rw [div_lt_iff₀ (by linarith)]; linarith : (1 + (twinWeightW 7) ^ 14) / (1 - (twinWeightW 7) ^ 14) < (107 : ℝ) / 100),
        div_pos (by linarith : 0 < 1 + (twinWeightW 7) ^ 14) (by linarith : 0 < 1 - (twinWeightW 7) ^ 14)]
    · refine bd2p_lt1_of_c2 (by decide) (c2_lt_ratio (p := 11) (by decide) (by norm_num) (by norm_num) ?_)
      have h47' := artanh_hi (t := 3 / 44) (by norm_num) (by norm_num); rw [show (1 + (3 : ℝ) / 44) / (1 - 3 / 44) = 47 / 41 by norm_num] at h47'
      have h47 : Real.log (47 / 41) < (1366 : ℝ) / 10000 := by norm_num at h47'; linarith
      have h66 : (476 : ℝ) / 1000 < Real.log (66 / 41) := by
        rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 66 / 41)]; exact eHi6 (y := 476 / 1000) (r := 66 / 41) (by norm_num) (by norm_num) (by norm_num)
      push_cast; rw [show ((11 : ℝ) + 3 / 4) / ((11 : ℝ) - 3 / 4) = 47 / 41 by norm_num,
        show (2 : ℝ) * (3 / 4) * 11 / (11 - 3 / 4) = 66 / 41 by norm_num]
      have hl11_pos : 0 < Real.log 11 := Real.log_pos (by norm_num); have hl47_pos : 0 < Real.log (47 / 41) := Real.log_pos (by norm_num); have hl2 : (6931 : ℝ) / 10000 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      calc Real.log 11 * Real.log (47 / 41)
          < ((239790 : ℝ) / 100000) * ((1366 : ℝ) / 10000) := mul_lt_mul'' log11_hi h47 hl11_pos.le hl47_pos.le
        _ < ((6931 : ℝ) / 10000) * ((476 : ℝ) / 1000) := by norm_num
        _ < Real.log 2 * Real.log (66 / 41) := mul_lt_mul'' hl2 h66 (by norm_num) (by norm_num)
    · refine bd2p_lt1_of_c2 (by decide) (c2_lt_ratio (p := 13) (by decide) (by norm_num) (by norm_num) ?_)
      have h13 : Real.log 13 < (2565 : ℝ) / 1000 := by
        have h := artanh_hi (t := 5 / 21) (by norm_num) (by norm_num); rw [show (1 + (5 : ℝ) / 21) / (1 - 5 / 21) = 13 / 8 by norm_num] at h; norm_num at h
        rw [show (13 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (13 / 8) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
        linarith [Real.log_two_lt_d9]
      have h55' := artanh_hi (t := 3 / 52) (by norm_num) (by norm_num); rw [show (1 + (3 : ℝ) / 52) / (1 - 3 / 52) = 55 / 49 by norm_num] at h55'
      have h55 : Real.log (55 / 49) < (1156 : ℝ) / 10000 := by norm_num at h55'; linarith
      have h78 : (464 : ℝ) / 1000 < Real.log (78 / 49) := by
        rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 78 / 49)]; exact eHi6 (y := 464 / 1000) (r := 78 / 49) (by norm_num) (by norm_num) (by norm_num)
      push_cast; rw [show ((13 : ℝ) + 3 / 4) / ((13 : ℝ) - 3 / 4) = 55 / 49 by norm_num,
        show (2 : ℝ) * (3 / 4) * 13 / (13 - 3 / 4) = 78 / 49 by norm_num]
      have hl13_pos : 0 < Real.log 13 := Real.log_pos (by norm_num); have hl55_pos : 0 < Real.log (55 / 49) := Real.log_pos (by norm_num); have hl2 : (6931 : ℝ) / 10000 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      calc Real.log 13 * Real.log (55 / 49)
          < ((2565 : ℝ) / 1000) * ((1156 : ℝ) / 10000) := mul_lt_mul'' h13 h55 hl13_pos.le hl55_pos.le
        _ < ((6931 : ℝ) / 10000) * ((464 : ℝ) / 1000) := by norm_num
        _ < Real.log 2 * Real.log (78 / 49) := mul_lt_mul'' hl2 h78 (by norm_num) (by norm_num)

/-! ## 7. Concrete Non-Vacuity Witnesses (`p = 5, 7, 11, 13`) -/
example : let _ : NeZero (5 ^ 1) := ⟨by decide⟩; 1 < twinU 5 ∧ cothHalfOverTwo < twinBoundD 5 (ordTwoModPow 5 1 (by decide)) :=
  ⟨twinRoot_u_lower_gt_one (by decide), twinBoundD1_gt_coth_half_all_odd_p_ge_five (by decide) (by decide) (by decide)⟩
example : let _ : NeZero (7 ^ 1) := ⟨by decide⟩; let _ : NeZero (7 ^ 2) := ⟨by decide⟩
    cTwoConst 7 (twinWeightW 7) < 1 ∧ cothHalfOverTwo < twinBoundD 7 (ordTwoModPow 7 1 (by decide)) ∧ twinBoundD 7 (ordTwoModPow 7 2 (by decide)) < 1 :=
  ⟨cTwoConst_twin_lt_one_all_p_ge_seven (by decide) (by decide), twinBoundD1_gt_coth_half_all_odd_p_ge_five (by decide) (by decide) (by decide),
    nonWieferich_boundD2_lt_one_all_p_ge_seven (by decide) (by decide) (by decide) (by decide)⟩
example : let _ : NeZero (11 ^ 2) := ⟨by decide⟩; let _ : NeZero (13 ^ 2) := ⟨by decide⟩
    (1 + 1 / (11 : ℝ) ≤ twinU 11 ∧ twinU 11 < 2 ∧ twinBoundD 11 (ordTwoModPow 11 2 (by decide)) < 1) ∧
    (1 + 1 / (13 : ℝ) ≤ twinU 13 ∧ twinU 13 < 2 ∧ twinBoundD 13 (ordTwoModPow 13 2 (by decide)) < 1) :=
  ⟨⟨twinRoot_u_lower_ge_one_add_inv_p (by decide), twinRoot_u_upper_lt_two (by decide), nonWieferich_boundD2_lt_one_all_p_ge_seven (by decide) (by decide) (by decide) (by decide)⟩,
   ⟨twinRoot_u_lower_ge_one_add_inv_p (by decide), twinRoot_u_upper_lt_two (by decide), nonWieferich_boundD2_lt_one_all_p_ge_seven (by decide) (by decide) (by decide) (by decide)⟩⟩

end
end CollatzAnalytic.TwinRootElementaryBoundsBase

/- APAF Bioinformatics | TwinRootElementaryBoundsBase.lean | Approved | 2026-12-29 -/
