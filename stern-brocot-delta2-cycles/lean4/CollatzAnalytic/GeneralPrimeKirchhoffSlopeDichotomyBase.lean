/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase

/-!
# General Odd-Prime Kirchhoff Critical-Slope Dichotomy (`p = 3` vs. `∀ p ≥ 5`)

Isolates the analytic critical-slope theorem (`prime_critical_slope_dichotomy`) for the unique
non-zero eigenvalue `λ_p(s) = p^(s - 1) / (2^s - 1)` of `K_{p, r}^{(c)}(s)`:

1. **`vSlope_eq_inv_eigenval_sub_one` & `hasDerivAt_vSlope`:**
   Expresses `1 / λ_p(s) - 1 = p * (2 / p)^s - p * (1 / p)^s - 1` and proves strict unimodality
   about its unique critical point `sPeak p = log(log p / log(p / 2)) / log 2`.
2. **`prime_critical_slope_dichotomy`:**
   Proves that `p = 3` has its second root at exact `s = 2 > 1` (`λ_3(s) > 1` on `(0, 1)`,
   `< 1` on `(1, 2)`, `> 1` on `(2, ∞)`), whereas every `p ≥ 5` has a unique second root
   `s_*(p) ∈ (0, 1)` (`λ_p(s) > 1` on `(0, s_*(p))`, `< 1` on `(s_*(p), 1)`), with explicit
   `p = 5` bracket `s_*(5) ∈ (1/2, 2/3)`.
-/

namespace CollatzAnalytic.GeneralPrimeKirchhoffSlopeDichotomyBase

open CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase

/-- Auxiliary unimodal slope function `v_p(s) = (2^s - 1) / p^(s - 1) - 1`. -/
noncomputable def vSlope (p : ℕ) (s : ℝ) : ℝ :=
  (p : ℝ) * ((2 : ℝ) / p) ^ s - (p : ℝ) * ((1 : ℝ) / p) ^ s - 1

/-- Unique critical point `s_peak(p) = log(log p / log(p / 2)) / log 2` of `vSlope p`. -/
noncomputable def sPeak (p : ℕ) : ℝ :=
  Real.log (Real.log (p : ℝ) / Real.log ((p : ℝ) / 2)) / Real.log 2

lemma vSlope_eq_inv_eigenval_sub_one {p : ℕ} (hp : 0 < p) {s : ℝ} (hs : 0 < s) :
    vSlope p s = 1 / primeKirchhoffEigenval p s - 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have h2s : (2 : ℝ) ^ s - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hs)).ne'
  have hps : (p : ℝ) ^ s = (p : ℝ) * (p : ℝ) ^ (s - 1) := by
    calc (p : ℝ) ^ s = (p : ℝ) ^ ((s - 1) + 1) := by ring_nf
      _ = (p : ℝ) ^ (s - 1) * (p : ℝ) ^ (1 : ℝ) := Real.rpow_add hp_pos _ _
      _ = (p : ℝ) * (p : ℝ) ^ (s - 1) := by rw [Real.rpow_one]; ring
  unfold vSlope primeKirchhoffEigenval
  rw [Real.div_rpow (by norm_num) hp_pos.le, Real.div_rpow (by norm_num) hp_pos.le,
    Real.one_rpow, hps]
  have hp1_ne : (p : ℝ) ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
  field_simp [hp_pos.ne', hp1_ne, h2s]

lemma hasDerivAt_vSlope {p : ℕ} (hp : 3 ≤ p) (s : ℝ) :
    HasDerivAt (vSlope p)
      ((p : ℝ) * ((p : ℝ) ^ (-s)) * ((2 : ℝ) ^ s * Real.log (2 / (p : ℝ)) + Real.log (p : ℝ))) s := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hconst_rpow : ∀ {a : ℝ}, 0 < a → HasDerivAt (fun x : ℝ => a ^ x) (a ^ s * Real.log a) s := by
    intro a ha
    have heq : (fun x : ℝ => a ^ x) = fun x : ℝ => Real.exp (Real.log a * x) :=
      funext fun x => Real.rpow_def_of_pos ha x
    rw [heq]
    have hd := (Real.hasDerivAt_exp (Real.log a * s)).comp s
      ((hasDerivAt_id s).const_mul (Real.log a))
    refine hd.congr_deriv ?_
    rw [← Real.rpow_def_of_pos ha s]; ring
  have h1 := (hconst_rpow (div_pos (by norm_num : (0 : ℝ) < 2) hp_pos)).const_mul (p : ℝ)
  have h2 := (hconst_rpow (div_pos (by norm_num : (0 : ℝ) < 1) hp_pos)).const_mul (p : ℝ)
  have h3 := (h1.sub h2).sub_const 1
  refine h3.congr_deriv ?_
  have hr1 : ((2 : ℝ) / p) ^ s = (2 : ℝ) ^ s * (p : ℝ) ^ (-s) := by
    rw [Real.div_rpow (by norm_num) hp_pos.le, div_eq_mul_inv, Real.rpow_neg hp_pos.le]
  have hr2 : ((1 : ℝ) / p) ^ s = (p : ℝ) ^ (-s) := by
    rw [Real.div_rpow (by norm_num) hp_pos.le, Real.one_rpow, one_div, Real.rpow_neg hp_pos.le]
  have hlog : Real.log ((1 : ℝ) / p) = -Real.log (p : ℝ) := by
    rw [one_div, Real.log_inv]
  rw [hr1, hr2, hlog]; ring

private lemma deriv_sign_vSlope {p : ℕ} (hp : 3 ≤ p) :
    let g : ℝ → ℝ := fun s => (2 : ℝ) ^ s * Real.log (2 / (p : ℝ)) + Real.log (p : ℝ)
    StrictAnti g ∧ g (sPeak p) = 0 ∧
    (∀ s, s < sPeak p → 0 < deriv (vSlope p) s) ∧
    (∀ s, sPeak p < s → deriv (vSlope p) s < 0) := by
  intro g
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
  have hlog_neg : Real.log (2 / (p : ℝ)) < 0 :=
    Real.log_neg (div_pos (by norm_num) hp_pos) ((div_lt_one hp_pos).mpr hp_gt2)
  have hlog_p2_pos : 0 < Real.log ((p : ℝ) / 2) :=
    Real.log_pos ((one_lt_div (by norm_num : (0 : ℝ) < 2)).mpr hp_gt2)
  have hlog_p_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hanti : StrictAnti g := fun x y hxy => by
    have hlt : (2 : ℝ) ^ x < (2 : ℝ) ^ y := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hxy
    dsimp [g]; nlinarith
  have hzero : g (sPeak p) = 0 := by
    dsimp [g, sPeak]
    have h2pk : (2 : ℝ) ^ (Real.log (Real.log (p : ℝ) / Real.log ((p : ℝ) / 2)) / Real.log 2) =
        Real.log (p : ℝ) / Real.log ((p : ℝ) / 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rw [show Real.log 2 * (Real.log (Real.log (p : ℝ) / Real.log ((p : ℝ) / 2)) / Real.log 2) =
        Real.log (Real.log (p : ℝ) / Real.log ((p : ℝ) / 2)) by field_simp [hlog2]]
      exact Real.exp_log (div_pos hlog_p_pos hlog_p2_pos)
    rw [h2pk, show (2 : ℝ) / p = ((p : ℝ) / 2)⁻¹ by field_simp [hp_pos.ne'], Real.log_inv]
    field_simp [hlog_p2_pos.ne']; ring
  have hpos_pref : ∀ s : ℝ, 0 < (p : ℝ) * (p : ℝ) ^ (-s) :=
    fun s => mul_pos hp_pos (Real.rpow_pos_of_pos hp_pos _)
  refine ⟨hanti, hzero, fun s hs => ?_, fun s hs => ?_⟩
  · rw [(hasDerivAt_vSlope hp s).deriv]; exact mul_pos (hpos_pref s) (hzero ▸ hanti hs)
  · rw [(hasDerivAt_vSlope hp s).deriv]; exact mul_neg_of_pos_of_neg (hpos_pref s) (hzero ▸ hanti hs)

private lemma vSlope_strictMono_left {p : ℕ} (hp : 3 ≤ p) :
    StrictMonoOn (vSlope p) (Set.Iic (sPeak p)) :=
  strictMonoOn_of_deriv_pos (convex_Iic _)
    (fun s _ => (hasDerivAt_vSlope hp s).continuousAt.continuousWithinAt)
    (fun s hs => (deriv_sign_vSlope hp).2.2.1 s (by simpa [interior_Iic] using hs))

private lemma vSlope_strictAnti_right {p : ℕ} (hp : 3 ≤ p) :
    StrictAntiOn (vSlope p) (Set.Ici (sPeak p)) :=
  strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun s _ => (hasDerivAt_vSlope hp s).continuousAt.continuousWithinAt)
    (fun s hs => (deriv_sign_vSlope hp).2.2.2 s (by simpa [interior_Ici] using hs))

/-- **Universal Odd-Prime Critical-Slope Dichotomy (`p = 3` vs. `∀ p ≥ 5`) + Explicit `p = 5` Bracket.** -/
theorem prime_critical_slope_dichotomy :
    (primeKirchhoffEigenval 3 1 = 1 ∧
      (∀ s : ℝ, 0 < s → s < 1 → 1 < primeKirchhoffEigenval 3 s) ∧
      (∀ s : ℝ, 1 < s → s < 2 → primeKirchhoffEigenval 3 s < 1) ∧
      (∀ s : ℝ, 2 < s → 1 < primeKirchhoffEigenval 3 s)) ∧
    (∀ p : ℕ, 5 ≤ p →
      primeKirchhoffEigenval p 1 = 1 ∧
      ∃ sStar : ℝ, 0 < sStar ∧ sStar < 1 ∧
        primeKirchhoffEigenval p sStar = 1 ∧
        (∀ s : ℝ, 0 < s → s < sStar → 1 < primeKirchhoffEigenval p s) ∧
        (∀ s : ℝ, sStar < s → s < 1 → primeKirchhoffEigenval p s < 1)) ∧
    (1 < primeKirchhoffEigenval 5 (1 / 2) ∧ primeKirchhoffEigenval 5 (2 / 3) < 1) := by
  have hiff_gt : ∀ {p : ℕ} (hp : 0 < p) {s : ℝ} (hs : 0 < s),
      1 < primeKirchhoffEigenval p s ↔ vSlope p s < 0 := fun {p} hp {s} hs => by
    rw [vSlope_eq_inv_eigenval_sub_one hp hs]
    have hpos := primeKirchhoffEigenval_pos hp hs
    constructor <;> intro h
    · have : 1 / primeKirchhoffEigenval p s < 1 := (div_lt_one hpos).mpr h
      linarith
    · have : 1 / primeKirchhoffEigenval p s < 1 := by linarith
      exact (div_lt_one hpos).mp this
  have hiff_lt : ∀ {p : ℕ} (hp : 0 < p) {s : ℝ} (hs : 0 < s),
      primeKirchhoffEigenval p s < 1 ↔ 0 < vSlope p s := fun {p} hp {s} hs => by
    rw [vSlope_eq_inv_eigenval_sub_one hp hs]
    have hpos := primeKirchhoffEigenval_pos hp hs
    constructor <;> intro h
    · have : 1 < 1 / primeKirchhoffEigenval p s := (one_lt_div hpos).mpr h
      linarith
    · have : 1 < 1 / primeKirchhoffEigenval p s := by linarith
      exact (one_lt_div hpos).mp this
  have hiff_eq : ∀ {p : ℕ} (hp : 0 < p) {s : ℝ} (hs : 0 < s),
      primeKirchhoffEigenval p s = 1 ↔ vSlope p s = 0 := fun {p} hp {s} hs => by
    rw [vSlope_eq_inv_eigenval_sub_one hp hs]
    have hpos := primeKirchhoffEigenval_pos hp hs
    constructor <;> intro h
    · rw [h]; norm_num
    · have : 1 / primeKirchhoffEigenval p s = 1 := by linarith
      rw [one_div] at this; exact inv_eq_one.mp this
  have hv0 : ∀ p : ℕ, 0 < p → vSlope p 0 = -1 := fun p _ => by unfold vSlope; simp
  have hv1 : ∀ p : ℕ, 0 < p → vSlope p 1 = 0 := fun p hp => by
    have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    unfold vSlope; norm_num; field_simp [this]; ring
  refine ⟨?_, ?_, ?_⟩
  · have hlam3_1 : primeKirchhoffEigenval 3 1 = 1 := by unfold primeKirchhoffEigenval; norm_num
    have hv3_2 : vSlope 3 2 = 0 := by unfold vSlope; norm_num
    have hg3_1 : 0 < (2 : ℝ) ^ (1 : ℝ) * Real.log (2 / 3) + Real.log 3 := by
      have : (2 : ℝ) ^ (1 : ℝ) * Real.log (2 / 3) + Real.log 3 = Real.log (4 / 3) := by
        rw [Real.rpow_one, ← Real.log_rpow (by norm_num : (0 : ℝ) < 2 / 3),
          ← Real.log_mul (by positivity) (by norm_num : (3 : ℝ) ≠ 0)]; norm_num
      rw [this]; exact Real.log_pos (by norm_num)
    have hg3_2 : (2 : ℝ) ^ (2 : ℝ) * Real.log (2 / 3) + Real.log 3 < 0 := by
      have : (2 : ℝ) ^ (2 : ℝ) * Real.log (2 / 3) + Real.log 3 = Real.log (16 / 27) := by
        rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
          show (4 : ℝ) * Real.log (2 / 3) = Real.log ((2 / 3 : ℝ) ^ (4 : ℕ)) by
            rw [Real.log_pow]; ring,
          ← Real.log_mul (by norm_num : (2 / 3 : ℝ) ^ 4 ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)]
        norm_num
      rw [this]; exact Real.log_neg (by norm_num) (by norm_num)
    have hpk_gt1 : 1 < sPeak 3 := by
      by_contra hle; push Not at hle
      have hds := deriv_sign_vSlope (p := 3) (by decide)
      have := hds.1.antitone (show sPeak 3 ≤ 1 from hle)
      linarith [hds.2.1, hg3_1]
    have hpk_lt2 : sPeak 3 < 2 := by
      by_contra hle; push Not at hle
      have hds := deriv_sign_vSlope (p := 3) (by decide)
      have := hds.1.antitone (show (2 : ℝ) ≤ sPeak 3 from hle)
      linarith [hds.2.1, hg3_2]
    refine ⟨hlam3_1, ?_, ?_, ?_⟩
    · intro s hs0 hs1
      rw [hiff_gt (by decide) hs0, ← hv1 3 (by decide)]
      exact vSlope_strictMono_left (by decide)
        (Set.mem_Iic.mpr (by linarith : s ≤ sPeak 3))
        (Set.mem_Iic.mpr hpk_gt1.le) hs1
    · intro s hs1 hs2
      rw [hiff_lt (by decide) (by linarith)]
      rcases le_total s (sPeak 3) with hle | hge
      · rw [← hv1 3 (by decide)]
        exact vSlope_strictMono_left (by decide)
          (Set.mem_Iic.mpr hpk_gt1.le) (Set.mem_Iic.mpr hle) hs1
      · rw [← hv3_2]
        exact vSlope_strictAnti_right (by decide)
          (Set.mem_Ici.mpr hge) (Set.mem_Ici.mpr hpk_lt2.le) hs2
    · intro s hs2
      rw [hiff_gt (by decide) (by linarith), ← hv3_2]
      exact vSlope_strictAnti_right (by decide)
        (Set.mem_Ici.mpr hpk_lt2.le)
        (Set.mem_Ici.mpr (by linarith : sPeak 3 ≤ s)) hs2
  · intro p hp5
    have hp3 : 3 ≤ p := by omega
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hlam1 : primeKirchhoffEigenval p 1 = 1 :=
      (hiff_eq (by omega) (by norm_num)).mpr (hv1 p (by omega))
    have hg1_neg : (2 : ℝ) ^ (1 : ℝ) * Real.log (2 / (p : ℝ)) + Real.log (p : ℝ) < 0 := by
      have : (2 : ℝ) ^ (1 : ℝ) * Real.log (2 / (p : ℝ)) + Real.log (p : ℝ) =
          Real.log (4 / (p : ℝ)) := by
        rw [Real.rpow_one, show (2 : ℝ) * Real.log (2 / p) = Real.log ((2 / (p : ℝ)) ^ (2 : ℕ)) by
            rw [Real.log_pow]; ring,
          ← Real.log_mul (by positivity) hp_pos.ne']
        congr 1; field_simp [hp_pos.ne']; ring
      rw [this]
      have hp4 : (4 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 4 < p)
      exact Real.log_neg (div_pos (by norm_num) hp_pos) ((div_lt_one hp_pos).mpr hp4)
    have hpk_lt1 : sPeak p < 1 := by
      by_contra hle; push Not at hle
      have hds := deriv_sign_vSlope hp3
      have := hds.1.antitone (show (1 : ℝ) ≤ sPeak p from hle)
      linarith [hds.2.1, hg1_neg]
    have hpk_pos : 0 < sPeak p := by
      unfold sPeak
      have hp2r : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
      have hlp2 : 0 < Real.log ((p : ℝ) / 2) := Real.log_pos ((one_lt_div (by norm_num)).mpr hp2r)
      have hlt : Real.log ((p : ℝ) / 2) < Real.log (p : ℝ) :=
        Real.log_lt_log (by linarith) (by linarith)
      exact div_pos (Real.log_pos ((one_lt_div hlp2).mpr hlt)) (Real.log_pos (by norm_num))
    have hvp_pos : 0 < vSlope p (sPeak p) := by
      rw [← hv1 p (by omega)]
      exact vSlope_strictAnti_right hp3 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hpk_lt1.le) hpk_lt1
    have hcont : ContinuousOn (vSlope p) (Set.Icc 0 (sPeak p)) :=
      fun s _ => (hasDerivAt_vSlope hp3 s).continuousAt.continuousWithinAt
    have hmem : (0 : ℝ) ∈ Set.Icc (vSlope p 0) (vSlope p (sPeak p)) :=
      ⟨by rw [hv0 p (by omega)]; norm_num, hvp_pos.le⟩
    obtain ⟨sStar, hs_mem, hvs_eq⟩ := intermediate_value_Icc hpk_pos.le hcont hmem
    have hs_pos : 0 < sStar := lt_of_le_of_ne hs_mem.1 (fun h => by
      subst h; rw [hv0 p (by omega)] at hvs_eq; norm_num at hvs_eq)
    have hs_lt_pk : sStar < sPeak p := lt_of_le_of_ne hs_mem.2 (fun h => by
      subst h; linarith [hvp_pos, hvs_eq])
    refine ⟨hlam1, sStar, hs_pos, lt_trans hs_lt_pk hpk_lt1,
      (hiff_eq (by omega) hs_pos).mpr hvs_eq, ?_, ?_⟩
    · intro s hs0 hss
      rw [hiff_gt (by omega) hs0, ← hvs_eq]
      exact vSlope_strictMono_left hp3 (lt_trans hss hs_lt_pk).le hs_lt_pk.le hss
    · intro s hss hs1
      rw [hiff_lt (by omega) (lt_trans hs_pos hss)]
      rcases le_total s (sPeak p) with hle | hge
      · rw [← hvs_eq]
        exact vSlope_strictMono_left hp3 hs_lt_pk.le hle hss
      · rw [← hv1 p (by omega)]
        exact vSlope_strictAnti_right hp3 hge hpk_lt1.le hs1
  · constructor
    · unfold primeKirchhoffEigenval
      have hden : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) - 1 :=
        sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num))
      rw [one_lt_div hden]
      have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      have h5 : ((5 : ℝ) ^ ((1 / 2 : ℝ) - 1)) ^ 2 = 1 / 5 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
      have h2_lt : (2 : ℝ) ^ (1 / 2 : ℝ) < 142 / 100 := by
        nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 2 : ℝ), hsq]
      have h5_gt : (44 / 100 : ℝ) < (5 : ℝ) ^ ((1 / 2 : ℝ) - 1) := by
        nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) ((1 / 2 : ℝ) - 1), h5]
      linarith
    · unfold primeKirchhoffEigenval
      have hden : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) - 1 :=
        sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num))
      rw [div_lt_one hden]
      have h2c : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      have h5c : ((5 : ℝ) ^ ((2 / 3 : ℝ) - 1)) ^ 3 = 1 / 5 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
      have h2_gt : (1587 / 1000 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := by
        have hx : (0 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by norm_num) _
        by_contra hle; push Not at hle
        have : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 ≤ (1587 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ hx hle 3
        rw [h2c] at this; norm_num at this
      have h5_lt : (5 : ℝ) ^ ((2 / 3 : ℝ) - 1) < (585 / 1000 : ℝ) := by
        have hx : (0 : ℝ) ≤ (5 : ℝ) ^ ((2 / 3 : ℝ) - 1) := Real.rpow_nonneg (by norm_num) _
        by_contra hle; push Not at hle
        have : (585 / 1000 : ℝ) ^ 3 ≤ ((5 : ℝ) ^ ((2 / 3 : ℝ) - 1)) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) hle 3
        rw [h5c] at this; norm_num at this
      linarith

end CollatzAnalytic.GeneralPrimeKirchhoffSlopeDichotomyBase

-- APAF Bioinformatics | GeneralPrimeKirchhoffSlopeDichotomyBase.lean | Approved | 2026-12-23
