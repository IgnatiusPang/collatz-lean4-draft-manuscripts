/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ParametricKirchhoffPhaseTransitionBase

/-!
# Parametric `3`-Adic Kirchhoff Operator: Odd-`c` Transfer, Kakutani Threshold, & `#624` (Facade)

Re-exports `CollatzAnalytic.ParametricKirchhoffPhaseTransitionBase` (Sections 1 & 2:
`r = 1` base case, recovery of `#623`, all-`s` rank-`1` nilpotency, exact spectrum,
martingale fibre consistency, and `L^2` Pythagoras orthogonality) inside the same
namespace, and proves the `#421` odd-`c` transfer (Section 3), the sharp Kakutani
singularity threshold at `s_sing = log_2(3 / 2)` (Section 4), and principal bundle `#624`.
-/

namespace CollatzAnalytic.ParametricKirchhoffPhaseTransitionCore

open scoped BigOperators
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.TwoPowOrderModThreePowLTEBase
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
open CollatzAnalytic.KirchhoffOperatorNilpotencyBase
open CollatzAnalytic.KirchhoffOperatorNilpotencyCore
open CollatzAnalytic.ParametricKirchhoffOperatorBase
open CollatzAnalytic.TowerSyracIterDistEquivalenceAndLpMomentCore

/-! ## 3. Unconditional `#421` Odd-`c` Transfer (`L^2`, `L^p`, Orlicz `L log L`) -/

private lemma coprimeMean_comp_kirchhoffWeight_all_c {c : ℤ} {r : ℕ}
    (hr : 1 ≤ r) (hc : c % 3 ≠ 0) (φ : ℝ → ℝ) :
    coprimeMean r (fun y => φ (kirchhoffWeight c r y)) =
      coprimeMean r (fun y => φ ((2 / 21 : ℝ) * towerEigVec r y)) := by
  rw [← coprimeMean_conj hr hc (fun y => φ (kirchhoffWeight c r y))]
  unfold coprimeMean; congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  rw [kirchhoffWeight_odd_c_conjugacy hr hc y, kirchhoffWeight_pos_one_eq_two_div_21_towerEigVec r hr y]

private lemma towerEigVec_nonneg' {r : ℕ} (hr : 1 ≤ r) (y : ℕ) : 0 ≤ towerEigVec r y := by
  by_cases h3 : y % 3 = 0
  · rw [towerEigVec_zero_of_dvd_three hr h3]
  · exact le_trans (by positivity) (towerEigVec_pos hr h3).1

/-- **Unconditional Polynomial `L^2` Bound for All `3 ∤ c` (`0` Premises, `#421` + `#623`).** -/
theorem kirchhoffWeight_all_c_l2_poly_bound :
    ∃ C_L2 : ℝ, 0 < C_L2 ∧ ∀ {c : ℤ} {r : ℕ}, 1 ≤ r → c % 3 ≠ 0 →
      coprimeMean r (fun y => (kirchhoffWeight c r y) ^ 2) ≤ C_L2 * ((r + 1 : ℕ) : ℝ) ^ 5 := by
  obtain ⟨C₀, hC₀, hbd⟩ := unconditional_towerEigVec_l2_poly_bound
  refine ⟨(2 / 21 : ℝ) ^ 2 * C₀, by positivity, fun {c} {r} hr hc => ?_⟩
  rw [coprimeMean_comp_kirchhoffWeight_all_c hr hc (fun x => x ^ 2)]
  have hpull : coprimeMean r (fun y => ((2 / 21 : ℝ) * towerEigVec r y) ^ 2) =
      (2 / 21 : ℝ) ^ 2 * coprimeMean r (fun y => (towerEigVec r y) ^ 2) := by
    unfold coprimeMean; simp_rw [mul_pow, ← Finset.mul_sum]; ring
  rw [hpull, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbd hr) (by positivity)

/-- **Unconditional Uniform Subcritical `L^p` Bound for All `3 ∤ c` (`1 < p < 2`, `0` Premises).** -/
theorem kirchhoffWeight_all_c_lp_uniform_bound {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ {c : ℤ} {r : ℕ}, 1 ≤ r → c % 3 ≠ 0 →
      coprimeMean r (fun y => (kirchhoffWeight c r y) ^ p) ≤ C_p := by
  obtain ⟨C₀, hC₀, hbd⟩ := unconditional_towerEigVec_lp_uniform_bound hp1 hp2
  refine ⟨(2 / 21 : ℝ) ^ p * C₀, by positivity, fun {c} {r} hr hc => ?_⟩
  rw [coprimeMean_comp_kirchhoffWeight_all_c hr hc (fun x => x ^ p)]
  have hpull : coprimeMean r (fun y => ((2 / 21 : ℝ) * towerEigVec r y) ^ p) =
      (2 / 21 : ℝ) ^ p * coprimeMean r (fun y => (towerEigVec r y) ^ p) := by
    unfold coprimeMean
    have heq : ∀ y : ℕ, ((2 / 21 : ℝ) * towerEigVec r y) ^ p =
        (2 / 21 : ℝ) ^ p * (towerEigVec r y) ^ p :=
      fun y => Real.mul_rpow (by norm_num) (towerEigVec_nonneg' hr y)
    simp_rw [heq, ← Finset.mul_sum]; ring
  rw [hpull]
  exact mul_le_mul_of_nonneg_left (hbd r hr) (by positivity)

/-- **Unconditional Uniform Orlicz `L log L` Bound for All `3 ∤ c` (`0` Premises).** -/
theorem kirchhoffWeight_all_c_orlicz_llogl_uniform_bound :
    ∃ C_orl : ℝ, 0 < C_orl ∧ ∀ {c : ℤ} {r : ℕ}, 1 ≤ r → c % 3 ≠ 0 →
      coprimeMean r (fun y => kirchhoffWeight c r y * Real.log (max (kirchhoffWeight c r y) 1)) ≤ C_orl := by
  obtain ⟨C₀, hC₀, hbd⟩ := unconditional_towerEigVec_orlicz_llogl_uniform_bound
  refine ⟨(2 / 21 : ℝ) * C₀, by positivity, fun {c} {r} hr hc => ?_⟩
  rw [coprimeMean_comp_kirchhoffWeight_all_c hr hc (fun x => x * Real.log (max x 1))]
  have hpt : ∀ y ∈ coprimeClasses r,
      ((2 / 21 : ℝ) * towerEigVec r y) * Real.log (max ((2 / 21 : ℝ) * towerEigVec r y) 1) ≤
        (2 / 21 : ℝ) * (towerEigVec r y * Real.log (max (towerEigVec r y) 1)) := by
    intro y _
    have hv_nn : 0 ≤ towerEigVec r y := towerEigVec_nonneg' hr y
    have hle : max ((2 / 21 : ℝ) * towerEigVec r y) 1 ≤ max (towerEigVec r y) 1 :=
      max_le_max (by linarith) le_rfl
    have hpos : 0 < max ((2 / 21 : ℝ) * towerEigVec r y) 1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hlog := Real.log_le_log hpos hle
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hv_nn) (by norm_num)
  have hmean : coprimeMean r (fun y => ((2 / 21 : ℝ) * towerEigVec r y) *
      Real.log (max ((2 / 21 : ℝ) * towerEigVec r y) 1)) ≤
      (2 / 21 : ℝ) * coprimeMean r (fun y => towerEigVec r y * Real.log (max (towerEigVec r y) 1)) := by
    unfold coprimeMean
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg ((coprimeClasses r).card))
    linarith only [hdiv, mul_div_assoc (2 / 21 : ℝ)
      (∑ y ∈ coprimeClasses r, towerEigVec r y * Real.log (max (towerEigVec r y) 1))
      ((coprimeClasses r).card : ℝ)]
  exact hmean.trans (mul_le_mul_of_nonneg_left (hbd r hr) (by norm_num))

/-! ## 4. Sharp Kakutani Singularity Threshold at `s_sing = log_2(3 / 2)` -/

/-- Exact level-to-level operator recurrence `h_r = λ_3(s)^(-1) * K_r(s) h_{r-1}` (`r ≥ 2`). -/
theorem kirchhoffWeightParam_succ_eq_scaled_op {c : ℤ} {s : ℝ} {r : ℕ}
    (hs : 0 < s) (hr : 2 ≤ r) (y : ℕ) :
    kirchhoffWeightParam c s r y =
      (kirchhoffEigenval s)⁻¹ * kirchhoffOpParam c s r (kirchhoffWeightParam c s (r - 1)) y := by
  have hfavg_one : fibreAvg r (fun _ => (1 : ℝ)) = fun _ => 1 := by
    funext x; unfold fibreAvg; ring
  have hiter_eq : ∀ z : ℕ,
      ((kirchhoffOpParam c s r)^[r] (fun _ => 1)) z =
        kirchhoffOpParam c s r ((kirchhoffOpParam c s (r - 1))^[r - 1] (fun _ => 1)) z := fun z => by
    have hs1 : ((kirchhoffOpParam c s r)^[r] (fun _ => 1)) z =
        kirchhoffOpParam c s r ((kirchhoffOpParam c s r)^[r - 1] (fun _ => 1)) z := by
      have hfn : (kirchhoffOpParam c s r)^[r] (fun _ => 1) =
          kirchhoffOpParam c s r ((kirchhoffOpParam c s r)^[r - 1] (fun _ => 1)) := by
        obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        exact Function.iterate_succ_apply' (kirchhoffOpParam c s (k + 1)) k (fun _ => 1)
      exact congrFun hfn z
    rw [hs1, kirchhoffOpParam_eq_of_fibreAvg hr]
    exact kirchhoffOpParam_congr_mod (fun x _ _ => by
      rw [fibreAvg_iterate_kirchhoffOpParam hs hr (r - 1) (fun _ => 1) x, hfavg_one]) z
  unfold kirchhoffWeightParam
  rw [hiter_eq y, kirchhoffOpParam_smul]
  have hpow_r : (kirchhoffEigenval s)⁻¹ ^ r = (kirchhoffEigenval s)⁻¹ * (kirchhoffEigenval s)⁻¹ ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  rw [hpow_r, mul_assoc]

private lemma corner_step_lower {s : ℝ} (hs : 0 < s) {r : ℕ} (hr : 2 ≤ r) :
    3 * (1 - (2 : ℝ) ^ (-s)) * kirchhoffWeightParam 1 s (r - 1) (3 ^ (r - 1) - 1) ≤
      kirchhoffWeightParam 1 s r (3 ^ r - 1) := by
  rw [kirchhoffWeightParam_succ_eq_scaled_op hs hr, kirchhoffOpParam_collapsed_to_prev hs hr]
  set P' : ℕ := 2 * 3 ^ (r - 1)
  have hP'_pos : 1 ≤ P' := Nat.mul_pos (by decide) (pow_pos (by decide) (r - 1))
  have hterm_nn : ∀ b ∈ Finset.Icc 1 P',
      0 ≤ (let num₀ : ℤ := (2 : ℤ) ^ b * (((3 ^ r - 1) % 3 ^ r : ℕ) : ℤ) - 1
           if num₀ % 3 = 0 ∧ intModThreePow (r - 1) (num₀ / 3) % 3 ≠ 0 then
             kirchhoffStepWeight s P' b *
               fibreAvg r (kirchhoffWeightParam 1 s (r - 1)) (intModThreePow (r - 1) (num₀ / 3))
           else 0) := by
    intro b _; dsimp only
    split_ifs
    · refine mul_nonneg (kirchhoffStepWeight_pos hs hP'_pos).le ?_
      unfold fibreAvg
      have hnn := kirchhoffWeightParam_nonneg (c := 1) (r := r - 1) hs
      set idx := intModThreePow (r - 1) (((2 : ℤ) ^ b * (((3 ^ r - 1) % 3 ^ r : ℕ) : ℤ) - 1) / 3)
      linarith [hnn (idx % 3 ^ (r - 1)), hnn (idx % 3 ^ (r - 1) + 3 ^ (r - 1)),
        hnn (idx % 3 ^ (r - 1) + 2 * 3 ^ (r - 1))]
    · exact le_rfl
  have hsingle := Finset.single_le_sum hterm_nn (Finset.mem_Icc.mpr ⟨le_rfl, hP'_pos⟩)
  have h3r_pos : 1 ≤ 3 ^ r := pow_pos (by decide : 0 < 3) r
  have h3p_pos : 1 ≤ 3 ^ (r - 1) := pow_pos (by decide : 0 < 3) (r - 1)
  have h3_dvd : 3 ∣ 3 ^ (r - 1) := dvd_pow_self 3 (by omega)
  have hmod_y : (3 ^ r - 1) % 3 ^ r = 3 ^ r - 1 := Nat.mod_eq_of_lt (by omega)
  have hpow3 : (3 : ℤ) ^ r = 3 * (3 : ℤ) ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hnum_eq : (2 : ℤ) ^ 1 * (((3 ^ r - 1 : ℕ) : ℤ)) - 1 = 3 * (2 * (3 : ℤ) ^ (r - 1) - 1) := by
    have hcast : ((3 ^ r - 1 : ℕ) : ℤ) = (3 : ℤ) ^ r - 1 := by
      rw [Nat.cast_sub h3r_pos]; push_cast; rfl
    rw [hcast, hpow3]; ring
  have hmod3_0 : ((2 : ℤ) ^ 1 * (((3 ^ r - 1 : ℕ) : ℤ)) - 1) % 3 = 0 := by
    rw [hnum_eq, Int.mul_emod_right]
  have hdiv_eq : ((2 : ℤ) ^ 1 * (((3 ^ r - 1 : ℕ) : ℤ)) - 1) / 3 = 2 * (3 : ℤ) ^ (r - 1) - 1 := by
    rw [hnum_eq, Int.mul_ediv_cancel_left _ (by decide : (3 : ℤ) ≠ 0)]
  have hx_eq : intModThreePow (r - 1) (2 * (3 : ℤ) ^ (r - 1) - 1) = 3 ^ (r - 1) - 1 := by
    rw [show 2 * (3 : ℤ) ^ (r - 1) - 1 = ((3 : ℤ) ^ (r - 1) - 1) + 1 * (3 : ℤ) ^ (r - 1) by ring,
      intModThreePow_add_mul]
    unfold intModThreePow
    have hnn : 0 ≤ (3 : ℤ) ^ (r - 1) - 1 := by
      have : (1 : ℤ) ≤ (3 : ℤ) ^ (r - 1) := by exact_mod_cast h3p_pos
      linarith
    have hlt : (3 : ℤ) ^ (r - 1) - 1 < (3 : ℤ) ^ (r - 1) := by linarith
    rw [Int.emod_eq_of_lt hnn hlt]
    have : ((3 : ℤ) ^ (r - 1) - 1) = ((3 ^ (r - 1) - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub h3p_pos]; push_cast; rfl
    rw [this]; exact Int.toNat_natCast _
  have hx_nd3 : (3 ^ (r - 1) - 1) % 3 ≠ 0 := by
    obtain ⟨m, hm⟩ := h3_dvd
    have hm1 : 1 ≤ m := by omega
    rw [hm]; omega
  have hfavg_eq : fibreAvg r (kirchhoffWeightParam 1 s (r - 1)) (3 ^ (r - 1) - 1) =
      kirchhoffWeightParam 1 s (r - 1) (3 ^ (r - 1) - 1) := by
    have hm1 : kirchhoffWeightParam 1 s (r - 1) (3 ^ (r - 1) - 1 + 3 ^ (r - 1)) =
        kirchhoffWeightParam 1 s (r - 1) (3 ^ (r - 1) - 1) := by
      rw [← kirchhoffWeightParam_mod_eq 1 s (by omega : 1 ≤ r - 1), Nat.add_mod_right,
        kirchhoffWeightParam_mod_eq 1 s (by omega : 1 ≤ r - 1)]
    have hm2 : kirchhoffWeightParam 1 s (r - 1) (3 ^ (r - 1) - 1 + 2 * 3 ^ (r - 1)) =
        kirchhoffWeightParam 1 s (r - 1) (3 ^ (r - 1) - 1) := by
      rw [← kirchhoffWeightParam_mod_eq 1 s (by omega : 1 ≤ r - 1), Nat.add_mul_mod_self_right,
        kirchhoffWeightParam_mod_eq 1 s (by omega : 1 ≤ r - 1)]
    unfold fibreAvg
    rw [Nat.mod_eq_of_lt (by omega : 3 ^ (r - 1) - 1 < 3 ^ (r - 1)), hm1, hm2]; ring
  dsimp only at hsingle
  rw [hmod_y, hmod3_0, hdiv_eq, hx_eq, ite_eq_left ⟨rfl, hx_nd3⟩, hfavg_eq] at hsingle
  have hw_lb : kirchhoffEigenval s * (3 * (1 - (2 : ℝ) ^ (-s))) ≤ kirchhoffStepWeight s P' 1 := by
    set X : ℝ := (2 : ℝ) ^ (s * (P' : ℝ))
    have hX_gt : (1 : ℝ) < X := two_rpow_gt_one (mul_pos hs (by exact_mod_cast (by omega : 0 < P')))
    have hX_pos : 0 < X := by linarith
    have h2s_gt : (1 : ℝ) < (2 : ℝ) ^ s := two_rpow_gt_one hs
    have h2s_pos : 0 < (2 : ℝ) ^ s := by linarith
    have hlhs : kirchhoffEigenval s * (3 * (1 - (2 : ℝ) ^ (-s))) = (3 : ℝ) ^ s * (2 : ℝ) ^ (-s) := by
      unfold kirchhoffEigenval
      have h3s : (3 : ℝ) ^ (s - 1) * 3 = (3 : ℝ) ^ s := by
        calc (3 : ℝ) ^ (s - 1) * 3 = (3 : ℝ) ^ (s - 1) * (3 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (3 : ℝ) ^ ((s - 1) + 1) := (Real.rpow_add (by norm_num) _ _).symm
          _ = (3 : ℝ) ^ s := by ring_nf
      have h1m : 1 - (2 : ℝ) ^ (-s) = ((2 : ℝ) ^ s - 1) / (2 : ℝ) ^ s := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; field_simp [h2s_pos.ne']
      rw [h1m, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [h2s_pos.ne', (sub_pos.mpr h2s_gt).ne']
      linarith [h3s]
    have hnum_w : (2 : ℝ) ^ (s * ((P' - 1 : ℕ) : ℝ)) = X * (2 : ℝ) ^ (-s) := by
      have : s * ((P' - 1 : ℕ) : ℝ) = s * (P' : ℝ) + (-s) := by
        rw [Nat.cast_sub hP'_pos, Nat.cast_one]; ring
      rw [this, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    unfold kirchhoffStepWeight
    rw [hlhs, hnum_w]
    have hratio : (1 : ℝ) ≤ X / (X - 1) := (one_le_div (sub_pos.mpr hX_gt)).mpr (by linarith)
    calc (3 : ℝ) ^ s * (2 : ℝ) ^ (-s)
        = (3 : ℝ) ^ s * (2 : ℝ) ^ (-s) * 1 := by ring
      _ ≤ (3 : ℝ) ^ s * (2 : ℝ) ^ (-s) * (X / (X - 1)) :=
          mul_le_mul_of_nonneg_left hratio (mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le
            (Real.rpow_pos_of_pos (by norm_num) _).le)
      _ = (3 : ℝ) ^ s * (X * (2 : ℝ) ^ (-s)) / (X - 1) := by ring
  have hlam_inv_nn : 0 ≤ (kirchhoffEigenval s)⁻¹ := inv_nonneg.mpr (kirchhoffEigenval_pos hs).le
  have hlam_ne : kirchhoffEigenval s ≠ 0 := (kirchhoffEigenval_pos hs).ne'
  set rhsSum := ∑ b ∈ Finset.Icc 1 P',
    let num₀ : ℤ := (2 : ℤ) ^ b * (((3 ^ r - 1) % 3 ^ r : ℕ) : ℤ) - 1
    if num₀ % 3 = 0 ∧ intModThreePow (r - 1) (num₀ / 3) % 3 ≠ 0 then
      kirchhoffStepWeight s P' b *
        fibreAvg r (kirchhoffWeightParam 1 s (r - 1)) (intModThreePow (r - 1) (num₀ / 3))
    else 0
  have h1 : 3 * (1 - (2 : ℝ) ^ (-s)) * kirchhoffWeightParam 1 s (r - 1) (3 ^ (r - 1) - 1) =
      (kirchhoffEigenval s)⁻¹ *
        ((kirchhoffEigenval s * (3 * (1 - (2 : ℝ) ^ (-s)))) *
          kirchhoffWeightParam 1 s (r - 1) (3 ^ (r - 1) - 1)) := by field_simp [hlam_ne]
  have h2 : (kirchhoffEigenval s)⁻¹ *
        ((kirchhoffEigenval s * (3 * (1 - (2 : ℝ) ^ (-s)))) *
          kirchhoffWeightParam 1 s (r - 1) (3 ^ (r - 1) - 1)) ≤
      (kirchhoffEigenval s)⁻¹ *
        (kirchhoffStepWeight s P' 1 * kirchhoffWeightParam 1 s (r - 1) (3 ^ (r - 1) - 1)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hw_lb (kirchhoffWeightParam_nonneg hs _)) hlam_inv_nn
  have h3 : (kirchhoffEigenval s)⁻¹ *
        (kirchhoffStepWeight s P' 1 * kirchhoffWeightParam 1 s (r - 1) (3 ^ (r - 1) - 1)) ≤
      (kirchhoffEigenval s)⁻¹ * rhsSum :=
    mul_le_mul_of_nonneg_left (by simpa [rhsSum, hmod_y] using hsingle) hlam_inv_nn
  exact h1.trans_le (h2.trans h3)

/-- **Universal Corner Geometric Lower Bound (`∀ s > 0, r ≥ 1, c : ℤ, c % 3 ≠ 0`).** -/
theorem kirchhoffWeightParam_corner_geom_lower_all_c {c : ℤ} {s : ℝ} {r : ℕ}
    (hs : 0 < s) (hr : 1 ≤ r) (hc : c % 3 ≠ 0) :
    (2 * (2 : ℝ) ^ s / (1 + (2 : ℝ) ^ s)) * (3 * (1 - (2 : ℝ) ^ (-s))) ^ (r - 1) ≤
      kirchhoffWeightParam c s r (mulModThreePow c r (3 ^ r - 1)) := by
  rw [kirchhoffWeightParam_odd_c_conjugacy hr hc]
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction m with
  | zero =>
      simp only [Nat.add_sub_cancel, pow_zero, mul_one, show 3 ^ 1 - 1 = 2 by decide]
      rw [kirchhoffWeightParam_one_pos_one hs 2]
      simp
  | succ n ih =>
      have hw_nn : 0 ≤ 3 * (1 - (2 : ℝ) ^ (-s)) := by
        have hlt : (2 : ℝ) ^ (-s) < 1 := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          exact inv_lt_one_of_one_lt₀ (two_rpow_gt_one hs)
        linarith
      have h1 : (2 * (2 : ℝ) ^ s / (1 + (2 : ℝ) ^ s)) * (3 * (1 - (2 : ℝ) ^ (-s))) ^ (n + 1) =
          (3 * (1 - (2 : ℝ) ^ (-s))) *
            ((2 * (2 : ℝ) ^ s / (1 + (2 : ℝ) ^ s)) * (3 * (1 - (2 : ℝ) ^ (-s))) ^ n) := by
        rw [pow_succ]; ring
      have h2 := mul_le_mul_of_nonneg_left ih hw_nn
      have h3 := corner_step_lower hs (by omega : 2 ≤ n + 2)
      exact h1.trans_le (h2.trans (by simpa [Nat.add_sub_cancel] using h3))

/-- **Exact Kakutani Singularity Threshold Characterisation (`s_sing = log_2(3 / 2)`).** -/
theorem corner_growth_factor_gt_one_iff {s : ℝ} :
    (1 < 3 * (1 - (2 : ℝ) ^ (-s)) ↔ sSingThreeHalves < s) ∧
    3 * (1 - (2 : ℝ) ^ (-sSingThreeHalves)) = 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hval : (2 : ℝ) ^ (-sSingThreeHalves) = 2 / 3 := by
    unfold sSingThreeHalves
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog_inv : -Real.log (3 / 2) = Real.log (2 / 3) := by
      rw [← Real.log_inv]; norm_num
    have hexp : Real.log 2 * -(Real.log (3 / 2) / Real.log 2) = Real.log (2 / 3) := by
      rw [show -(Real.log (3 / 2) / Real.log 2) = (-Real.log (3 / 2)) / Real.log 2 by ring,
        hlog_inv, mul_div_cancel₀ _ hlog2.ne']
    rw [hexp, Real.exp_log (by norm_num : (0 : ℝ) < 2 / 3)]
  refine ⟨?_, by rw [hval]; norm_num⟩
  constructor
  · intro h
    have hlt : (2 : ℝ) ^ (-s) < (2 : ℝ) ^ (-sSingThreeHalves) := by rw [hval]; linarith
    have hneg : -s < -sSingThreeHalves :=
      (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hlt
    linarith
  · intro h
    have hneg : -s < -sSingThreeHalves := by linarith
    have hlt : (2 : ℝ) ^ (-s) < (2 : ℝ) ^ (-sSingThreeHalves) :=
      (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hneg
    rw [hval] at hlt; linarith

/-- **Universal `L^∞` Divergence Above `s_sing = log_2(3 / 2)` for Every `3 ∤ c`.** -/
theorem kirchhoffWeightParam_unbounded_of_gt_log2_three_halves {c : ℤ} {s : ℝ}
    (hs : sSingThreeHalves < s) (hc : c % 3 ≠ 0) (M : ℝ) :
    ∃ r : ℕ, 1 ≤ r ∧ ∃ y ∈ coprimeClasses r, M ≤ kirchhoffWeightParam c s r y := by
  have hs_pos : 0 < s := lt_trans
    (div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))) hs
  set α : ℝ := 3 * (1 - (2 : ℝ) ^ (-s))
  set c₀ : ℝ := 2 * (2 : ℝ) ^ s / (1 + (2 : ℝ) ^ s)
  have hα : 1 < α := corner_growth_factor_gt_one_iff.1.mpr hs
  have hc₀ : 0 < c₀ := div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
    (by linarith [two_rpow_gt_one hs_pos])
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (M / c₀) hα
  refine ⟨m + 1, by omega, mulModThreePow c (m + 1) (3 ^ (m + 1) - 1), ?_, ?_⟩
  · refine mulModThreePow_mem_coprimeClasses (by omega) hc ?_
    have : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (by omega)
    have : 1 ≤ 3 ^ (m + 1) := pow_pos (by decide : 0 < 3) (m + 1)
    omega
  · have hlow := kirchhoffWeightParam_corner_geom_lower_all_c hs_pos (by omega : 1 ≤ m + 1) hc
    simp only [Nat.add_sub_cancel] at hlow
    have hM : M ≤ c₀ * α ^ m := by
      have := (div_le_iff₀ hc₀).mp hm.le
      linarith
    exact hM.trans hlow

/-! ## 5. Principal Declaration `#624` (`0` Axioms, Honest Non-Closure) -/

/-- **Principal `#624` Bundle (`0` Axioms, `Side A` / `Side B`):**
Universal all-`s > 0`, all-`r ≥ 1`, all-`3 ∤ c` parametric `3`-adic Kirchhoff operator theory:
fibre commutation, `r`-step rank-`1` nilpotency with eigenvalue `λ_3(s) = 3^(s - 1) / (2^s - 1)`,
exact spectrum, odd-`c` conjugacy, martingale `L^2` Pythagoras orthogonality, exact recovery of
`#623` at `s = 1`, unconditional `#421` `L^2` / subcritical `L^p` / Orlicz `L log L` transfer to
every `3 ∤ c`, sharp Kakutani singularity threshold at `s_sing = log_2(3 / 2)`, and explicit
`collatz_conjecture_closed = false`. -/
theorem parametric_kirchhoff_nilpotency_lp_odd_c_transfer_and_kakutani_threshold_core :
    (∀ (c : ℤ) (s : ℝ) (r : ℕ), 0 < s → 2 ≤ r → ∀ (f : ℕ → ℝ) (y : ℕ),
      kirchhoffOpParam c s r f y = kirchhoffOpParam c s r (fibreAvg r f) y ∧
      fibreAvg r (kirchhoffOpParam c s r f) y = kirchhoffOpParam c s (r - 1) (fibreAvg r f) y) ∧
    (∀ (c : ℤ) (s : ℝ) (r : ℕ), 0 < s → 1 ≤ r → c % 3 ≠ 0 → ∀ (f : ℕ → ℝ) (y : ℕ),
      ((kirchhoffOpParam c s r)^[r] f) y =
        (kirchhoffEigenval s) ^ r * kirchhoffWeightParam c s r y * coprimeMean r f ∧
      kirchhoffOpParam c s r (kirchhoffWeightParam c s r) y =
        kirchhoffEigenval s * kirchhoffWeightParam c s r y ∧
      kirchhoffWeightParam c s r (mulModThreePow c r y) = kirchhoffWeightParam 1 s r y ∧
      kirchhoffWeightParam c 1 r y = kirchhoffWeight c r y) ∧
    (∀ (c : ℤ) (s : ℝ) (r : ℕ), 0 < s → 1 ≤ r → c % 3 ≠ 0 →
      coprimeMean r (kirchhoffWeightParam c s r) = 1 ∧
      coprimeMean r (fun y => (kirchhoffWeightParam c s r y) ^ 2) =
        coprimeMean 1 (fun y => (kirchhoffWeightParam c s 1 y) ^ 2) +
          ∑ j ∈ Finset.Icc 2 r, coprimeMean j (fun y => (paramTopTritFluc c s j y) ^ 2)) ∧
    ((∃ C_L2 : ℝ, 0 < C_L2 ∧ ∀ {c : ℤ} {r : ℕ}, 1 ≤ r → c % 3 ≠ 0 →
        coprimeMean r (fun y => (kirchhoffWeight c r y) ^ 2) ≤ C_L2 * ((r + 1 : ℕ) : ℝ) ^ 5) ∧
     (∀ {p : ℝ}, 1 < p → p < 2 → ∃ C_p : ℝ, 0 < C_p ∧ ∀ {c : ℤ} {r : ℕ}, 1 ≤ r → c % 3 ≠ 0 →
        coprimeMean r (fun y => (kirchhoffWeight c r y) ^ p) ≤ C_p) ∧
     (∃ C_orl : ℝ, 0 < C_orl ∧ ∀ {c : ℤ} {r : ℕ}, 1 ≤ r → c % 3 ≠ 0 →
        coprimeMean r (fun y => kirchhoffWeight c r y * Real.log (max (kirchhoffWeight c r y) 1)) ≤ C_orl)) ∧
    ((∀ {s : ℝ}, 1 < 3 * (1 - (2 : ℝ) ^ (-s)) ↔ sSingThreeHalves < s) ∧
     3 * (1 - (2 : ℝ) ^ (-sSingThreeHalves)) = 1 ∧
     (∀ (c : ℤ) (s : ℝ) (r : ℕ), 0 < s → 1 ≤ r → c % 3 ≠ 0 →
       (2 * (2 : ℝ) ^ s / (1 + (2 : ℝ) ^ s)) * (3 * (1 - (2 : ℝ) ^ (-s))) ^ (r - 1) ≤
         kirchhoffWeightParam c s r (mulModThreePow c r (3 ^ r - 1))) ∧
     (∀ (c : ℤ) (s : ℝ), sSingThreeHalves < s → c % 3 ≠ 0 → ∀ M : ℝ,
       ∃ r : ℕ, 1 ≤ r ∧ ∃ y ∈ coprimeClasses r, M ≤ kirchhoffWeightParam c s r y)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ _ _ hs hr f y => ⟨kirchhoffOpParam_eq_of_fibreAvg hr f y,
      fibreAvg_kirchhoffOpParam_eq hs hr f y⟩,
   fun _ _ _ hs hr hc f y => ⟨kirchhoffOpParam_iterate_r_eq_rank_one hs hr hc f y,
      kirchhoffWeightParam_fixed hs hr hc y,
      kirchhoffWeightParam_odd_c_conjugacy hr hc y,
      kirchhoffWeightParam_at_one _ _ y⟩,
   fun _ _ _ hs hr hc => ⟨coprimeMean_kirchhoffWeightParam hs hr hc,
      kirchhoffWeightParam_l2_pythagoras hs hc hr⟩,
   ⟨kirchhoffWeight_all_c_l2_poly_bound,
    fun {_} hp1 hp2 => kirchhoffWeight_all_c_lp_uniform_bound hp1 hp2,
    kirchhoffWeight_all_c_orlicz_llogl_uniform_bound⟩,
   ⟨fun {s} => (corner_growth_factor_gt_one_iff (s := s)).1,
    (corner_growth_factor_gt_one_iff (s := sSingThreeHalves)).2,
    fun _ _ _ hs hr hc => kirchhoffWeightParam_corner_geom_lower_all_c hs hr hc,
    fun _ _ hs hc M => kirchhoffWeightParam_unbounded_of_gt_log2_three_halves hs hc M⟩,
   ⟨false, rfl⟩⟩

end CollatzAnalytic.ParametricKirchhoffPhaseTransitionCore

/- APAF Bioinformatics | ParametricKirchhoffPhaseTransitionCore.lean | Approved | 2026-12-26 -/
