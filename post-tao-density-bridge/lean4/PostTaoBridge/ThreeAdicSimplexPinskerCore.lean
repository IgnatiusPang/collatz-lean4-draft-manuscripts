/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import PostTaoBridge.ThreeAdicEntropyCalculusBase

/-!
# Track A6 (Module 1B-i): `3`-Simplex Fair-Pair Gain & `√(6 D_KL)` Pinsker Bound

Establishes:
1. `three_simplex_fair_pair_entropy_gain`: exact `1 / 8` three-simplex fair-pair Shannon entropy
   gain against any nonzero shift `e : Fin 3`.
2. `three_simplex_l1_le_sqrt_six_kl`: elementary `√(6 D_KL)` Pinsker inequality on the `3`-simplex.
-/

namespace PostTaoBridge.ThreeAdicSimplexPinskerCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.SyracuseKLRegularity
open PostTaoBridge.ThreeAdicEntropyCalculusBase

noncomputable section

private lemma one_sub_add_log_ge_sq_on_unit {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t ^ 2 ≤ (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t) := by
  let dg : ℝ → ℝ := fun u => Real.log (1 + u) - Real.log (1 - u) - 2 * u
  have hdg_mono : MonotoneOn dg (Set.Ico (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (ContinuousOn.mul continuousOn_const continuousOn_id)
      refine ContinuousOn.sub ?_ ?_
      · exact ContinuousOn.log (continuousOn_const.add continuousOn_id) fun u hu => by linarith [hu.1]
      · exact ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun u hu => by linarith [hu.2]
    · rw [interior_Ico]
      intro u hu
      refine DifferentiableAt.differentiableWithinAt ?_
      have h1 : 1 + u ≠ 0 := by linarith [hu.1]
      have h2 : 1 - u ≠ 0 := by linarith [hu.2]
      exact (((differentiableAt_const (1 : ℝ)).add differentiableAt_id).log h1).sub
        (((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).log h2) |>.sub
        ((differentiableAt_const (2 : ℝ)).mul differentiableAt_id)
    · rw [interior_Ico]
      intro u hu
      have hu1p : 1 + u ≠ 0 := by linarith [hu.1]
      have hu1m : 1 - u ≠ 0 := by linarith [hu.2]
      have hder : HasDerivAt dg (1 / (1 + u) + 1 / (1 - u) - 2) u := by
        have ha : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by
          simpa using ((hasDerivAt_id u).const_add (1 : ℝ)).log hu1p
        have hb : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - u)) u := by
          simpa using ((hasDerivAt_id u).const_sub (1 : ℝ)).log hu1m
        have hc : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
          simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
        convert (ha.sub hb).sub hc using 1
        ring
      rw [hder.deriv]
      have heq : 1 / (1 + u) + 1 / (1 - u) - 2 = (2 * u ^ 2) / ((1 + u) * (1 - u)) := by
        field_simp [hu1p, hu1m]; ring
      rw [heq]
      have hpos : 0 < (1 + u) * (1 - u) := mul_pos (by linarith [hu.1]) (by linarith [hu.2])
      exact div_nonneg (by positivity) hpos.le
  have hdg_nn : ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ dg u := fun u hu => by
    have h0 : dg 0 = 0 := by dsimp [dg]; norm_num
    rw [← h0]
    exact hdg_mono ⟨le_rfl, zero_lt_one⟩ hu hu.1
  let g : ℝ → ℝ := fun u => (1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) - u ^ 2
  have hg_mono : MonotoneOn g (Set.Ico (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) (continuousOn_pow 2)
      · exact (continuousOn_const.add continuousOn_id).mul
          (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun u hu => by linarith [hu.1])
      · exact (continuousOn_const.sub continuousOn_id).mul
          (ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun u hu => by linarith [hu.2])
    · rw [interior_Ico]
      intro u hu
      refine DifferentiableAt.differentiableWithinAt ?_
      have h1 : 1 + u ≠ 0 := by linarith [hu.1]
      have h2 : 1 - u ≠ 0 := by linarith [hu.2]
      exact ((((differentiableAt_const (1 : ℝ)).add differentiableAt_id).mul
          (((differentiableAt_const (1 : ℝ)).add differentiableAt_id).log h1)).add
        (((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).mul
          (((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).log h2))).sub
        (differentiableAt_pow 2)
    · rw [interior_Ico]
      intro u hu
      have hu1p : 1 + u ≠ 0 := by linarith [hu.1]
      have hu1m : 1 - u ≠ 0 := by linarith [hu.2]
      have ha : HasDerivAt (fun x : ℝ => (1 + x) * Real.log (1 + x))
          (1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u))) u :=
        ((hasDerivAt_id u).const_add (1 : ℝ)).mul
          ((((hasDerivAt_id u).const_add (1 : ℝ)).log hu1p).congr_deriv (by simp))
      have hb : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
          ((-1) * Real.log (1 - u) + (1 - u) * ((-1) / (1 - u))) u :=
        ((hasDerivAt_id u).const_sub (1 : ℝ)).mul
          ((((hasDerivAt_id u).const_sub (1 : ℝ)).log hu1m).congr_deriv (by simp))
      have hc : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      have hder : HasDerivAt g (dg u) u := by
        convert (ha.add hb).sub hc using 1
        dsimp [dg]; field_simp [hu1p, hu1m]; ring
      rw [hder.deriv]
      exact hdg_nn u ⟨hu.1.le, hu.2⟩
  have hg0 : g 0 = 0 := by dsimp [g]; norm_num
  have hle : g 0 ≤ g t := hg_mono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0
  dsimp [g] at hg0 hle
  linarith

private lemma pair_two_mul_log_two_gt_one : 1 ≤ 2 * Real.log 2 := by
  have he4 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  have hlog4 : 1 ≤ Real.log 4 := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) he4
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog4
  norm_num at hlog4 ⊢
  exact hlog4

private lemma two_point_entropy_midpoint_gain_le {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (a - b) ^ 2 / 8 +
      (if (a + b) / 2 = 0 then (0 : ℝ) else ((a + b) / 2) * Real.log ((a + b) / 2)) ≤
      ((if a = 0 then (0 : ℝ) else a * Real.log a) +
       (if b = 0 then (0 : ℝ) else b * Real.log b)) / 2 := by
  set m : ℝ := (a + b) / 2
  by_cases hm0 : m = 0
  · dsimp [m] at hm0
    have ha_eq0 : a = 0 := by linarith
    have hb_eq0 : b = 0 := by linarith
    simp [m, ha_eq0, hb_eq0]
  · have hm_pos : 0 < m := lt_of_le_of_ne (by dsimp [m]; linarith) (Ne.symm hm0)
    have hm_le1 : m ≤ 1 := by dsimp [m]; linarith
    suffices hcore : ∀ x y : ℝ, 0 ≤ y → y ≤ x → x ≤ 1 → x + y = 2 * m →
        (x - y) ^ 2 / 8 + m * Real.log m ≤
          ((if x = 0 then (0 : ℝ) else x * Real.log x) +
           (if y = 0 then (0 : ℝ) else y * Real.log y)) / 2 by
      have hsym : (if m = 0 then (0 : ℝ) else m * Real.log m) = m * Real.log m := by simp [hm0]
      rw [hsym]
      rcases le_total b a with hba | hab
      · exact hcore a b hb0 hba ha1 (by dsimp [m]; ring)
      · have h1 := hcore b a ha0 hab hb1 (by dsimp [m]; ring)
        have hsq : (a - b) ^ 2 = (b - a) ^ 2 := by ring
        rw [hsq]; linarith
    intro x y hy0 hyx hx1 hxy_sum
    let t : ℝ := (x - y) / (2 * m)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
    have ht1 : t ≤ 1 := by dsimp [t]; rw [div_le_one (by positivity)]; linarith
    have hx_eq : x = m * (1 + t) := by dsimp [t]; field_simp [hm_pos.ne']; linarith
    have hy_eq : y = m * (1 - t) := by dsimp [t]; field_simp [hm_pos.ne']; linarith
    have hxy_diff : (x - y) ^ 2 / 8 = (m ^ 2 * t ^ 2) / 2 := by rw [hx_eq, hy_eq]; ring
    by_cases ht_eq1 : t = 1
    · have hy_eq0 : y = 0 := by rw [hy_eq, ht_eq1]; ring
      have hx_eq2m : x = 2 * m := by rw [hx_eq, ht_eq1]; ring
      have hx_ne0 : x ≠ 0 := by rw [hx_eq2m]; positivity
      rw [hxy_diff, ht_eq1, one_pow, mul_one]
      simp only [hx_ne0, hy_eq0, ↓reduceIte, add_zero]
      rw [hx_eq2m, Real.log_mul (by norm_num) hm_pos.ne']
      have hlog2 := pair_two_mul_log_two_gt_one
      have hm_sq : m ^ 2 ≤ m := by nlinarith
      nlinarith
    · have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 ht_eq1
      have hx_pos : 0 < x := by rw [hx_eq]; exact mul_pos hm_pos (by linarith)
      have hy_pos : 0 < y := by rw [hy_eq]; exact mul_pos hm_pos (by linarith)
      simp only [hx_pos.ne', hy_pos.ne', ↓reduceIte]
      rw [hxy_diff]
      have hgap := one_sub_add_log_ge_sq_on_unit ht0 ht_lt1
      have hlog_x : Real.log x = Real.log m + Real.log (1 + t) := by
        rw [hx_eq, Real.log_mul hm_pos.ne' (by linarith)]
      have hlog_y : Real.log y = Real.log m + Real.log (1 - t) := by
        rw [hy_eq, Real.log_mul hm_pos.ne' (by linarith)]
      have hlhs : ((x * Real.log x + y * Real.log y) / 2) - m * Real.log m =
          (m / 2) * ((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)) := by
        rw [hlog_x, hlog_y, hx_eq, hy_eq]; ring
      have hm_le_sq : (m ^ 2 * t ^ 2) / 2 ≤ (m / 2) * t ^ 2 := by nlinarith [sq_nonneg t]
      nlinarith

/-- Exact `1 / 8` three-simplex fair-pair Shannon entropy gain against any nonzero shift `e : Fin 3`. -/
theorem three_simplex_fair_pair_entropy_gain (p : Fin 3 → ℝ) (e : Fin 3)
    (hp_nn : ∀ t, 0 ≤ p t) (hp_sum : ∑ t : Fin 3, p t = 1) (he : e ≠ 0) :
    (1 / 8 : ℝ) * (Real.log 3 - finEntropy p) ≤
      finEntropy (fun t => (p t + p (t - e)) / 2) - finEntropy p := by
  have hp_le1 : ∀ t : Fin 3, p t ≤ 1 := fun t => by
    rw [← hp_sum]; exact Finset.single_le_sum (fun x _ => hp_nn x) (Finset.mem_univ t)
  have hshift_ent : finEntropy (fun t => p (t - e)) = finEntropy p :=
    finEntropy_comp_equiv (Equiv.subRight e) p
  have hpt : ∀ t : Fin 3, (p t - p (t - e)) ^ 2 / 8 +
      (if (p t + p (t - e)) / 2 = 0 then (0 : ℝ)
        else ((p t + p (t - e)) / 2) * Real.log ((p t + p (t - e)) / 2)) ≤
      ((if p t = 0 then (0 : ℝ) else p t * Real.log (p t)) +
       (if p (t - e) = 0 then (0 : ℝ) else p (t - e) * Real.log (p (t - e)))) / 2 :=
    fun t => two_point_entropy_midpoint_gain_le (hp_nn t) (hp_le1 t) (hp_nn _) (hp_le1 _)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun t _ => hpt t
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at hsum
  have hsumR : (∑ t : Fin 3, ((if p t = 0 then (0 : ℝ) else p t * Real.log (p t)) +
      (if p (t - e) = 0 then (0 : ℝ) else p (t - e) * Real.log (p (t - e)))) / 2) =
      ((∑ t : Fin 3, if p t = 0 then (0 : ℝ) else p t * Real.log (p t)) +
       (∑ t : Fin 3, if p (t - e) = 0 then (0 : ℝ) else p (t - e) * Real.log (p (t - e)))) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]
  rw [hsumR] at hsum
  have hq_ent : ∑ t : Fin 3, (if (p t + p (t - e)) / 2 = 0 then (0 : ℝ) else
      ((p t + p (t - e)) / 2) * Real.log ((p t + p (t - e)) / 2)) =
      -finEntropy (fun t => (p t + p (t - e)) / 2) := by
    unfold finEntropy; ring
  have hp_ent : ∑ t : Fin 3, (if p t = 0 then (0 : ℝ) else p t * Real.log (p t)) =
      -finEntropy p := by
    unfold finEntropy; ring
  have hps_ent : ∑ t : Fin 3, (if p (t - e) = 0 then (0 : ℝ) else p (t - e) * Real.log (p (t - e))) =
      -finEntropy p := by
    have heq : ∑ t : Fin 3, (if p (t - e) = 0 then (0 : ℝ) else p (t - e) * Real.log (p (t - e))) =
        -finEntropy (fun t => p (t - e)) := by unfold finEntropy; ring
    rw [heq, hshift_ent]
  have hsq_eq : ∑ t : Fin 3, (p t - p (t - e)) ^ 2 =
      3 * ∑ t : Fin 3, (p t - 1 / 3) ^ 2 := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    rw [Fin.sum_univ_three] at hp_sum
    fin_cases e
    · exact absurd rfl he
    · have hs0 : (0 : Fin 3) - 1 = 2 := by decide
      have hs1 : (1 : Fin 3) - 1 = 0 := by decide
      have hs2 : (2 : Fin 3) - 1 = 1 := by decide
      change (p 0 - p (0 - 1)) ^ 2 + (p 1 - p (1 - 1)) ^ 2 + (p 2 - p (2 - 1)) ^ 2 = _
      rw [hs0, hs1, hs2]
      nlinarith [show (p 0 - p 2) ^ 2 + (p 1 - p 0) ^ 2 + (p 2 - p 1) ^ 2 =
        3 * ((p 0 - 1 / 3) ^ 2 + (p 1 - 1 / 3) ^ 2 + (p 2 - 1 / 3) ^ 2) -
          ((p 0 + p 1 + p 2 - 1) ^ 2) by ring, hp_sum]
    · have hs0 : (0 : Fin 3) - 2 = 1 := by decide
      have hs1 : (1 : Fin 3) - 2 = 2 := by decide
      have hs2 : (2 : Fin 3) - 2 = 0 := by decide
      change (p 0 - p (0 - 2)) ^ 2 + (p 1 - p (1 - 2)) ^ 2 + (p 2 - p (2 - 2)) ^ 2 = _
      rw [hs0, hs1, hs2]
      nlinarith [show (p 0 - p 1) ^ 2 + (p 1 - p 2) ^ 2 + (p 2 - p 0) ^ 2 =
        3 * ((p 0 - 1 / 3) ^ 2 + (p 1 - 1 / 3) ^ 2 + (p 2 - 1 / 3) ^ 2) -
          ((p 0 + p 1 + p 2 - 1) ^ 2) by ring, hp_sum]
  have hkl_le : Real.log 3 - finEntropy p ≤ 3 * ∑ t : Fin 3, (p t - 1 / 3) ^ 2 := by
    have htp := (three_point_kl_le_three_mul_l1.2 (p 0) (p 1) (p 2) (hp_nn 0) (hp_nn 1) (hp_nn 2)
      (by simpa [Fin.sum_univ_three] using hp_sum)).1
    have hkl_eq : mulLogThree (p 0) + mulLogThree (p 1) + mulLogThree (p 2) =
        Real.log 3 - finEntropy p := by
      unfold mulLogThree finEntropy
      rw [Fin.sum_univ_three]
      rw [Fin.sum_univ_three] at hp_sum
      have hterm : ∀ x : ℝ, (if x = 0 then (0 : ℝ) else x * Real.log (3 * x)) =
          x * Real.log 3 + (if x = 0 then 0 else x * Real.log x) := fun x => by
        by_cases hx : x = 0
        · simp [hx]
        · simp only [hx, ↓reduceIte]; rw [Real.log_mul (by norm_num) hx]; ring
      rw [hterm (p 0), hterm (p 1), hterm (p 2)]
      have hl3 : p 0 * Real.log 3 + p 1 * Real.log 3 + p 2 * Real.log 3 = Real.log 3 := by
        calc p 0 * Real.log 3 + p 1 * Real.log 3 + p 2 * Real.log 3
            = (p 0 + p 1 + p 2) * Real.log 3 := by ring
          _ = Real.log 3 := by rw [hp_sum, one_mul]
      linarith
    rw [Fin.sum_univ_three]
    linarith [htp, hkl_eq]
  rw [hq_ent, hp_ent, hps_ent, hsq_eq] at hsum
  linarith

private lemma real_log_sq_ineq_zero_three {u : ℝ} (hu0 : 0 ≤ u) (hu3 : u ≤ 3) :
    (u - 1) ^ 2 / 6 ≤ (if u = 0 then (0 : ℝ) else u * Real.log u) - (u - 1) := by
  by_cases hu_eq0 : u = 0
  · subst hu_eq0; norm_num
  · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_eq0)
    simp only [hu_eq0, ↓reduceIte]
    let k : ℝ → ℝ := fun x => Real.log x - (x - 1) / 3
    have hk_mono : MonotoneOn k (Set.Ioc (0 : ℝ) 3) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 3) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_ ?_
        · exact ContinuousOn.log continuousOn_id fun x hx => hx.1.ne'
        · exact (continuousOn_id.sub continuousOn_const).div_const 3
      · rw [interior_Ioc]
        intro x hx
        exact (differentiableAt_id.log hx.1.ne').sub
          ((differentiableAt_id.sub (differentiableAt_const 1)).div_const 3) |>.differentiableWithinAt
      · rw [interior_Ioc]
        intro x hx
        have hder : HasDerivAt k (1 / x - 1 / 3) x := by
          have ha : HasDerivAt (fun y : ℝ => Real.log y) (1 / x) x := by
            simpa using (hasDerivAt_id x).log hx.1.ne'
          have hb : HasDerivAt (fun y : ℝ => (y - 1) / 3) (1 / 3) x := by
            simpa using ((hasDerivAt_id x).sub_const 1).div_const 3
          exact ha.sub hb
        rw [hder.deriv]
        have h13 : (1 / 3 : ℝ) ≤ 1 / x := one_div_le_one_div_of_le hx.1 hx.2.le
        linarith
    have hk1 : k 1 = 0 := by dsimp [k]; norm_num
    let h : ℝ → ℝ := fun x => x * Real.log x - (x - 1) - (x - 1) ^ 2 / 6
    have hh_der : ∀ x : ℝ, 0 < x → HasDerivAt h (k x) x := fun x hx => by
      have ha : HasDerivAt (fun y : ℝ => y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
        (hasDerivAt_id x).mul (hasDerivAt_log hx.ne')
      have hb : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
      have hc : HasDerivAt (fun y : ℝ => (y - 1) ^ 2 / 6) ((2 * (x - 1)) / 6) x := by
        simpa using (((hasDerivAt_id x).sub_const 1).pow 2).div_const 6
      convert (ha.sub hb).sub hc using 1
      dsimp [k]; field_simp [hx.ne']; ring
    have hh_cont : ContinuousOn h (Set.Ioc (0 : ℝ) 3) := by
      refine ((continuousOn_id.mul (ContinuousOn.log continuousOn_id fun x hx =>
        (Set.mem_Ioc.mp hx).1.ne')).sub
        (continuousOn_id.sub continuousOn_const)).sub
        (((continuousOn_id.sub continuousOn_const).pow 2).div_const 6)
    rcases le_or_gt u 1 with hu1 | hu1
    · have hh_anti : AntitoneOn h (Set.Ioc (0 : ℝ) 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
          (hh_cont.mono fun x hx => ⟨hx.1, hx.2.trans (by norm_num)⟩) ?_ ?_
        · rw [interior_Ioc]; intro x hx; exact (hh_der x hx.1).differentiableAt.differentiableWithinAt
        · rw [interior_Ioc]; intro x hx
          rw [(hh_der x hx.1).deriv, ← hk1]
          exact hk_mono ⟨hx.1, hx.2.le.trans (by norm_num)⟩ ⟨by norm_num, by norm_num⟩ hx.2.le
      have hge := hh_anti ⟨hu_pos, hu1⟩ ⟨by norm_num, le_rfl⟩ hu1
      dsimp [h] at hge; simp only [Real.log_one] at hge; linarith
    · have hh_mono : MonotoneOn h (Set.Icc (1 : ℝ) 3) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 1 3)
          (hh_cont.mono fun x hx => ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2⟩) ?_ ?_
        · rw [interior_Icc]; intro x hx
          exact (hh_der x (lt_trans (by norm_num) hx.1)).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro x hx
          rw [(hh_der x (lt_trans (by norm_num) hx.1)).deriv, ← hk1]
          exact hk_mono ⟨by norm_num, by norm_num⟩ ⟨lt_trans (by norm_num) hx.1, hx.2.le⟩ hx.1.le
      have hge := hh_mono ⟨le_rfl, by norm_num⟩ ⟨hu1.le, hu3⟩ hu1.le
      dsimp [h] at hge; simp only [Real.log_one] at hge; linarith

/-- Elementary `√(6 D_KL)` Pinsker inequality on the `3`-simplex. -/
theorem three_simplex_l1_le_sqrt_six_kl (p : Fin 3 → ℝ)
    (hp_nn : ∀ t, 0 ≤ p t) (hp_sum : ∑ t : Fin 3, p t = 1) :
    ∑ t : Fin 3, |p t - 1 / 3| ≤ Real.sqrt (6 * (Real.log 3 - finEntropy p)) := by
  have hpt : ∀ t : Fin 3, (3 * p t - 1) ^ 2 / 6 ≤
      (if p t = 0 then (0 : ℝ) else (3 * p t) * Real.log (3 * p t)) - (3 * p t - 1) := by
    intro t
    have hle1 : p t ≤ 1 := by
      rw [← hp_sum]; exact Finset.single_le_sum (fun x _ => hp_nn x) (Finset.mem_univ t)
    have h := real_log_sq_ineq_zero_three (u := 3 * p t) (by linarith [hp_nn t]) (by linarith)
    by_cases ht0 : p t = 0
    · simp only [ht0, mul_zero, ↓reduceIte] at h ⊢; exact h
    · have ht3 : 3 * p t ≠ 0 := by positivity
      have h' : (3 * p t - 1) ^ 2 / 6 ≤ (3 * p t) * Real.log (3 * p t) - (3 * p t - 1) := by
        simpa [ht3] using h
      simp only [ht0, ↓reduceIte]
      exact h'
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun t _ => hpt t
  have hzero : ∑ t : Fin 3, (3 * p t - 1) = 0 := by
    rw [Fin.sum_univ_three]; rw [Fin.sum_univ_three] at hp_sum; linarith
  have hlhs : ∑ t : Fin 3, (3 * p t - 1) ^ 2 / 6 = (3 / 2 : ℝ) * ∑ t : Fin 3, (p t - 1 / 3) ^ 2 := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]; ring
  have hrhs : ∑ t : Fin 3, ((if p t = 0 then (0 : ℝ) else (3 * p t) * Real.log (3 * p t)) - (3 * p t - 1)) =
      3 * (Real.log 3 - finEntropy p) := by
    rw [Finset.sum_sub_distrib, hzero, sub_zero]
    unfold finEntropy
    have hsp : ∀ t : Fin 3, (if p t = 0 then (0 : ℝ) else (3 * p t) * Real.log (3 * p t)) =
        3 * (p t * Real.log 3 + (if p t = 0 then 0 else p t * Real.log (p t))) := fun t => by
      by_cases ht : p t = 0
      · simp [ht]
      · simp only [ht, ↓reduceIte]; rw [Real.log_mul (by norm_num) ht]; ring
    simp_rw [hsp, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    ring
  rw [hlhs, hrhs] at hsum
  have hcs : (∑ t : Fin 3, |p t - 1 / 3|) ^ 2 ≤ 3 * ∑ t : Fin 3, (p t - 1 / 3) ^ 2 := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have hsq0 : |p 0 - 1 / 3| ^ 2 = (p 0 - 1 / 3) ^ 2 := sq_abs _
    have hsq1 : |p 1 - 1 / 3| ^ 2 = (p 1 - 1 / 3) ^ 2 := sq_abs _
    have hsq2 : |p 2 - 1 / 3| ^ 2 = (p 2 - 1 / 3) ^ 2 := sq_abs _
    nlinarith [sq_nonneg (|p 0 - 1 / 3| - |p 1 - 1 / 3|),
      sq_nonneg (|p 0 - 1 / 3| - |p 2 - 1 / 3|),
      sq_nonneg (|p 1 - 1 / 3| - |p 2 - 1 / 3|)]
  have hsq : (∑ t : Fin 3, |p t - 1 / 3|) ^ 2 ≤ 6 * (Real.log 3 - finEntropy p) := by linarith
  exact Real.le_sqrt_of_sq_le hsq

end
end PostTaoBridge.ThreeAdicSimplexPinskerCore

/- APAF Bioinformatics | ThreeAdicSimplexPinskerCore.lean | Approved | 2026-12-13 -/
