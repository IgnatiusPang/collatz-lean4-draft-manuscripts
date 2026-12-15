/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.OrliczTauberianBridge
import CollatzSynthesis.TwistedMultiscaleDFT

/-!
# `CollatzSynthesis.CriticalLpHelpers`

Reusable finite-set `L^p` inequalities (Young, weighted Jensen, Minkowski, Hölder
`L^1`–`L^{p₁}` interpolation), projective averaging (`projMod3Pow_succ_avg`),
harmonic Green `L^p` moment (`syrGreenLpMoment`), Markov UI tail bound, and the
`2^a`-fibre odd-to-full dyadic-shell transfer (`odd_shell_transfer_to_full_dyadic_shell`)
for the standalone `tao2022-remark116-natural-density` closure.
-/

namespace CollatzSynthesis.Tier3BClosure

open scoped BigOperators Classical
open Real CollatzLean CollatzAnalytic CollatzSynthesis

noncomputable section

/-! ## 1. Finite-Set Convex, Young, Jensen, Minkowski, & Hölder Inequalities -/

theorem sliceLp_rpow_weighted_young {u v α : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hα0 : 0 < α) (hα1 : α < 1) :
    u ^ α * v ^ (1 - α) ≤ α * u + (1 - α) * v := by
  have h1α0 : 0 < 1 - α := sub_pos.mpr hα1
  by_cases hu0 : u = 0
  · subst hu0; rw [Real.zero_rpow hα0.ne', zero_mul]; positivity
  · by_cases hv0 : v = 0
    · subst hv0; rw [Real.zero_rpow h1α0.ne', mul_zero]; positivity
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
      have hconv := convexOn_exp.2 (Set.mem_univ (Real.log u)) (Set.mem_univ (Real.log v))
        hα0.le h1α0.le (by ring : α + (1 - α) = 1)
      have hlhs : u ^ α * v ^ (1 - α) = Real.exp (α * Real.log u + (1 - α) * Real.log v) := by
        rw [Real.rpow_def_of_pos hu_pos, Real.rpow_def_of_pos hv_pos, ← Real.exp_add]
        congr 1; ring
      rw [hlhs]
      simpa [smul_eq_mul, Real.exp_log hu_pos, Real.exp_log hv_pos] using hconv

theorem finset_rpow_weighted_jensen {ι : Type*} (I : Finset ι)
    (w f : ι → ℝ) (W p : ℝ) (_hW : 1 ≤ W) (hp : 1 ≤ p)
    (hw_nn : ∀ i ∈ I, 0 ≤ w i) (hw_sum : ∑ i ∈ I, w i ≤ W)
    (hf_nn : ∀ i ∈ I, 0 ≤ f i) :
    (∑ i ∈ I, w i * f i) ^ p ≤ W ^ (p - 1) * ∑ i ∈ I, w i * (f i) ^ p := by
  set S : ℝ := ∑ i ∈ I, w i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg hw_nn
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  by_cases hS0 : S = 0
  · have hw0 : ∀ i ∈ I, w i = 0 := fun i hi =>
      le_antisymm ((Finset.single_le_sum hw_nn hi).trans_eq hS0) (hw_nn i hi)
    have hlhs0 : ∑ i ∈ I, w i * f i = 0 := Finset.sum_eq_zero fun i hi => by simp [hw0 i hi]
    have hrhs0 : ∑ i ∈ I, w i * (f i) ^ p = 0 := Finset.sum_eq_zero fun i hi => by simp [hw0 i hi]
    rw [hlhs0, hrhs0, Real.zero_rpow hp_pos.ne', mul_zero]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hsum1 : ∑ i ∈ I, w i / S = 1 := by
      rw [← Finset.sum_div, div_self hS_pos.ne']
    have hj := (convexOn_rpow hp).map_sum_le
      (fun i hi => div_nonneg (hw_nn i hi) hS_pos.le) hsum1
      (fun i hi => Set.mem_Ici.mpr (hf_nn i hi))
    have hid1 : ∑ i ∈ I, w i * f i = S * ∑ i ∈ I, (w i / S) • f i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [smul_eq_mul]; field_simp [hS_pos.ne']
    have hid2 : ∑ i ∈ I, (w i / S) • (f i) ^ p = (1 / S) * ∑ i ∈ I, w i * (f i) ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [smul_eq_mul]; ring
    have hmean_nn : 0 ≤ ∑ i ∈ I, (w i / S) • f i :=
      Finset.sum_nonneg fun i hi => smul_nonneg (div_nonneg (hw_nn i hi) hS_pos.le) (hf_nn i hi)
    rw [hid1, Real.mul_rpow hS_pos.le hmean_nn]
    calc S ^ p * (∑ i ∈ I, (w i / S) • f i) ^ p
        ≤ S ^ p * ∑ i ∈ I, (w i / S) • (f i) ^ p :=
          mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hS_pos.le p)
      _ = (S ^ p * (1 / S)) * ∑ i ∈ I, w i * (f i) ^ p := by rw [hid2]; ring
      _ = S ^ (p - 1) * ∑ i ∈ I, w i * (f i) ^ p := by
          congr 1
          calc S ^ p * (1 / S) = S ^ p * S ^ (-1 : ℝ) := by rw [Real.rpow_neg hS_pos.le, Real.rpow_one, one_div]
            _ = S ^ (p + (-1 : ℝ)) := (Real.rpow_add hS_pos p (-1)).symm
            _ = S ^ (p - 1) := by ring_nf
      _ ≤ W ^ (p - 1) * ∑ i ∈ I, w i * (f i) ^ p :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hS_pos.le hw_sum (sub_nonneg.mpr hp))
            (Finset.sum_nonneg fun i hi => mul_nonneg (hw_nn i hi) (Real.rpow_nonneg (hf_nn i hi) p))

theorem finset_lp_minkowski_add {α : Type*} (J : Finset α) (u v : α → ℝ) (p : ℝ)
    (hp : 1 ≤ p) (hu : ∀ x ∈ J, 0 ≤ u x) (hv : ∀ x ∈ J, 0 ≤ v x) :
    (∑ x ∈ J, (u x + v x) ^ p) ^ (1 / p) ≤
      (∑ x ∈ J, (u x) ^ p) ^ (1 / p) + (∑ x ∈ J, (v x) ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  set U : ℝ := (∑ x ∈ J, (u x) ^ p) ^ (1 / p)
  set V : ℝ := (∑ x ∈ J, (v x) ^ p) ^ (1 / p)
  have hU_nn : 0 ≤ U := Real.rpow_nonneg (Finset.sum_nonneg fun x hx => Real.rpow_nonneg (hu x hx) p) _
  have hV_nn : 0 ≤ V := Real.rpow_nonneg (Finset.sum_nonneg fun x hx => Real.rpow_nonneg (hv x hx) p) _
  have hzero_of_sum0 : ∀ (f : α → ℝ), (∀ x ∈ J, 0 ≤ f x) → (∑ x ∈ J, (f x) ^ p) ^ (1 / p) = 0 →
      ∀ x ∈ J, f x = 0 := fun f hf h0 x hx => by
    have hsum0 : ∑ y ∈ J, (f y) ^ p = 0 := by
      have hback := congrArg (· ^ p) h0
      rw [← Real.rpow_mul (Finset.sum_nonneg fun y hy => Real.rpow_nonneg (hf y hy) p),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one, Real.zero_rpow hp_pos.ne'] at hback
      exact hback
    have hpt0 : (f x) ^ p = 0 := le_antisymm
      ((Finset.single_le_sum (fun y hy => Real.rpow_nonneg (hf y hy) p) hx).trans_eq hsum0)
      (Real.rpow_nonneg (hf x hx) p)
    by_contra hne
    linarith [Real.rpow_pos_of_pos (lt_of_le_of_ne (hf x hx) (Ne.symm hne)) p]
  by_cases hU0 : U = 0
  · have hsum_eq : ∑ x ∈ J, (u x + v x) ^ p = ∑ x ∈ J, (v x) ^ p :=
      Finset.sum_congr rfl fun x hx => by simp [hzero_of_sum0 u hu hU0 x hx]
    rw [hsum_eq, hU0, zero_add]
  · by_cases hV0 : V = 0
    · have hsum_eq : ∑ x ∈ J, (u x + v x) ^ p = ∑ x ∈ J, (u x) ^ p :=
        Finset.sum_congr rfl fun x hx => by simp [hzero_of_sum0 v hv hV0 x hx]
      rw [hsum_eq, hV0, add_zero]
    · have hU_pos : 0 < U := lt_of_le_of_ne hU_nn (Ne.symm hU0)
      have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
      set M : ℝ := U + V
      have hM_pos : 0 < M := add_pos hU_pos hV_pos
      set t : ℝ := U / M
      have ht_nn : 0 ≤ t := (div_pos hU_pos hM_pos).le
      have h1mt_nn : 0 ≤ 1 - t := sub_nonneg.mpr ((div_lt_one hM_pos).mpr (by linarith)).le
      have hUp : ∑ x ∈ J, (u x / U) ^ p = 1 := by
        have hsum_U : ∑ x ∈ J, (u x) ^ p = U ^ p := by
          dsimp [U]; rw [← Real.rpow_mul (Finset.sum_nonneg fun x hx => Real.rpow_nonneg (hu x hx) p),
            one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        have hrew : ∑ x ∈ J, (u x / U) ^ p = (∑ x ∈ J, (u x) ^ p) / U ^ p := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x hx => Real.div_rpow (hu x hx) hU_pos.le p
        rw [hrew, hsum_U, div_self (Real.rpow_pos_of_pos hU_pos p).ne']
      have hVp : ∑ x ∈ J, (v x / V) ^ p = 1 := by
        have hsum_V : ∑ x ∈ J, (v x) ^ p = V ^ p := by
          dsimp [V]; rw [← Real.rpow_mul (Finset.sum_nonneg fun x hx => Real.rpow_nonneg (hv x hx) p),
            one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        have hrew : ∑ x ∈ J, (v x / V) ^ p = (∑ x ∈ J, (v x) ^ p) / V ^ p := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x hx => Real.div_rpow (hv x hx) hV_pos.le p
        rw [hrew, hsum_V, div_self (Real.rpow_pos_of_pos hV_pos p).ne']
      have hpt : ∀ x ∈ J, ((u x + v x) / M) ^ p ≤ t * (u x / U) ^ p + (1 - t) * (v x / V) ^ p := fun x hx => by
        have hcomb : t * (u x / U) + (1 - t) * (v x / V) = (u x + v x) / M := by
          have h1mt : 1 - t = V / M := by dsimp [t, M]; field_simp [hM_pos.ne']; ring
          rw [h1mt]; dsimp [t]; field_simp [hM_pos.ne', hU_pos.ne', hV_pos.ne']
        simpa [smul_eq_mul, hcomb] using (convexOn_rpow hp).2
          (Set.mem_Ici.mpr (div_nonneg (hu x hx) hU_pos.le))
          (Set.mem_Ici.mpr (div_nonneg (hv x hx) hV_pos.le)) ht_nn h1mt_nn (by ring : t + (1 - t) = 1)
      have hdiv_le : ∑ x ∈ J, ((u x + v x) / M) ^ p ≤ 1 := by
        calc ∑ x ∈ J, ((u x + v x) / M) ^ p
            ≤ ∑ x ∈ J, (t * (u x / U) ^ p + (1 - t) * (v x / V) ^ p) := Finset.sum_le_sum hpt
          _ = t * ∑ x ∈ J, (u x / U) ^ p + (1 - t) * ∑ x ∈ J, (v x / V) ^ p := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = 1 := by rw [hUp, hVp]; ring
      have hMp_le : ∑ x ∈ J, (u x + v x) ^ p ≤ M ^ p := by
        have hrew : ∑ x ∈ J, ((u x + v x) / M) ^ p = (∑ x ∈ J, (u x + v x) ^ p) / M ^ p := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun x hx => Real.div_rpow (add_nonneg (hu x hx) (hv x hx)) hM_pos.le p
        rw [hrew, div_le_one (Real.rpow_pos_of_pos hM_pos p)] at hdiv_le
        exact hdiv_le
      calc (∑ x ∈ J, (u x + v x) ^ p) ^ (1 / p)
          ≤ (M ^ p) ^ (1 / p) := Real.rpow_le_rpow
            (Finset.sum_nonneg fun x hx => Real.rpow_nonneg (add_nonneg (hu x hx) (hv x hx)) p) hMp_le (by positivity)
        _ = M := by rw [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

theorem finset_lp_minkowski_sum {ι α : Type*} (I : Finset ι) (J : Finset α)
    (f : ι → α → ℝ) (p : ℝ) (hp : 1 ≤ p) (hf : ∀ i ∈ I, ∀ x ∈ J, 0 ≤ f i x) :
    (∑ x ∈ J, (∑ i ∈ I, f i x) ^ p) ^ (1 / p) ≤
      ∑ i ∈ I, (∑ x ∈ J, (f i x) ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Real.zero_rpow hp_pos.ne', Finset.sum_const_zero,
      Real.zero_rpow (div_pos zero_lt_one hp_pos).ne', le_refl]
  | @insert a s ha ih =>
    have hmink := finset_lp_minkowski_add J (f a) (fun x => ∑ i ∈ s, f i x) p hp
      (fun x hx => hf a (Finset.mem_insert_self _ _) x hx)
      (fun x hx => Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi) x hx)
    have hrew : (∑ x ∈ J, (∑ i ∈ insert a s, f i x) ^ p) ^ (1 / p) =
        (∑ x ∈ J, (f a x + ∑ i ∈ s, f i x) ^ p) ^ (1 / p) := by simp_rw [Finset.sum_insert ha]
    rw [hrew, Finset.sum_insert ha]
    exact hmink.trans (add_le_add le_rfl (ih fun i hi x hx => hf i (Finset.mem_insert_of_mem hi) x hx))

theorem finset_lp_holder_interp_l1_lp {α : Type*} (J : Finset α) (hJ : J.Nonempty)
    (f : α → ℝ) (hf : ∀ x ∈ J, 0 ≤ f x) (q₁ p₁ M₁ M_p : ℝ)
    (hq1 : 1 < q₁) (hqp : q₁ < p₁) (hM1_pos : 0 < M₁) (hMp_pos : 0 < M_p)
    (h1 : (1 / (J.card : ℝ)) * ∑ x ∈ J, f x ≤ M₁)
    (hp : (1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ p₁ ≤ M_p ^ p₁) :
    ((1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ q₁) ^ (1 / q₁) ≤
      M_p ^ (p₁ * (q₁ - 1) / (q₁ * (p₁ - 1))) *
        M₁ ^ ((p₁ - q₁) / (q₁ * (p₁ - 1))) := by
  have hp1_gt1 : 1 < p₁ := hq1.trans hqp
  have hp1_pos : 0 < p₁ := by linarith
  have hq1_pos : 0 < q₁ := by linarith
  have hJ_pos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hJ
  let θ : ℝ := (q₁ - 1) / (p₁ - 1)
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1mθ : 1 - θ = (p₁ - q₁) / (p₁ - 1) := by
    dsimp [θ]; field_simp [show p₁ - 1 ≠ 0 by linarith]; ring
  let P : ℝ := M_p ^ p₁
  have hP_pos : 0 < P := Real.rpow_pos_of_pos hMp_pos p₁
  have hden_pos : 0 < P ^ θ * M₁ ^ (1 - θ) :=
    mul_pos (Real.rpow_pos_of_pos hP_pos θ) (Real.rpow_pos_of_pos hM1_pos (1 - θ))
  have hpt : ∀ x ∈ J,
      (f x) ^ q₁ / (P ^ θ * M₁ ^ (1 - θ)) ≤
        θ * ((f x) ^ p₁ / P) + (1 - θ) * (f x / M₁) := by
    intro x hx
    have hfx := hf x hx
    by_cases hfx0 : f x = 0
    · rw [hfx0, Real.zero_rpow hq1_pos.ne', zero_div, Real.zero_rpow hp1_pos.ne',
        zero_div, mul_zero, zero_div, mul_zero, add_zero]
    · have hfx_pos : 0 < f x := lt_of_le_of_ne hfx (Ne.symm hfx0)
      have h_young := sliceLp_rpow_weighted_young
        (div_nonneg (Real.rpow_nonneg hfx p₁) hP_pos.le)
        (div_nonneg hfx hM1_pos.le) hθ0 hθ1
      have hlhs : ((f x) ^ p₁ / P) ^ θ * (f x / M₁) ^ (1 - θ) =
          (f x) ^ q₁ / (P ^ θ * M₁ ^ (1 - θ)) := by
        rw [Real.div_rpow (Real.rpow_nonneg hfx p₁) hP_pos.le,
          Real.div_rpow hfx hM1_pos.le, ← Real.rpow_mul hfx p₁ θ]
        have hexp : p₁ * θ + (1 - θ) = q₁ := by
          dsimp [θ]; field_simp [show p₁ - 1 ≠ 0 by linarith]; ring
        calc ((f x) ^ (p₁ * θ) / P ^ θ) * ((f x) ^ (1 - θ) / M₁ ^ (1 - θ))
            = ((f x) ^ (p₁ * θ) * (f x) ^ (1 - θ)) / (P ^ θ * M₁ ^ (1 - θ)) := by ring
          _ = (f x) ^ (p₁ * θ + (1 - θ)) / (P ^ θ * M₁ ^ (1 - θ)) := by
                rw [← Real.rpow_add hfx_pos]
          _ = (f x) ^ q₁ / (P ^ θ * M₁ ^ (1 - θ)) := by rw [hexp]
      exact hlhs ▸ h_young
  have hsum_pt := Finset.sum_le_sum hpt
  have havg_div :
      ((1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ q₁) / (P ^ θ * M₁ ^ (1 - θ)) ≤ 1 := by
    have hL : ((1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ q₁) / (P ^ θ * M₁ ^ (1 - θ)) =
        (1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ q₁ / (P ^ θ * M₁ ^ (1 - θ)) := by
      rw [← Finset.sum_div]; ring
    have hR : (1 / (J.card : ℝ)) *
          ∑ x ∈ J, (θ * ((f x) ^ p₁ / P) + (1 - θ) * (f x / M₁)) =
        θ * (((1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ p₁) / P) +
          (1 - θ) * (((1 / (J.card : ℝ)) * ∑ x ∈ J, f x) / M₁) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.sum_div, ← Finset.sum_div]
      ring
    have hbd1 : ((1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ p₁) / P ≤ 1 :=
      (div_le_one hP_pos).mpr hp
    have hbd2 : ((1 / (J.card : ℝ)) * ∑ x ∈ J, f x) / M₁ ≤ 1 :=
      (div_le_one hM1_pos).mpr h1
    calc ((1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ q₁) / (P ^ θ * M₁ ^ (1 - θ))
        = (1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ q₁ / (P ^ θ * M₁ ^ (1 - θ)) := hL
      _ ≤ (1 / (J.card : ℝ)) *
            ∑ x ∈ J, (θ * ((f x) ^ p₁ / P) + (1 - θ) * (f x / M₁)) :=
            mul_le_mul_of_nonneg_left hsum_pt (by positivity)
      _ = θ * (((1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ p₁) / P) +
            (1 - θ) * (((1 / (J.card : ℝ)) * ∑ x ∈ J, f x) / M₁) := hR
      _ ≤ θ * 1 + (1 - θ) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hbd1 hθ0.le)
              (mul_le_mul_of_nonneg_left hbd2 (sub_nonneg.mpr hθ1.le))
      _ = 1 := by ring
  have hmom_le : (1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ q₁ ≤ P ^ θ * M₁ ^ (1 - θ) :=
    (div_le_one hden_pos).mp havg_div
  have hmom_nn : 0 ≤ (1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ q₁ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun x hx => Real.rpow_nonneg (hf x hx) q₁)
  calc ((1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ q₁) ^ (1 / q₁)
      ≤ (P ^ θ * M₁ ^ (1 - θ)) ^ (1 / q₁) :=
        Real.rpow_le_rpow hmom_nn hmom_le (by positivity)
    _ = (P ^ θ) ^ (1 / q₁) * (M₁ ^ (1 - θ)) ^ (1 / q₁) :=
        Real.mul_rpow (Real.rpow_nonneg hP_pos.le θ) (Real.rpow_nonneg hM1_pos.le (1 - θ))
    _ = M_p ^ (p₁ * (q₁ - 1) / (q₁ * (p₁ - 1))) *
          M₁ ^ ((p₁ - q₁) / (q₁ * (p₁ - 1))) := by
        dsimp [P]
        rw [← Real.rpow_mul hMp_pos.le p₁ θ, ← Real.rpow_mul hMp_pos.le (p₁ * θ) (1 / q₁),
          ← Real.rpow_mul hM1_pos.le (1 - θ) (1 / q₁)]
        have hexp1 : p₁ * θ * (1 / q₁) = p₁ * (q₁ - 1) / (q₁ * (p₁ - 1)) := by
          dsimp [θ]; field_simp [hq1_pos.ne', show p₁ - 1 ≠ 0 by linarith]
        have hexp2 : (1 - θ) * (1 / q₁) = (p₁ - q₁) / (q₁ * (p₁ - 1)) := by
          rw [h1mθ]; field_simp [hq1_pos.ne', show p₁ - 1 ≠ 0 by linarith]
        rw [hexp1, hexp2]

theorem finset_lp_rpow_triangle_avg {α : Type*} (J : Finset α) (hJ : J.Nonempty)
    (p : ℝ) (hp : 1 ≤ p) (f g : α → ℝ) (hf : ∀ x ∈ J, 0 ≤ f x) (_hg : ∀ x ∈ J, 0 ≤ g x)
    (hfg : ∀ x ∈ J, f x ≤ g x) :
    ((1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ p) ^ (1 / p) ≤
      ((1 / (J.card : ℝ)) * ∑ x ∈ J, (g x) ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have _ : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hJ
  refine Real.rpow_le_rpow
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun x hx => Real.rpow_nonneg (hf x hx) p))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx =>
      Real.rpow_le_rpow (hf x hx) (hfg x hx) hp_pos.le) (by positivity)) (by positivity)

/-! ## 2. Projective Averaging on `ZMod (3^k)` -/

private lemma projMod3Pow_succ_fiber_sum_one (k : ℕ) (u : ZMod (3 ^ k)) :
    (∑ w : ZMod (3 ^ (k + 1)),
      if projMod3Pow (k + 1) k (Nat.le_succ k) w = u then (1 : ℝ) else 0) = 3 := by
  have := neZero_three_pow k
  have := neZero_three_pow (k + 1)
  let w₀ : ZMod (3 ^ (k + 1)) := (u.val : ZMod (3 ^ (k + 1)))
  have hw₀ : projMod3Pow (k + 1) k (Nat.le_succ k) w₀ = u := by
    dsimp [w₀]
    have hm := map_natCast (projMod3Pow (k + 1) k (Nat.le_succ k)) u.val
    change projMod3Pow (k + 1) k (Nat.le_succ k) (u.val : ZMod (3 ^ (k + 1))) = u
    rw [hm, ZMod.natCast_zmod_val]
  have hfib := sum_fiber_eq_marginal3C k (fun _ : ZMod (3 ^ (k + 1)) => (1 : ℂ)) w₀
  rw [hw₀] at hfib
  unfold marginal3C at hfib
  have hre := congr_arg Complex.re hfib
  have hlhs : (∑ _r ∈ Finset.range 3, (1 : ℂ)).re = 3 := by simp
  have hrhs :
      (∑ x : ZMod (3 ^ (k + 1)),
        if projMod3Pow (k + 1) k (Nat.le_succ k) x = u then (1 : ℂ) else 0).re =
      ∑ x : ZMod (3 ^ (k + 1)),
        if projMod3Pow (k + 1) k (Nat.le_succ k) x = u then (1 : ℝ) else 0 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  linarith

theorem projMod3Pow_succ_avg (k : ℕ) (H : ZMod (3 ^ k) → ℝ) :
    (1 / (3 : ℝ) ^ (k + 1)) *
        ∑ w : ZMod (3 ^ (k + 1)), H (projMod3Pow (k + 1) k (Nat.le_succ k) w) =
      (1 / (3 : ℝ) ^ k) * ∑ u : ZMod (3 ^ k), H u := by
  have := neZero_three_pow k
  have := neZero_three_pow (k + 1)
  have hfib_sum :
      ∑ w : ZMod (3 ^ (k + 1)), H (projMod3Pow (k + 1) k (Nat.le_succ k) w) =
        3 * ∑ u : ZMod (3 ^ k), H u := by
    calc ∑ w : ZMod (3 ^ (k + 1)), H (projMod3Pow (k + 1) k (Nat.le_succ k) w)
        = ∑ u : ZMod (3 ^ k),
            ∑ w ∈ Finset.univ.filter (fun x : ZMod (3 ^ (k + 1)) =>
              projMod3Pow (k + 1) k (Nat.le_succ k) x = u),
              H (projMod3Pow (k + 1) k (Nat.le_succ k) w) := by
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := projMod3Pow (k + 1) k (Nat.le_succ k)) (fun _ _ => Finset.mem_univ _)]
      _ = ∑ u : ZMod (3 ^ k),
            ∑ _w ∈ Finset.univ.filter (fun x : ZMod (3 ^ (k + 1)) =>
              projMod3Pow (k + 1) k (Nat.le_succ k) x = u), H u := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w hw => ?_
          rw [(Finset.mem_filter.mp hw).2]
      _ = ∑ u : ZMod (3 ^ k),
            (∑ w : ZMod (3 ^ (k + 1)),
              if projMod3Pow (k + 1) k (Nat.le_succ k) w = u then (1 : ℝ) else 0) * H u := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          congr 1
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ u : ZMod (3 ^ k), 3 * H u := by
          refine Finset.sum_congr rfl fun u _ => by rw [projMod3Pow_succ_fiber_sum_one k u]
      _ = 3 * ∑ u : ZMod (3 ^ k), H u := (Finset.mul_sum _ _ _).symm
  rw [hfib_sum, pow_succ]
  field_simp [show (3 : ℝ) ^ k ≠ 0 by positivity]

/-! ## 3. Harmonic Green `L^p` Moment, Markov Tail, & `2^a`-Fibre Dyadic Transfer -/

/-- Weighted harmonic Green `L^p` moment `∑_{1 ≤ y ≤ N} (g_{K,N}(y))^p / (y * H_N)`. -/
def syrGreenLpMoment (K N : ℕ) (A W : Finset ℕ) (p : ℝ) : ℝ :=
  ∑ y ∈ Finset.Icc 1 N,
    (syrGreenRN K N A W y) ^ p / ((y : ℝ) * (harmonic N : ℝ))

theorem syrGreenUITail_le_lp_div_rpow (K N : ℕ) (A W : Finset ℕ)
    (p M : ℝ) (hp : 1 ≤ p) (hM : 0 < M) (hN : 1 ≤ N) :
    syrGreenUITail K N A W M ≤ syrGreenLpMoment K N A W p / M ^ (p - 1) := by
  have hLN_pos : (0 : ℝ) < (harmonic N : ℝ) := by exact_mod_cast harmonic_pos_of_pos hN
  have hMp_pos : 0 < M ^ (p - 1) := Real.rpow_pos_of_pos hM _
  rw [le_div_iff₀ hMp_pos]
  unfold syrGreenUITail syrGreenLpMoment
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun y hy => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y hy _ => by
      have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hy).1
      exact div_nonneg (Real.rpow_nonneg (syrGreenRN_nonneg K N A W y) p) (mul_pos hy_pos hLN_pos).le)
  rw [Finset.mem_filter, Finset.mem_Icc] at hy
  have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy.1.1
  have hg_pos : 0 < syrGreenRN K N A W y := lt_trans hM hy.2
  have hpow : M ^ (p - 1) ≤ (syrGreenRN K N A W y) ^ (p - 1) :=
    Real.rpow_le_rpow hM.le hy.2.le (sub_nonneg.mpr hp)
  have hpow_g : syrGreenRN K N A W y * (syrGreenRN K N A W y) ^ (p - 1) =
      (syrGreenRN K N A W y) ^ p := by
    conv_rhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hg_pos, Real.rpow_one]
  calc (syrGreenRN K N A W y / ((y : ℝ) * (harmonic N : ℝ))) * M ^ (p - 1)
      = (syrGreenRN K N A W y * M ^ (p - 1)) / ((y : ℝ) * (harmonic N : ℝ)) := by ring
    _ ≤ (syrGreenRN K N A W y * (syrGreenRN K N A W y) ^ (p - 1)) /
          ((y : ℝ) * (harmonic N : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hg_pos.le)
          (mul_pos hy_pos hLN_pos).le
    _ = (syrGreenRN K N A W y) ^ p / ((y : ℝ) * (harmonic N : ℝ)) := by rw [hpow_g]

theorem odd_shell_transfer_to_full_dyadic_shell
    (g : ℕ → ℝ) (hg : Monotone g) (K v : ℕ) (hv1 : 1 ≤ v) (hKv : 2000 + v ≤ K)
    (R : ℝ) (hR : 0 ≤ R)
    (hodd : ∀ a < v,
      (((oddDyadicShell (K - a + 1)).filter (fun n => ¬ ((collatzMin n : ℝ) < g n))).card : ℝ) /
          (2 : ℝ) ^ (K - a) ≤
        ((K - a : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ ((K - a) / 2000) + R) :
    dyadicShellDensityPred (fun n => ¬ ((collatzMin n : ℝ) < g n)) K ≤
      2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) + R) + 2 / (2 : ℝ) ^ v := by
  let P_g : ℕ → Prop := fun n => ¬ ((collatzMin n : ℝ) < g n)
  let B : ℝ := (K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) + R
  let fiber : ℕ → Finset ℕ := fun a => (dyadicShellPred P_g K).filter (fun n => val2 n = a)
  have hpart : dyadicShellPred P_g K = (Finset.range (K + 1)).biUnion fiber := by
    ext n; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, fiber]
    constructor
    · intro hn; have hm := hn; rw [dyadicShellPred, Finset.mem_filter, Finset.mem_Ico] at hm
      have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow K 2 (by decide)) hm.1.1
      have hfac := two_pow_val2_mul_oddPart n hn1
      have hu1 : 1 ≤ oddPart n := by have := oddPart_odd n hn1; omega
      have h2v_le : 2 ^ val2 n ≤ n := by
        calc 2 ^ val2 n = 2 ^ val2 n * 1 := (mul_one _).symm
          _ ≤ 2 ^ val2 n * oddPart n := Nat.mul_le_mul_left _ hu1
          _ = n := hfac
      have hv_lt : val2 n < K + 1 :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h2v_le hm.1.2)
      exact ⟨val2 n, hv_lt, hn, rfl⟩
    · rintro ⟨_, _, hn, _⟩; exact hn
  have hfib_inj : ∀ a : ℕ, Set.InjOn oddPart (fiber a : Set ℕ) := by
    intro a n₁ hn₁ n₂ hn₂ heq; dsimp only [fiber] at hn₁ hn₂
    rw [Finset.mem_coe, Finset.mem_filter, dyadicShellPred, Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
    have hn1 : 1 ≤ n₁ := le_trans (Nat.one_le_pow K 2 (by decide)) hn₁.1.1.1
    have hn2 : 1 ≤ n₂ := le_trans (Nat.one_le_pow K 2 (by decide)) hn₂.1.1.1
    have hf1 := two_pow_val2_mul_oddPart n₁ hn1
    have hf2 := two_pow_val2_mul_oddPart n₂ hn2
    rw [hn₁.2] at hf1; rw [hn₂.2] at hf2
    change oddPart n₁ = oddPart n₂ at heq
    rw [← hf1, ← hf2, heq]
  have hfib_good : ∀ a < v, ((fiber a).card : ℝ) ≤ B * (2 : ℝ) ^ (K - a) := by
    intro a ha
    have hKa_2000 : 2000 ≤ K - a := by omega
    have hmaps : Set.MapsTo oddPart (fiber a : Set ℕ)
        (((oddDyadicShell (K - a + 1)).filter P_g : Finset ℕ) : Set ℕ) := by
      intro n hn
      rw [Finset.mem_coe, Finset.mem_filter, dyadicShellPred, Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_Pg⟩, hvn⟩
      have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow K 2 (by decide)) hn_lo
      have hfac := two_pow_val2_mul_oddPart n hn1
      rw [hvn] at hfac
      have hu_odd : oddPart n % 2 = 1 := oddPart_odd n hn1
      have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
      have hu_lo : 2 ^ (K - a) ≤ oddPart n :=
        Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hfac]; exact hn_lo) (Nat.pow_pos (by decide))
      have hu_hi : oddPart n < 2 ^ (K - a + 1) :=
        (Nat.mul_lt_mul_left (Nat.pow_pos (by decide) : 0 < 2 ^ a)).mp (by rw [hfac, ← h2Ka1]; exact hn_hi)
      have hu_le_n : oddPart n ≤ n := by
        conv_rhs => rw [← hfac]
        exact Nat.le_mul_of_pos_left (oddPart n) (Nat.pow_pos (by decide) : 0 < 2 ^ a)
      have hu_Pg : P_g (oddPart n) := by
        dsimp [P_g] at hn_Pg ⊢
        rw [not_lt] at hn_Pg ⊢
        have h1 : g (oddPart n) ≤ g n := hg hu_le_n
        have h2 : collatzMin n ≤ collatzMin (oddPart n) := by
          have h := t22Uncond_collatzMin_two_pow_mul_le a (oddPart n)
          rwa [hfac] at h
        have h2R : (collatzMin n : ℝ) ≤ (collatzMin (oddPart n) : ℝ) := by exact_mod_cast h2
        linarith
      rw [Finset.mem_coe, Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel]
      exact ⟨⟨⟨hu_lo, hu_hi⟩, hu_odd⟩, hu_Pg⟩
    have hcard_le : ((fiber a).card : ℝ) ≤ (((oddDyadicShell (K - a + 1)).filter P_g).card : ℝ) := by
      exact_mod_cast Finset.card_le_card_of_injOn oddPart hmaps (hfib_inj a)
    have hodd_le := hodd a ha
    have hrem_mono : ((K - a : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ ((K - a) / 2000) ≤
        (K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) := by
      have hsq : ((K - a : ℕ) : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le K a) 2
      have hpow : (2 : ℝ) ^ ((K - v) / 2000) ≤ (2 : ℝ) ^ ((K - a) / 2000) :=
        pow_le_pow_right₀ (by norm_num) (Nat.div_le_div_right (by omega))
      exact div_le_div₀ (by positivity) hsq (by positivity) hpow
    have h2Ka_pos : (0 : ℝ) < (2 : ℝ) ^ (K - a) := by positivity
    have hfrac_B : (((oddDyadicShell (K - a + 1)).filter P_g).card : ℝ) / (2 : ℝ) ^ (K - a) ≤ B :=
      hodd_le.trans (by dsimp [B]; linarith)
    exact (div_le_iff₀ h2Ka_pos).mp ((div_le_div_of_nonneg_right hcard_le h2Ka_pos.le).trans hfrac_B)
  have hfib_tail : ∀ a ∈ Finset.Ico v (K + 1), ((fiber a).card : ℝ) ≤ (2 : ℝ) ^ (K - a) := by
    intro a ha; rw [Finset.mem_Ico] at ha
    have hmaps : Set.MapsTo oddPart (fiber a : Set ℕ)
        ((Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1)) : Finset ℕ) : Set ℕ) := by
      intro n hn
      rw [Finset.mem_coe, Finset.mem_filter, dyadicShellPred, Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, _⟩, hvn⟩
      have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow K 2 (by decide)) hn_lo
      have hfac := two_pow_val2_mul_oddPart n hn1; rw [hvn] at hfac
      have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
      exact Finset.mem_Ico.mpr
        ⟨Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hfac]; exact hn_lo) (Nat.pow_pos (by decide)),
          (Nat.mul_lt_mul_left (Nat.pow_pos (by decide) : 0 < 2 ^ a)).mp (by rw [hfac, ← h2Ka1]; exact hn_hi)⟩
    exact_mod_cast (Finset.card_le_card_of_injOn oddPart hmaps (hfib_inj a)).trans_eq
      (by rw [Nat.card_Ico, pow_succ']; omega :
        (Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1))).card = 2 ^ (K - a))
  have hsum_ico : ∀ w : ℕ, w ≤ K → ∑ a ∈ Finset.Ico w (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ (K - w) := by
    intro w hw
    have hgeom : ∀ N : ℕ, ∑ b ∈ Finset.range (N + 1), 2 ^ b + 1 = 2 ^ (N + 1) := by
      intro N; induction N with
      | zero => decide
      | succ k ih => rw [Finset.sum_range_succ, pow_succ']; omega
    have hnat : ∑ a ∈ Finset.Ico w (K + 1), 2 ^ (K - a) ≤ 2 * 2 ^ (K - w) := by
      have hsum_eq : ∑ a ∈ Finset.Ico w (K + 1), 2 ^ (K - a) = ∑ b ∈ Finset.range (K - w + 1), 2 ^ b :=
        Finset.sum_nbij' (fun a => K - a) (fun b => K - b)
          (fun a ha => by rw [Finset.mem_Ico] at ha; exact Finset.mem_range.mpr (by omega))
          (fun b hb => by rw [Finset.mem_range] at hb; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          (fun a ha => by rw [Finset.mem_Ico] at ha; omega)
          (fun b hb => by rw [Finset.mem_range] at hb; omega)
          (fun _ _ => rfl)
      rw [hsum_eq]; have hg1 := hgeom (K - w); rw [pow_succ'] at hg1; omega
    exact_mod_cast hnat
  have hsum_all_two : ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ K := by
    rw [show Finset.range (K + 1) = Finset.Ico 0 (K + 1) by ext a; simp]
    simpa using hsum_ico 0 (Nat.zero_le K)
  have hsum_tail_two : ∑ a ∈ Finset.Ico v (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v := by
    have hR2 := hsum_ico v (by omega)
    have hpow : (2 : ℝ) ^ K = (2 : ℝ) ^ (K - v) * (2 : ℝ) ^ v := by
      conv_lhs => rw [show K = (K - v) + v by omega, pow_add]
    have hne : (2 : ℝ) ^ v ≠ 0 := by positivity
    rw [hpow]; calc _ ≤ 2 * (2 : ℝ) ^ (K - v) := hR2
      _ = 2 * ((2 : ℝ) ^ (K - v) * (2 : ℝ) ^ v) / (2 : ℝ) ^ v := by field_simp
  have hsplit_range : Finset.range (K + 1) = Finset.range v ∪ Finset.Ico v (K + 1) := by
    ext a; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj_range : Disjoint (Finset.range v) (Finset.Ico v (K + 1)) := by
    rw [Finset.disjoint_left]; intro a h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hcard_tot : ((dyadicShellPred P_g K).card : ℝ) ≤ 2 * B * (2 : ℝ) ^ K + 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v := by
    have hnat : (dyadicShellPred P_g K).card ≤ ∑ a ∈ Finset.range (K + 1), (fiber a).card := by
      rw [hpart]; exact Finset.card_biUnion_le
    have hR2 : ((dyadicShellPred P_g K).card : ℝ) ≤ ∑ a ∈ Finset.range (K + 1), ((fiber a).card : ℝ) := by exact_mod_cast hnat
    rw [hsplit_range, Finset.sum_union hdisj_range] at hR2
    have h1 : ∑ a ∈ Finset.range v, ((fiber a).card : ℝ) ≤ 2 * B * (2 : ℝ) ^ K := by
      calc ∑ a ∈ Finset.range v, ((fiber a).card : ℝ)
          ≤ ∑ a ∈ Finset.range v, B * (2 : ℝ) ^ (K - a) :=
            Finset.sum_le_sum fun a ha => hfib_good a (Finset.mem_range.mp ha)
        _ = B * ∑ a ∈ Finset.range v, (2 : ℝ) ^ (K - a) := (Finset.mul_sum _ _ _).symm
        _ ≤ B * ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) hB_nn
            intro a ha; rw [Finset.mem_range] at ha ⊢; omega
        _ ≤ B * (2 * (2 : ℝ) ^ K) := mul_le_mul_of_nonneg_left hsum_all_two hB_nn
        _ = 2 * B * (2 : ℝ) ^ K := by ring
    have h2 : ∑ a ∈ Finset.Ico v (K + 1), ((fiber a).card : ℝ) ≤ 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v :=
      (Finset.sum_le_sum hfib_tail).trans hsum_tail_two
    linarith
  unfold dyadicShellDensityPred
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have h1 := div_le_div_of_nonneg_right hcard_tot h2K_pos.le
  have h2K_ne : (2 : ℝ) ^ K ≠ 0 := h2K_pos.ne'
  have hrhs_eq : (2 * B * (2 : ℝ) ^ K + 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v) / (2 : ℝ) ^ K =
      2 * B + 2 / (2 : ℝ) ^ v := by field_simp
  rwa [hrhs_eq] at h1

/-! ## 4. Shared Harmonic `1/k²` & Finite DFT Helpers -/

theorem sum_inv_sq_ico_le_two (s : ℕ) :
    ∑ k ∈ Finset.Ico 1 s, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  have hrec : ∀ m : ℕ,
      ∑ j ∈ Finset.range m, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) ≤
        2 - (if m = 0 then (2 : ℝ) else 1 / (m : ℝ)) := by
    intro m; cases m with
    | zero => simp
    | succ k =>
      induction k with
      | zero => simp; norm_num
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hstep : (1 : ℝ) / (((k + 1 + 1 : ℕ) : ℝ) ^ 2) ≤
            1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
          have h12 : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
          rw [h12]
          have hdiff : 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) =
              1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
            field_simp [hk1.ne', hk2.ne']; push_cast; ring
          rw [hdiff, one_div_le_one_div (by positivity) (by positivity)]
          push_cast; nlinarith
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ih ⊢
        linarith
  have hnb : ∑ k ∈ Finset.Ico 1 s, (1 : ℝ) / (k : ℝ) ^ 2 =
      ∑ i ∈ Finset.range (s - 1), (1 : ℝ) / (((i + 1 : ℕ) : ℝ) ^ 2) :=
    Finset.sum_nbij' (fun k => k - 1) (fun i => i + 1)
      (fun k hk => Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hk; omega))
      (fun i hi => Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩)
      (fun k hk => by rw [Finset.mem_Ico] at hk; omega)
      (fun _ _ => by omega)
      (fun k hk => by rw [Finset.mem_Ico] at hk; rw [Nat.sub_add_cancel hk.1])
  rw [hnb]
  refine (hrec (s - 1)).trans ?_
  split_ifs <;> linarith [show (0 : ℝ) ≤ 1 / ((s - 1 : ℕ) : ℝ) by positivity]

theorem sliceDFT_orthog_sub (M a b : ℕ) (hM : 1 ≤ M) (ha : a < M) (hb : b < M) :
    (∑ r ∈ Finset.range M,
      Complex.exp (2 * Real.pi * Complex.I * (((b : ℤ) - (a : ℤ)) : ℂ) * (r : ℂ) / (M : ℂ))) =
      if b = a then (M : ℂ) else 0 := by
  by_cases hba : b = a
  · subst hba; simp [Finset.sum_const, nsmul_eq_mul]
  · simp only [hba, ↓reduceIte]
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((b : ℤ) - (a : ℤ)) : ℂ) / (M : ℂ))
    have hrew : ∀ r : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * (((b : ℤ) - (a : ℤ)) : ℂ) * (r : ℂ) / (M : ℂ)) =
          ζ ^ r := fun r => by dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
    simp_rw [hrew]
    have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1; dsimp [ζ] at h1; rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hk_eq : (((b : ℤ) - (a : ℤ)) : ℂ) = (k : ℂ) * (M : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        calc (2 * Real.pi * Complex.I) * (((b : ℤ) - (a : ℤ)) : ℂ)
            = (2 * Real.pi * Complex.I * (((b : ℤ) - (a : ℤ)) : ℂ) / (M : ℂ)) * (M : ℂ) := by
              field_simp [hM_ne]
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) * (M : ℂ) := congrArg (· * (M : ℂ)) hk
          _ = (2 * Real.pi * Complex.I) * ((k : ℂ) * (M : ℂ)) := by ring
      have hkZ : (b : ℤ) - (a : ℤ) = k * (M : ℤ) := by exact_mod_cast hk_eq
      rcases lt_or_gt_of_ne (show k ≠ 0 by intro hk0; subst hk0; omega) with hk_neg | hk_pos
      · have : k * (M : ℤ) ≤ -(M : ℤ) := by nlinarith
        omega
      · have : (M : ℤ) ≤ k * (M : ℤ) := by nlinarith
        omega
    rw [geom_sum_eq hζ_ne1]
    have hζM : ζ ^ M = 1 := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul]
      have heq : (M : ℂ) * (2 * Real.pi * Complex.I * (((b : ℤ) - (a : ℤ)) : ℂ) / (M : ℂ)) =
          (((b : ℤ) - (a : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hM_ne]
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    rw [hζM, sub_self, zero_div]

theorem sliceDFT_norm_le_sum (M : ℕ) (c : ℕ → ℝ) (hc : ∀ a, 0 ≤ c a) (r : ℕ) :
    ‖sliceDFT M c r‖ ≤ ∑ a ∈ Finset.range M, c a := by
  unfold sliceDFT
  have hterm : ∀ a ∈ Finset.range M,
      ‖(c a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((a * r : ℕ) : ℂ) / (M : ℂ))‖ ≤ c a :=
    fun a _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc a),
        show 2 * Real.pi * Complex.I * ((a * r : ℕ) : ℂ) / (M : ℂ) =
          ((2 * Real.pi * ((a * r : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)

end
end CollatzSynthesis.Tier3BClosure

/- APAF Bioinformatics | CriticalLpHelpers.lean | Approved | 2026-12-10 -/
