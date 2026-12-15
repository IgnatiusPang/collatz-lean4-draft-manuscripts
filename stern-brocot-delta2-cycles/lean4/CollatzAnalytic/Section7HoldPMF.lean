/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ChernoffDiscretePMF
import CollatzAnalytic.ChernoffExpTail
import CollatzAnalytic.ChernoffLocalLimitMain
import CollatzAnalytic.Section7TriangleGeometry
import CollatzAnalytic.Section7PascalCore

/-!
# `CollatzAnalytic.Section7HoldPMF`
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology
noncomputable section
open Classical

/-- **Tao (2022), Lemma 7.6 (`hold`):**
    Two-dimensional Chernoff tail and local concentration bounds for `pmfConv holdPMF m`
    around mean `(4 m, 16 m)`, instantiated directly from Lemma 2.2 (`tao_lemma_2_2_pointwise`
    and `tao_lemma_2_2_tail`). -/
theorem tao_lemma_7_6_hold :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ (m : ℕ) (L : Fin 2 → ℤ),
        pmfConv holdPMF m L ≤
          C * (max m 1 : ℝ) ^ (-(1 : ℝ)) *
            taoG m (c * vecL2Norm (fun i => (L i : ℝ) - (m : ℝ) * (if i = 0 then 4 else 16)))) ∧
      (∀ (m : ℕ) (lam : ℝ), 0 ≤ lam →
        (∑' L : Fin 2 → ℤ,
          if lam ≤ vecL2Norm (fun i => (L i : ℝ) - (m : ℝ) * (if i = 0 then 4 else 16))
          then pmfConv holdPMF m L else 0) ≤ C * taoG m (c * lam)) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hpt⟩ :=
    tao_lemma_2_2_pointwise (d := 2) (by decide) holdPMF_isDiscretePMF holdPMF_hasExpTail holdPMF_isNonDegenerate
  obtain ⟨c₂, C₂, hc₂, hC₂, htail⟩ :=
    tao_lemma_2_2_tail (d := 2) (by decide) holdPMF_isDiscretePMF holdPMF_hasExpTail
  have hmean : ∀ i : Fin 2, pmfMean holdPMF i = if i = 0 then 4 else 16 := by
    intro i; fin_cases i
    · exact holdPMF_mean_zero
    · exact holdPMF_mean_one
  refine ⟨min c₁ c₂, max C₁ (2 * C₂), lt_min hc₁ hc₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_, ?_⟩
  · intro m L
    have hpt_m := hpt m L
    simp_rw [hmean] at hpt_m
    have hneg1 : -(2 : ℝ) / 2 = -1 := by norm_num
    have hpt_m' : pmfConv holdPMF m L ≤
        C₁ * (max m 1 : ℝ) ^ (-(1 : ℝ)) *
          taoG m (c₁ * vecL2Norm (fun i => (L i : ℝ) - (m : ℝ) * (if i = 0 then 4 else 16))) := by
      simpa [hneg1] using hpt_m
    have hmono := taoG_mono_abs (n := m)
      (y := min c₁ c₂ * vecL2Norm (fun i => (L i : ℝ) - (m : ℝ) * (if i = 0 then 4 else 16)))
      (x := c₁ * vecL2Norm (fun i => (L i : ℝ) - (m : ℝ) * (if i = 0 then 4 else 16)))
      (by
        rw [abs_of_nonneg (mul_nonneg (lt_min hc₁ hc₂).le (vecL2Norm_nonneg _)),
          abs_of_nonneg (mul_nonneg hc₁.le (vecL2Norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (vecL2Norm_nonneg _))
    refine le_trans hpt_m' ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hmono
      (taoG_nonneg _ _) (by positivity)
  · intro m lam hlam
    have htail_m := htail m lam hlam
    simp_rw [hmean] at htail_m
    have hmono := taoG_mono_abs (n := m) (y := min c₁ c₂ * lam) (x := c₂ * lam) (by
      rw [abs_of_nonneg (mul_nonneg (lt_min hc₁ hc₂).le hlam),
        abs_of_nonneg (mul_nonneg hc₂.le hlam)]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) hlam)
    refine le_trans htail_m ?_
    have hC2_le : C₂ * (2 : ℝ) ≤ max C₁ (2 * C₂) := by linarith [le_max_right C₁ (2 * C₂)]
    have hC2_nn : 0 ≤ C₂ * (2 : ℝ) := by linarith [hC₂]
    -- `tao_lemma_2_2_tail` outputs `C₂ * ↑2 * taoG m (c₂ * lam)` or `C₂ * taoG m (c₂ * lam)`; handle directly:
    have hC2_1 : C₂ ≤ max C₁ (2 * C₂) := le_trans (by linarith [hC₂]) hC2_le
    exact mul_le_mul hC2_1 hmono (taoG_nonneg _ _) (le_trans hC₂.le hC2_1)

/-- For any function `g : ℕ → ℝ`, `geomPairExpect g` equals `∑' b : ℕ, pascalW b * g b`. -/
theorem geomPairExpect_eq_pascal_tsum (g : ℕ → ℝ) :
    geomPairExpect g = ∑' b : ℕ, pascalW b * g b := by
  unfold geomPairExpect
  let f : ℕ → ℝ := fun b => pascalW b * g b
  have h0 : f 0 = 0 := by simp [f]
  have h1 : f 1 = 0 := by simp [f]
  have hshift : (fun s : ℕ => ((s : ℝ) + 1) * (1 / 2 : ℝ) ^ (s + 2) * g (s + 2)) =
      fun s => f (s + 2) := by
    ext s
    have h2 : 2 ≤ s + 2 := by omega
    simp only [f, pascalW, h2, ↓reduceIte]
    have hsub : s + 2 - 1 = s + 1 := by omega
    rw [hsub, Nat.cast_add, Nat.cast_one]
  rw [hshift]
  by_cases hsum : Summable (fun s : ℕ => f (s + 2))
  · have hf_sum : HasSum f (∑' s : ℕ, f (s + 2)) := by
      rw [← hasSum_nat_add_iff' 2]
      have h01 : ∑ i ∈ Finset.range 2, f i = 0 := by simp [Finset.sum_range_succ, h0, h1]
      rw [h01, sub_zero]
      exact hsum.hasSum
    exact hf_sum.tsum_eq.symm
  · have hnf : ¬ Summable f := fun hf => hsum ((summable_nat_add_iff 2).mpr hf)
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hnf]

/-- Exact pre-stopping walk weight after `m` `Hold` steps without reaching height `R`. -/
def stopPre : ℕ → ℕ → (Fin 2 → ℤ) → ℝ
  | 0, R, v => if 1 ≤ R ∧ v = 0 then 1 else 0
  | m + 1, R, v => if v 0 < (R : ℤ) then
      ∑' u : Fin 2 → ℤ, (if 1 ≤ u 0 then stopPre m R (v - u) * holdPMF u else 0)
    else 0

theorem stopPre_nonneg (m R : ℕ) (v : Fin 2 → ℤ) : 0 ≤ stopPre m R v := by
  induction m generalizing v with
  | zero => unfold stopPre; split_ifs <;> norm_num
  | @succ m ih =>
    unfold stopPre
    split_ifs
    · exact tsum_nonneg fun u => by split_ifs; exact mul_nonneg (ih _) (holdPMF_nonneg u); exact le_rfl
    · exact le_rfl

theorem stopPre_support {m R : ℕ} {v : Fin 2 → ℤ} (h : stopPre m R v ≠ 0) :
    (m : ℤ) ≤ v 0 ∧ v 0 < (R : ℤ) ∧ 1 ≤ R := by
  induction m generalizing v with
  | zero =>
    unfold stopPre at h
    split_ifs at h with hr
    · rw [hr.2]; simp; omega
    · contradiction
  | @succ m ih =>
    unfold stopPre at h
    split_ifs at h with hvR
    · by_contra hnot
      have hz_fn : (fun u : Fin 2 → ℤ => if 1 ≤ u 0 then stopPre m R (v - u) * holdPMF u else 0) =
          fun _ => 0 := by
        ext u
        split_ifs with hu1
        · by_cases hs : stopPre m R (v - u) = 0
          · simp [hs]
          · obtain ⟨hm_le, _, hR1⟩ := ih hs
            exfalso; apply hnot
            refine ⟨by push_cast; simp at hm_le; omega, hvR, hR1⟩
        · rfl
      exact h (by rw [hz_fn, tsum_zero])
    · contradiction

theorem stopPre_eq_zero_of_le {m R : ℕ} (hRm : R ≤ m) (v : Fin 2 → ℤ) : stopPre m R v = 0 := by
  by_contra h
  obtain ⟨hm_le, hvR, _⟩ := stopPre_support h
  omega

theorem stopPre_le_pmfConv (m R : ℕ) (v : Fin 2 → ℤ) : stopPre m R v ≤ pmfConv holdPMF m v := by
  induction m generalizing v with
  | zero =>
    by_cases h1 : 1 ≤ R <;> by_cases hv : v = 0 <;> simp [stopPre, pmfConv, h1, hv]
  | @succ m ih =>
    unfold stopPre pmfConv
    split_ifs with hvR
    · have hsum_conv : Summable (fun u : Fin 2 → ℤ => holdPMF u * pmfConv holdPMF m (v - u)) :=
        Summable.of_nonneg_of_le
          (fun u => mul_nonneg (holdPMF_nonneg u) (pmfConv_nonneg holdPMF_nonneg _ _))
          (fun u => mul_le_of_le_one_right (holdPMF_nonneg u)
            (pmfConv_le_one holdPMF_isDiscretePMF _ _))
          holdPMF_isDiscretePMF.summable
      have hsum_pre : Summable (fun u : Fin 2 → ℤ =>
          if 1 ≤ u 0 then stopPre m R (v - u) * holdPMF u else 0) :=
        Summable.of_nonneg_of_le (fun u => by
          split_ifs
          · exact mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg u)
          · exact le_rfl)
          (fun u => by
            split_ifs
            · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (ih (v - u)) (holdPMF_nonneg u)
            · exact mul_nonneg (holdPMF_nonneg u) (pmfConv_nonneg holdPMF_nonneg _ _))
          hsum_conv
      exact hsum_pre.tsum_le_tsum (fun u => by
        split_ifs
        · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (ih (v - u)) (holdPMF_nonneg u)
        · exact mul_nonneg (holdPMF_nonneg u) (pmfConv_nonneg holdPMF_nonneg _ _)) hsum_conv
    · exact pmfConv_nonneg holdPMF_nonneg (m + 1) v

theorem stopPre_summable (m R : ℕ) : Summable (stopPre m R) :=
  Summable.of_nonneg_of_le (stopPre_nonneg m R) (stopPre_le_pmfConv m R)
    (pmfConv_isDiscretePMF holdPMF_isDiscretePMF m).summable

/-- Stopped `Hold` process `Stop_r` crossing vertical threshold `r` (`v 0 ≥ r`). -/
def stopAt : ℕ → (Fin 2 → ℤ) → ℝ
  | 0, v => if v = 0 then 1 else 0
  | r + 1, v => if (r + 1 : ℤ) ≤ v 0 then
      ∑ m ∈ Finset.range (r + 1), ∑' w : Fin 2 → ℤ, stopPre m (r + 1) w * holdPMF (v - w)
    else 0

theorem stopAt_nonneg (r : ℕ) (v : Fin 2 → ℤ) : 0 ≤ stopAt r v := by
  induction r with
  | zero => simp only [stopAt]; split_ifs <;> norm_num
  | succ r _ =>
    simp only [stopAt]; split_ifs
    · exact Finset.sum_nonneg fun m _ => tsum_nonneg fun w => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)
    · exact le_rfl

theorem stopAt_support_ge {r : ℕ} {v : Fin 2 → ℤ} (h : stopAt r v ≠ 0) : (r : ℤ) ≤ v 0 := by
  induction r with
  | zero =>
    simp only [stopAt] at h
    split_ifs at h with hv
    · rw [hv]; simp
    · contradiction
  | succ r _ =>
    simp only [stopAt] at h
    split_ifs at h with hv
    · exact_mod_cast hv
    · contradiction

/-- Bijection `(w, u) ↦ (w + u, w)` on `ℤ² × ℤ²`. -/
private def convSwapEquiv : (Fin 2 → ℤ) × (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) × (Fin 2 → ℤ) where
  toFun p := (p.1 + p.2, p.1)
  invFun q := (q.2, q.1 - q.2)
  left_inv p := by ext i <;> simp
  right_inv q := by ext i <;> simp

private theorem summable_conv_swap2 (a b : (Fin 2 → ℤ) → ℝ)
    (hF : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) => a p.1 * b p.2)) :
    Summable (fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) => a q.2 * b (q.1 - q.2)) := by
  have hc : Summable ((fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) => a q.2 * b (q.1 - q.2)) ∘ ⇑convSwapEquiv) :=
    hF.congr fun p => by dsimp [convSwapEquiv]; simp only [add_sub_cancel_left]
  exact (convSwapEquiv.summable_iff).mp hc

theorem summable_conv_swap3 (a b w : (Fin 2 → ℤ) → ℝ)
    (hF : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) => a p.1 * b p.2 * w (p.1 + p.2))) :
    Summable (fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) => w q.1 * (a q.2 * b (q.1 - q.2))) := by
  have hc : Summable ((fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) => w q.1 * (a q.2 * b (q.1 - q.2))) ∘ ⇑convSwapEquiv) :=
    hF.congr fun p => by dsimp [convSwapEquiv]; simp only [add_sub_cancel_left]; ring
  exact (convSwapEquiv.summable_iff).mp hc

theorem tsum_conv_swap3 (a b w : (Fin 2 → ℤ) → ℝ) :
    (∑' q : (Fin 2 → ℤ) × (Fin 2 → ℤ), w q.1 * (a q.2 * b (q.1 - q.2))) =
      ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), a p.1 * b p.2 * w (p.1 + p.2) := by
  rw [← convSwapEquiv.tsum_eq]
  exact tsum_congr fun p => by dsimp [convSwapEquiv]; simp only [add_sub_cancel_left]; ring

private theorem conv_flip_tsum (a b : (Fin 2 → ℤ) → ℝ) (v : Fin 2 → ℤ) :
    (∑' w : Fin 2 → ℤ, a w * b (v - w)) = ∑' u : Fin 2 → ℤ, a (v - u) * b u := by
  let f_inv : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
    { toFun := fun w => v - w
      invFun := fun u => v - u
      left_inv := fun w => by simp
      right_inv := fun u => by simp }
  exact (tsum_congr fun w => by simp [f_inv, sub_sub_cancel]).symm.trans
    (f_inv.tsum_eq fun u => a (v - u) * b u)

theorem stopPre_succ_add_exitT (m R : ℕ) (v : Fin 2 → ℤ) :
    stopPre (m + 1) R v + (if (R : ℤ) ≤ v 0 then ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) else 0) =
      ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) := by
  have honly1 : (∑' u : Fin 2 → ℤ, stopPre m R (v - u) * holdPMF u) =
      ∑' u : Fin 2 → ℤ, (if 1 ≤ u 0 then stopPre m R (v - u) * holdPMF u else 0) := by
    refine tsum_congr fun u => ?_
    by_cases hu1 : 1 ≤ u 0
    · simp [hu1]
    · by_cases hz : holdPMF u = 0
      · simp [hu1, hz]
      · exact absurd (holdPMF_support hz).1 hu1
  rw [stopPre]
  by_cases hvR : v 0 < (R : ℤ)
  · have hvR' : ¬ (R : ℤ) ≤ v 0 := by omega
    rw [if_pos hvR, if_neg hvR', add_zero, ← honly1, ← conv_flip_tsum]
  · have hvR' : (R : ℤ) ≤ v 0 := by omega
    rw [if_neg hvR, if_pos hvR', zero_add]

/-- Generic nonnegative weighted convolution swap. -/
private theorem tsum_conv_swap_nonneg (a b : (Fin 2 → ℤ) → ℝ)
    (ha0 : ∀ w, 0 ≤ a w) (hb0 : ∀ u, 0 ≤ b u)
    (ha : Summable a) (hb : Summable b) (hb_bd : ∀ u, b u ≤ 1) :
    (∑' v : Fin 2 → ℤ, ∑' w : Fin 2 → ℤ, a w * b (v - w)) = (∑' w, a w) * (∑' u, b u) := by
  have hprod : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) => a p.1 * b p.2) :=
    (summable_prod_of_nonneg fun p => mul_nonneg (ha0 p.1) (hb0 p.2)).mpr
      ⟨fun w => hb.mul_left (a w), by
        simp_rw [tsum_mul_left]
        exact ha.mul_right _⟩
  have hsum_vw : Summable (fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) => a q.2 * b (q.1 - q.2)) :=
    summable_conv_swap2 a b hprod
  have htsum_eq : ∑' q : (Fin 2 → ℤ) × (Fin 2 → ℤ), a q.2 * b (q.1 - q.2) =
      (∑' w, a w) * (∑' u, b u) := by
    calc
      ∑' q : (Fin 2 → ℤ) × (Fin 2 → ℤ), a q.2 * b (q.1 - q.2)
        = ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), a p.1 * b p.2 := by
          rw [← convSwapEquiv.tsum_eq]
          refine tsum_congr fun p => ?_
          dsimp [convSwapEquiv]; simp [add_sub_cancel_left]
      _ = ∑' w : Fin 2 → ℤ, ∑' u : Fin 2 → ℤ, a w * b u := hprod.tsum_prod' fun w => hb.mul_left (a w)
      _ = ∑' w : Fin 2 → ℤ, a w * (∑' u : Fin 2 → ℤ, b u) := by simp_rw [tsum_mul_left]
      _ = (∑' w, a w) * (∑' u, b u) := tsum_mul_right
  have hrow_v : ∀ v : Fin 2 → ℤ, Summable (fun w : Fin 2 → ℤ => a w * b (v - w)) := fun v =>
    Summable.of_nonneg_of_le (fun w => mul_nonneg (ha0 w) (hb0 _))
      (fun w => mul_le_of_le_one_right (ha0 w) (hb_bd _)) ha
  rw [← htsum_eq, hsum_vw.tsum_prod' hrow_v]

theorem stopAt_isDiscretePMF (r : ℕ) : IsDiscretePMF 2 (stopAt r) := by
  refine ⟨stopAt_nonneg r, ?_⟩
  cases r with
  | zero =>
    convert (hasSum_ite_eq (0 : Fin 2 → ℤ) (1 : ℝ)).tsum_eq using 1
    refine tsum_congr fun v => by simp [stopAt, eq_comm]
  | succ r =>
    set R : ℕ := r + 1
    let exitT : ℕ → (Fin 2 → ℤ) → ℝ := fun m v =>
      if (R : ℤ) ≤ v 0 then ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) else 0
    have hexit_nn : ∀ m v, 0 ≤ exitT m v := fun m v => by
      dsimp [exitT]; split_ifs
      · exact tsum_nonneg fun w => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)
      · exact le_rfl
    have hhold_le1 : ∀ u, holdPMF u ≤ 1 := fun u =>
      (holdPMF_isDiscretePMF.summable.le_tsum u fun _ _ => holdPMF_nonneg _).trans_eq
        holdPMF_isDiscretePMF.tsum_eq_one
    have hconv_eq : ∀ m : ℕ,
        (∑' v : Fin 2 → ℤ, ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w)) =
          ∑' w : Fin 2 → ℤ, stopPre m R w := fun m => by
      have hs := tsum_conv_swap_nonneg (stopPre m R) holdPMF
        (stopPre_nonneg m R) holdPMF_nonneg (stopPre_summable m R) holdPMF_isDiscretePMF.summable
        hhold_le1
      simpa [holdPMF_isDiscretePMF.tsum_eq_one] using hs
    have hsplit_v : ∀ m v,
        stopPre (m + 1) R v + exitT m v =
          ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) := fun m v =>
      stopPre_succ_add_exitT m R v
    have hsrhs : ∀ m : ℕ,
        Summable (fun v : Fin 2 → ℤ => ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w)) := fun m => by
      have hprod : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) => stopPre m R p.1 * holdPMF p.2) :=
        (summable_prod_of_nonneg fun p => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)).mpr
          ⟨fun w => holdPMF_isDiscretePMF.summable.mul_left (stopPre m R w),
            by simp_rw [tsum_mul_left]; exact (stopPre_summable m R).mul_right _⟩
      have hvw : Summable (fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) => stopPre m R q.2 * holdPMF (q.1 - q.2)) :=
        summable_conv_swap2 (stopPre m R) holdPMF hprod
      exact ((summable_prod_of_nonneg fun q => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)).mp hvw).2
    have hs_exit : ∀ m : ℕ, Summable (exitT m) := fun m =>
      Summable.of_nonneg_of_le (hexit_nn m) (fun v => by
        rw [← hsplit_v m v]; linarith only [stopPre_nonneg (m + 1) R v]) (hsrhs m)
    have hstep_sum : ∀ m : ℕ,
        (∑' v : Fin 2 → ℤ, stopPre (m + 1) R v) + (∑' v : Fin 2 → ℤ, exitT m v) =
          ∑' w : Fin 2 → ℤ, stopPre m R w := fun m => by
      rw [← (stopPre_summable (m + 1) R).tsum_add (hs_exit m)]
      simp_rw [hsplit_v m]
      exact hconv_eq m
    have htele : ∀ M : ℕ,
        (∑' v : Fin 2 → ℤ, stopPre M R v) + ∑ m ∈ Finset.range M, (∑' v : Fin 2 → ℤ, exitT m v) =
          ∑' v : Fin 2 → ℤ, stopPre 0 R v := fun M => by
      induction M with
      | zero => simp
      | @succ M ih =>
        rw [Finset.sum_range_succ]
        linarith only [ih, hstep_sum M]
    have h0 : ∑' v : Fin 2 → ℤ, stopPre 0 R v = 1 := by
      have hfn : stopPre 0 R = fun v => if v = 0 then (1 : ℝ) else 0 := by
        ext v; unfold stopPre; simp [R]
      rw [hfn]
      exact (hasSum_ite_eq (0 : Fin 2 → ℤ) (1 : ℝ)).tsum_eq
    have hR0 : ∑' v : Fin 2 → ℤ, stopPre R R v = 0 := by
      have hz : stopPre R R = fun _ => 0 := funext fun v => stopPre_eq_zero_of_le (le_refl R) v
      rw [hz, tsum_zero]
    have htot := htele R
    rw [h0, hR0, zero_add] at htot
    have hstop_eq : stopAt (r + 1) = fun v => ∑ m ∈ Finset.range R, exitT m v := by
      ext v; unfold stopAt; dsimp [exitT, R]; split_ifs <;> simp
    rw [hstop_eq, tsum_finset_sum' (Finset.range R) fun m _ => hs_exit m]
    exact htot

/-- Exact memoryless first-coordinate marginal of `holdPMF`:
    for `g ≥ 1`, `∑' u with g + K ≤ u 0, holdPMF u = (3/4)^K * ∑' u with g ≤ u 0, holdPMF u`. -/
private theorem holdPMF_tail_first_shift (g K : ℕ) (hg : 1 ≤ g) :
    (∑' u : Fin 2 → ℤ, if (g + K : ℤ) ≤ u 0 then holdPMF u else 0) =
      (3 / 4 : ℝ) ^ K * (∑' u : Fin 2 → ℤ, if (g : ℤ) ≤ u 0 then holdPMF u else 0) := by
  have hcol : ∀ k : ℕ, (∑' S : ℕ, holdPMF ![((k : ℤ) + 1), ((S : ℤ) + 3)]) =
      (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k := fun k => by
    have hfn : (fun S : ℕ => holdPMF ![((k : ℤ) + 1), ((S : ℤ) + 3)]) =
        fun S => ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k) * pascalPrimeConv k S := by
      ext S; unfold holdPMF; simp
    rw [hfn, tsum_mul_left, (hasSum_pascalPrimeConv k).tsum_eq, mul_one]
  have hslice : ∀ T : ℕ, 1 ≤ T →
      (∑' u : Fin 2 → ℤ, if (T : ℤ) ≤ u 0 then holdPMF u else 0) = (3 / 4 : ℝ) ^ (T - 1) := by
    intro T hT
    rw [tsum_hold_subtype fun v hv => by split_ifs; unfold holdPMF; simp [hv]; rfl]
    have hrow_sum : ∀ k : ℕ,
        Summable (fun S : ℕ => if (T : ℤ) ≤ ((k : ℤ) + 1) then holdPMF ![((k : ℤ) + 1), ((S : ℤ) + 3)] else 0) :=
      fun k => by
        by_cases hk : (T : ℤ) ≤ (k : ℤ) + 1
        · simp [hk]
          exact ((hasSum_pascalPrimeConv k).mul_left ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k)).summable.congr
            fun S => by unfold holdPMF; simp
        · simp [hk, summable_zero]
    have hcol_T : ∀ k : ℕ,
        (∑' S : ℕ, if (T : ℤ) ≤ ((k : ℤ) + 1) then holdPMF ![((k : ℤ) + 1), ((S : ℤ) + 3)] else 0) =
          if T - 1 ≤ k then (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k else 0 := fun k => by
      split_ifs with h1 h2
      · simpa [h1] using hcol k
      · exfalso; omega
      · exfalso; omega
      · simp
    have htot_sum : Summable (fun k : ℕ => if T - 1 ≤ k then (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k else 0) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
        (fun k => by split_ifs; exact le_rfl; positivity)
        ((hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
          (by norm_num : (3 / 4 : ℝ) < 1)).mul_left (1 / 4 : ℝ)).summable
    have hprod : Summable (fun p : ℕ × ℕ =>
        if (T : ℤ) ≤ ((p.1 : ℤ) + 1) then holdPMF ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] else 0) :=
      (summable_prod_of_nonneg fun p => by split_ifs; exact holdPMF_nonneg _; exact le_rfl).mpr
        ⟨hrow_sum, by simpa [hcol_T] using htot_sum⟩
    have hswap_eq := hprod.tsum_prod' hrow_sum
    have hswap_fn : (∑' p : ℕ × ℕ, if (T : ℤ) ≤ ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] 0 then holdPMF ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] else 0) =
        ∑' p : ℕ × ℕ, if (T : ℤ) ≤ ((p.1 : ℤ) + 1) then holdPMF ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] else 0 := rfl
    rw [hswap_fn, hswap_eq]
    simp_rw [hcol_T]
    have hshift : (∑' k : ℕ, if T - 1 ≤ k then (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k else 0) =
        ∑' d : ℕ, (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (d + (T - 1)) := by
      let e : ℕ ≃ {k : ℕ // T - 1 ≤ k} :=
        { toFun := fun d => ⟨d + (T - 1), by omega⟩
          invFun := fun k => k.1 - (T - 1)
          left_inv := fun d => by simp
          right_inv := fun k => Subtype.ext (by have := k.2; simp; omega) }
      have h1 : (∑' k : ℕ, if T - 1 ≤ k then (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k else 0) =
          ∑' x : {k : ℕ // T - 1 ≤ k}, (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ x.1 :=
        (tsum_congr fun k => by
          dsimp [Set.indicator]; split_ifs <;> rfl).trans
          (tsum_subtype {k : ℕ | T - 1 ≤ k} (fun k => (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k)).symm
      rw [h1, ← e.tsum_eq]
      rfl
    rw [hshift]
    have hgeom := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)).mul_left ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (T - 1))
    convert hgeom.tsum_eq using 1
    · refine tsum_congr fun d => ?_; rw [pow_add]; ring
    · ring
  have h1 := hslice (g + K) (by omega)
  have h2 := hslice g hg
  have hcon1 : ∀ u : Fin 2 → ℤ, ((g + K : ℕ) : ℤ) ≤ u 0 ↔ (g : ℤ) + (K : ℤ) ≤ u 0 := fun u => by
    push_cast; rfl
  simp_rw [hcon1] at h1
  rw [h1, h2, show g + K - 1 = K + (g - 1) by omega, pow_add]

/-- Weighted convolution swap for arbitrary nonnegative functions on `ℤ²`. -/
private theorem tsum_conv_swap_weight (a b wfn : (Fin 2 → ℤ) → ℝ)
    (ha0 : ∀ w, 0 ≤ a w) (hb0 : ∀ u, 0 ≤ b u) (hw0 : ∀ v, 0 ≤ wfn v)
    (hprod : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) => a p.1 * b p.2 * wfn (p.1 + p.2))) :
    (∑' v : Fin 2 → ℤ, wfn v * ∑' w : Fin 2 → ℤ, a w * b (v - w)) =
      ∑' w : Fin 2 → ℤ, a w * ∑' u : Fin 2 → ℤ, b u * wfn (w + u) := by
  have hsum_vw : Summable (fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
      wfn q.1 * (a q.2 * b (q.1 - q.2))) :=
    summable_conv_swap3 a b wfn hprod
  have hrow_v : ∀ v : Fin 2 → ℤ, Summable (fun w : Fin 2 → ℤ => wfn v * (a w * b (v - w))) :=
    ((summable_prod_of_nonneg fun q => mul_nonneg (hw0 q.1) (mul_nonneg (ha0 q.2) (hb0 _))).mp hsum_vw).1
  have hprod' : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) => a p.1 * (b p.2 * wfn (p.1 + p.2))) :=
    hprod.congr fun p => mul_assoc _ _ _
  have hrow_w : ∀ w : Fin 2 → ℤ, Summable (fun u : Fin 2 → ℤ => a w * (b u * wfn (w + u))) :=
    ((summable_prod_of_nonneg fun p => mul_nonneg (ha0 p.1) (mul_nonneg (hb0 p.2) (hw0 _))).mp hprod').1
  have hLHS : (∑' v : Fin 2 → ℤ, wfn v * ∑' w : Fin 2 → ℤ, a w * b (v - w)) =
      ∑' q : (Fin 2 → ℤ) × (Fin 2 → ℤ), wfn q.1 * (a q.2 * b (q.1 - q.2)) := by
    simp_rw [← tsum_mul_left]
    exact (hsum_vw.tsum_prod' hrow_v).symm
  have hRHS : (∑' w : Fin 2 → ℤ, a w * ∑' u : Fin 2 → ℤ, b u * wfn (w + u)) =
      ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), a p.1 * b p.2 * wfn (p.1 + p.2) := by
    simp_rw [← tsum_mul_left]
    calc
      ∑' w : Fin 2 → ℤ, ∑' u : Fin 2 → ℤ, a w * (b u * wfn (w + u))
        = ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), a p.1 * (b p.2 * wfn (p.1 + p.2)) :=
          (hprod'.tsum_prod' hrow_w).symm
      _ = ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), a p.1 * b p.2 * wfn (p.1 + p.2) :=
          tsum_congr fun p => (mul_assoc _ _ _).symm
  rw [hLHS, hRHS, ← convSwapEquiv.tsum_eq]
  refine tsum_congr fun p => ?_
  dsimp [convSwapEquiv]; simp [add_sub_cancel_left]; ring

/-- Closed-form geometric overshoot tail bound: `P_{stopAt r}(v 0 ≥ r + K) ≤ (3 / 4) ^ K`. -/
theorem stopAt_overshoot_tail (r K : ℕ) :
    (∑' v : Fin 2 → ℤ, if (r + K : ℤ) ≤ v 0 then stopAt r v else 0) ≤ (3 / 4 : ℝ) ^ K := by
  induction r with
  | zero =>
    cases K with
    | zero =>
      simp only [Nat.cast_zero, add_zero, pow_zero]
      have hle : ∀ v : Fin 2 → ℤ, (if (0 : ℤ) ≤ v 0 then stopAt 0 v else 0) ≤ stopAt 0 v := fun v => by
        split_ifs; exact le_rfl; exact stopAt_nonneg 0 v
      have hs : Summable (fun v => if (0 : ℤ) ≤ v 0 then stopAt 0 v else 0) :=
        Summable.of_nonneg_of_le (fun v => by split_ifs; exact stopAt_nonneg 0 v; exact le_rfl)
          hle (stopAt_isDiscretePMF 0).summable
      exact (hs.tsum_le_tsum hle (stopAt_isDiscretePMF 0).summable).trans_eq (stopAt_isDiscretePMF 0).tsum_eq_one
    | succ K =>
      have hz : (fun v : Fin 2 → ℤ => if ((0 : ℕ) + (K + 1 : ℕ) : ℤ) ≤ v 0 then stopAt 0 v else 0) =
          fun _ => 0 := by
        ext v; split_ifs with h
        · by_cases hv : v = 0
          · subst hv; simp at h; omega
          · simp [stopAt, hv]
        · rfl
      rw [hz, tsum_zero]
      positivity
  | succ r _ =>
    set R : ℕ := r + 1
    let exitT : ℕ → (Fin 2 → ℤ) → ℝ := fun m v =>
      if (R : ℤ) ≤ v 0 then ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) else 0
    have hstep : ∀ (T : ℕ) (_hRT : R ≤ T) (m : ℕ),
        (∑' v : Fin 2 → ℤ, (if (T : ℤ) ≤ v 0 then (1 : ℝ) else 0) * ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w)) =
          ∑' w : Fin 2 → ℤ, stopPre m R w *
            ∑' u : Fin 2 → ℤ, (if (T : ℤ) ≤ (w + u) 0 then holdPMF u else 0) := by
      intro T _ m
      have hprod : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
          stopPre m R p.1 * holdPMF p.2 * (if (T : ℤ) ≤ (p.1 + p.2) 0 then (1 : ℝ) else 0)) := by
        have hbase : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) => stopPre m R p.1 * holdPMF p.2) :=
          (summable_prod_of_nonneg fun p => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)).mpr
            ⟨fun w => holdPMF_isDiscretePMF.summable.mul_left (stopPre m R w),
              by simp_rw [tsum_mul_left]; exact (stopPre_summable m R).mul_right _⟩
        refine Summable.of_nonneg_of_le (fun p => by
          split_ifs
          · exact mul_nonneg (mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)) zero_le_one
          · exact mul_nonneg (mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)) le_rfl)
          (fun p => by
            split_ifs
            · rw [mul_one]
            · rw [mul_zero]; exact mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _))
          hbase
      have hsw := tsum_conv_swap_weight (stopPre m R) holdPMF (fun v => if (T : ℤ) ≤ v 0 then 1 else 0)
        (stopPre_nonneg m R) holdPMF_nonneg (fun v => by split_ifs <;> norm_num) hprod
      simpa [mul_ite, mul_one, mul_zero] using hsw
    have hexit_rel : ∀ m : ℕ,
        (∑' v : Fin 2 → ℤ, if (R + K : ℤ) ≤ v 0 then exitT m v else 0) =
          (3 / 4 : ℝ) ^ K * ∑' v : Fin 2 → ℤ, exitT m v := fun m => by
      have hLHS_eq : (fun v : Fin 2 → ℤ => if (R + K : ℤ) ≤ v 0 then exitT m v else 0) =
          fun v => (if ((R + K : ℕ) : ℤ) ≤ v 0 then (1 : ℝ) else 0) *
            ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) := by
        ext v; dsimp [exitT]
        by_cases h1 : (R + K : ℤ) ≤ v 0
        · have h2 : (R : ℤ) ≤ v 0 := by omega
          have h1' : ((R + K : ℕ) : ℤ) ≤ v 0 := by exact_mod_cast h1
          simp [h1, h2, h1']
        · have h1' : ¬ ((R + K : ℕ) : ℤ) ≤ v 0 := by exact_mod_cast h1
          simp [h1, h1']
      have hRHS_eq : exitT m = fun v => (if (R : ℤ) ≤ v 0 then (1 : ℝ) else 0) *
          ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) := by
        ext v; dsimp [exitT]; split_ifs <;> simp
      rw [hLHS_eq, hstep (R + K) (by omega) m, hRHS_eq, hstep R le_rfl m, ← tsum_mul_left]
      refine tsum_congr fun w => ?_
      by_cases hw : stopPre m R w = 0
      · simp [hw]
      · obtain ⟨_, hwR, _⟩ := stopPre_support hw
        set g : ℕ := (R - w 0).toNat
        have hg1 : 1 ≤ g := by dsimp [g]; omega
        have hcond1 : ∀ u : Fin 2 → ℤ, ((R + K : ℕ) : ℤ) ≤ (w + u) 0 ↔ (g + K : ℤ) ≤ u 0 := fun u => by
          simp [g]; omega
        have hcond2 : ∀ u : Fin 2 → ℤ, (R : ℤ) ≤ (w + u) 0 ↔ (g : ℤ) ≤ u 0 := fun u => by
          simp [g]; omega
        simp_rw [hcond1, hcond2]
        rw [holdPMF_tail_first_shift g K hg1]
        ring
    have hexit_sum : ∀ m : ℕ, Summable (exitT m) := fun m => by
      have hprod : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) => stopPre m R p.1 * holdPMF p.2) :=
        (summable_prod_of_nonneg fun p => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)).mpr
          ⟨fun w => holdPMF_isDiscretePMF.summable.mul_left (stopPre m R w),
            by simp_rw [tsum_mul_left]; exact (stopPre_summable m R).mul_right _⟩
      have hvw : Summable (fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) => stopPre m R q.2 * holdPMF (q.1 - q.2)) :=
        summable_conv_swap2 (stopPre m R) holdPMF hprod
      have hsrhs := ((summable_prod_of_nonneg fun q => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)).mp hvw).2
      exact Summable.of_nonneg_of_le (fun v => by
        dsimp [exitT]; split_ifs
        · exact tsum_nonneg fun w => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)
        · exact le_rfl)
        (fun v => by
          dsimp [exitT]; split_ifs
          · exact le_rfl
          · exact tsum_nonneg fun w => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _))
        hsrhs
    have hexit_K_sum : ∀ m : ℕ, Summable (fun v : Fin 2 → ℤ => if (R + K : ℤ) ≤ v 0 then exitT m v else 0) := fun m =>
      Summable.of_nonneg_of_le (fun v => by
        split_ifs
        · dsimp [exitT]; split_ifs
          · exact tsum_nonneg fun w => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)
          · exact le_rfl
        · exact le_rfl)
        (fun v => by
          split_ifs
          · exact le_rfl
          · dsimp [exitT]; split_ifs
            · exact tsum_nonneg fun w => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)
            · exact le_rfl) (hexit_sum m)
    have hstop_eq : stopAt (r + 1) = fun v => ∑ m ∈ Finset.range R, exitT m v := by
      ext v; unfold stopAt; dsimp [exitT, R]; split_ifs <;> simp
    have hstopK_eq : (fun v : Fin 2 → ℤ => if ((r + 1 : ℕ) + K : ℤ) ≤ v 0 then stopAt (r + 1) v else 0) =
        fun v => ∑ m ∈ Finset.range R, (if (R + K : ℤ) ≤ v 0 then exitT m v else 0) := by
      ext v; rw [hstop_eq]; split_ifs <;> simp
    rw [hstopK_eq, tsum_finset_sum' (Finset.range R) fun m _ => hexit_K_sum m]
    simp_rw [hexit_rel]
    rw [← Finset.mul_sum, ← tsum_finset_sum' (Finset.range R) fun m _ => hexit_sum m,
      ← hstop_eq, (stopAt_isDiscretePMF (r + 1)).tsum_eq_one, mul_one]

/-- Quadratic centered MGF bound for `holdPMF` along `u 1 - 4 * u 0`. -/
theorem holdPMF_drift_mgf_bound :
    ∃ c_mgf C_mgf : ℝ, 0 < c_mgf ∧ 0 < C_mgf ∧
      ∀ t : ℝ, |t| ≤ c_mgf →
        Summable (fun u : Fin 2 → ℤ => holdPMF u * Real.exp (t * ((u 1 : ℝ) - 4 * (u 0 : ℝ)))) ∧
        (∑' u : Fin 2 → ℤ, holdPMF u * Real.exp (t * ((u 1 : ℝ) - 4 * (u 0 : ℝ)))) ≤ Real.exp (C_mgf * t ^ 2) := by
  obtain ⟨C_q, hCq_pos, hquad⟩ := centered_mgf_quad_bound holdPMF_isDiscretePMF holdPMF_hasExpTail
  set c₀ : ℝ := Real.log (25 / 24) / 2
  have hc₀_pos : 0 < c₀ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  set c_mgf : ℝ := c₀ / 40
  set C_mgf : ℝ := 25 * C_q
  refine ⟨c_mgf, C_mgf, div_pos hc₀_pos (by norm_num), mul_pos (by norm_num) hCq_pos, fun t ht => ?_⟩
  let lam : Fin 2 → ℝ := ![-(4 * t), t]
  have hnorm_sq : vecL2Norm lam ^ 2 = 17 * t ^ 2 := by
    rw [vecL2Norm_sq, Fin.sum_univ_two]
    dsimp [lam]; ring
  have hnorm_le : vecL2Norm lam ≤ 5 * |t| := by
    have h1 : vecL2Norm lam ^ 2 ≤ (5 * |t|) ^ 2 := by
      rw [hnorm_sq, mul_pow, sq_abs]; nlinarith [sq_nonneg t]
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (vecL2Norm_nonneg _), Real.sqrt_sq (by positivity)] at h2
    exact h2
  have hlam_bd : vecL2Norm lam ≤ c₀ / (4 * (max (2 : ℕ) 1 : ℝ)) := by
    have hm : (4 * (max (2 : ℕ) 1 : ℝ)) = 8 := by norm_num
    rw [hm]
    calc
      vecL2Norm lam ≤ 5 * |t| := hnorm_le
      _ ≤ 5 * c_mgf := by nlinarith
      _ = c₀ / 8 := by dsimp [c_mgf]; ring
  have hsum := tilted_term_summable holdPMF_isDiscretePMF holdPMF_hasExpTail hlam_bd
  have hdot_eq : ∀ u : Fin 2 → ℤ, vecDot lam (fun i => (u i : ℝ)) = t * ((u 1 : ℝ) - 4 * (u 0 : ℝ)) := fun u => by
    unfold vecDot
    rw [Fin.sum_univ_two]
    dsimp [lam]; ring
  have hdot_mean : vecDot lam (pmfMean holdPMF) = 0 := by
    unfold vecDot
    rw [Fin.sum_univ_two]
    dsimp [lam]
    rw [holdPMF_mean_zero, holdPMF_mean_one]
    ring
  have hq := hquad lam hlam_bd
  rw [hdot_mean, neg_zero, Real.exp_zero, one_mul] at hq
  refine ⟨hsum.congr (fun u => by rw [hdot_eq]), ?_⟩
  have hmgf_eq : (∑' u : Fin 2 → ℤ, holdPMF u * Real.exp (t * ((u 1 : ℝ) - 4 * (u 0 : ℝ)))) =
      realMGF holdPMF lam := by
    unfold realMGF
    refine tsum_congr fun u => by rw [hdot_eq]
  rw [hmgf_eq]
  calc
    realMGF holdPMF lam ≤ 1 + C_q * vecL2Norm lam ^ 2 := hq
    _ ≤ 1 + C_q * (25 * t ^ 2) := by
      have hsq : vecL2Norm lam ^ 2 ≤ 25 * t ^ 2 := by rw [hnorm_sq]; nlinarith [sq_nonneg t]
      nlinarith [hCq_pos]
    _ = 1 + C_mgf * t ^ 2 := by dsimp [C_mgf]; ring
    _ ≤ Real.exp (C_mgf * t ^ 2) := by linarith [Real.add_one_le_exp (C_mgf * t ^ 2)]

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7HoldPMF.lean | Approved | 2026-12-07 -/
