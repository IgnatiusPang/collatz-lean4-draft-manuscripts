/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseCharCore
import CollatzAnalytic.SyracuseValuationCylinders
import CollatzAnalytic.SyracuseGeomExpectation
import CollatzAnalytic.Section7TriangleGeometry
import CollatzAnalytic.Section6ZModFourier
import CollatzAnalytic.Section6PrefixInjectivity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# `CollatzAnalytic.Section6ParsevalSplit`
-/

namespace CollatzAnalytic

noncomputable section

/-- Complex `geomTupleExpect` splits over tuple concatenation for bounded functions. -/
theorem geomTupleExpect_append_mul (m₁ m₂ : ℕ)
    (G₁ : List ℕ → ℂ) (G₂ : List ℕ → List ℕ → ℂ) :
    geomTupleExpect (m₁ + m₂) (fun l => G₁ (l.take m₁) * G₂ (l.take m₁) (l.drop m₁)) =
      geomTupleExpect m₁ (fun l₁ => G₁ l₁ * geomTupleExpect m₂ (fun l₂ => G₂ l₁ l₂)) := by
  induction m₁ generalizing G₁ G₂ with
  | zero =>
    simp only [zero_add, List.take_zero, List.drop_zero, geomTupleExpect]
    exact geomTupleExpect_mul_left m₂ (G₁ []) (fun l₂ => G₂ [] l₂)
  | succ m₁ ih =>
    rw [Nat.succ_add]
    simp only [geomTupleExpect, geomExpect]
    congr 1; funext k
    congr 1
    exact ih (fun l₁ => G₁ ((k + 1) :: l₁)) (fun l₁ l₂ => G₂ ((k + 1) :: l₁) l₂)

/-- `zmodFT` of a `Geom(1/2)^m` pushforward distribution equals the corresponding complex `geomTupleExpect`. -/
private theorem zmodFT_geomRealPushforward (M m : ℕ) [NeZero M]
    (φ : List ℕ → ℝ) (hφ : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → 0 ≤ φ l ∧ φ l ≤ 1)
    (ψ : List ℕ → ZMod M) (ξ : ZMod M) :
    zmodFT M (fun w => geomRealTupleExpect m (fun l => if ψ l = w then φ l else 0)) ξ =
      geomTupleExpect m (fun l => (φ l : ℂ) * stdChar M (ξ * ψ l)) := by
  let G : List ℕ → ℂ := fun l => (φ l : ℂ) * stdChar M (ξ * ψ l)
  have hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → ‖G l‖ ≤ 1 := by
    intro l hl hm
    dsimp [G]
    rw [norm_mul, Complex.norm_real, norm_stdChar, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (hφ l hl hm).1]
    exact (hφ l hl hm).2
  rw [geomTupleExpect_eq_re_im m 1 (by norm_num) G hG]
  have hre :
      (zmodFT M (fun w => geomRealTupleExpect m (fun l => if ψ l = w then φ l else 0)) ξ).re =
        geomRealTupleExpect m (fun l => (G l).re + 1) - 1 := by
    unfold zmodFT
    rw [Complex.re_sum]
    have hpt : ∀ w : ZMod M,
        ((geomRealTupleExpect m (fun l => if ψ l = w then φ l else 0) : ℂ) * stdChar M (ξ * w)).re =
          geomRealTupleExpect m (fun l => if ψ l = w then φ l * (1 + (stdChar M (ξ * w)).re) else 0) -
            geomRealTupleExpect m (fun l => if ψ l = w then φ l else 0) := by
      intro w
      rw [Complex.re_ofReal_mul]
      rw [show (fun l => if ψ l = w then φ l * (1 + (stdChar M (ξ * w)).re) else 0) =
          fun l => (1 + (stdChar M (ξ * w)).re) * (if ψ l = w then φ l else 0) by
        funext l; split_ifs <;> ring]
      rw [geomRealTupleExpect_mul_left]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib]
    have hsum1 :
        ∑ w : ZMod M, geomRealTupleExpect m (fun l => if ψ l = w then φ l * (1 + (stdChar M (ξ * w)).re) else 0) =
          geomRealTupleExpect m (fun l => φ l * (1 + (stdChar M (ξ * ψ l)).re)) := by
      rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ m 2 (by norm_num)
        (fun w l => if ψ l = w then φ l * (1 + (stdChar M (ξ * w)).re) else 0)
        (fun w _ l hl hm => by
          by_cases hw : ψ l = w
          · simp only [hw, ↓reduceIte]
            have habs := le_trans (Complex.abs_re_le_norm _) (norm_stdChar M (ξ * w)).le
            rw [abs_le] at habs
            exact ⟨mul_nonneg (hφ l hl hm).1 (by linarith),
              calc φ l * (1 + (stdChar M (ξ * w)).re) ≤ 1 * 2 :=
                mul_le_mul (hφ l hl hm).2 (by linarith) (by linarith) (by norm_num)
              _ = 2 := one_mul 2⟩
          · simp [hw])]
      congr 1; funext l
      have heq : (∑ w : ZMod M, if ψ l = w then φ l * (1 + (stdChar M (ξ * w)).re) else 0) =
          ∑ w : ZMod M, if w = ψ l then φ l * (1 + (stdChar M (ξ * ψ l)).re) else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : ψ l = w
        · subst hw; simp
        · have hw' : w ≠ ψ l := fun h => hw h.symm
          simp [hw, hw']
      rw [heq, Finset.sum_ite_eq' Finset.univ (ψ l)]
      simp
    have hsum2 :
        ∑ w : ZMod M, geomRealTupleExpect m (fun l => if ψ l = w then φ l else 0) =
          geomRealTupleExpect m φ := by
      rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ m 1 (by norm_num)
        (fun w l => if ψ l = w then φ l else 0)
        (fun _ _ l hl hm => by split_ifs <;> [exact hφ l hl hm; exact ⟨le_rfl, zero_le_one⟩])]
      congr 1; funext l
      have heq : (∑ w : ZMod M, if ψ l = w then φ l else 0) =
          ∑ w : ZMod M, if w = ψ l then φ l else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : ψ l = w
        · subst hw; simp
        · have hw' : w ≠ ψ l := fun h => hw h.symm
          simp [hw, hw']
      rw [heq, Finset.sum_ite_eq' Finset.univ (ψ l)]
      simp
    rw [hsum1, hsum2]
    have hG_le_φ : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → ‖G l‖ ≤ φ l := fun l hl hm => by
      dsimp [G]
      rw [norm_mul, Complex.norm_real, norm_stdChar, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (hφ l hl hm).1]
    have hdiff :
        geomRealTupleExpect m (fun l => φ l * (1 + (stdChar M (ξ * ψ l)).re)) =
          geomRealTupleExpect m (fun l => φ l + (G l).re) := by
      refine geomRealTupleExpect_congr_len _ _ _ fun l _ _ => ?_
      dsimp [G]; rw [Complex.re_ofReal_mul]; ring
    have hsplit :
        geomRealTupleExpect m (fun l => (G l).re + 1) =
          geomRealTupleExpect m (fun l => (φ l + (G l).re) + (1 - φ l)) := by
      refine geomRealTupleExpect_congr_len _ _ _ fun l _ _ => by ring
    have hadd := geomRealTupleExpect_add_of_bd m 2 (by norm_num)
      (fun l => φ l + (G l).re) (fun l => 1 - φ l)
      (fun l hl hm => by
        have habs := le_trans (Complex.abs_re_le_norm _) (hG_le_φ l hl hm)
        rw [abs_le] at habs
        exact ⟨by linarith, by linarith [(hφ l hl hm).2]⟩)
      (fun l hl hm => ⟨by linarith [(hφ l hl hm).2], by linarith [(hφ l hl hm).1]⟩)
    have h1sub :
        geomRealTupleExpect m (fun l => 1 - φ l) = 1 - geomRealTupleExpect m φ := by
      have ha := geomRealTupleExpect_add_of_bd m 1 (by norm_num) (fun l => 1 - φ l) φ
        (fun l hl hm => ⟨by linarith [(hφ l hl hm).2], by linarith [(hφ l hl hm).1]⟩) hφ
      have heq1 : geomRealTupleExpect m (fun l => (1 - φ l) + φ l) = 1 :=
        (geomRealTupleExpect_congr_len _ _ _ fun l _ _ => by ring).trans
          (geomRealTupleExpect_const_one m)
      linarith
    rw [hdiff, hsplit, hadd, h1sub]
    ring
  have him :
      (zmodFT M (fun w => geomRealTupleExpect m (fun l => if ψ l = w then φ l else 0)) ξ).im =
        geomRealTupleExpect m (fun l => (G l).im + 1) - 1 := by
    unfold zmodFT
    rw [Complex.im_sum]
    have hpt : ∀ w : ZMod M,
        ((geomRealTupleExpect m (fun l => if ψ l = w then φ l else 0) : ℂ) * stdChar M (ξ * w)).im =
          geomRealTupleExpect m (fun l => if ψ l = w then φ l * (1 + (stdChar M (ξ * w)).im) else 0) -
            geomRealTupleExpect m (fun l => if ψ l = w then φ l else 0) := by
      intro w
      rw [Complex.im_ofReal_mul]
      rw [show (fun l => if ψ l = w then φ l * (1 + (stdChar M (ξ * w)).im) else 0) =
          fun l => (1 + (stdChar M (ξ * w)).im) * (if ψ l = w then φ l else 0) by
        funext l; split_ifs <;> ring]
      rw [geomRealTupleExpect_mul_left]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib]
    have hsum1 :
        ∑ w : ZMod M, geomRealTupleExpect m (fun l => if ψ l = w then φ l * (1 + (stdChar M (ξ * w)).im) else 0) =
          geomRealTupleExpect m (fun l => φ l * (1 + (stdChar M (ξ * ψ l)).im)) := by
      rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ m 2 (by norm_num)
        (fun w l => if ψ l = w then φ l * (1 + (stdChar M (ξ * w)).im) else 0)
        (fun w _ l hl hm => by
          by_cases hw : ψ l = w
          · simp only [hw, ↓reduceIte]
            have habs := le_trans (Complex.abs_im_le_norm _) (norm_stdChar M (ξ * w)).le
            rw [abs_le] at habs
            exact ⟨mul_nonneg (hφ l hl hm).1 (by linarith),
              calc φ l * (1 + (stdChar M (ξ * w)).im) ≤ 1 * 2 :=
                mul_le_mul (hφ l hl hm).2 (by linarith) (by linarith) (by norm_num)
              _ = 2 := one_mul 2⟩
          · simp [hw])]
      congr 1; funext l
      have heq : (∑ w : ZMod M, if ψ l = w then φ l * (1 + (stdChar M (ξ * w)).im) else 0) =
          ∑ w : ZMod M, if w = ψ l then φ l * (1 + (stdChar M (ξ * ψ l)).im) else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : ψ l = w
        · subst hw; simp
        · have hw' : w ≠ ψ l := fun h => hw h.symm
          simp [hw, hw']
      rw [heq, Finset.sum_ite_eq' Finset.univ (ψ l)]
      simp
    have hsum2 :
        ∑ w : ZMod M, geomRealTupleExpect m (fun l => if ψ l = w then φ l else 0) =
          geomRealTupleExpect m φ := by
      rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ m 1 (by norm_num)
        (fun w l => if ψ l = w then φ l else 0)
        (fun _ _ l hl hm => by split_ifs <;> [exact hφ l hl hm; exact ⟨le_rfl, zero_le_one⟩])]
      congr 1; funext l
      have heq : (∑ w : ZMod M, if ψ l = w then φ l else 0) =
          ∑ w : ZMod M, if w = ψ l then φ l else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : ψ l = w
        · subst hw; simp
        · have hw' : w ≠ ψ l := fun h => hw h.symm
          simp [hw, hw']
      rw [heq, Finset.sum_ite_eq' Finset.univ (ψ l)]
      simp
    rw [hsum1, hsum2]
    have hG_le_φ : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → ‖G l‖ ≤ φ l := fun l hl hm => by
      dsimp [G]
      rw [norm_mul, Complex.norm_real, norm_stdChar, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (hφ l hl hm).1]
    have hdiff :
        geomRealTupleExpect m (fun l => φ l * (1 + (stdChar M (ξ * ψ l)).im)) =
          geomRealTupleExpect m (fun l => φ l + (G l).im) := by
      refine geomRealTupleExpect_congr_len _ _ _ fun l _ _ => ?_
      dsimp [G]; rw [Complex.im_ofReal_mul]; ring
    have hsplit :
        geomRealTupleExpect m (fun l => (G l).im + 1) =
          geomRealTupleExpect m (fun l => (φ l + (G l).im) + (1 - φ l)) := by
      refine geomRealTupleExpect_congr_len _ _ _ fun l _ _ => by ring
    have hadd := geomRealTupleExpect_add_of_bd m 2 (by norm_num)
      (fun l => φ l + (G l).im) (fun l => 1 - φ l)
      (fun l hl hm => by
        have habs := le_trans (Complex.abs_im_le_norm _) (hG_le_φ l hl hm)
        rw [abs_le] at habs
        exact ⟨by linarith, by linarith [(hφ l hl hm).2]⟩)
      (fun l hl hm => ⟨by linarith [(hφ l hl hm).2], by linarith [(hφ l hl hm).1]⟩)
    have h1sub :
        geomRealTupleExpect m (fun l => 1 - φ l) = 1 - geomRealTupleExpect m φ := by
      have ha := geomRealTupleExpect_add_of_bd m 1 (by norm_num) (fun l => 1 - φ l) φ
        (fun l hl hm => ⟨by linarith [(hφ l hl hm).2], by linarith [(hφ l hl hm).1]⟩) hφ
      have heq1 : geomRealTupleExpect m (fun l => (1 - φ l) + φ l) = 1 :=
        (geomRealTupleExpect_congr_len _ _ _ fun l _ _ => by ring).trans
          (geomRealTupleExpect_const_one m)
      linarith
    rw [hdiff, hsplit, hadd, h1sub]
    ring
  apply Complex.ext
  · rw [hre]; simp [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
  · rw [him]; simp [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]

theorem pow_three_mul_lt_sum_cond {j S_B : ℕ} (hj : 60 ≤ j)
    (hSB : 7 * ((19 * j) / 20) < 4 * S_B) : 3 ^ (j + 1) ≤ 2 ^ S_B := by
  have h5S : 8 * (j + 1) ≤ 5 * S_B := by omega
  have h5pow : (3 ^ (j + 1)) ^ 5 ≤ (2 ^ S_B) ^ 5 := by
    have h243 : 3 ^ 5 ≤ 2 ^ 8 := by decide
    calc (3 ^ (j + 1)) ^ 5 = (3 ^ 5) ^ (j + 1) := by
          rw [← pow_mul, mul_comm (j + 1) 5, pow_mul]
      _ ≤ (2 ^ 8) ^ (j + 1) := Nat.pow_le_pow_left h243 (j + 1)
      _ = 2 ^ (8 * (j + 1)) := by rw [← pow_mul]
      _ ≤ 2 ^ (5 * S_B) := Nat.pow_le_pow_right (by decide) h5S
      _ = (2 ^ S_B) ^ 5 := by rw [← pow_mul, mul_comm]
  exact (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp h5pow

theorem stdChar_mul_three_pow_proj {j j₀ j₁ : ℕ} (hadd : j₀ + j₁ = j + 1) (hj₁ : 1 ≤ j₁)
    (ξ : ZMod (3 ^ (j + 1))) (x : ZMod (3 ^ (j + 1))) :
    have := neZero_three_pow (j + 1)
    have := neZero_three_pow j₁
    stdChar (3 ^ (j + 1)) (ξ * ((3 ^ j₀ : ℕ) : ZMod (3 ^ (j + 1))) * x) =
      stdChar (3 ^ j₁) (projMod3Pow (j + 1) j₁ (by omega) ξ * projMod3Pow (j + 1) j₁ (by omega) x) := by
  have := neZero_three_pow (j + 1)
  have := neZero_three_pow j₁
  unfold stdChar
  congr 1
  have hcast_eq :
      projMod3Pow (j + 1) j₁ (by omega) (ξ * x) =
        projMod3Pow (j + 1) j₁ (by omega) ξ * projMod3Pow (j + 1) j₁ (by omega) x := map_mul _ _ _
  rw [← hcast_eq]
  have hval_mod : (projMod3Pow (j + 1) j₁ (by omega) (ξ * x)).val = (ξ * x).val % 3 ^ j₁ := by
    have h1 : projMod3Pow (j + 1) j₁ (by omega) (ξ * x) = (((ξ * x).val : ℕ) : ZMod (3 ^ j₁)) := by
      have := map_natCast (projMod3Pow (j + 1) j₁ (by omega)) (ξ * x).val
      simpa [ZMod.natCast_zmod_val] using this
    rw [h1, ZMod.val_natCast]
  have h3pow : 3 ^ (j + 1) = 3 ^ j₁ * 3 ^ j₀ := by rw [← pow_add, add_comm j₁ j₀, hadd]
  have hmul_val : (ξ * ((3 ^ j₀ : ℕ) : ZMod (3 ^ (j + 1))) * x).val =
      ((ξ * x).val % 3 ^ j₁) * 3 ^ j₀ := by
    have h1 : ξ * ((3 ^ j₀ : ℕ) : ZMod (3 ^ (j + 1))) * x =
        (((ξ * x).val * 3 ^ j₀ : ℕ) : ZMod (3 ^ (j + 1))) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]; ring
    have hmod : (ξ * x).val * 3 ^ j₀ % 3 ^ (j + 1) = (ξ * x).val % 3 ^ j₁ * 3 ^ j₀ := by
      let v : ℕ := (ξ * x).val
      change v * 3 ^ j₀ % 3 ^ (j + 1) = v % 3 ^ j₁ * 3 ^ j₀
      rw [h3pow, Nat.mul_mod_mul_right]
    rw [h1, ZMod.val_natCast, hmod]
  have h3c : ((3 ^ (j + 1) : ℕ) : ℂ) = ((3 ^ j₁ * 3 ^ j₀ : ℕ) : ℂ) := by rw [h3pow]
  rw [hmul_val, hval_mod, h3c]
  have h3j0_ne : ((3 ^ j₀ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
  push_cast
  field_simp [h3j0_ne]

theorem sum_Ico_telescope (f : ℕ → ℝ) {k₀ k₁ : ℕ} (hk : k₀ ≤ k₁) :
    ∑ j ∈ Finset.Ico k₀ k₁, (f (j + 1) - f j) = f k₁ - f k₀ := by
  induction k₁, hk using Nat.le_induction with
  | base => simp
  | succ k₁ hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    ring

theorem exp_mul_poly_le_const {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ K * r ^ n ≤ C := by
  have hbern : ∀ (y : ℝ), 0 ≤ y → y ≤ 1 → ∀ m : ℕ, 1 - (m : ℝ) * y ≤ (1 - y) ^ m := by
    intro y hy0 hy1 m
    induction m with
    | zero => simp
    | succ m ih =>
      by_cases hm : 1 ≤ ((m : ℝ) + 1) * y
      · have : 0 ≤ (1 - y) ^ (m + 1) := pow_nonneg (by linarith) _
        push_cast; linarith
      · have hm0 : ((m : ℝ)) * y ≤ 1 := by linarith
        have h1y : 0 ≤ 1 - y := by linarith
        have hstep : (1 - (m : ℝ) * y) * (1 - y) ≤ (1 - y) ^ (m + 1) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right ih h1y
        have hdrop : 1 - ((m + 1 : ℕ) : ℝ) * y ≤ (1 - (m : ℝ) * y) * (1 - y) := by
          push_cast
          nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ m) (sq_nonneg y)]
        exact le_trans hdrop hstep
  let N₀ : ℕ := Nat.ceil ((K : ℝ) / (1 - r))
  have hN0_ge : (K : ℝ) / (1 - r) ≤ (N₀ : ℝ) := Nat.le_ceil _
  have hstep_dec : ∀ n : ℕ, N₀ ≤ n →
      ((n + 2 : ℕ) : ℝ) ^ K * r ^ (n + 1) ≤ ((n + 1 : ℕ) : ℝ) ^ K * r ^ n := by
    intro n hn
    have hnr : (K : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 1 - r := by
      have h1r : 0 < 1 - r := by linarith
      have hn_ge : (N₀ : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ n + 2)
      have hdiv_le : (K : ℝ) / (1 - r) ≤ ((n + 2 : ℕ) : ℝ) := le_trans hN0_ge hn_ge
      rw [div_le_iff₀ (by positivity)] at hdiv_le ⊢
      linarith
    have hy0 : (0 : ℝ) ≤ 1 / ((n + 2 : ℕ) : ℝ) := by positivity
    have hy1 : (1 / ((n + 2 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast (by omega : 1 ≤ n + 2)
    have hb := hbern (1 / ((n + 2 : ℕ) : ℝ)) hy0 hy1 K
    have hr_le : r ≤ (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ K := by
      have hk_mul : (K : ℝ) * (1 / ((n + 2 : ℕ) : ℝ)) = (K : ℝ) / ((n + 2 : ℕ) : ℝ) := by ring
      linarith
    have h1sub_eq : (1 - 1 / ((n + 2 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) := by
      push_cast
      have hne : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [h1sub_eq, div_pow] at hr_le
    have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ K := by positivity
    rw [le_div_iff₀ hn2_pos] at hr_le
    rw [pow_succ']
    calc ((n + 2 : ℕ) : ℝ) ^ K * (r * r ^ n)
        = (r * ((n + 2 : ℕ) : ℝ) ^ K) * r ^ n := by ring
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ K * r ^ n := mul_le_mul_of_nonneg_right hr_le (by positivity)
  have htail : ∀ t : ℕ, ((N₀ + t + 1 : ℕ) : ℝ) ^ K * r ^ (N₀ + t) ≤
      ((N₀ + 1 : ℕ) : ℝ) ^ K * r ^ N₀ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hdec := hstep_dec (N₀ + t) (by omega)
      calc ((N₀ + (t + 1) + 1 : ℕ) : ℝ) ^ K * r ^ (N₀ + (t + 1))
          = ((N₀ + t + 2 : ℕ) : ℝ) ^ K * r ^ (N₀ + t + 1) := by
              rw [show N₀ + (t + 1) + 1 = N₀ + t + 2 by omega,
                show N₀ + (t + 1) = N₀ + t + 1 by omega]
        _ ≤ ((N₀ + t + 1 : ℕ) : ℝ) ^ K * r ^ (N₀ + t) := hdec
        _ ≤ ((N₀ + 1 : ℕ) : ℝ) ^ K * r ^ N₀ := ih
  let C : ℝ := max 1 (∑ i ∈ Finset.range (N₀ + 1), ((i + 1 : ℕ) : ℝ) ^ K * r ^ i)
  refine ⟨C, by positivity, fun n => ?_⟩
  have hN0_bd : ((N₀ + 1 : ℕ) : ℝ) ^ K * r ^ N₀ ≤ C := by
    refine le_trans ?_ (le_max_right _ _)
    exact Finset.single_le_sum (s := Finset.range (N₀ + 1))
      (f := fun i => ((i + 1 : ℕ) : ℝ) ^ K * r ^ i)
      (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))
  by_cases hn : n ≤ N₀
  · refine le_trans ?_ (le_max_right _ _)
    exact Finset.single_le_sum (s := Finset.range (N₀ + 1))
      (f := fun i => ((i + 1 : ℕ) : ℝ) ^ K * r ^ i)
      (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))
  · have hm : N₀ + (n - N₀) = n := by omega
    refine le_trans ?_ hN0_bd
    simpa [hm] using htail (n - N₀)

open Classical in
theorem goodS_zmodFT_eq (j j₀ j₁ : ℕ) (hj_add : j₀ + j₁ = j + 1) (hj₁1 : 1 ≤ j₁)
    (S_B : ℕ) (GoodB : List ℕ → Prop) (ξ : ZMod (3 ^ (j + 1))) :
    have := neZero_three_pow (j + 1)
    have := neZero_three_pow j₁
    zmodFT (3 ^ (j + 1))
      (fun w => geomRealTupleExpect (j₀ + j₁) (fun l =>
        if syracIterOffset (halfMod3Pow (j + 1)) l = w then
          (if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then (1 : ℝ) else 0)
        else 0)) ξ =
    zmodFT (3 ^ (j + 1))
      (fun u => geomRealTupleExpect j₀ (fun l_B =>
        if GoodB l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (j + 1)) l_B = u then 1 else 0)) ξ *
      syracIterChar j₁ (projMod3Pow (j + 1) j₁ (by omega) (ξ * (halfMod3Pow (j + 1)) ^ S_B)) := by
  have := neZero_three_pow (j + 1)
  have := neZero_three_pow j₁
  let ξ₁ : ZMod (3 ^ j₁) := projMod3Pow (j + 1) j₁ (by omega) (ξ * (halfMod3Pow (j + 1)) ^ S_B)
  let φg : List ℕ → ℝ := fun l => if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then 1 else 0
  let φB : List ℕ → ℝ := fun l_B => if GoodB l_B ∧ l_B.sum = S_B then 1 else 0
  change zmodFT (3 ^ (j + 1)) (fun w => geomRealTupleExpect (j₀ + j₁)
      (fun l => if syracIterOffset (halfMod3Pow (j + 1)) l = w then φg l else 0)) ξ =
    zmodFT (3 ^ (j + 1)) (fun u => geomRealTupleExpect j₀
      (fun l_B => if GoodB l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (j + 1)) l_B = u then 1 else 0)) ξ *
      syracIterChar j₁ ξ₁
  rw [zmodFT_geomRealPushforward (3 ^ (j + 1)) (j₀ + j₁) φg
    (fun _ _ _ => by dsimp [φg]; split_ifs <;> norm_num)]
  have hPB_rw :
      (fun u => geomRealTupleExpect j₀ (fun l_B =>
        if GoodB l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (j + 1)) l_B = u then (1 : ℝ) else 0)) =
      fun u => geomRealTupleExpect j₀ (fun l_B =>
        if syracIterOffset (halfMod3Pow (j + 1)) l_B = u then φB l_B else 0) := by
    funext u
    refine geomRealTupleExpect_congr_len _ _ _ fun l_B _ _ => ?_
    dsimp [φB]
    by_cases ho : syracIterOffset (halfMod3Pow (j + 1)) l_B = u
    · by_cases hg : GoodB l_B ∧ l_B.sum = S_B <;> simp [ho, hg]
    · simp [ho]
  rw [hPB_rw, zmodFT_geomRealPushforward (3 ^ (j + 1)) j₀ φB
    (fun _ _ _ => by dsimp [φB]; split_ifs <;> norm_num)]
  have hcon_eq :
      geomTupleExpect (j₀ + j₁) (fun l => (φg l : ℂ) *
        stdChar (3 ^ (j + 1)) (ξ * syracIterOffset (halfMod3Pow (j + 1)) l)) =
      geomTupleExpect (j₀ + j₁) (fun l =>
        ((φB (l.take j₀) : ℂ) *
          stdChar (3 ^ (j + 1)) (ξ * syracIterOffset (halfMod3Pow (j + 1)) (l.take j₀))) *
          stdChar (3 ^ j₁) (ξ₁ * syracIterOffset (halfMod3Pow j₁) (l.drop j₀))) := by
    refine geomTupleExpect_congr_len_c (j₀ + j₁) _ _ fun l hl _ => ?_
    have hlen_t : (l.take j₀).length = j₀ := List.length_take_of_le (by omega)
    by_cases hc : GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B
    · have hfg : φg l = 1 := by simp [φg, hc]
      have hfB : φB (l.take j₀) = 1 := by simp [φB, hc]
      rw [hfg, hfB, Complex.ofReal_one, one_mul, one_mul]
      conv_lhs => rw [← List.take_append_drop j₀ l, syracIterOffset_append, hlen_t, mul_add,
        stdChar_add (3 ^ (j + 1))]
      congr 1
      have hsum_eq : (l.take j₀).sum = S_B := hc.2
      have hmul3 : ξ * ((3 : ZMod (3 ^ (j + 1))) ^ j₀ *
          (halfMod3Pow (j + 1)) ^ (l.take j₀).sum *
          syracIterOffset (halfMod3Pow (j + 1)) (l.drop j₀)) =
          (ξ * (halfMod3Pow (j + 1)) ^ S_B) * ((3 ^ j₀ : ℕ) : ZMod (3 ^ (j + 1))) *
            syracIterOffset (halfMod3Pow (j + 1)) (l.drop j₀) := by
        rw [hsum_eq, Nat.cast_pow]; ring
      rw [hmul3, stdChar_mul_three_pow_proj hj_add hj₁1]
      congr 1
      have hproj_off : projMod3Pow (j + 1) j₁ (by omega)
          (syracIterOffset (halfMod3Pow (j + 1)) (l.drop j₀)) =
          syracIterOffset (halfMod3Pow j₁) (l.drop j₀) := by
        rw [map_syracIterOffset]; congr 1; exact projMod3Pow_halfMod3Pow (j + 1) j₁ (by omega)
      rw [hproj_off]
    · have hfg : φg l = 0 := by simp [φg, hc]
      have hfB : φB (l.take j₀) = 0 := by simp [φB, hc]
      rw [hfg, hfB, Complex.ofReal_zero, zero_mul, zero_mul, zero_mul]
  rw [hcon_eq, geomTupleExpect_append_mul j₀ j₁
    (fun l₁ => (φB l₁ : ℂ) * stdChar (3 ^ (j + 1)) (ξ * syracIterOffset (halfMod3Pow (j + 1)) l₁))
    (fun _ l₂ => stdChar (3 ^ j₁) (ξ₁ * syracIterOffset (halfMod3Pow j₁) l₂))]
  have hrew :
      geomTupleExpect j₀ (fun l₁ =>
        ((φB l₁ : ℂ) * stdChar (3 ^ (j + 1)) (ξ * syracIterOffset (halfMod3Pow (j + 1)) l₁)) *
          geomTupleExpect j₁ (fun l₂ => stdChar (3 ^ j₁) (ξ₁ * syracIterOffset (halfMod3Pow j₁) l₂))) =
      geomTupleExpect j₀ (fun l₁ => syracIterChar j₁ ξ₁ *
        ((φB l₁ : ℂ) * stdChar (3 ^ (j + 1)) (ξ * syracIterOffset (halfMod3Pow (j + 1)) l₁))) := by
    refine geomTupleExpect_congr_len_c j₀ _ _ fun l₁ _ _ => ?_
    dsimp [syracIterChar, syracIterCharAt]; ring
  rw [hrew, geomTupleExpect_mul_left, mul_comm]

end
end CollatzAnalytic

/- APAF Bioinformatics | Section6ParsevalSplit.lean | Approved | 2026-12-07 -/
