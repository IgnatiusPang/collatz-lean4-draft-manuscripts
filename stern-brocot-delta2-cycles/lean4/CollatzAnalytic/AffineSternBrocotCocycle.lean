/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.AffineSternBrocotCocycleDefs

/-!
# Universal `ℤ[a, b]` Affine Cocycles and Stern-Brocot Determinant Theory (Facade: Sections 5 & 6)

Re-exports `CollatzAnalytic.AffineSternBrocotCocycleDefs` (Sections 1 to 4: universal
`CommRing R` cocycle, determinant identity, Stern-Brocot `{a, b}`-smoothness,
adjacent-swap law, and coprime `(a, b, c)` divisibility floor with sharpness witnesses)
inside the same namespace, and proves trajectory telescoping (Section 5) and the
higher-order Halbeisen-Hungerbuhler extremal rational cycle envelope (Section 6).
-/

namespace CollatzAnalytic.AffineSternBrocotCocycle

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.CycleWordFoundations

/-! ## 5. Generalized Affine Step Relation & Trajectory Telescoping -/

/-- Generalized affine Collatz-type step predicate over `ℤ`:
`a * y = b * x + c` when `bit = true`, and `a * y = x` when `bit = false`. -/
def IsGenAffineStep (a b : ℕ) (c : ℤ) (bit : Bool) (x y : ℤ) : Prop :=
  if bit then (a : ℤ) * y = (b : ℤ) * x + c else (a : ℤ) * y = x

/-- Block-level affine telescoping along any binary word `w : List Bool`:
`a^|w| * x(|w|) = b^|w|₁ * x(0) + c * C_{a,b}(w)`. -/
theorem isGenAffineStep_block_eq {a b : ℕ} {c : ℤ} (w : List Bool) (x : ℕ → ℤ)
    (hstep : ∀ k < w.length, IsGenAffineStep a b c (wordAt w k) (x k) (x (k + 1))) :
    (a : ℤ) ^ w.length * x w.length =
      (b : ℤ) ^ shortcutOnes w * x 0 + c * genHornerDrift (a : ℤ) (b : ℤ) w := by
  induction w generalizing x with
  | nil =>
    simp [shortcutOnes, genHornerDrift]
  | cons hd tl ih =>
    have hstep_tl : ∀ k < tl.length,
        IsGenAffineStep a b c (wordAt tl k) (x (k + 1)) (x (k + 1 + 1)) := by
      intro k hk
      have hs := hstep (k + 1) (by simp only [List.length_cons]; omega)
      simpa [wordAt] using hs
    have iht := ih (fun k => x (k + 1)) hstep_tl
    have h0 := hstep 0 (by simp)
    cases hd
    · simp only [wordAt, IsGenAffineStep, Bool.false_eq_true, ↓reduceIte] at h0
      simp only [List.length_cons, shortcutOnes, Bool.false_eq_true, ↓reduceIte, zero_add,
        genHornerDrift, pow_succ]
      calc ((a : ℤ) ^ tl.length * (a : ℤ)) * x (tl.length + 1)
          = (a : ℤ) * ((a : ℤ) ^ tl.length * x (tl.length + 1)) := by ring
        _ = (a : ℤ) * ((b : ℤ) ^ shortcutOnes tl * x 1 + c * genHornerDrift (a : ℤ) (b : ℤ) tl) := by
            rw [iht]
        _ = (b : ℤ) ^ shortcutOnes tl * ((a : ℤ) * x 1) +
            c * ((a : ℤ) * genHornerDrift (a : ℤ) (b : ℤ) tl) := by ring
        _ = (b : ℤ) ^ shortcutOnes tl * x 0 + c * ((a : ℤ) * genHornerDrift (a : ℤ) (b : ℤ) tl) := by
            rw [h0]
    · simp only [wordAt, IsGenAffineStep, ↓reduceIte] at h0
      simp only [List.length_cons, shortcutOnes, ↓reduceIte, genHornerDrift, pow_succ,
        Nat.add_comm 1 (shortcutOnes tl)]
      calc ((a : ℤ) ^ tl.length * (a : ℤ)) * x (tl.length + 1)
          = (a : ℤ) * ((a : ℤ) ^ tl.length * x (tl.length + 1)) := by ring
        _ = (a : ℤ) * ((b : ℤ) ^ shortcutOnes tl * x 1 + c * genHornerDrift (a : ℤ) (b : ℤ) tl) := by
            rw [iht]
        _ = (b : ℤ) ^ shortcutOnes tl * ((a : ℤ) * x 1) +
            c * ((a : ℤ) * genHornerDrift (a : ℤ) (b : ℤ) tl) := by ring
        _ = (b : ℤ) ^ shortcutOnes tl * ((b : ℤ) * x 0 + c) +
            c * ((a : ℤ) * genHornerDrift (a : ℤ) (b : ℤ) tl) := by
            rw [h0]
        _ = ((b : ℤ) ^ shortcutOnes tl * (b : ℤ)) * x 0 +
            c * ((b : ℤ) ^ shortcutOnes tl + (a : ℤ) * genHornerDrift (a : ℤ) (b : ℤ) tl) := by
            ring

/-- Every `w.length`-periodic `IsGenAffineStep a b c` trajectory `x : ℕ → ℤ` satisfies
the exact cyclotomic cycle equation `((a : ℤ)^|w| - (b : ℤ)^|w|₁) * x r = c * C_{a,b}(R_r w)`
at every offset `r`. -/
theorem periodic_genAffineStep_cycle_eq {a b : ℕ} {c : ℤ} (w : List Bool)
    (x : ℕ → ℤ) (hx_per : ∀ k, x (k + w.length) = x k)
    (hstep : ∀ k, IsGenAffineStep a b c (wordAt w (k % w.length)) (x k) (x (k + 1)))
    (r : ℕ) :
    ((a : ℤ) ^ w.length - (b : ℤ) ^ shortcutOnes w) * x r =
      c * genHornerDrift (a : ℤ) (b : ℤ) (rotateWordLeft r w) := by
  have hrot_len : (rotateWordLeft r w).length = w.length := rotateWordLeft_length r w
  have hrot_ones : shortcutOnes (rotateWordLeft r w) = shortcutOnes w :=
    rotateWordLeft_shortcutOnes r w
  have hstep_rot : ∀ k < (rotateWordLeft r w).length,
      IsGenAffineStep a b c (wordAt (rotateWordLeft r w) k) (x (k + r)) (x (k + 1 + r)) := by
    intro k hk
    rw [hrot_len] at hk
    rw [wordAt_rotateWordLeft r hk]
    have hs := hstep (k + r)
    rw [show k + r + 1 = k + 1 + r by ring] at hs
    exact hs
  have hblk := isGenAffineStep_block_eq (rotateWordLeft r w) (fun k => x (k + r)) hstep_rot
  rw [hrot_len, hrot_ones] at hblk
  have hxr : x (w.length + r) = x r := by rw [add_comm]; exact hx_per r
  simp only [zero_add, hxr] at hblk
  linarith

/-! ## 6. Higher-Order Halbeisen–Hungerbühler Extremal Rational Cycle Envelope -/

private theorem genHornerDrift_swap_VU_le {R : Type*} [CommRing R] [LinearOrder R]
    [IsOrderedRing R] (a b : R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (U V : List Bool) (hdet : 0 ≤ genStammerDet a b U V) (pref suf : List Bool) :
    genHornerDrift a b (pref ++ V ++ U ++ suf) ≤
      genHornerDrift a b (pref ++ U ++ V ++ suf) := by
  have h1 : pref ++ U ++ V ++ suf = pref ++ ((U ++ V) ++ suf) := by simp [List.append_assoc]
  have h2 : pref ++ V ++ U ++ suf = pref ++ ((V ++ U) ++ suf) := by simp [List.append_assoc]
  rw [h1, h2,
    genHornerDrift_append a b pref ((U ++ V) ++ suf),
    genHornerDrift_append a b pref ((V ++ U) ++ suf),
    genHornerDrift_append a b (U ++ V) suf,
    genHornerDrift_append a b (V ++ U) suf]
  have hlen : (U ++ V).length = (V ++ U).length := by simp [add_comm]
  rw [hlen]
  have hcomm := genHornerDrift_commutator a b U V
  have hdiff :
      (b ^ shortcutOnes ((U ++ V) ++ suf) * genHornerDrift a b pref +
        a ^ pref.length *
          (b ^ shortcutOnes suf * genHornerDrift a b (U ++ V) +
            a ^ (V ++ U).length * genHornerDrift a b suf)) -
      (b ^ shortcutOnes ((V ++ U) ++ suf) * genHornerDrift a b pref +
        a ^ pref.length *
          (b ^ shortcutOnes suf * genHornerDrift a b (V ++ U) +
            a ^ (V ++ U).length * genHornerDrift a b suf)) =
      a ^ pref.length * b ^ shortcutOnes suf * genStammerDet a b U V := by
    have hones : shortcutOnes ((U ++ V) ++ suf) = shortcutOnes ((V ++ U) ++ suf) := by
      simp only [shortcutOnes_append]; ring
    rw [hones, ← hcomm]
    ring
  have hnn : 0 ≤ a ^ pref.length * b ^ shortcutOnes suf * genStammerDet a b U V :=
    mul_nonneg (mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _)) hdet
  rw [← hdiff] at hnn
  exact sub_nonneg.mp hnn

private theorem genDrift_true_cons_replicate_le (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (U V : List Bool) (hdet : 0 ≤ genStammerDet a b U V) (k m : ℕ) :
    genHornerDrift a b (asyncBlocksWord U V (true :: (List.replicate k false ++ List.replicate m true))) ≤
      genHornerDrift a b (asyncBlocksWord U V (List.replicate k false ++ List.replicate (m + 1) true)) := by
  induction k with
  | zero =>
    simp [List.replicate_succ]
  | succ k ih =>
    have hs2 :
        genHornerDrift a b (asyncBlocksWord U V (true :: false :: (List.replicate k false ++ List.replicate m true))) ≤
          genHornerDrift a b (asyncBlocksWord U V (false :: true :: (List.replicate k false ++ List.replicate m true))) := by
      have hL : asyncBlocksWord U V (true :: false :: (List.replicate k false ++ List.replicate m true)) =
          [] ++ V ++ U ++ asyncBlocksWord U V (List.replicate k false ++ List.replicate m true) := by
        simp [asyncBlocksWord, genBlocksWord, List.append_assoc]
      have hR : asyncBlocksWord U V (false :: true :: (List.replicate k false ++ List.replicate m true)) =
          [] ++ U ++ V ++ asyncBlocksWord U V (List.replicate k false ++ List.replicate m true) := by
        simp [asyncBlocksWord, genBlocksWord, List.append_assoc]
      rw [hL, hR]
      exact genHornerDrift_swap_VU_le a b ha hb U V hdet []
        (asyncBlocksWord U V (List.replicate k false ++ List.replicate m true))
    have hstep :
        genHornerDrift a b (asyncBlocksWord U V (false :: true :: (List.replicate k false ++ List.replicate m true))) ≤
          genHornerDrift a b (asyncBlocksWord U V (false :: (List.replicate k false ++ List.replicate (m + 1) true))) := by
      have hL : asyncBlocksWord U V (false :: true :: (List.replicate k false ++ List.replicate m true)) =
          U ++ asyncBlocksWord U V (true :: (List.replicate k false ++ List.replicate m true)) := rfl
      have hR : asyncBlocksWord U V (false :: (List.replicate k false ++ List.replicate (m + 1) true)) =
          U ++ asyncBlocksWord U V (List.replicate k false ++ List.replicate (m + 1) true) := rfl
      rw [hL, hR, genHornerDrift_append a b U, genHornerDrift_append a b U]
      have hones_eq :
          shortcutOnes (asyncBlocksWord U V (true :: (List.replicate k false ++ List.replicate m true))) =
            shortcutOnes (asyncBlocksWord U V (List.replicate k false ++ List.replicate (m + 1) true)) := by
        rw [asyncBlocksWord_shortcutOnes, asyncBlocksWord_shortcutOnes]
        simp [List.count_append, List.count_replicate]
      rw [hones_eq]
      exact add_le_add_right (mul_le_mul_of_nonneg_left ih (pow_nonneg ha _)) _
    exact le_trans hs2 hstep

/-- **Sorted Upper Extremal Bound (Generalized):** when `0 ≤ a`, `0 ≤ b`, and `0 ≤ genStammerDet a b U V`,
placing all `U` (`false`) blocks before all `V` (`true`) blocks maximizes `genHornerDrift a b (asyncBlocksWord U V s)`. -/
theorem genBlocksWord_drift_le_sorted (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (U V : List Bool) (hdet : 0 ≤ genStammerDet a b U V) (s : List Bool) :
    genHornerDrift a b (asyncBlocksWord U V s) ≤
      genHornerDrift a b (asyncBlocksWord U V
        (List.replicate (s.count false) false ++ List.replicate (s.count true) true)) := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases x
    · simp only [List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true)]
      have hL : asyncBlocksWord U V (false :: xs) = U ++ asyncBlocksWord U V xs := rfl
      have hR : asyncBlocksWord U V (List.replicate (xs.count false + 1) false ++ List.replicate (xs.count true) true) =
          U ++ asyncBlocksWord U V (List.replicate (xs.count false) false ++ List.replicate (xs.count true) true) := by
        simp [List.replicate_succ, asyncBlocksWord, genBlocksWord]
      rw [hL, hR, genHornerDrift_append a b U, genHornerDrift_append a b U]
      have hones_eq :
          shortcutOnes (asyncBlocksWord U V xs) =
            shortcutOnes (asyncBlocksWord U V
              (List.replicate (xs.count false) false ++ List.replicate (xs.count true) true)) := by
        rw [asyncBlocksWord_shortcutOnes, asyncBlocksWord_shortcutOnes]
        simp [List.count_append, List.count_replicate]
      rw [hones_eq]
      exact add_le_add_right (mul_le_mul_of_nonneg_left ih (pow_nonneg ha _)) _
    · simp only [List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false)]
      have hmono :
          genHornerDrift a b (V ++ asyncBlocksWord U V xs) ≤
            genHornerDrift a b (V ++ asyncBlocksWord U V
              (List.replicate (xs.count false) false ++ List.replicate (xs.count true) true)) := by
        rw [genHornerDrift_append a b V, genHornerDrift_append a b V]
        have hones_eq :
            shortcutOnes (asyncBlocksWord U V xs) =
              shortcutOnes (asyncBlocksWord U V
                (List.replicate (xs.count false) false ++ List.replicate (xs.count true) true)) := by
          rw [asyncBlocksWord_shortcutOnes, asyncBlocksWord_shortcutOnes]
          simp [List.count_append, List.count_replicate]
        rw [hones_eq]
        exact add_le_add_right (mul_le_mul_of_nonneg_left ih (pow_nonneg ha _)) _
      have hL : asyncBlocksWord U V (true :: xs) = V ++ asyncBlocksWord U V xs := rfl
      rw [hL]
      exact le_trans hmono
        (genDrift_true_cons_replicate_le a b ha hb U V hdet (xs.count false) (xs.count true))

private theorem genDrift_false_cons_replicate_ge (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (U V : List Bool) (hdet : 0 ≤ genStammerDet a b U V) (k m : ℕ) :
    genHornerDrift a b (asyncBlocksWord U V (List.replicate m true ++ List.replicate (k + 1) false)) ≤
      genHornerDrift a b (asyncBlocksWord U V (false :: (List.replicate m true ++ List.replicate k false))) := by
  induction m with
  | zero =>
    simp [List.replicate_succ]
  | succ m ih =>
    have hs2 :
        genHornerDrift a b (asyncBlocksWord U V (true :: false :: (List.replicate m true ++ List.replicate k false))) ≤
          genHornerDrift a b (asyncBlocksWord U V (false :: true :: (List.replicate m true ++ List.replicate k false))) := by
      have hL : asyncBlocksWord U V (true :: false :: (List.replicate m true ++ List.replicate k false)) =
          [] ++ V ++ U ++ asyncBlocksWord U V (List.replicate m true ++ List.replicate k false) := by
        simp [asyncBlocksWord, genBlocksWord, List.append_assoc]
      have hR : asyncBlocksWord U V (false :: true :: (List.replicate m true ++ List.replicate k false)) =
          [] ++ U ++ V ++ asyncBlocksWord U V (List.replicate m true ++ List.replicate k false) := by
        simp [asyncBlocksWord, genBlocksWord, List.append_assoc]
      rw [hL, hR]
      exact genHornerDrift_swap_VU_le a b ha hb U V hdet []
        (asyncBlocksWord U V (List.replicate m true ++ List.replicate k false))
    have hstep :
        genHornerDrift a b (asyncBlocksWord U V (true :: (List.replicate m true ++ List.replicate (k + 1) false))) ≤
          genHornerDrift a b (asyncBlocksWord U V (true :: false :: (List.replicate m true ++ List.replicate k false))) := by
      have hL : asyncBlocksWord U V (true :: (List.replicate m true ++ List.replicate (k + 1) false)) =
          V ++ asyncBlocksWord U V (List.replicate m true ++ List.replicate (k + 1) false) := rfl
      have hR : asyncBlocksWord U V (true :: false :: (List.replicate m true ++ List.replicate k false)) =
          V ++ asyncBlocksWord U V (false :: (List.replicate m true ++ List.replicate k false)) := rfl
      rw [hL, hR, genHornerDrift_append a b V, genHornerDrift_append a b V]
      have hones_eq :
          shortcutOnes (asyncBlocksWord U V (List.replicate m true ++ List.replicate (k + 1) false)) =
            shortcutOnes (asyncBlocksWord U V (false :: (List.replicate m true ++ List.replicate k false))) := by
        rw [asyncBlocksWord_shortcutOnes, asyncBlocksWord_shortcutOnes]
        simp [List.count_append, List.count_replicate]
      rw [hones_eq]
      exact add_le_add_right (mul_le_mul_of_nonneg_left ih (pow_nonneg ha _)) _
    have htop :
        asyncBlocksWord U V (List.replicate (m + 1) true ++ List.replicate (k + 1) false) =
          asyncBlocksWord U V (true :: (List.replicate m true ++ List.replicate (k + 1) false)) := by
      simp [List.replicate_succ]
    have hbot :
        asyncBlocksWord U V (false :: (List.replicate (m + 1) true ++ List.replicate k false)) =
          asyncBlocksWord U V (false :: true :: (List.replicate m true ++ List.replicate k false)) := by
      simp [List.replicate_succ]
    rw [htop, hbot]
    exact le_trans hstep hs2

/-- **Reverse-Sorted Lower Extremal Bound (Generalized):** when `0 ≤ a`, `0 ≤ b`, and `0 ≤ genStammerDet a b U V`,
placing all `V` (`true`) blocks before all `U` (`false`) blocks minimizes `genHornerDrift a b (asyncBlocksWord U V s)`. -/
theorem genBlocksWord_drift_ge_reverse_sorted (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (U V : List Bool) (hdet : 0 ≤ genStammerDet a b U V) (s : List Bool) :
    genHornerDrift a b (asyncBlocksWord U V
        (List.replicate (s.count true) true ++ List.replicate (s.count false) false)) ≤
      genHornerDrift a b (asyncBlocksWord U V s) := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases x
    · simp only [List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true)]
      have hmono :
          genHornerDrift a b (U ++ asyncBlocksWord U V
              (List.replicate (xs.count true) true ++ List.replicate (xs.count false) false)) ≤
            genHornerDrift a b (U ++ asyncBlocksWord U V xs) := by
        rw [genHornerDrift_append a b U, genHornerDrift_append a b U]
        have hones_eq :
            shortcutOnes (asyncBlocksWord U V
                (List.replicate (xs.count true) true ++ List.replicate (xs.count false) false)) =
              shortcutOnes (asyncBlocksWord U V xs) := by
          rw [asyncBlocksWord_shortcutOnes, asyncBlocksWord_shortcutOnes]
          simp [List.count_append, List.count_replicate]
        rw [hones_eq]
        exact add_le_add_right (mul_le_mul_of_nonneg_left ih (pow_nonneg ha _)) _
      have hR : asyncBlocksWord U V (false :: xs) = U ++ asyncBlocksWord U V xs := rfl
      rw [hR]
      exact le_trans
        (genDrift_false_cons_replicate_ge a b ha hb U V hdet (xs.count false) (xs.count true)) hmono
    · simp only [List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false)]
      have hL : asyncBlocksWord U V (List.replicate (xs.count true + 1) true ++ List.replicate (xs.count false) false) =
          V ++ asyncBlocksWord U V (List.replicate (xs.count true) true ++ List.replicate (xs.count false) false) := by
        simp [List.replicate_succ, asyncBlocksWord, genBlocksWord]
      have hR : asyncBlocksWord U V (true :: xs) = V ++ asyncBlocksWord U V xs := rfl
      rw [hL, hR, genHornerDrift_append a b V, genHornerDrift_append a b V]
      have hones_eq :
          shortcutOnes (asyncBlocksWord U V
              (List.replicate (xs.count true) true ++ List.replicate (xs.count false) false)) =
            shortcutOnes (asyncBlocksWord U V xs) := by
        rw [asyncBlocksWord_shortcutOnes, asyncBlocksWord_shortcutOnes]
        simp [List.count_append, List.count_replicate]
      rw [hones_eq]
      exact add_le_add_right (mul_le_mul_of_nonneg_left ih (pow_nonneg ha _)) _

/-- **Higher-Order Halbeisen–Hungerbühler Envelope Theorem:**
for any `a ≥ 1`, `b ≥ 0` in `ℤ` and **every** lower or upper Stern–Brocot pair `(U, V)`
and every block selector `s : List Bool`, `C_{a,b}(W_{U,V}(s))` is trapped tightly between
its reverse-sorted (`V^q U^p`) and sorted (`U^p V^q`) block rearrangements. -/
theorem sternBrocot_halbeisen_hungerbuhler_envelope (a b : ℤ) (ha : 1 ≤ a) (hb : 0 ≤ b)
    (U V : List Bool) (hsb : IsLowerSternBrocotPair U V ∨ IsUpperSternBrocotPair U V)
    (s : List Bool) :
    genHornerDrift a b (asyncBlocksWord U V
        (List.replicate (s.count true) true ++ List.replicate (s.count false) false)) ≤
      genHornerDrift a b (asyncBlocksWord U V s) ∧
    genHornerDrift a b (asyncBlocksWord U V s) ≤
      genHornerDrift a b (asyncBlocksWord U V
        (List.replicate (s.count false) false ++ List.replicate (s.count true) true)) := by
  have hdet_nn : 0 ≤ genStammerDet a b U V := by
    have ha0 : 0 ≤ a := by omega
    have ha1 : 0 ≤ a - 1 := by omega
    rcases hsb with hlow | hupp
    · rw [lowerSternBrocotPair_genStammerDet a b hlow]
      exact mul_nonneg (mul_nonneg ha1 (pow_nonneg ha0 _)) (pow_nonneg hb _)
    · rw [upperSternBrocotPair_genStammerDet a b hupp]
      exact mul_nonneg (mul_nonneg ha1 (pow_nonneg ha0 _)) (pow_nonneg hb _)
  exact ⟨genBlocksWord_drift_ge_reverse_sorted a b (by omega) hb U V hdet_nn s,
         genBlocksWord_drift_le_sorted a b (by omega) hb U V hdet_nn s⟩

private theorem asyncBlocksWord_base_eq (w : List Bool) :
    asyncBlocksWord [false] [true] w = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [asyncBlocksWord, genBlocksWord, ih]

private theorem shortcutOnes_eq_count_true (w : List Bool) :
    shortcutOnes w = w.count true := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [shortcutOnes, ih, add_comm]

private theorem shortcutWordDrift_replicate_true (A : ℕ) :
    shortcutWordDrift (List.replicate A true) = 3 ^ A - 2 ^ A := by
  induction A with
  | zero => simp [shortcutWordDrift]
  | succ A ih =>
    have h23 : 2 ^ A ≤ 3 ^ A := Nat.pow_le_pow_left (by decide) A
    have hones : shortcutOnes (List.replicate A true) = A := by
      simp [shortcutOnes_eq_count_true]
    rw [List.replicate_succ, shortcutWordDrift, hones, ih]
    have h1 : 3 ^ A + 2 * (3 ^ A - 2 ^ A) = 3 ^ (A + 1) - 2 ^ (A + 1) := by
      rw [pow_succ 3 A, pow_succ 2 A]
      omega
    exact h1

private theorem shortcutWordDrift_replicate_false_append (p : ℕ) (u : List Bool) :
    shortcutWordDrift (List.replicate p false ++ u) = 2 ^ p * shortcutWordDrift u := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.replicate_succ, List.cons_append, shortcutWordDrift, ih, pow_succ]
    ring

private theorem shortcutWordDrift_replicate_true_append_false (A p : ℕ) :
    shortcutWordDrift (List.replicate A true ++ List.replicate p false) = 3 ^ A - 2 ^ A := by
  rw [shortcutWordDrift_append, shortcutOnes_eq_count_true, List.count_replicate,
    ite_eq_right (by decide),
    pow_zero, one_mul, show shortcutWordDrift (List.replicate p false) = 0 by
      induction p with
      | zero => rfl
      | succ p ih => simp [List.replicate_succ, shortcutWordDrift, ih],
    mul_zero, add_zero, shortcutWordDrift_replicate_true]

private theorem bool_list_count_add_length (l : List Bool) :
    l.count false + l.count true = l.length := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    cases b
    · rw [List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true), List.length_cons]
      omega
    · rw [List.count_cons_of_ne (by decide : true ≠ false), List.count_cons_self, List.length_cons]
      omega

/-- **Classical Halbeisen–Hungerbühler (1997) Level-0 Corollary:**
specializing `sternBrocot_halbeisen_hungerbuhler_envelope` to Level 0 (`U = [0], V = [1]`)
yields the sharp extremal bounds `3^A - 2^A ≤ drift(w) ≤ 2^(S - A) * (3^A - 2^A)` for all words `w`. -/
theorem halbeisen_hungerbuhler_level0_corollary (w : List Bool) :
    3 ^ shortcutOnes w - 2 ^ shortcutOnes w ≤ shortcutWordDrift w ∧
    shortcutWordDrift w ≤ 2 ^ (w.length - shortcutOnes w) * (3 ^ shortcutOnes w - 2 ^ shortcutOnes w) := by
  have henv := sternBrocot_halbeisen_hungerbuhler_envelope (2 : ℤ) (3 : ℤ) (by decide) (by decide)
    [false] [true] (Or.inl .base) w
  rw [asyncBlocksWord_base_eq, asyncBlocksWord_base_eq, asyncBlocksWord_base_eq,
    genHornerDrift_two_three, genHornerDrift_two_three, genHornerDrift_two_three] at henv
  have hlo : shortcutWordDrift (List.replicate (w.count true) true ++ List.replicate (w.count false) false) ≤
      shortcutWordDrift w := by exact_mod_cast henv.1
  have hhi : shortcutWordDrift w ≤
      shortcutWordDrift (List.replicate (w.count false) false ++ List.replicate (w.count true) true) := by
    exact_mod_cast henv.2
  rw [shortcutWordDrift_replicate_true_append_false, ← shortcutOnes_eq_count_true] at hlo
  rw [shortcutWordDrift_replicate_false_append, shortcutWordDrift_replicate_true,
    ← shortcutOnes_eq_count_true] at hhi
  have hcount := bool_list_count_add_length w
  have hsub : w.count false = w.length - shortcutOnes w := by
    rw [shortcutOnes_eq_count_true]; omega
  rw [hsub] at hhi
  exact ⟨hlo, hhi⟩

end CollatzAnalytic.AffineSternBrocotCocycle

/- APAF Bioinformatics | AffineSternBrocotCocycle.lean | Approved | 2026-12-26 -/
