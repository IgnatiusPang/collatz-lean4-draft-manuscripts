import CollatzAnalytic.CyclicShiftHornerResultant

/-!
# Phase 59 Milestone 2a: `3 × 3` Multi-Shift Cubic Resultants & Cycle Dichotomy

Extends `CollatzAnalytic.CyclicShiftHornerResultant` (`2 × 2` `(2^S - 3^A)^2 ∣ det`) to the
un-eliminated `3 × 3` adjacent-shift circulant matrix `circShift3 S w a b c` with rows
`[C_i, C_{i+1}, C_{i+2}]` (`i ∈ {a, b, c}`):

1. **Exact Cubic Determinant Identities (`four_mul_circShift3_det_00_10_01`,
   `four_mul_circShift3_det_01_10_11`):**
   On `(00, 10, 01)` transitions: `4 * det = C_a * (2 * C_b + D) * (C_c + D)`.
   On `(01, 10, 11)` transitions:
   `4 * det = 6 C_a C_b C_c + 5 C_a C_b D + 2 C_a C_c D + 2 C_a D^2 + C_b D^2 - C_c D^2`.
2. **Cubic Cycle Divisibility & `-17` Non-Vacuity (`dvd_wordC_imp_circShift3_cube_dvd`):**
   Every `S`-periodic word with `(2^S - 3^A) ∣ wordC S w` forces `(2^S - 3^A)^3 ∣ det(circShift3)`
   for all `a, b, c`, witnessed non-vacuously at `-17` (`D = -139`, `(-139)^3 ∣ det ≠ 0`).
3. **Positive Cycle Dichotomy (`integer_cycle_circShift3_dichotomy`):**
   Every `S`-periodic positive integer trajectory (`1 ≤ S`, `3^A < 2^S`) EITHER lies in the
   trivial `[1, 2]` cycle (`x 0 = 1 ∨ x 0 = 2`, where `det = 0` identically for all `a, b, c`)
   OR admits concrete indices `a, b, c` with **`0 < det(circShift3 S w a b c)` AND
   `(2^S - 3^A)^3 ∣ det(circShift3 S w a b c)`**, while breaking on both `ghostWord57` (`5/7`)
   and `minusCycle5Word` (`3n - 1` at `5`).
-/

namespace CollatzAnalytic.CubicShiftHornerResultant

open scoped BigOperators
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CyclicShiftHornerResultant

/-- Un-eliminated `3 × 3` adjacent-shift circulant submatrix
    `!![C_a, C_{a+1}, C_{a+2}; C_b, C_{b+1}, C_{b+2}; C_c, C_{c+1}, C_{c+2}]`. -/
def circShift3 (S : ℕ) (w : ℕ → Bool) (a b c : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    let r0 := match i with | 0 => a | 1 => b | 2 => c
    (wordC S (rotateWord (r0 + j.val) w) : ℤ)

private lemma wordC_rotate_step_two {S : ℕ} (w : ℕ → Bool) (h_per : ∀ k, w (k + S) = w k) (j : ℕ) :
    4 * (wordC S (rotateWord (j + 2) w) : ℤ) =
      (if w j then 3 else 1) * (if w (j + 1) then 3 else 1) * (wordC S (rotateWord j w) : ℤ) +
        ((if w (j + 1) then 3 else 1) * (if w j then (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w else 0) +
          2 * (if w (j + 1) then (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w else 0)) := by
  have h1 := wordC_rotate_step w h_per j
  have h2 := wordC_rotate_step w h_per (j + 1)
  rw [show j + 1 + 1 = j + 2 by omega] at h2
  linarith [congrArg ((if w (j + 1) then (3 : ℤ) else 1) * ·) h1,
    congrArg (2 * ·) h2]

private lemma wordC_rotate_step_mul2 {S : ℕ} (w : ℕ → Bool) (h_per : ∀ k, w (k + S) = w k) (j : ℕ) :
    2 * (wordC S (rotateWord (j + 1) w) : ℤ) =
      (if w j then 3 else 1) * (wordC S (rotateWord j w) : ℤ) +
        (if w j then (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w else 0) :=
  wordC_rotate_step w h_per j

/-- **Closed-Form `3 × 3` Circulant Determinant on `(00, 10, 01)`:**
    `4 * det(circShift3 S w a b c) = C_a * (2 * C_b + D) * (C_c + D)`. -/
theorem four_mul_circShift3_det_00_10_01 {S : ℕ} (w : ℕ → Bool) (h_per : ∀ k, w (k + S) = w k)
    {a b c : ℕ} (ha0 : w a = false) (ha1 : w (a + 1) = false)
    (hb0 : w b = true) (hb1 : w (b + 1) = false)
    (hc0 : w c = false) (hc1 : w (c + 1) = true) :
    4 * (circShift3 S w a b c).det =
      (wordC S (rotateWord a w) : ℤ) *
        (2 * (wordC S (rotateWord b w) : ℤ) + ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w)) *
        ((wordC S (rotateWord c w) : ℤ) + ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w)) := by
  have ha_1 := wordC_rotate_step_mul2 w h_per a
  have ha_2 := wordC_rotate_step_two w h_per a
  have hb_1 := wordC_rotate_step_mul2 w h_per b
  have hb_2 := wordC_rotate_step_two w h_per b
  have hc_1 := wordC_rotate_step_mul2 w h_per c
  have hc_2 := wordC_rotate_step_two w h_per c
  simp only [ha0, ha1, hb0, hb1, hc0, hc1, Bool.false_eq_true, ↓reduceIte] at ha_1 ha_2 hb_1 hb_2 hc_1 hc_2
  rw [circShift3, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero]
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w
  set Ca : ℤ := (wordC S (rotateWord a w) : ℤ)
  set Ca1 : ℤ := (wordC S (rotateWord (a + 1) w) : ℤ)
  set Ca2 : ℤ := (wordC S (rotateWord (a + 2) w) : ℤ)
  set Cb : ℤ := (wordC S (rotateWord b w) : ℤ)
  set Cb1 : ℤ := (wordC S (rotateWord (b + 1) w) : ℤ)
  set Cb2 : ℤ := (wordC S (rotateWord (b + 2) w) : ℤ)
  set Cc : ℤ := (wordC S (rotateWord c w) : ℤ)
  set Cc1 : ℤ := (wordC S (rotateWord (c + 1) w) : ℤ)
  set Cc2 : ℤ := (wordC S (rotateWord (c + 2) w) : ℤ)
  have h8 :
      8 * (Ca * Cb1 * Cc2 + Ca1 * Cb2 * Cc + Ca2 * Cb * Cc1 -
        Ca * Cb2 * Cc1 - Ca1 * Cb * Cc2 - Ca2 * Cb1 * Cc) =
      Ca * (2 * Cb1) * (4 * Cc2) + (2 * Ca1) * (4 * Cb2) * Cc + (4 * Ca2) * Cb * (2 * Cc1) -
        Ca * (4 * Cb2) * (2 * Cc1) - (2 * Ca1) * Cb * (4 * Cc2) - (4 * Ca2) * (2 * Cb1) * Cc := by ring
  rw [ha_1, ha_2, hb_1, hb_2, hc_1, hc_2] at h8
  have hlin : 2 * (4 * (Ca * Cb1 * Cc2 + Ca1 * Cb2 * Cc + Ca2 * Cb * Cc1 -
      Ca * Cb2 * Cc1 - Ca1 * Cb * Cc2 - Ca2 * Cb1 * Cc)) =
      2 * (Ca * (2 * Cb + D) * (Cc + D)) := by
    calc
      2 * (4 * (Ca * Cb1 * Cc2 + Ca1 * Cb2 * Cc + Ca2 * Cb * Cc1 -
          Ca * Cb2 * Cc1 - Ca1 * Cb * Cc2 - Ca2 * Cb1 * Cc))
          = 8 * (Ca * Cb1 * Cc2 + Ca1 * Cb2 * Cc + Ca2 * Cb * Cc1 -
              Ca * Cb2 * Cc1 - Ca1 * Cb * Cc2 - Ca2 * Cb1 * Cc) := by ring
      _ = _ := h8
      _ = 2 * (Ca * (2 * Cb + D) * (Cc + D)) := by ring
  linarith

/-- **Closed-Form `3 × 3` Circulant Determinant on `(01, 10, 11)`:**
    `4 * det = 6 C_a C_b C_c + 5 C_a C_b D + 2 C_a C_c D + 2 C_a D^2 + C_b D^2 - C_c D^2`. -/
theorem four_mul_circShift3_det_01_10_11 {S : ℕ} (w : ℕ → Bool) (h_per : ∀ k, w (k + S) = w k)
    {a b c : ℕ} (ha0 : w a = false) (ha1 : w (a + 1) = true)
    (hb0 : w b = true) (hb1 : w (b + 1) = false)
    (hc0 : w c = true) (hc1 : w (c + 1) = true) :
    4 * (circShift3 S w a b c).det =
      6 * (wordC S (rotateWord a w) : ℤ) * (wordC S (rotateWord b w) : ℤ) *
          (wordC S (rotateWord c w) : ℤ) +
        5 * (wordC S (rotateWord a w) : ℤ) * (wordC S (rotateWord b w) : ℤ) *
          ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) +
        2 * (wordC S (rotateWord a w) : ℤ) * (wordC S (rotateWord c w) : ℤ) *
          ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) +
        2 * (wordC S (rotateWord a w) : ℤ) * ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ^ 2 +
        (wordC S (rotateWord b w) : ℤ) * ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ^ 2 -
        (wordC S (rotateWord c w) : ℤ) * ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ^ 2 := by
  have ha_1 := wordC_rotate_step_mul2 w h_per a
  have ha_2 := wordC_rotate_step_two w h_per a
  have hb_1 := wordC_rotate_step_mul2 w h_per b
  have hb_2 := wordC_rotate_step_two w h_per b
  have hc_1 := wordC_rotate_step_mul2 w h_per c
  have hc_2 := wordC_rotate_step_two w h_per c
  simp only [ha0, ha1, hb0, hb1, hc0, hc1, Bool.false_eq_true, ↓reduceIte] at ha_1 ha_2 hb_1 hb_2 hc_1 hc_2
  rw [circShift3, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero]
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w
  set Ca : ℤ := (wordC S (rotateWord a w) : ℤ)
  set Ca1 : ℤ := (wordC S (rotateWord (a + 1) w) : ℤ)
  set Ca2 : ℤ := (wordC S (rotateWord (a + 2) w) : ℤ)
  set Cb : ℤ := (wordC S (rotateWord b w) : ℤ)
  set Cb1 : ℤ := (wordC S (rotateWord (b + 1) w) : ℤ)
  set Cb2 : ℤ := (wordC S (rotateWord (b + 2) w) : ℤ)
  set Cc : ℤ := (wordC S (rotateWord c w) : ℤ)
  set Cc1 : ℤ := (wordC S (rotateWord (c + 1) w) : ℤ)
  set Cc2 : ℤ := (wordC S (rotateWord (c + 2) w) : ℤ)
  have h8 :
      8 * (Ca * Cb1 * Cc2 + Ca1 * Cb2 * Cc + Ca2 * Cb * Cc1 -
        Ca * Cb2 * Cc1 - Ca1 * Cb * Cc2 - Ca2 * Cb1 * Cc) =
      Ca * (2 * Cb1) * (4 * Cc2) + (2 * Ca1) * (4 * Cb2) * Cc + (4 * Ca2) * Cb * (2 * Cc1) -
        Ca * (4 * Cb2) * (2 * Cc1) - (2 * Ca1) * Cb * (4 * Cc2) - (4 * Ca2) * (2 * Cb1) * Cc := by ring
  rw [ha_1, ha_2, hb_1, hb_2, hc_1, hc_2] at h8
  have hlin : 2 * (4 * (Ca * Cb1 * Cc2 + Ca1 * Cb2 * Cc + Ca2 * Cb * Cc1 -
      Ca * Cb2 * Cc1 - Ca1 * Cb * Cc2 - Ca2 * Cb1 * Cc)) =
      2 * (6 * Ca * Cb * Cc + 5 * Ca * Cb * D + 2 * Ca * Cc * D +
        2 * Ca * D ^ 2 + Cb * D ^ 2 - Cc * D ^ 2) := by
    calc
      2 * (4 * (Ca * Cb1 * Cc2 + Ca1 * Cb2 * Cc + Ca2 * Cb * Cc1 -
          Ca * Cb2 * Cc1 - Ca1 * Cb * Cc2 - Ca2 * Cb1 * Cc))
          = 8 * (Ca * Cb1 * Cc2 + Ca1 * Cb2 * Cc + Ca2 * Cb * Cc1 -
              Ca * Cb2 * Cc1 - Ca1 * Cb * Cc2 - Ca2 * Cb1 * Cc) := by ring
      _ = _ := h8
      _ = 2 * (6 * Ca * Cb * Cc + 5 * Ca * Cb * D + 2 * Ca * Cc * D +
            2 * Ca * D ^ 2 + Cb * D ^ 2 - Cc * D ^ 2) := by ring
  linarith

/-- **General Cubic Resultant Divisibility:** whenever `(2^S - 3^A) ∣ wordC S w` (`1 ≤ S`,
    `w` `S`-periodic), `(2^S - 3^A) ^ 3 ∣ (circShift3 S w a b c).det` for ALL `a, b, c : ℕ`. -/
theorem dvd_wordC_imp_circShift3_cube_dvd {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (h_per : ∀ k, w (k + S) = w k)
    (hdvd : ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ (wordC S w : ℤ))
    (a b c : ℕ) :
    ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ^ 3 ∣ (circShift3 S w a b c).det := by
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w
  have dvd_shift : ∀ r : ℕ, ∃ y : ℤ, (wordC S (rotateWord r w) : ℤ) = D * y := by
    intro r
    exact (dvd_wordC_rotate_iff hS w h_per r).mpr hdvd
  obtain ⟨ya, hya⟩ := dvd_shift a
  obtain ⟨ya1, hya1⟩ := dvd_shift (a + 1)
  obtain ⟨ya2, hya2⟩ := dvd_shift (a + 2)
  obtain ⟨yb, hyb⟩ := dvd_shift b
  obtain ⟨yb1, hyb1⟩ := dvd_shift (b + 1)
  obtain ⟨yb2, hyb2⟩ := dvd_shift (b + 2)
  obtain ⟨yc, hyc⟩ := dvd_shift c
  obtain ⟨yc1, hyc1⟩ := dvd_shift (c + 1)
  obtain ⟨yc2, hyc2⟩ := dvd_shift (c + 2)
  rw [circShift3, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero]
  rw [hya, hya1, hya2, hyb, hyb1, hyb2, hyc, hyc1, hyc2]
  refine ⟨ya * yb1 * yc2 + ya1 * yb2 * yc + ya2 * yb * yc1 -
      ya * yb2 * yc1 - ya1 * yb * yc2 - ya2 * yb1 * yc, ?_⟩
  ring

/-- Canonical `11`-periodic signed Collatz cycle word at `-17` (`S = 11, A = 7, D = -139`). -/
def minus17Word : ℕ → Bool
  | k =>
    let r := k % 11
    (r == 0) || (r == 1) || (r == 2) || (r == 3) || (r == 5) || (r == 6) || (r == 7)

/-- Explicit Non-Vacuity Witness on `-17`: `det(circShift3 11 minus17Word 8 3 4) ≠ 0` AND
    `(-139 : ℤ)^3 ∣ det(circShift3 11 minus17Word 8 3 4)`. -/
theorem minus17Word_circShift3_nonvacuity :
    (2 : ℤ) ^ 11 - (3 : ℤ) ^ onesTotal 11 minus17Word = -139 ∧
    (circShift3 11 minus17Word 8 3 4).det ≠ 0 ∧
    (((2 : ℤ) ^ 11 - (3 : ℤ) ^ onesTotal 11 minus17Word) ^ 3) ∣
      (circShift3 11 minus17Word 8 3 4).det := by
  refine ⟨by decide, by decide, by decide⟩

private lemma two_periodic_circShift3_det_eq_zero_aux {w : ℕ → Bool}
    (hw2 : ∀ k, w (k + 2) = w k) (r s : ℕ) :
    rotateWord (r + s) w = rotateWord (r % 2 + s) w := by
  have hk : ∀ q x : ℕ, w (x + 2 * q) = w x := by
    intro q
    induction q with
    | zero => intro x; simp
    | succ q ih =>
      intro x
      rw [show x + 2 * (q + 1) = (x + 2 * q) + 2 by omega, hw2, ih]
  funext j
  simp only [rotateWord]
  have hdiv : r = r % 2 + 2 * (r / 2) := by omega
  conv_lhs =>
    rw [hdiv, show j + (r % 2 + 2 * (r / 2) + s) = (j + (r % 2 + s)) + 2 * (r / 2) by omega]
  exact hk (r / 2) (j + (r % 2 + s))

/-- Every `2`-periodic word (`w (k + 2) = w k`) forces `(circShift3 S w a b c).det = 0` identically. -/
theorem two_periodic_circShift3_det_eq_zero {S : ℕ} (w : ℕ → Bool)
    (hw2 : ∀ k, w (k + 2) = w k) (a b c : ℕ) :
    (circShift3 S w a b c).det = 0 := by
  rw [circShift3, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero]
  have ha0 : rotateWord a w = rotateWord (a % 2) w := by
    simpa using two_periodic_circShift3_det_eq_zero_aux hw2 a 0
  have hb0 : rotateWord b w = rotateWord (b % 2) w := by
    simpa using two_periodic_circShift3_det_eq_zero_aux hw2 b 0
  have hc0 : rotateWord c w = rotateWord (c % 2) w := by
    simpa using two_periodic_circShift3_det_eq_zero_aux hw2 c 0
  rw [ha0, two_periodic_circShift3_det_eq_zero_aux hw2 a 1,
      two_periodic_circShift3_det_eq_zero_aux hw2 a 2,
      hb0, two_periodic_circShift3_det_eq_zero_aux hw2 b 1,
      two_periodic_circShift3_det_eq_zero_aux hw2 b 2,
      hc0, two_periodic_circShift3_det_eq_zero_aux hw2 c 1,
      two_periodic_circShift3_det_eq_zero_aux hw2 c 2]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
    simp only [ha, hb, hc] <;> ring

private lemma exists_transition_of_false_true (w : ℕ → Bool) :
    ∀ k i : ℕ, w i = false → w (i + k) = true →
      ∃ j : ℕ, i ≤ j ∧ w j = false ∧ w (j + 1) = true := by
  intro k
  induction k with
  | zero => intro i hi0 hi1; simp only [Nat.add_zero] at hi1; rw [hi0] at hi1; cases hi1
  | succ k ih =>
    intro i hi0 hik
    cases hprev : w (i + k)
    · exact ⟨i + k, by omega, hprev, hik⟩
    · exact ih i hi0 hprev

private lemma exists_transition_of_true_false (w : ℕ → Bool) :
    ∀ k i : ℕ, w i = true → w (i + k) = false →
      ∃ j : ℕ, i ≤ j ∧ w j = true ∧ w (j + 1) = false := by
  intro k
  induction k with
  | zero => intro i hi0 hi1; simp only [Nat.add_zero] at hi1; rw [hi0] at hi1; cases hi1
  | succ k ih =>
    intro i hi0 hik
    cases hprev : w (i + k)
    · exact ih i hi0 hprev
    · exact ⟨i + k, by omega, hprev, hik⟩

private lemma alternating_even_period {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (h_per : ∀ k, w (k + S) = w k) (halt : ∀ k, w (k + 1) = !(w k)) :
    ∃ m : ℕ, 1 ≤ m ∧ S = 2 * m := by
  have hflip : ∀ t : ℕ, w (0 + t) = if t % 2 = 0 then w 0 else !(w 0) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show 0 + (t + 1) = (0 + t) + 1 by omega, halt (0 + t), ih]
      rcases Nat.mod_two_eq_zero_or_one t with ht | ht
      · have ht1 : (t + 1) % 2 = 1 := by omega
        simp [ht, ht1]
      · have ht1 : (t + 1) % 2 = 0 := by omega
        simp [ht, ht1]
  have hS_eq : w (0 + S) = w 0 := h_per 0
  rw [hflip S] at hS_eq
  rcases Nat.mod_two_eq_zero_or_one S with hSev | hSodd
  · exact ⟨S / 2, by omega, by omega⟩
  · simp only [hSodd, one_ne_zero, ↓reduceIte] at hS_eq
    cases hw0 : w 0 <;> simp [hw0] at hS_eq

private lemma two_step_alt_even_eq (w : ℕ → Bool) (x : ℕ → ℕ)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (halt : ∀ k, w (k + 1) = !(w k)) (j : ℕ) :
    (4 : ℤ) * ((x (2 * j + 2) : ℤ) - (if w 0 then 1 else 2)) =
      3 * ((x (2 * j) : ℤ) - (if w 0 then 1 else 2)) := by
  have hflip : ∀ t : ℕ, w t = if t % 2 = 0 then w 0 else !(w 0) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [halt t, ih]
      rcases Nat.mod_two_eq_zero_or_one t with ht | ht
      · have ht1 : (t + 1) % 2 = 1 := by omega
        simp [ht, ht1]
      · have ht1 : (t + 1) % 2 = 0 := by omega
        simp [ht, ht1]
  have h2j : (2 * j) % 2 = 0 := by omega
  have h2j1 : (2 * j + 1) % 2 = 1 := by omega
  have hk0 := h_step (2 * j)
  have hk1 := h_step (2 * j + 1)
  have hw0 := hflip (2 * j)
  have hw1 := hflip (2 * j + 1)
  simp only [h2j, h2j1, ↓reduceIte, one_ne_zero] at hw0 hw1
  cases hb0 : w 0
  · simp only [hb0, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hw0 hw1 ⊢
    rw [hw0] at hk0; rw [hw1] at hk1
    simp only [IsCollatzStep, Bool.false_eq_true, ↓reduceIte] at hk0 hk1
    have h0z : ((2 * x (2 * j + 1) : ℕ) : ℤ) = (x (2 * j) : ℤ) := by exact_mod_cast hk0.2
    have h1z : ((2 * x (2 * j + 1 + 1) : ℕ) : ℤ) = ((3 * x (2 * j + 1) + 1 : ℕ) : ℤ) := by
      exact_mod_cast hk1.2
    push_cast at h0z h1z
    rw [show 2 * j + 2 = 2 * j + 1 + 1 by omega]
    linarith
  · simp only [hb0, ↓reduceIte, Bool.not_true] at hw0 hw1 ⊢
    rw [hw0] at hk0; rw [hw1] at hk1
    simp only [IsCollatzStep, Bool.false_eq_true, ↓reduceIte] at hk0 hk1
    have h0z : ((2 * x (2 * j + 1) : ℕ) : ℤ) = ((3 * x (2 * j) + 1 : ℕ) : ℤ) := by
      exact_mod_cast hk0.2
    have h1z : ((2 * x (2 * j + 1 + 1) : ℕ) : ℤ) = (x (2 * j + 1) : ℤ) := by exact_mod_cast hk1.2
    push_cast at h0z h1z
    rw [show 2 * j + 2 = 2 * j + 1 + 1 by omega]
    linarith

/-- **Phase 59 Milestone 2a Main Dichotomy (`3 × 3` Multi-Shift Cubic Resultant):**
    any `S`-periodic positive integer trajectory `(x, w)` (`1 ≤ S`, `3 ^ A < 2 ^ S`, `1 ≤ x k`)
    EITHER belongs to the trivial `[1, 2]` cycle (`x 0 = 1 ∨ x 0 = 2`, with `det = 0` everywhere)
    OR exhibits shifts `a, b, c : ℕ` where `0 < (circShift3 S w a b c).det` AND
    `(2^S - 3^A)^3 ∣ (circShift3 S w a b c).det`. -/
theorem integer_cycle_circShift3_dichotomy
    {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool) (h_per : ∀ k, w (k + S) = w k)
    (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k) (hx_per : ∀ k, x (k + S) = x k)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (hratio : 3 ^ onesTotal S w < 2 ^ S) :
    ((x 0 = 1 ∨ x 0 = 2) ∧ ∀ a b c : ℕ, (circShift3 S w a b c).det = 0) ∨
      (∃ a b c : ℕ, 0 < (circShift3 S w a b c).det ∧
        ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ^ 3 ∣ (circShift3 S w a b c).det) := by
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w
  have hD_pos : 0 < D := by
    have hr : (3 : ℤ) ^ onesTotal S w < (2 : ℤ) ^ S := by exact_mod_cast hratio
    dsimp [D]; omega
  have hxC : ∀ r : ℕ, (wordC S (rotateWord r w) : ℤ) = D * (x r : ℤ) := by
    intro r
    have hblk := collatz_block_eq_wordC S (rotateWord r w) (fun k => x (k + r))
      (fun k _ => by simpa [rotateWord, Nat.add_assoc, Nat.add_comm 1 r] using h_step (k + r))
    simp only [Nat.zero_add] at hblk
    have hxr : x (S + r) = x r := by rw [Nat.add_comm, hx_per]
    rw [hxr, onesTotal_rotate r S w h_per] at hblk
    have hz : ((2 ^ S * x r : ℕ) : ℤ) =
        ((3 ^ onesTotal S w * x r + wordC S (rotateWord r w) : ℕ) : ℤ) := congrArg Nat.cast hblk
    push_cast at hz
    dsimp [D]
    linarith
  have hdvd_C0 : D ∣ (wordC S w : ℤ) := ⟨(x 0 : ℤ), by simpa using hxC 0⟩
  have h_exists_true : ∃ i, i < S ∧ w i = true := by
    by_contra hnone
    have hfalse : ∀ i < S, w i = false := by
      intro i hi
      cases hwi : w i with
      | false => rfl
      | true => exfalso; exact hnone ⟨i, hi, hwi⟩
    have hA0 : onesTotal S w = 0 := by
      unfold onesTotal
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi
      simp [hfalse i (Finset.mem_range.mp hi)]
    have hC0_zero : wordC S w = 0 := by
      unfold wordC
      apply Finset.sum_eq_zero
      intro k hk
      simp [hfalse k (Finset.mem_range.mp hk)]
    have hc0z := hxC 0
    rw [rotateWord_zero, hC0_zero, Nat.cast_zero] at hc0z
    have hx0_pos : (0 : ℤ) < x 0 := by exact_mod_cast hx_pos 0
    nlinarith
  have h_exists_false : ∃ j, j < S ∧ w j = false := by
    by_contra hnone
    have htrue : ∀ j < S, w j = true := by
      intro j hj
      cases hwj : w j with
      | true => rfl
      | false => exfalso; exact hnone ⟨j, hj, hwj⟩
    have hAS : onesTotal S w = S := by
      unfold onesTotal
      rw [Finset.filter_true_of_mem (fun j hj => htrue j (Finset.mem_range.mp hj)), Finset.card_range]
    rw [hAS] at hratio
    have h2le3 : 2 ^ S ≤ 3 ^ S := Nat.pow_le_pow_left (by decide) S
    omega
  obtain ⟨i1, hi1S, hwi1⟩ := h_exists_true
  obtain ⟨j0, hj0S, hwj0⟩ := h_exists_false
  have h_trans01 : ∃ c, w c = false ∧ w (c + 1) = true := by
    rcases Nat.lt_or_ge j0 i1 with hlt | hge
    · have hw_eq : w (j0 + (i1 - j0)) = true := by rw [show j0 + (i1 - j0) = i1 by omega]; exact hwi1
      obtain ⟨c, _, hc0, hc1⟩ := exists_transition_of_false_true w (i1 - j0) j0 hwj0 hw_eq
      exact ⟨c, hc0, hc1⟩
    · have hi_add : w (j0 + (i1 + S - j0)) = true := by
        rw [show j0 + (i1 + S - j0) = i1 + S by omega, h_per, hwi1]
      obtain ⟨c, _, hc0, hc1⟩ := exists_transition_of_false_true w (i1 + S - j0) j0 hwj0 hi_add
      exact ⟨c, hc0, hc1⟩
  have h_trans10 : ∃ b, w b = true ∧ w (b + 1) = false := by
    rcases Nat.lt_or_ge i1 j0 with hlt | hge
    · have hw_eq : w (i1 + (j0 - i1)) = false := by rw [show i1 + (j0 - i1) = j0 by omega]; exact hwj0
      obtain ⟨b, _, hb0, hb1⟩ := exists_transition_of_true_false w (j0 - i1) i1 hwi1 hw_eq
      exact ⟨b, hb0, hb1⟩
    · have hj_add : w (i1 + (j0 + S - i1)) = false := by
        rw [show i1 + (j0 + S - i1) = j0 + S by omega, h_per, hwj0]
      obtain ⟨b, _, hb0, hb1⟩ := exists_transition_of_true_false w (j0 + S - i1) i1 hwi1 hj_add
      exact ⟨b, hb0, hb1⟩
  obtain ⟨c01, hc01_0, hc01_1⟩ := h_trans01
  obtain ⟨b10, hb10_0, hb10_1⟩ := h_trans10
  by_cases h00 : ∃ a00, w a00 = false ∧ w (a00 + 1) = false
  · rcases h00 with ⟨a00, ha00_0, ha00_1⟩
    right
    refine ⟨a00, b10, c01, ?_, dvd_wordC_imp_circShift3_cube_dvd hS w h_per hdvd_C0 a00 b10 c01⟩
    have hdet := four_mul_circShift3_det_00_10_01 w h_per ha00_0 ha00_1 hb10_0 hb10_1 hc01_0 hc01_1
    rw [hxC a00, hxC b10, hxC c01] at hdet
    have hxa : (0 : ℤ) < x a00 := by exact_mod_cast hx_pos a00
    have hxb : (0 : ℤ) < x b10 := by exact_mod_cast hx_pos b10
    have hxc : (0 : ℤ) < x c01 := by exact_mod_cast hx_pos c01
    have hfac : (D * (x a00 : ℤ)) * (2 * (D * (x b10 : ℤ)) + D) * ((D * (x c01 : ℤ)) + D) =
        D ^ 3 * ((x a00 : ℤ) * (2 * (x b10 : ℤ) + 1) * ((x c01 : ℤ) + 1)) := by ring
    rw [hfac] at hdet
    have hD3 : 0 < D ^ 3 := pow_pos hD_pos 3
    have hprod_pos : 0 < (x a00 : ℤ) * (2 * (x b10 : ℤ) + 1) * ((x c01 : ℤ) + 1) := by positivity
    nlinarith
  · by_cases h11 : ∃ c11, w c11 = true ∧ w (c11 + 1) = true
    · rcases h11 with ⟨c11, hc11_0, hc11_1⟩
      right
      refine ⟨c01, b10, c11, ?_, dvd_wordC_imp_circShift3_cube_dvd hS w h_per hdvd_C0 c01 b10 c11⟩
      have hdet := four_mul_circShift3_det_01_10_11 w h_per hc01_0 hc01_1 hb10_0 hb10_1 hc11_0 hc11_1
      rw [hxC c01, hxC b10, hxC c11] at hdet
      have hxa : (1 : ℤ) ≤ x c01 := by exact_mod_cast hx_pos c01
      have hxb : (1 : ℤ) ≤ x b10 := by exact_mod_cast hx_pos b10
      have hxc : (1 : ℤ) ≤ x c11 := by exact_mod_cast hx_pos c11
      have hfac :
          6 * (D * (x c01 : ℤ)) * (D * (x b10 : ℤ)) * (D * (x c11 : ℤ)) +
            5 * (D * (x c01 : ℤ)) * (D * (x b10 : ℤ)) * D +
            2 * (D * (x c01 : ℤ)) * (D * (x c11 : ℤ)) * D +
            2 * (D * (x c01 : ℤ)) * D ^ 2 +
            (D * (x b10 : ℤ)) * D ^ 2 -
            (D * (x c11 : ℤ)) * D ^ 2 =
          D ^ 3 * ((6 * (x c01 : ℤ) * (x b10 : ℤ) - 1) * (x c11 : ℤ) +
            5 * (x c01 : ℤ) * (x b10 : ℤ) + 2 * (x c01 : ℤ) * (x c11 : ℤ) +
            2 * (x c01 : ℤ) + (x b10 : ℤ)) := by ring
      rw [hfac] at hdet
      have hD3 : 0 < D ^ 3 := pow_pos hD_pos 3
      have h6ab : 1 ≤ 6 * (x c01 : ℤ) * (x b10 : ℤ) - 1 := by nlinarith
      have hpos_rhs :
          0 < (6 * (x c01 : ℤ) * (x b10 : ℤ) - 1) * (x c11 : ℤ) +
            5 * (x c01 : ℤ) * (x b10 : ℤ) + 2 * (x c01 : ℤ) * (x c11 : ℤ) +
            2 * (x c01 : ℤ) + (x b10 : ℤ) := by nlinarith
      nlinarith
    · have halt : ∀ k, w (k + 1) = !(w k) := by
        intro k
        cases hwk : w k <;> cases hwk1 : w (k + 1)
        · exfalso; exact h00 ⟨k, hwk, hwk1⟩
        · rfl
        · rfl
        · exfalso; exact h11 ⟨k, hwk, hwk1⟩
      have hw2 : ∀ k, w (k + 2) = w k := by
        intro k
        rw [show k + 2 = (k + 1) + 1 by omega, halt (k + 1), halt k, Bool.not_not]
      obtain ⟨m, hm1, hSm⟩ := alternating_even_period hS w h_per halt
      set target : ℤ := if w 0 then 1 else 2
      have hiter : ∀ j : ℕ, (4 : ℤ) ^ j * ((x (2 * j) : ℤ) - target) =
          (3 : ℤ) ^ j * ((x 0 : ℤ) - target) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have hstep_j := two_step_alt_even_eq w x h_step halt j
          change (4 : ℤ) * ((x (2 * j + 2) : ℤ) - target) =
            3 * ((x (2 * j) : ℤ) - target) at hstep_j
          calc
            (4 : ℤ) ^ (j + 1) * ((x (2 * (j + 1)) : ℤ) - target)
                = (4 : ℤ) ^ j * (4 * ((x (2 * j + 2) : ℤ) - target)) := by
                  rw [pow_succ, show 2 * (j + 1) = 2 * j + 2 by omega]; ring
            _ = (4 : ℤ) ^ j * (3 * ((x (2 * j) : ℤ) - target)) := by rw [hstep_j]
            _ = 3 * ((4 : ℤ) ^ j * ((x (2 * j) : ℤ) - target)) := by ring
            _ = 3 * ((3 : ℤ) ^ j * ((x 0 : ℤ) - target)) := by rw [ih]
            _ = (3 : ℤ) ^ (j + 1) * ((x 0 : ℤ) - target) := by rw [pow_succ]; ring
      have hm_eq := hiter m
      have hxm : x (2 * m) = x 0 := by rw [← hSm]; simpa using hx_per 0
      rw [hxm] at hm_eq
      have h4m_gt_3m : (3 : ℤ) ^ m < (4 : ℤ) ^ m := by
        have hp : 3 ^ m < 4 ^ m := Nat.pow_lt_pow_left (by decide) (by omega)
        exact_mod_cast hp
      have hx0_eq : (x 0 : ℤ) = target := by nlinarith
      have hdisj : x 0 = 1 ∨ x 0 = 2 := by
        dsimp [target] at hx0_eq
        cases hw0 : w 0
        · simp only [hw0, Bool.false_eq_true, ↓reduceIte] at hx0_eq
          right; omega
        · simp only [hw0, ↓reduceIte] at hx0_eq
          left; omega
      left
      exact ⟨hdisj, fun a b c => two_periodic_circShift3_det_eq_zero w hw2 a b c⟩

/-- **4-Foil Break 1 (`ℤ[1/6]` ghost `5/7`):** `(2^4 - 3^2)^3 = 7^3` does NOT divide
    `(circShift3 4 ghostWord57 2 1 0).det`. -/
theorem circShift3_breaks_ghostWord57 :
    ¬ (((2 : ℤ) ^ 4 - (3 : ℤ) ^ onesTotal 4 ghostWord57) ^ 3) ∣
      (circShift3 4 ghostWord57 2 1 0).det := by
  decide

/-- **4-Foil Break 2 (`3n - 1` cycle `5`):** `(2^5 - 3^3)^3 = 5^3` does NOT divide
    `(circShift3 5 minusCycle5Word 4 1 0).det`. -/
theorem circShift3_breaks_minusCycle5 :
    ¬ (((2 : ℤ) ^ 5 - (3 : ℤ) ^ onesTotal 5 minusCycle5Word) ^ 3) ∣
      (circShift3 5 minusCycle5Word 4 1 0).det := by
  decide

/-- Explicit Non-Vacuity Witness for `integer_cycle_circShift3_dichotomy` on `[1, 2]`. -/
example :
    let w : ℕ → Bool := fun k => k % 2 == 0
    ∀ a b c : ℕ, (circShift3 2 w a b c).det = 0 :=
  fun a b c => two_periodic_circShift3_det_eq_zero _ (fun k => by simp) a b c

end CollatzAnalytic.CubicShiftHornerResultant
