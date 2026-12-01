/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AsyncSmoothDetFloor
import CollatzAnalytic.SynchronousBlockSubshiftClosure

/-!
# Universal `ℤ[a, b]` Affine Cocycles and Stern–Brocot Determinant Theory Beyond `3x + 1`

Lifts the asynchronous determinant identity, commutator sorting law, adjacent-swap formula,
and Stern–Brocot `{a, b}`-smoothness theorem from `(2, 3)` to **arbitrary** commutative rings
`R` and elements `a, b : R` (in particular the universal polynomial ring `ℤ[a, b]`):

1. **Universal `CommRing R` Cocycle & Determinant Identity (`genHornerDrift_append`,
   `genAsyncBlocksWord_det_identity`, `genHornerDrift_commutator`):**
   - `genHornerDrift a b (u ++ v) = b ^ |v|₁ * genHornerDrift a b u + a ^ |u| * genHornerDrift a b v`
   - `(a^|U| - b^|U|₁) * C_{a,b}(W_{U,V}(s)) - C_{a,b}(U) * (a^|w| - b^|w|₁) = det_{a,b}(U,V) * Q_{U,V}^{(a,b)}(s)`
   - `C_{a,b}(U ++ V) - C_{a,b}(V ++ U) = det_{a,b}(U, V)`
2. **Universal Stern–Brocot `{a, b}`-Smoothness (`genStammerDet_base`,
   `genStammerDet_sternBrocot_recurrences`, `lowerSternBrocotPair_genStammerDet`,
   `upperSternBrocotPair_genStammerDet`):**
   For every pair in the lower (resp. upper) Stern–Brocot tree:
   `genStammerDet a b U V = (a - 1) * a ^ (|V| - 1) * b ^ |U|₁`
   (resp. `(a - 1) * a ^ (|U| - 1) * b ^ (|V|₁ - 1)`), with specialization `(2, 3)` recovering
   `listStammerDet` (`genHornerDrift_two_three`, `genStammerDet_two_three`).
3. **Universal Adjacent-Swap Difference (`genHornerDrift_adjacent_swap`):**
   `C_{a,b}(u ++ [0, 1] ++ v) - C_{a,b}(u ++ [1, 0] ++ v) = (a - 1) * a ^ |u| * b ^ |v|₁`.
4. **Universal `(a, b, c)` Generalized Affine Map Divisibility Floor & Real-Cycle Sharpness
   (`gen_async_sternBrocot_divisibility_floor`, `gen_affine_sharpness_witnesses`):**
   Proves universal Stern–Brocot boundary divisibility for any coprime integer map
   `(b x + c) / a` (`IsCoprime a b`), paired with exact integer cycles for `3x - 1` (`{5, 7, 10}`),
   `5x + 1` (`13`), and `3x + 5` (`23`).
-/

namespace CollatzAnalytic.AffineSternBrocotCocycle

open CollatzLean
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.AsyncSmoothDetFloor

/-! ## 1. Universal `CommRing R` Cocycle, Determinant Identity & Commutator Law -/

/-- Generalized Horner drift cocycle `C_{a,b}(w)` over an arbitrary commutative ring `R`. -/
-- [Manuscript: Section 6, Eq. (gen-drift) (sec:gen-ab)]
def genHornerDrift {R : Type*} [CommRing R] (a b : R) : List Bool → R
  | [] => 0
  | false :: bs => a * genHornerDrift a b bs
  | true :: bs => b ^ shortcutOnes bs + a * genHornerDrift a b bs

/-- Exact affine concatenation law for `genHornerDrift` over any `CommRing R`. -/
-- [Manuscript: Section 6, Proposition 6.1(1) (prop:gen-cocycle)]
theorem genHornerDrift_append {R : Type*} [CommRing R] (a b : R) (u v : List Bool) :
    genHornerDrift a b (u ++ v) =
      b ^ shortcutOnes v * genHornerDrift a b u + a ^ u.length * genHornerDrift a b v := by
  induction u with
  | nil =>
    simp [genHornerDrift]
  | cons x xs ih =>
    cases x
    · simp only [List.cons_append, genHornerDrift, List.length_cons, pow_succ, ih]
      ring
    · simp only [List.cons_append, genHornerDrift, List.length_cons, shortcutOnes_append,
        pow_add, pow_succ, ih]
      ring

/-- Generalized stammering determinant `det_{a,b}(U, V)` over any `CommRing R`. -/
-- [Manuscript: Section 6, Eq. (gen-det) (sec:gen-ab)]
def genStammerDet {R : Type*} [CommRing R] (a b : R) (U V : List Bool) : R :=
  (a ^ U.length - b ^ shortcutOnes U) * genHornerDrift a b V -
    (a ^ V.length - b ^ shortcutOnes V) * genHornerDrift a b U

/-- Generalized asynchronous selector polynomial `Q_{U,V}^{(a,b)}(s)` over any `CommRing R`. -/
def genAsyncSelPoly {R : Type*} [CommRing R] (a b : R) (U V : List Bool) : List Bool → R
  | [] => 0
  | false :: bs => a ^ U.length * genAsyncSelPoly a b U V bs
  | true :: bs => b ^ shortcutOnes (asyncBlocksWord U V bs) + a ^ V.length * genAsyncSelPoly a b U V bs

/-- **Universal `R`-Algebra Asynchronous Determinant Identity:**
for any commutative ring `R`, any `a, b : R`, and any `U, V, s : List Bool`,
`(a^|U| - b^|U|₁) * C_{a,b}(W_{U,V}(s)) - C_{a,b}(U) * (a^|w| - b^|w|₁) = det_{a,b}(U, V) * Q_{U,V}^{(a,b)}(s)`. -/
-- [Manuscript: Section 6, Theorem 6.2(1) (thm:gen-sb-smooth)]
theorem genAsyncBlocksWord_det_identity {R : Type*} [CommRing R] (a b : R)
    (U V s : List Bool) :
    (a ^ U.length - b ^ shortcutOnes U) * genHornerDrift a b (asyncBlocksWord U V s) -
      genHornerDrift a b U *
        (a ^ (asyncBlocksWord U V s).length - b ^ shortcutOnes (asyncBlocksWord U V s)) =
      genStammerDet a b U V * genAsyncSelPoly a b U V s := by
  induction s with
  | nil =>
    simp [asyncBlocksWord, genBlocksWord, genHornerDrift, shortcutOnes, genAsyncSelPoly]
  | cons x xs ih =>
    set t := asyncBlocksWord U V xs
    have hlen_t : t.length = (asyncBlocksWord U V xs).length := rfl
    have hones_t : shortcutOnes t = shortcutOnes (asyncBlocksWord U V xs) := rfl
    cases x
    · have hw : asyncBlocksWord U V (false :: xs) = U ++ t := rfl
      rw [hw, List.length_append, shortcutOnes_append, genHornerDrift_append,
        genAsyncSelPoly, pow_add, pow_add]
      have hcalc :
          (a ^ U.length - b ^ shortcutOnes U) *
              (b ^ shortcutOnes t * genHornerDrift a b U + a ^ U.length * genHornerDrift a b t) -
            genHornerDrift a b U *
              (a ^ U.length * a ^ t.length - b ^ shortcutOnes U * b ^ shortcutOnes t) =
          a ^ U.length *
            ((a ^ U.length - b ^ shortcutOnes U) * genHornerDrift a b t -
              genHornerDrift a b U * (a ^ t.length - b ^ shortcutOnes t)) := by
        ring
      rw [hcalc, ih]
      ring
    · have hw : asyncBlocksWord U V (true :: xs) = V ++ t := rfl
      rw [hw, List.length_append, shortcutOnes_append, genHornerDrift_append,
        genAsyncSelPoly, pow_add, pow_add]
      have hcalc :
          (a ^ U.length - b ^ shortcutOnes U) *
              (b ^ shortcutOnes t * genHornerDrift a b V + a ^ V.length * genHornerDrift a b t) -
            genHornerDrift a b U *
              (a ^ V.length * a ^ t.length - b ^ shortcutOnes V * b ^ shortcutOnes t) =
          genStammerDet a b U V * b ^ shortcutOnes t +
            a ^ V.length *
              ((a ^ U.length - b ^ shortcutOnes U) * genHornerDrift a b t -
                genHornerDrift a b U * (a ^ t.length - b ^ shortcutOnes t)) := by
        unfold genStammerDet
        ring
      rw [hcalc, ih]
      ring

/-- **Universal Commutator Sorting Law over `CommRing R`:**
`C_{a,b}(U ++ V) - C_{a,b}(V ++ U) = det_{a,b}(U, V)`. -/
-- [Manuscript: Section 6, Proposition 6.1(2) (prop:gen-cocycle)]
theorem genHornerDrift_commutator {R : Type*} [CommRing R] (a b : R) (U V : List Bool) :
    genHornerDrift a b (U ++ V) - genHornerDrift a b (V ++ U) = genStammerDet a b U V := by
  rw [genHornerDrift_append, genHornerDrift_append]
  unfold genStammerDet
  ring

/-! ## 2. Universal Stern–Brocot `{a, b}`-Smoothness Over Any `CommRing R` -/

/-- Exact base determinant over any commutative ring `R`: `det_{a,b}(0, 1) = a - 1`. -/
theorem genStammerDet_base {R : Type*} [CommRing R] (a b : R) :
    genStammerDet a b [false] [true] = a - 1 := by
  simp [genStammerDet, genHornerDrift, shortcutOnes]

/-- **Four Universal Stern–Brocot Recurrences over `CommRing R`:**
concatenation multiplies `genStammerDet a b U V` strictly by `a^|·|` or `b^|·|₁`. -/
-- [Manuscript: Section 6, Theorem 6.2(2) (thm:gen-sb-smooth)]
theorem genStammerDet_sternBrocot_recurrences {R : Type*} [CommRing R] (a b : R)
    (U V : List Bool) :
    genStammerDet a b U (U ++ V) = a ^ U.length * genStammerDet a b U V ∧
    genStammerDet a b (U ++ V) V = b ^ shortcutOnes V * genStammerDet a b U V ∧
    genStammerDet a b U (V ++ U) = b ^ shortcutOnes U * genStammerDet a b U V ∧
    genStammerDet a b (V ++ U) V = a ^ V.length * genStammerDet a b U V := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · unfold genStammerDet
    rw [List.length_append, shortcutOnes_append, genHornerDrift_append, pow_add, pow_add]
    ring

private theorem lowerSB_len_pos {U V : List Bool} (h : IsLowerSternBrocotPair U V) :
    1 ≤ U.length ∧ 1 ≤ V.length := by
  induction h with
  | base => simp
  | left _ ih => simp; omega
  | right _ ih => simp; omega

private theorem upperSB_pos {U V : List Bool} (h : IsUpperSternBrocotPair U V) :
    1 ≤ U.length ∧ 1 ≤ shortcutOnes V := by
  induction h with
  | base => simp [shortcutOnes]
  | left _ ih => simp; omega
  | right h' ih =>
    simp only [shortcutOnes_append]
    exact ⟨ih.1, by omega⟩

/-- **Universal Lower Stern–Brocot `{a, b}`-Smoothness over `CommRing R`:**
for every consecutive lower Christoffel / Stern–Brocot pair `(U, V)`,
`genStammerDet a b U V = (a - 1) * a ^ (|V| - 1) * b ^ |U|₁`. -/
-- [Manuscript: Section 6, Theorem 6.2(3) (thm:gen-sb-smooth)]
theorem lowerSternBrocotPair_genStammerDet {R : Type*} [CommRing R] (a b : R)
    {U V : List Bool} (h : IsLowerSternBrocotPair U V) :
    genStammerDet a b U V = (a - 1) * a ^ (V.length - 1) * b ^ shortcutOnes U := by
  induction h with
  | base =>
    simp [genStammerDet_base, shortcutOnes]
  | @left U V h' ih =>
    have hrec := (genStammerDet_sternBrocot_recurrences a b U V).2.1
    rw [hrec, ih, shortcutOnes_append, pow_add]
    ring
  | @right U V h' ih =>
    have hrec := (genStammerDet_sternBrocot_recurrences a b U V).1
    have hpos := (lowerSB_len_pos h').2
    rw [hrec, ih, List.length_append, show U.length + V.length - 1 = U.length + (V.length - 1) by omega,
      pow_add]
    ring

/-- **Universal Upper Stern–Brocot `{a, b}`-Smoothness over `CommRing R`:**
for every consecutive upper Christoffel / Stern–Brocot pair `(U, V)`,
`genStammerDet a b U V = (a - 1) * a ^ (|U| - 1) * b ^ (|V|₁ - 1)`. -/
-- [Manuscript: Section 6, Theorem 6.2(3) (thm:gen-sb-smooth)]
theorem upperSternBrocotPair_genStammerDet {R : Type*} [CommRing R] (a b : R)
    {U V : List Bool} (h : IsUpperSternBrocotPair U V) :
    genStammerDet a b U V = (a - 1) * a ^ (U.length - 1) * b ^ (shortcutOnes V - 1) := by
  induction h with
  | base =>
    simp [genStammerDet_base, shortcutOnes]
  | @left U V h' ih =>
    have hrec := (genStammerDet_sternBrocot_recurrences a b U V).2.2.2
    have hpos := (upperSB_pos h').1
    rw [hrec, ih, List.length_append, show V.length + U.length - 1 = V.length + (U.length - 1) by omega,
      pow_add]
    ring
  | @right U V h' ih =>
    have hrec := (genStammerDet_sternBrocot_recurrences a b U V).2.2.1
    have hpos := (upperSB_pos h').2
    rw [hrec, ih, shortcutOnes_append,
      show shortcutOnes V + shortcutOnes U - 1 = shortcutOnes U + (shortcutOnes V - 1) by omega,
      pow_add]
    ring

/-! ## 3. Universal Adjacent-Swap Law & `(2, 3)` Collatz Specialization -/

/-- **Universal Adjacent-Swap Difference over `CommRing R`:**
`C_{a,b}(u ++ [0, 1] ++ v) - C_{a,b}(u ++ [1, 0] ++ v) = (a - 1) * a ^ |u| * b ^ |v|₁`. -/
-- [Manuscript: Section 6, Proposition 6.1(3) (prop:gen-cocycle)]
theorem genHornerDrift_adjacent_swap {R : Type*} [CommRing R] (a b : R) (u v : List Bool) :
    genHornerDrift a b (u ++ [false, true] ++ v) -
      genHornerDrift a b (u ++ [true, false] ++ v) =
      (a - 1) * a ^ u.length * b ^ shortcutOnes v := by
  rw [List.append_assoc, List.append_assoc, genHornerDrift_append, genHornerDrift_append,
    genHornerDrift_append, genHornerDrift_append]
  have h01_ones : shortcutOnes ([false, true] ++ v) = 1 + shortcutOnes v := by
    simp [shortcutOnes]
  have h10_ones : shortcutOnes ([true, false] ++ v) = 1 + shortcutOnes v := by
    simp [shortcutOnes]
  have h01_d : genHornerDrift a b [false, true] = a := by
    simp [genHornerDrift, shortcutOnes]
  have h10_d : genHornerDrift a b [true, false] = 1 := by
    simp [genHornerDrift, shortcutOnes]
  rw [h01_ones, h10_ones, h01_d, h10_d]
  simp only [List.length_cons, List.length_nil]
  ring

/-- Exact specialization bridge `genHornerDrift (2 : ℤ) (3 : ℤ) w = shortcutWordDrift w`. -/
-- [Manuscript: Section 6, Specialization Bridge (prop:gen-cocycle)]
theorem genHornerDrift_two_three (w : List Bool) :
    genHornerDrift (2 : ℤ) (3 : ℤ) w = (shortcutWordDrift w : ℤ) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [genHornerDrift, shortcutWordDrift, ih]

/-- Exact specialization bridge `genStammerDet (2 : ℤ) (3 : ℤ) U V = listStammerDet U V`. -/
-- [Manuscript: Section 6, Specialization Bridge (thm:gen-sb-smooth)]
theorem genStammerDet_two_three (U V : List Bool) :
    genStammerDet (2 : ℤ) (3 : ℤ) U V = listStammerDet U V := by
  unfold genStammerDet listStammerDet
  rw [genHornerDrift_two_three U, genHornerDrift_two_three V]

/-! ## 4. Universal `(a, b, c)` Generalized Affine Map Floor & Real-Cycle Sharpness -/

private theorem isCoprime_pow_sub_pow_left {a b : ℤ} (hcop : IsCoprime a b)
    {S A : ℕ} (hS : 1 ≤ S) (_hA : 1 ≤ A) :
    IsCoprime (a ^ S - b ^ A) a := by
  have hba : IsCoprime (b ^ A) a := hcop.symm.pow_left
  rcases hba with ⟨u, v, huv⟩
  obtain ⟨S', hS'⟩ := Nat.exists_eq_add_of_le hS
  have haS : a ^ S = a * a ^ S' := by rw [hS', add_comm, pow_succ']
  refine ⟨-u, v + u * a ^ S', ?_⟩
  calc (-u) * (a ^ S - b ^ A) + (v + u * a ^ S') * a
      = u * b ^ A + v * a + u * (a * a ^ S' - a ^ S) := by ring
    _ = 1 + u * (a * a ^ S' - a * a ^ S') := by rw [huv, haS]
    _ = 1 := by ring

private theorem isCoprime_pow_sub_pow_smooth {a b : ℤ} (hcop : IsCoprime a b)
    {S A : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (e f : ℕ) :
    IsCoprime (a ^ e * b ^ f) (a ^ S - b ^ A) := by
  have h1 : IsCoprime a (a ^ S - b ^ A) := (isCoprime_pow_sub_pow_left hcop hS hA).symm
  have h2 : IsCoprime b (a ^ S - b ^ A) := by
    have hab : IsCoprime (a ^ S) b := hcop.pow_left
    rcases hab with ⟨u, v, huv⟩
    obtain ⟨A', hA'⟩ := Nat.exists_eq_add_of_le hA
    have hbA : b ^ A = b * b ^ A' := by rw [hA', add_comm, pow_succ']
    refine ⟨v + u * b ^ A', u, ?_⟩
    calc (v + u * b ^ A') * b + u * (a ^ S - b ^ A)
        = u * a ^ S + v * b + u * (b * b ^ A' - b ^ A) := by ring
      _ = 1 + u * (b * b ^ A' - b * b ^ A') := by rw [huv, hbA]
      _ = 1 := by ring
  exact (h1.pow_left).mul_left (h2.pow_left)

private theorem genAsyncSelPoly_pos {a b : ℤ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (U V s : List Bool) (ht : true ∈ s) :
    0 < genAsyncSelPoly a b U V s := by
  induction s with
  | nil => simp at ht
  | cons x xs ih =>
    cases x
    · simp only [List.mem_cons, Bool.true_eq_false, false_or] at ht
      simp only [genAsyncSelPoly]
      exact mul_pos (pow_pos (by omega) _) (ih ht)
    · simp only [genAsyncSelPoly]
      have h1 : 0 < b ^ shortcutOnes (asyncBlocksWord U V xs) := pow_pos (by omega) _
      have hnn : ∀ l : List Bool, 0 ≤ genAsyncSelPoly a b U V l := by
        intro l; induction l with
        | nil => simp [genAsyncSelPoly]
        | cons y ys ihy =>
          cases y
          · simp only [genAsyncSelPoly]; exact mul_nonneg (pow_nonneg (by omega) _) ihy
          · simp only [genAsyncSelPoly]
            exact add_nonneg (pow_nonneg (by omega) _) (mul_nonneg (pow_nonneg (by omega) _) ihy)
      have h2 : 0 ≤ a ^ V.length * genAsyncSelPoly a b U V xs :=
        mul_nonneg (pow_nonneg (by omega) _) (hnn xs)
      omega

private theorem count_rotateWordLeft (c : Bool) (j : ℕ) (s : List Bool) :
    (rotateWordLeft j s).count c = s.count c := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    cases s with
    | nil => exact ih []
    | cons x xs =>
      simp only [rotateWordLeft, rotateWordLeft1]
      rw [ih (xs ++ [x]), List.count_append, List.count_cons, List.count_cons, List.count_nil]
      omega

/-- **Universal Coprime `(a, b, c)` Generalized Affine Stern–Brocot Floor:**
for **any** coprime integers `a ≥ 2`, `b ≥ 1` (`IsCoprime a b`), any shift `c ≠ 0`, and any
lower Stern–Brocot pair `(U, V)` (`1 ≤ |U|₁`), any solution `x_j` of the generalized periodic
cycle equation `(a^S - b^A) * x_j = c * C_{a,b}(R_j w)` satisfies the exact `{a, b}`-smooth
divisibility constraint:
`a^(|V| - 1) * b^|U|₁ ∣ (a^|U| - b^|U|₁) * x_j - c * C_{a,b}(U)`,
and whenever `a^S ≠ b^A` and `true ∈ s`, the magnitude floor
`a^(|V| - 1) * b^|U|₁ ≤ |(a^|U| - b^|U|₁) * x_j - c * C_{a,b}(U)|`. -/
-- [Manuscript: Section 6, Theorem 6.3 (thm:gen-affine-floor)]
theorem gen_async_sternBrocot_divisibility_floor
    (a b c : ℤ) (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : c ≠ 0) (hcop : IsCoprime a b)
    (U V : List Bool) (hsb : IsLowerSternBrocotPair U V) (_hU_ones : 1 ≤ shortcutOnes U)
    (s : List Bool) (hs_ne : s ≠ []) (ht : true ∈ s) (j : ℕ) (x_j : ℤ)
    (hcyc_j :
      (a ^ (asyncBlocksWord U V s).length - b ^ shortcutOnes (asyncBlocksWord U V s)) * x_j =
        c * genHornerDrift a b (asyncBlocksWord U V (rotateWordLeft j s)))
    (hD_ne :
      a ^ (asyncBlocksWord U V s).length - b ^ shortcutOnes (asyncBlocksWord U V s) ≠ 0) :
    (a ^ (V.length - 1) * b ^ shortcutOnes U) ∣
      ((a ^ U.length - b ^ shortcutOnes U) * x_j - c * genHornerDrift a b U) ∧
    a ^ (V.length - 1) * b ^ shortcutOnes U ≤
      Int.natAbs ((a ^ U.length - b ^ shortcutOnes U) * x_j - c * genHornerDrift a b U) := by
  set sj := rotateWordLeft j s
  set wj := asyncBlocksWord U V sj
  set w := asyncBlocksWord U V s
  have hlen_eq : wj.length = w.length := by
    dsimp [wj, w, sj]
    rw [asyncBlocksWord_length, asyncBlocksWord_length,
      count_rotateWordLeft false j s, count_rotateWordLeft true j s]
  have hones_eq : shortcutOnes wj = shortcutOnes w := by
    dsimp [wj, w, sj]
    rw [asyncBlocksWord_shortcutOnes, asyncBlocksWord_shortcutOnes,
      count_rotateWordLeft false j s, count_rotateWordLeft true j s]
  have hid := genAsyncBlocksWord_det_identity a b U V sj
  rw [show asyncBlocksWord U V sj = wj from rfl, hlen_eq, hones_eq] at hid
  rw [lowerSternBrocotPair_genStammerDet a b hsb] at hid
  have hmul_eq :
      (a ^ w.length - b ^ shortcutOnes w) *
          ((a ^ U.length - b ^ shortcutOnes U) * x_j - c * genHornerDrift a b U) =
        (a ^ (V.length - 1) * b ^ shortcutOnes U) *
          (c * (a - 1) * genAsyncSelPoly a b U V sj) := by
    calc
      (a ^ w.length - b ^ shortcutOnes w) *
            ((a ^ U.length - b ^ shortcutOnes U) * x_j - c * genHornerDrift a b U)
          = (a ^ U.length - b ^ shortcutOnes U) * ((a ^ w.length - b ^ shortcutOnes w) * x_j) -
              c * (genHornerDrift a b U * (a ^ w.length - b ^ shortcutOnes w)) := by ring
      _ = c * ((a ^ U.length - b ^ shortcutOnes U) * genHornerDrift a b wj -
              genHornerDrift a b U * (a ^ w.length - b ^ shortcutOnes w)) := by
            rw [hcyc_j]; ring
      _ = c * ((a - 1) * a ^ (V.length - 1) * b ^ shortcutOnes U * genAsyncSelPoly a b U V sj) := by
            rw [hid]
      _ = (a ^ (V.length - 1) * b ^ shortcutOnes U) *
            (c * (a - 1) * genAsyncSelPoly a b U V sj) := by ring
  have hw_len_pos : 1 ≤ w.length := by
    have hU_len_pos := (lowerSB_len_pos hsb).1
    have hV_len_pos := (lowerSB_len_pos hsb).2
    have hcnt : 1 ≤ s.count false + s.count true := by
      cases s with
      | nil => contradiction
      | cons x xs => cases x <;> simp <;> omega
    dsimp [w]; rw [asyncBlocksWord_length]; nlinarith
  have hw_ones_pos : 1 ≤ shortcutOnes w := by
    have hct : 1 ≤ s.count true := by
      clear * - ht; induction s with
      | nil => simp at ht
      | cons x xs ih =>
        cases x
        · simp only [List.mem_cons, Bool.true_eq_false, false_or] at ht
          simp [ih ht]
        · simp
    have hV_ones : 1 ≤ shortcutOnes V := by
      clear * - hsb; induction hsb with
      | base => simp [shortcutOnes]
      | left _ ih => exact ih
      | right _ ih => simp [shortcutOnes_append]; omega
    dsimp [w]; rw [asyncBlocksWord_shortcutOnes]; nlinarith
  have hcop_pow : IsCoprime (a ^ (V.length - 1) * b ^ shortcutOnes U)
      (a ^ w.length - b ^ shortcutOnes w) :=
    isCoprime_pow_sub_pow_smooth hcop hw_len_pos hw_ones_pos (V.length - 1) (shortcutOnes U)
  have hdvd : (a ^ (V.length - 1) * b ^ shortcutOnes U) ∣
      ((a ^ U.length - b ^ shortcutOnes U) * x_j - c * genHornerDrift a b U) := by
    refine hcop_pow.dvd_of_dvd_mul_left ?_
    exact ⟨c * (a - 1) * genAsyncSelPoly a b U V sj, hmul_eq⟩
  have hht_sj : true ∈ sj := by
    dsimp [sj]
    clear * - ht
    induction j generalizing s with
    | zero => exact ht
    | succ j ih =>
      cases s with
      | nil => simp at ht
      | cons x xs =>
        simp only [rotateWordLeft, rotateWordLeft1]
        apply ih
        simp only [List.mem_cons] at ht
        rcases ht with hEq | hmem
        · subst hEq; simp
        · simp [hmem]
  have hsel_pos : 0 < genAsyncSelPoly a b U V sj := genAsyncSelPoly_pos ha hb U V sj hht_sj
  have hne0 : (a ^ U.length - b ^ shortcutOnes U) * x_j - c * genHornerDrift a b U ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul_eq
    have ha1 : a - 1 ≠ 0 := by omega
    have hsm_pos : a ^ (V.length - 1) * b ^ shortcutOnes U ≠ 0 := by positivity
    have hprod_ne : (a ^ (V.length - 1) * b ^ shortcutOnes U) *
        (c * (a - 1) * genAsyncSelPoly a b U V sj) ≠ 0 := by
      apply mul_ne_zero hsm_pos
      apply mul_ne_zero (mul_ne_zero hc ha1) (ne_of_gt hsel_pos)
    exact hprod_ne hmul_eq.symm
  refine ⟨hdvd, ?_⟩
  rcases hdvd with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hq
    exact hne0 hq
  have hsm_nn : 0 ≤ a ^ (V.length - 1) * b ^ shortcutOnes U := by positivity
  calc a ^ (V.length - 1) * b ^ shortcutOnes U
      ≤ (a ^ (V.length - 1) * b ^ shortcutOnes U) * Int.natAbs q := by
        have h1 : (1 : ℤ) ≤ (Int.natAbs q : ℤ) := by omega
        nlinarith
    _ = Int.natAbs (a ^ (V.length - 1) * b ^ shortcutOnes U) * Int.natAbs q := by
        rw [Int.natAbs_of_nonneg hsm_nn]
    _ = Int.natAbs ((a ^ (V.length - 1) * b ^ shortcutOnes U) * q) := by
        rw [← Nat.cast_mul, ← Int.natAbs_mul]
    _ = Int.natAbs ((a ^ U.length - b ^ shortcutOnes U) * x_j - c * genHornerDrift a b U) := by
        rw [← hq]

/-- **Sharpness Witnesses with Actual Integer Cycles (`3x - 1`, `5x + 1`, `3x + 5`):**
1. `3x - 1` (`a=2, b=3, c=-1`, `w = 110`): `(2^3 - 3^2) * 5 = (-1) * C_{2,3}(110)` (`{5, 7, 10}`).
2. `5x + 1` (`a=2, b=5, c=1`, `w = 1110000`): `(2^7 - 5^3) * 13 = 1 * C_{2,5}(1110000)` (`13`).
3. `3x + 5` (`a=2, b=3, c=5`, `w = 11010`): `(2^5 - 3^3) * 23 = 5 * C_{2,3}(11010)` (`23`). -/
-- [Manuscript: Section 6, Sharpness Witnesses (cor:gen-sharpness)]
theorem gen_affine_sharpness_witnesses :
    (((2 : ℤ) ^ ([true, true, false] : List Bool).length -
        (3 : ℤ) ^ shortcutOnes [true, true, false]) * 5 =
      (-1 : ℤ) * genHornerDrift (2 : ℤ) (3 : ℤ) [true, true, false]) ∧
    (((2 : ℤ) ^ ([true, true, true, false, false, false, false] : List Bool).length -
        (5 : ℤ) ^ shortcutOnes [true, true, true, false, false, false, false]) * 13 =
      (1 : ℤ) * genHornerDrift (2 : ℤ) (5 : ℤ) [true, true, true, false, false, false, false]) ∧
    (((2 : ℤ) ^ ([true, true, false, true, false] : List Bool).length -
        (3 : ℤ) ^ shortcutOnes [true, true, false, true, false]) * 23 =
      (5 : ℤ) * genHornerDrift (2 : ℤ) (3 : ℤ) [true, true, false, true, false]) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end CollatzAnalytic.AffineSternBrocotCocycle

#print axioms CollatzAnalytic.AffineSternBrocotCocycle.genHornerDrift_append
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.genAsyncBlocksWord_det_identity
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.genHornerDrift_commutator
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.genStammerDet_base
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.genStammerDet_sternBrocot_recurrences
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.lowerSternBrocotPair_genStammerDet
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.upperSternBrocotPair_genStammerDet
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.genHornerDrift_adjacent_swap
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.genHornerDrift_two_three
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.genStammerDet_two_three
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.gen_async_sternBrocot_divisibility_floor
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.gen_affine_sharpness_witnesses
