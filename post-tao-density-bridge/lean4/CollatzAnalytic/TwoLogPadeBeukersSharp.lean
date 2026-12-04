/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import CollatzAnalytic.TwoLogMeasureSharp
import CollatzAnalytic.LcmBoundChebyshev
import PostTaoBridge.GeomCycleParameterExplosion

/-!
# 2D Beukers–Rhin Saddle, Gear-3 `L = 27720` Chebyshev, & Unconditional `κ = 13` Measure

Implements Module 3 (Declarations 13–16) with full mathematical honesty:
13. **`beukers_rhin_2d_rational_kernel_identity`:**
    Exact 2D Beukers–Rhin rational kernel integral
    `∫ x in 0..1, ∫ y in 0..1, 1 / (2 + x + y)^2 = 2 * Real.log 3 - 3 * Real.log 2`
    together with the `[2, 3]` Laurent polynomial kernel algebraic identity.
14. **`beukers_rhin_2d_kernel_saddle_upper_bound`:**
    Uniform 2D saddle bound `135 * x * (1 - x) * y * (1 - y) ≤ (2 + x + y)^2` on `[0, 1]^2`
    paired with the unconditional rational kernel inequality `989 * (u - 2) * (3 - u) ≤ 100 * u`
    on `[2, 3]` (discriminant `-879 < 0`).
15. **`linear_form_two_log_kappa13_unconditional`:**
    Gear-3 Chebyshev identity at `L = 27720`, `M₁ = 220` sharpening the `lcmUpTo` asymptotic
    base from `291/100` to `2848/1000` (`κ = 13`), upgrading `κ = 14 → 13` unconditionally in
    `HasTwoLogMeasure 13 C₁₃`.
16. **`collatz_cycle_kappa13_and_parametric_min_cap`:**
    Unconditional `O(S^14)` cycle minimum cap from `κ = 13` together with the parametric
    bridge `(HasTwoLogMeasure κ C_κ) → n ≤ (C_κ / 3) * S^(κ + 1)` (`κ = 13`, `8`, `5`).
-/

namespace CollatzAnalytic

open scoped BigOperators
open Real
open PostTaoBridge.GeomCycleParameterExplosion

/-! ## 1. 2D Beukers–Rhin Kernel Integral & `[2, 3]` Saddle Bound -/

/-- Generic two-log linear-form measure predicate (`HasTwoLogMeasure κ C_κ`). -/
def HasTwoLogMeasure (κ C_κ : ℝ) : Prop :=
  0 < κ ∧ 0 < C_κ ∧
    ∀ S A : ℕ, 1 ≤ S → A ≤ S →
      (1 : ℝ) ≤ |(S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3| * (C_κ * (S : ℝ) ^ κ)

/-- **Theorem 13 (`beukers_rhin_2d_rational_kernel_identity`):**
Exact evaluation of the 2D Beukers–Rhin rational double integral
`∫ x in 0..1, ∫ y in 0..1, 1 / (2 + x + y)^2 = 2 * log 3 - 3 * log 2`
together with the Laurent polynomial power identity `((u - 2) * (3 - u))^n = (u - 2)^n * (3 - u)^n`. -/
theorem beukers_rhin_2d_rational_kernel_identity :
    (∫ x in (0 : ℝ)..1, (∫ y in (0 : ℝ)..1, (1 : ℝ) / (2 + x + y) ^ 2)) =
        2 * Real.log 3 - 3 * Real.log 2 ∧
      ∀ (n : ℕ) (u : ℝ), ((u - 2) * (3 - u)) ^ n = (u - 2) ^ n * (3 - u) ^ n := by
  refine ⟨?_, fun n u => mul_pow _ _ n⟩
  have hinner : ∀ x : ℝ, x ∈ Set.uIcc (0 : ℝ) 1 →
      (∫ y in (0 : ℝ)..1, (1 : ℝ) / (2 + x + y) ^ 2) = 1 / (2 + x) - 1 / (3 + x) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => -(1 : ℝ) / (2 + x + t)) ((1 : ℝ) / (2 + x + y) ^ 2) y := by
      intro y hy
      rw [Set.uIcc_of_le (by norm_num)] at hy
      have hpos' : y + (2 + x) ≠ 0 := by linarith [hx.1, hy.1]
      have hinv := ((hasDerivAt_id y).add_const (2 + x)).inv hpos'
      have hf : (fun t : ℝ => -(1 : ℝ) / (2 + x + t)) = (fun t : ℝ => -((t + (2 + x))⁻¹)) := by
        ext t; ring
      have hd : (1 : ℝ) / (2 + x + y) ^ 2 = -(-(1 : ℝ) / (y + (2 + x)) ^ 2) := by ring
      rw [hf, hd]
      exact hinv.neg
    have hint : IntervalIntegrable (fun y : ℝ => (1 : ℝ) / (2 + x + y) ^ 2)
        MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num)]
      refine ContinuousOn.div continuousOn_const
        ((continuousOn_const.add continuousOn_id).pow 2) fun y hy => ?_
      have hpos : (0 : ℝ) < 2 + x + y := by linarith [hx.1, hy.1]
      exact pow_ne_zero 2 hpos.ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  rw [intervalIntegral.integral_congr hinner]
  have houter_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Real.log (2 + t) - Real.log (3 + t))
        (1 / (2 + x) - 1 / (3 + x)) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have h2 : x + 2 ≠ 0 := by linarith [hx.1]
    have h3 : x + 3 ≠ 0 := by linarith [hx.1]
    have hd2 : HasDerivAt (fun t : ℝ => Real.log (2 + t)) (1 / (2 + x)) x := by
      have hf2 : (fun t : ℝ => Real.log (2 + t)) = (fun t : ℝ => Real.log (t + 2)) := by
        ext t; ring_nf
      have hdv2 : (1 : ℝ) / (2 + x) = 1 / (x + 2) := by ring
      rw [hf2, hdv2]
      exact ((hasDerivAt_id x).add_const (2 : ℝ)).log h2
    have hd3 : HasDerivAt (fun t : ℝ => Real.log (3 + t)) (1 / (3 + x)) x := by
      have hf3 : (fun t : ℝ => Real.log (3 + t)) = (fun t : ℝ => Real.log (t + 3)) := by
        ext t; ring_nf
      have hdv3 : (1 : ℝ) / (3 + x) = 1 / (x + 3) := by ring
      rw [hf3, hdv3]
      exact ((hasDerivAt_id x).add_const (3 : ℝ)).log h3
    exact hd2.sub hd3
  have houter_int : IntervalIntegrable (fun x : ℝ => 1 / (2 + x) - 1 / (3 + x))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num)]
    refine ContinuousOn.sub
      (ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
        fun x hx => (by linarith [hx.1] : (0 : ℝ) < 2 + x).ne')
      (ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
        fun x hx => (by linarith [hx.1] : (0 : ℝ) < 3 + x).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt houter_deriv houter_int]
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  rw [show (2 : ℝ) + 1 = 3 by norm_num, show (3 : ℝ) + 1 = 4 by norm_num,
    add_zero, add_zero, hlog4]
  ring

/-- **Theorem 14 (`beukers_rhin_2d_kernel_saddle_upper_bound`):**
Uniform 2D kernel saddle bound `135 * x * (1 - x) * y * (1 - y) ≤ (2 + x + y)^2` on `[0, 1]^2`
paired with the unconditional single-log Laurent kernel inequality `989 * (u - 2) * (3 - u) ≤ 100 * u`
on `[2, 3]` (certifying `κ = 3 ≤ 5` for `log (3 / 2)` via discriminant `-879 < 0`). -/
theorem beukers_rhin_2d_kernel_saddle_upper_bound :
    (∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      135 * x * (1 - x) * y * (1 - y) ≤ (2 + x + y) ^ 2) ∧
    (∀ u : ℝ, 2 ≤ u → u ≤ 3 → 989 * (u - 2) * (3 - u) ≤ 100 * u) := by
  constructor
  · intro x y hx0 hx1 hy0 hy1
    let s := x + y
    let p := x * y
    have hs0 : 0 ≤ s := add_nonneg hx0 hy0
    have hs2 : s ≤ 2 := by linarith
    have hp0 : 0 ≤ p := mul_nonneg hx0 hy0
    have h4p : 4 * p ≤ s ^ 2 := by
      have : 0 ≤ (x - y) ^ 2 := sq_nonneg _
      dsimp [s, p]
      linarith
    have hprod_id : x * (1 - x) * y * (1 - y) = p * (1 - s + p) := by
      dsimp [s, p]; ring
    have h1sp_nn : 0 ≤ 1 - s + p := by
      have : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)
      dsimp [s, p]
      linarith
    have h1sp_le : 4 * (1 - s + p) ≤ (2 - s) ^ 2 := by linarith
    have h16_le : 16 * (x * (1 - x) * y * (1 - y)) ≤ (s * (2 - s)) ^ 2 := by
      rw [hprod_id]
      have hmul : (4 * p) * (4 * (1 - s + p)) ≤ s ^ 2 * (2 - s) ^ 2 :=
        mul_le_mul h4p h1sp_le (mul_nonneg (by norm_num) h1sp_nn) (sq_nonneg s)
      linarith
    have hquad_pos : 0 ≤ 581 * s ^ 2 - 962 * s + 400 := by
      have hsq : 0 ≤ (581 * s - 481) ^ 2 + 1039 := by positivity
      nlinarith
    have hlin_bd : 581 * (s * (2 - s)) ≤ 200 * (2 + s) := by linarith
    have hs2s_nn : 0 ≤ s * (2 - s) := mul_nonneg hs0 (sub_nonneg.mpr hs2)
    have hsq_bd : (581 * (s * (2 - s))) ^ 2 ≤ (200 * (2 + s)) ^ 2 := by
      exact sq_le_sq' (by linarith) hlin_bd
    nlinarith
  · intro u _ _
    have hsq : 0 ≤ (1978 * u - 4845) ^ 2 + 879 * 1 := by positivity
    nlinarith

/-! ## 2. Gear-3 `L = 27720, M₁ = 220` Chebyshev Engine & `κ = 13` Two-Log Measure -/

private def pos27720 : List ℕ :=
  [1, 6, 10, 15, 21, 22, 28, 35, 36, 55, 60, 88, 90, 90, 99, 99, 120, 126, 126, 126,
   154, 168, 210, 210, 210, 220, 220, 220, 264, 280, 315, 330, 330, 330, 420, 462,
   462, 504, 504, 693, 770, 770, 770, 924, 1155, 1155, 1155, 1260, 1260, 1848, 1980,
   2772, 2772, 2772, 6930]

private def neg27720 : List ℕ :=
  [2, 3, 5, 7, 11, 18, 20, 24, 30, 30, 42, 44, 63, 70, 84, 105, 105, 105, 110, 110,
   110, 132, 165, 180, 180, 180, 198, 231, 231, 252, 252, 252, 308, 308, 308, 360,
   385, 385, 385, 440, 630, 630, 630, 792, 840, 840, 840, 990, 990, 990, 1320, 1386,
   1386, 1386, 1540, 2310, 2310, 2310, 2520, 5544, 5544, 5544, 9240, 13860, 13860,
   13860, 27720, 27720, 27720]

private def cheb1386Ok (k : ℕ) : Bool :=
  checkChebRange 220 pos27720 neg27720 12 (1386 * k) 1386

private theorem cheb_c0 : cheb1386Ok 0 = true := by decide
private theorem cheb_c1 : cheb1386Ok 1 = true := by decide
private theorem cheb_c2 : cheb1386Ok 2 = true := by decide
private theorem cheb_c3 : cheb1386Ok 3 = true := by decide
private theorem cheb_c4 : cheb1386Ok 4 = true := by decide
private theorem cheb_c5 : cheb1386Ok 5 = true := by decide
private theorem cheb_c6 : cheb1386Ok 6 = true := by decide
private theorem cheb_c7 : cheb1386Ok 7 = true := by decide
private theorem cheb_c8 : cheb1386Ok 8 = true := by decide
private theorem cheb_c9 : cheb1386Ok 9 = true := by decide
private theorem cheb_c10 : cheb1386Ok 10 = true := by decide
private theorem cheb_c11 : cheb1386Ok 11 = true := by decide
private theorem cheb_c12 : cheb1386Ok 12 = true := by decide
private theorem cheb_c13 : cheb1386Ok 13 = true := by decide
private theorem cheb_c14 : cheb1386Ok 14 = true := by decide
private theorem cheb_c15 : cheb1386Ok 15 = true := by decide
private theorem cheb_c16 : cheb1386Ok 16 = true := by decide
private theorem cheb_c17 : cheb1386Ok 17 = true := by decide
private theorem cheb_c18 : cheb1386Ok 18 = true := by decide
private theorem cheb_c19 : cheb1386Ok 19 = true := by decide

private theorem cheb27720_all_chunks : (List.range 20).all cheb1386Ok = true := by
  rw [List.all_eq_true]
  intro k hk
  rw [List.mem_range] at hk
  rcases Nat.lt_or_ge k 10 with hk1 | hk1
  · interval_cases k
    · exact cheb_c0
    · exact cheb_c1
    · exact cheb_c2
    · exact cheb_c3
    · exact cheb_c4
    · exact cheb_c5
    · exact cheb_c6
    · exact cheb_c7
    · exact cheb_c8
    · exact cheb_c9
  · interval_cases k
    · exact cheb_c10
    · exact cheb_c11
    · exact cheb_c12
    · exact cheb_c13
    · exact cheb_c14
    · exact cheb_c15
    · exact cheb_c16
    · exact cheb_c17
    · exact cheb_c18
    · exact cheb_c19

private theorem cheb27720_header :
    (decide (0 < 27720) && decide (0 < 220) && decide (220 ≤ 27720) &&
      pos27720.all (fun d => decide (0 < d) && (27720 % d == 0)) &&
      neg27720.all (fun d => decide (0 < d) && (27720 % d == 0)) &&
      (divFloorSum pos27720 27720 == divFloorSum neg27720 27720)) = true := by
  decide

private theorem cheb27720_valid : chebyshevValidB 27720 220 pos27720 neg27720 = true := by
  unfold chebyshevValidB
  rw [cheb27720_header, Bool.true_and, List.all_eq_true]
  intro u hu
  rw [List.mem_range] at hu
  have hk : u / 1386 < 20 := by omega
  have hck := (List.all_eq_true.mp cheb27720_all_chunks) (u / 1386) (List.mem_range.mpr hk)
  exact checkChebRange_sound 220 pos27720 neg27720 12 (1386 * (u / 1386)) 1386 hck u
    (by omega) (by omega)

private def eval235711 (e : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  2 ^ e.1 * 3 ^ e.2.1 * 5 ^ e.2.2.1 * 7 ^ e.2.2.2.1 * 11 ^ e.2.2.2.2

private def R27720 : ℕ := eval235711 (11566, 5898, 3375, 2688, 1507)

private lemma factor_selfPow_235711 (a b c d f k : ℕ)
    (hk : k = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ f) :
    k ^ k = eval235711 (a * k, b * k, c * k, d * k, f * k) := by
  conv_lhs => lhs; rw [hk]
  simp only [eval235711, mul_pow, ← pow_mul]

private lemma p235711_mul (a1 b1 c1 d1 f1 a2 b2 c2 d2 f2 : ℕ) :
    (2 ^ a1 * 3 ^ b1 * 5 ^ c1 * 7 ^ d1 * 11 ^ f1) *
      (2 ^ a2 * 3 ^ b2 * 5 ^ c2 * 7 ^ d2 * 11 ^ f2) =
      2 ^ (a1 + a2) * 3 ^ (b1 + b2) * 5 ^ (c1 + c2) * 7 ^ (d1 + d2) * 11 ^ (f1 + f2) := by
  calc (2 ^ a1 * 3 ^ b1 * 5 ^ c1 * 7 ^ d1 * 11 ^ f1) *
          (2 ^ a2 * 3 ^ b2 * 5 ^ c2 * 7 ^ d2 * 11 ^ f2)
      = (2 ^ a1 * 2 ^ a2) * (3 ^ b1 * 3 ^ b2) * (5 ^ c1 * 5 ^ c2) *
          (7 ^ d1 * 7 ^ d2) * (11 ^ f1 * 11 ^ f2) := by ac_rfl
    _ = _ := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]

private lemma eval235711_mul (e1 e2 : ℕ × ℕ × ℕ × ℕ × ℕ) :
    eval235711 e1 * eval235711 e2 =
      eval235711 (e1.1 + e2.1, e1.2.1 + e2.2.1, e1.2.2.1 + e2.2.2.1,
        e1.2.2.2.1 + e2.2.2.2.1, e1.2.2.2.2 + e2.2.2.2.2) :=
  p235711_mul _ _ _ _ _ _ _ _ _ _

private lemma eval235711_pow (e : ℕ × ℕ × ℕ × ℕ × ℕ) (m : ℕ) :
    (eval235711 e) ^ m =
      eval235711 (e.1 * m, e.2.1 * m, e.2.2.1 * m, e.2.2.2.1 * m, e.2.2.2.2 * m) := by
  dsimp [eval235711]
  simp only [mul_pow, ← pow_mul]

private def list235711 (es : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : ℕ :=
  es.foldr (fun e acc => eval235711 e * acc) 1

private def sum235711 (es : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  es.foldr (fun e acc =>
    (e.1 + acc.1, e.2.1 + acc.2.1, e.2.2.1 + acc.2.2.1,
     e.2.2.2.1 + acc.2.2.2.1, e.2.2.2.2 + acc.2.2.2.2)) (0, 0, 0, 0, 0)

private theorem list235711_eq_eval235711 (es : List (ℕ × ℕ × ℕ × ℕ × ℕ)) :
    list235711 es = eval235711 (sum235711 es) := by
  induction es with
  | nil => simp [list235711, sum235711, eval235711]
  | cons e rest ih =>
    change eval235711 e * list235711 rest = eval235711 (e.1 + (sum235711 rest).1,
      e.2.1 + (sum235711 rest).2.1, e.2.2.1 + (sum235711 rest).2.2.1,
      e.2.2.2.1 + (sum235711 rest).2.2.2.1, e.2.2.2.2 + (sum235711 rest).2.2.2.2)
    rw [ih]
    exact eval235711_mul e (sum235711 rest)

private def listSelfPow235711 (es : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  es.all (fun t => t.1 == 2 ^ t.2.1 * 3 ^ t.2.2.1 * 5 ^ t.2.2.2.1 * 7 ^ t.2.2.2.2.1 * 11 ^ t.2.2.2.2.2)

private lemma listSelfPow_eq_list235711 :
    ∀ es : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ), listSelfPow235711 es = true →
      listSelfPow (es.map Prod.fst) =
        list235711 (es.map fun t =>
          (t.2.1 * t.1, t.2.2.1 * t.1, t.2.2.2.1 * t.1, t.2.2.2.2.1 * t.1, t.2.2.2.2.2 * t.1))
  | [], _ => rfl
  | t :: rest, h => by
    simp only [listSelfPow235711, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have ih := listSelfPow_eq_list235711 rest h.2
    change t.1 ^ t.1 * listSelfPow (rest.map Prod.fst) =
      eval235711 (t.2.1 * t.1, t.2.2.1 * t.1, t.2.2.2.1 * t.1, t.2.2.2.2.1 * t.1, t.2.2.2.2.2 * t.1) *
        list235711 (rest.map _)
    rw [factor_selfPow_235711 _ _ _ _ _ t.1 h.1, ih]

private def pos27720Factors : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(27720, 3, 2, 1, 1, 1), (4620, 2, 1, 1, 1, 1), (2772, 2, 2, 0, 1, 1), (1848, 3, 1, 0, 1, 1),
   (1320, 3, 1, 1, 0, 1), (1260, 2, 2, 1, 1, 0), (990, 1, 2, 1, 0, 1), (792, 3, 2, 0, 0, 1),
   (770, 1, 0, 1, 1, 1), (504, 3, 2, 0, 1, 0), (462, 1, 1, 0, 1, 1), (315, 0, 2, 1, 1, 0),
   (308, 2, 0, 0, 1, 1), (308, 2, 0, 0, 1, 1), (280, 3, 0, 1, 1, 0), (280, 3, 0, 1, 1, 0),
   (231, 0, 1, 0, 1, 1), (220, 2, 0, 1, 0, 1), (220, 2, 0, 1, 0, 1), (220, 2, 0, 1, 0, 1),
   (180, 2, 2, 1, 0, 0), (165, 0, 1, 1, 0, 1), (132, 2, 1, 0, 0, 1), (132, 2, 1, 0, 0, 1),
   (132, 2, 1, 0, 0, 1), (126, 1, 2, 0, 1, 0), (126, 1, 2, 0, 1, 0), (126, 1, 2, 0, 1, 0),
   (105, 0, 1, 1, 1, 0), (99, 0, 2, 0, 0, 1), (88, 3, 0, 0, 0, 1), (84, 2, 1, 0, 1, 0),
   (84, 2, 1, 0, 1, 0), (84, 2, 1, 0, 1, 0), (66, 1, 1, 0, 0, 1), (60, 2, 1, 1, 0, 0),
   (60, 2, 1, 1, 0, 0), (55, 0, 0, 1, 0, 1), (55, 0, 0, 1, 0, 1), (40, 3, 0, 1, 0, 0),
   (36, 2, 2, 0, 0, 0), (36, 2, 2, 0, 0, 0), (36, 2, 2, 0, 0, 0), (30, 1, 1, 1, 0, 0),
   (24, 3, 1, 0, 0, 0), (24, 3, 1, 0, 0, 0), (24, 3, 1, 0, 0, 0), (22, 1, 0, 0, 0, 1),
   (22, 1, 0, 0, 0, 1), (15, 0, 1, 1, 0, 0), (14, 1, 0, 0, 1, 0), (10, 1, 0, 1, 0, 0),
   (10, 1, 0, 1, 0, 0), (10, 1, 0, 1, 0, 0), (4, 2, 0, 0, 0, 0)]

private def neg27720Factors : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(13860, 2, 2, 1, 1, 1), (9240, 3, 1, 1, 1, 1), (5544, 3, 2, 0, 1, 1), (3960, 3, 2, 1, 0, 1),
   (2520, 3, 2, 1, 1, 0), (1540, 2, 0, 1, 1, 1), (1386, 1, 2, 0, 1, 1), (1155, 0, 1, 1, 1, 1),
   (924, 2, 1, 0, 1, 1), (924, 2, 1, 0, 1, 1), (660, 2, 1, 1, 0, 1), (630, 1, 2, 1, 1, 0),
   (440, 3, 0, 1, 0, 1), (396, 2, 2, 0, 0, 1), (330, 1, 1, 1, 0, 1), (264, 3, 1, 0, 0, 1),
   (264, 3, 1, 0, 0, 1), (264, 3, 1, 0, 0, 1), (252, 2, 2, 0, 1, 0), (252, 2, 2, 0, 1, 0),
   (252, 2, 2, 0, 1, 0), (210, 1, 1, 1, 1, 0), (168, 3, 1, 0, 1, 0), (154, 1, 0, 0, 1, 1),
   (154, 1, 0, 0, 1, 1), (154, 1, 0, 0, 1, 1), (140, 2, 0, 1, 1, 0), (120, 3, 1, 1, 0, 0),
   (120, 3, 1, 1, 0, 0), (110, 1, 0, 1, 0, 1), (110, 1, 0, 1, 0, 1), (110, 1, 0, 1, 0, 1),
   (90, 1, 2, 1, 0, 0), (90, 1, 2, 1, 0, 0), (90, 1, 2, 1, 0, 0), (77, 0, 0, 0, 1, 1),
   (72, 3, 2, 0, 0, 0), (72, 3, 2, 0, 0, 0), (72, 3, 2, 0, 0, 0), (63, 0, 2, 0, 1, 0),
   (44, 2, 0, 0, 0, 1), (44, 2, 0, 0, 0, 1), (44, 2, 0, 0, 0, 1), (35, 0, 0, 1, 1, 0),
   (33, 0, 1, 0, 0, 1), (33, 0, 1, 0, 0, 1), (33, 0, 1, 0, 0, 1), (28, 2, 0, 0, 1, 0),
   (28, 2, 0, 0, 1, 0), (28, 2, 0, 0, 1, 0), (21, 0, 1, 0, 1, 0), (20, 2, 0, 1, 0, 0),
   (20, 2, 0, 1, 0, 0), (20, 2, 0, 1, 0, 0), (18, 1, 2, 0, 0, 0), (12, 2, 1, 0, 0, 0),
   (12, 2, 1, 0, 0, 0), (12, 2, 1, 0, 0, 0), (11, 0, 0, 0, 0, 1), (5, 0, 0, 1, 0, 0),
   (5, 0, 0, 1, 0, 0), (5, 0, 0, 1, 0, 0), (3, 0, 1, 0, 0, 0), (2, 1, 0, 0, 0, 0),
   (2, 1, 0, 0, 0, 0), (2, 1, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0),
   (1, 0, 0, 0, 0, 0)]

private theorem listSelfPow_pos27720 :
    listSelfPow (pos27720.map (27720 / ·)) = eval235711 (123592, 79938, 39010, 42427, 43769) := by
  have hmap : pos27720.map (27720 / ·) = pos27720Factors.map Prod.fst := by decide
  have hfac : listSelfPow235711 pos27720Factors = true := by decide
  have hsum : sum235711 (pos27720Factors.map fun t =>
      (t.2.1 * t.1, t.2.2.1 * t.1, t.2.2.2.1 * t.1, t.2.2.2.2.1 * t.1, t.2.2.2.2.2 * t.1)) =
      (123592, 79938, 39010, 42427, 43769) := by decide
  rw [hmap, listSelfPow_eq_list235711 _ hfac, list235711_eq_eval235711, hsum]

private theorem listSelfPow_neg27720 :
    listSelfPow (neg27720.map (27720 / ·)) = eval235711 (112026, 74040, 35635, 39739, 42262) := by
  have hmap : neg27720.map (27720 / ·) = neg27720Factors.map Prod.fst := by decide
  have hfac : listSelfPow235711 neg27720Factors = true := by decide
  have hsum : sum235711 (neg27720Factors.map fun t =>
      (t.2.1 * t.1, t.2.2.1 * t.1, t.2.2.2.1 * t.1, t.2.2.2.2.1 * t.1, t.2.2.2.2.2 * t.1)) =
      (112026, 74040, 35635, 39739, 42262) := by decide
  rw [hmap, listSelfPow_eq_list235711 _ hfac, list235711_eq_eval235711, hsum]

private theorem listSelfPow_ratio27720 :
    listSelfPow (pos27720.map (27720 / ·)) = R27720 * listSelfPow (neg27720.map (27720 / ·)) := by
  rw [listSelfPow_pos27720, listSelfPow_neg27720, R27720, eval235711_mul]
  congr 1

private theorem lcmUpTo_27720_mul_le (T : ℕ) :
    lcmUpTo (27720 * T) ≤ lcmUpTo (126 * T) * ((47756 * T + 1) ^ 54 * R27720 ^ T) := by
  have h := chebyshev_mul_lcm_le cheb27720_valid (by decide : pos27720 ≠ []) listSelfPow_ratio27720 T
  have hdiv : 27720 * T / 220 = 126 * T := by omega
  have hsum : (pos27720.map (27720 / ·)).sum = 47756 := by decide
  have hlen : pos27720.length - 1 = 54 := by decide
  rwa [hdiv, hsum, hlen] at h

private theorem R27720_piece_q :
    eval235711 (91, 46, 26, 21, 11) * 291 * 1000 ^ 214 ≤ 2848 ^ 214 * 100 := by
  norm_num [eval235711]

private theorem R27720_piece_r1 :
    eval235711 (16, 17, 16, 7, 20) * 1000 ^ 112 ≤ 2848 ^ 112 := by
  norm_num [eval235711]

private theorem R27720_piece_r2 :
    eval235711 (20, 17, 19, 7, 21) * 1000 ^ 142 ≤ 2848 ^ 142 := by
  norm_num [eval235711]

private lemma reord7 (a b c d e f g : ℕ) :
    (a * b * c) * (d * e) * (f * g) = (a * d * f) * b * (c * e * g) := by
  ring

private lemma reord4 (a b c d : ℕ) : (a * b) * c * d = (a * c * d) * b := by
  ring

private lemma dom_lhs_combine (e1 e2 e3 : ℕ × ℕ × ℕ × ℕ × ℕ) (w b k1 k2 k3 m1 m2 : ℕ) :
    (eval235711 e1 * w * b ^ k1) ^ m1 * (eval235711 e2 * b ^ k2) ^ m2 * (eval235711 e3 * b ^ k3) =
      eval235711 (e1.1 * m1 + e2.1 * m2 + e3.1, e1.2.1 * m1 + e2.2.1 * m2 + e3.2.1,
        e1.2.2.1 * m1 + e2.2.2.1 * m2 + e3.2.2.1, e1.2.2.2.1 * m1 + e2.2.2.2.1 * m2 + e3.2.2.2.1,
        e1.2.2.2.2 * m1 + e2.2.2.2.2 * m2 + e3.2.2.2.2) *
        w ^ m1 * b ^ (k1 * m1 + k2 * m2 + k3) := by
  rw [mul_pow, mul_pow, mul_pow, eval235711_pow, eval235711_pow, ← pow_mul, ← pow_mul]
  calc (eval235711 (e1.1 * m1, e1.2.1 * m1, e1.2.2.1 * m1, e1.2.2.2.1 * m1, e1.2.2.2.2 * m1) *
          w ^ m1 * b ^ (k1 * m1)) *
          (eval235711 (e2.1 * m2, e2.2.1 * m2, e2.2.2.1 * m2, e2.2.2.2.1 * m2, e2.2.2.2.2 * m2) *
            b ^ (k2 * m2)) *
          (eval235711 e3 * b ^ k3)
      = (eval235711 (e1.1 * m1, e1.2.1 * m1, e1.2.2.1 * m1, e1.2.2.2.1 * m1, e1.2.2.2.2 * m1) *
            eval235711 (e2.1 * m2, e2.2.1 * m2, e2.2.2.1 * m2, e2.2.2.2.1 * m2, e2.2.2.2.2 * m2) *
            eval235711 e3) *
          w ^ m1 * (b ^ (k1 * m1) * b ^ (k2 * m2) * b ^ k3) := by ring
    _ = _ := by rw [eval235711_mul, eval235711_mul, ← pow_add, ← pow_add]

private lemma dom_rhs_combine (c d k1 k2 k3 m1 m2 : ℕ) :
    (c ^ k1 * d) ^ m1 * (c ^ k2) ^ m2 * c ^ k3 = c ^ (k1 * m1 + k2 * m2 + k3) * d ^ m1 := by
  rw [mul_pow, ← pow_mul, ← pow_mul]
  calc (c ^ (k1 * m1) * d ^ m1) * c ^ (k2 * m2) * c ^ k3
      = (c ^ (k1 * m1) * c ^ (k2 * m2) * c ^ k3) * d ^ m1 := by ring
    _ = _ := by rw [← pow_add, ← pow_add]

private theorem R27720_dom_step :
    R27720 * 291 ^ 126 * 1000 ^ 27666 ≤ 2848 ^ 27666 * 100 ^ 126 := by
  have hq : (eval235711 (91, 46, 26, 21, 11) * 291 * 1000 ^ 214) ^ 126 ≤
      (2848 ^ 214 * 100) ^ 126 := Nat.pow_le_pow_left R27720_piece_q 126
  have hr1 : (eval235711 (16, 17, 16, 7, 20) * 1000 ^ 112) ^ 5 ≤
      (2848 ^ 112) ^ 5 := Nat.pow_le_pow_left R27720_piece_r1 5
  have hmul := Nat.mul_le_mul (Nat.mul_le_mul hq hr1) R27720_piece_r2
  have hL := dom_lhs_combine (91, 46, 26, 21, 11) (16, 17, 16, 7, 20) (20, 17, 19, 7, 21)
    291 1000 214 112 142 126 5
  have hL_eq :
      eval235711 (91 * 126 + 16 * 5 + 20, 46 * 126 + 17 * 5 + 17,
        26 * 126 + 16 * 5 + 19, 21 * 126 + 7 * 5 + 7, 11 * 126 + 20 * 5 + 21) *
        291 ^ 126 * 1000 ^ (214 * 126 + 112 * 5 + 142) =
      R27720 * 291 ^ 126 * 1000 ^ 27666 :=
    congrArg₂ (· * ·)
      (congrArg (· * 291 ^ 126) (congrArg eval235711 (by decide)))
      (congrArg (1000 ^ ·) (by decide))
  have hR := dom_rhs_combine 2848 100 214 112 142 126 5
  have hR_eq : 2848 ^ (214 * 126 + 112 * 5 + 142) * 100 ^ 126 = 2848 ^ 27666 * 100 ^ 126 :=
    congrArg (· * 100 ^ 126) (congrArg (2848 ^ ·) (by decide))
  rw [hL, hL_eq, hR, hR_eq] at hmul
  exact hmul

private theorem poly54_dom_base_piece : (47756 * 531 + 1 : ℕ) * 1000 ^ 17 ≤ 2848 ^ 17 := by
  norm_num

private lemma pow_combine_base {A b c k m r : ℕ} (h1 : A * b ^ k ≤ c ^ k) (h2 : b ≤ c) :
    A ^ m * b ^ (k * m + r) ≤ c ^ (k * m + r) := by
  have hm := Nat.pow_le_pow_left h1 m
  rw [mul_pow, ← pow_mul, ← pow_mul] at hm
  have hr := Nat.pow_le_pow_left h2 r
  calc A ^ m * b ^ (k * m + r)
      = (A ^ m * b ^ (k * m)) * b ^ r := by rw [pow_add, mul_assoc]
    _ ≤ c ^ (k * m) * c ^ r := Nat.mul_le_mul hm hr
    _ = c ^ (k * m + r) := by rw [← pow_add]

private theorem poly54_dom_base : (47756 * 531 + 1 : ℕ) ^ 54 * 1000 ^ 955 ≤ 2848 ^ 955 := by
  have h := pow_combine_base (m := 54) (r := 37) poly54_dom_base_piece (by decide : 1000 ≤ 2848)
  have hexp : 17 * 54 + 37 = 955 := by decide
  rw [hexp] at h
  exact h

private theorem poly54_dom_step : 2 ^ 54 * 1000 ^ 54 ≤ 2848 ^ 54 := by
  norm_num

private theorem poly54_dom_all {T : ℕ} (hT : 531 ≤ T) :
    (47756 * T + 1) ^ 54 * 1000 ^ (54 * T - 27719) ≤ 2848 ^ (54 * T - 27719) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hT
  clear hT
  induction k with
  | zero =>
    have h01 : 531 + 0 = 531 := by omega
    have h02 : 54 * 531 - 27719 = 955 := by decide
    rw [h01, h02]
    exact poly54_dom_base
  | succ k ih =>
    have hm1 : 47756 * (531 + (k + 1)) + 1 ≤ 2 * (47756 * (531 + k) + 1) := by omega
    have hm54 : (47756 * (531 + (k + 1)) + 1) ^ 54 ≤ 2 ^ 54 * (47756 * (531 + k) + 1) ^ 54 := by
      calc (47756 * (531 + (k + 1)) + 1) ^ 54
          ≤ (2 * (47756 * (531 + k) + 1)) ^ 54 := Nat.pow_le_pow_left hm1 54
        _ = 2 ^ 54 * (47756 * (531 + k) + 1) ^ 54 := by rw [mul_pow]
    have hexp : 54 * (531 + (k + 1)) - 27719 = (54 * (531 + k) - 27719) + 54 := by omega
    rw [hexp, pow_add, pow_add]
    calc (47756 * (531 + (k + 1)) + 1) ^ 54 * (1000 ^ (54 * (531 + k) - 27719) * 1000 ^ 54)
        ≤ (2 ^ 54 * (47756 * (531 + k) + 1) ^ 54) * (1000 ^ (54 * (531 + k) - 27719) * 1000 ^ 54) :=
          Nat.mul_le_mul_right _ hm54
      _ = ((47756 * (531 + k) + 1) ^ 54 * 1000 ^ (54 * (531 + k) - 27719)) * (2 ^ 54 * 1000 ^ 54) := by
          ring
      _ ≤ 2848 ^ (54 * (531 + k) - 27719) * 2848 ^ 54 := Nat.mul_le_mul ih poly54_dom_step

private theorem cheb27720_dom_all {T : ℕ} (hT : 531 ≤ T) :
    ((291 / 100 : ℝ) ^ (126 * T)) *
        (((47756 * T + 1) ^ 54 * R27720 ^ T : ℕ) : ℝ) ≤
      (2848 / 1000 : ℝ) ^ (27720 * T - 27719) := by
  have h1 : ((R27720 : ℝ) ^ T * (291 / 100 : ℝ) ^ (126 * T)) ≤ (2848 / 1000 : ℝ) ^ (27666 * T) := by
    have hpow := Nat.pow_le_pow_left R27720_dom_step T
    have hpowR : ((R27720 * 291 ^ 126 * 1000 ^ 27666) ^ T : ℝ) ≤
        ((2848 ^ 27666 * 100 ^ 126) ^ T : ℝ) := by
      exact_mod_cast hpow
    rw [div_pow, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hLpow : ((R27720 : ℝ) * 291 ^ 126 * 1000 ^ 27666) ^ T =
        (R27720 : ℝ) ^ T * 291 ^ (126 * T) * 1000 ^ (27666 * T) := by
      simp only [mul_pow, ← pow_mul]
    have hRpow : ((2848 : ℝ) ^ 27666 * 100 ^ 126) ^ T =
        2848 ^ (27666 * T) * 100 ^ (126 * T) := by
      simp only [mul_pow, ← pow_mul]
    rw [hLpow, hRpow] at hpowR
    linarith
  have h2R : (((47756 * T + 1) ^ 54 : ℕ) : ℝ) ≤ (2848 / 1000 : ℝ) ^ (54 * T - 27719) := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast poly54_dom_all hT
  have hexp : 27666 * T + (54 * T - 27719) = 27720 * T - 27719 := by omega
  calc (291 / 100 : ℝ) ^ (126 * T) * (((47756 * T + 1) ^ 54 * R27720 ^ T : ℕ) : ℝ)
      = ((R27720 : ℝ) ^ T * (291 / 100 : ℝ) ^ (126 * T)) * (((47756 * T + 1) ^ 54 : ℕ) : ℝ) := by
          push_cast; ring
    _ ≤ (2848 / 1000 : ℝ) ^ (27666 * T) * (2848 / 1000 : ℝ) ^ (54 * T - 27719) :=
          mul_le_mul h1 h2R (by positivity) (by positivity)
    _ = (2848 / 1000 : ℝ) ^ (27720 * T - 27719) := by rw [← pow_add, hexp]

private noncomputable def Clcm2848 : ℝ := (2910 / 2848 : ℝ) ^ (27720 * 531)

private lemma clcm2848_ge_one : (1 : ℝ) ≤ Clcm2848 := by
  unfold Clcm2848
  exact one_le_pow₀ (by norm_num)

/-- Gear-3 sharp `lcmUpTo` bound for all `n : ℕ`: `lcm(1, ..., n) ≤ Clcm2848 * (2848 / 1000) ^ n`. -/
theorem lcmUpTo_le_2848_div_1000_pow (n : ℕ) :
    (lcmUpTo n : ℝ) ≤ Clcm2848 * (2848 / 1000 : ℝ) ^ n := by
  rcases le_or_gt n (27720 * 531) with hn_small | hn_big
  · have h291 := lcmUpTo_le_291_div_100_pow_tight n
    have hratio : (291 / 100 : ℝ) ^ n ≤ Clcm2848 * (2848 / 1000 : ℝ) ^ n := by
      have h1 : (2910 / 2848 : ℝ) ^ n ≤ Clcm2848 := by
        unfold Clcm2848
        exact pow_le_pow_right₀ (by norm_num) hn_small
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2848 / 1000 : ℝ) ^ n)
      refine le_trans ?_ h2
      rw [← mul_pow]
      have heq : (291 / 100 : ℝ) = (2910 / 2848 : ℝ) * (2848 / 1000 : ℝ) := by norm_num
      rw [heq]
    exact h291.trans hratio
  · set T := (n + 27719) / 27720
    have hT : 531 ≤ T := by dsimp [T]; omega
    have hn_le : n ≤ 27720 * T := by dsimp [T]; omega
    have hexp_le : 27720 * T - 27719 ≤ n := by dsimp [T]; omega
    have h_lcm := le_trans (lcmUpTo_mono hn_le) (lcmUpTo_27720_mul_le T)
    have h_head := lcmUpTo_le_291_div_100_pow_tight (126 * T)
    have h_lcmR : (lcmUpTo n : ℝ) ≤
        (lcmUpTo (126 * T) : ℝ) * (((47756 * T + 1) ^ 54 * R27720 ^ T : ℕ) : ℝ) := by
      exact_mod_cast h_lcm
    have h_step := cheb27720_dom_all hT
    have h_mul := mul_le_mul_of_nonneg_right h_head
      (by positivity : (0 : ℝ) ≤ (((47756 * T + 1) ^ 54 * R27720 ^ T : ℕ) : ℝ))
    have h_pow : (2848 / 1000 : ℝ) ^ (27720 * T - 27719) ≤ (2848 / 1000 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num) hexp_le
    have h_nocl : (lcmUpTo n : ℝ) ≤ (2848 / 1000 : ℝ) ^ n :=
      h_lcmR.trans (h_mul.trans (h_step.trans h_pow))
    have h_add : (2848 / 1000 : ℝ) ^ n ≤ Clcm2848 * (2848 / 1000 : ℝ) ^ n :=
      le_mul_of_one_le_left (by positivity) clcm2848_ge_one
    exact h_nocl.trans h_add

private lemma exists_lcm_2848 :
    ∃ C_lcm : ℝ, 1 ≤ C_lcm ∧ ∀ n : ℕ, (lcmUpTo n : ℝ) ≤ C_lcm * (2848 / 1000 : ℝ) ^ n :=
  ⟨Clcm2848, clcm2848_ge_one, lcmUpTo_le_2848_div_1000_pow⟩

private noncomputable def D6Beukers : ℝ := (2848 / 1000 : ℝ) ^ 6
private noncomputable def QBeukers : ℝ := (D6Beukers * 237081600) ^ 2
private noncomputable def σBeukers : ℝ := (3815 / D6Beukers) ^ 2

private lemma d6_beukers_bound : 11 / 8 * (D6Beukers / 3815) ≤ 1 := by
  unfold D6Beukers; norm_num

private lemma twoq_growth_beukers {C_lcm : ℝ} (hcl : 1 ≤ C_lcm)
    (hlcm : ∀ n : ℕ, (lcmUpTo n : ℝ) ≤ C_lcm * (2848 / 1000 : ℝ) ^ n) (n : ℕ) :
    |(twoq n : ℝ)| ≤ (C_lcm * D6Beukers * 237081600) * QBeukers ^ n := by
  have hcl_nn : 0 ≤ C_lcm := le_trans zero_le_one hcl
  unfold twoq
  rw [abs_of_nonneg (by positivity)]
  have h1 := hlcm (6 * (2 * n + 1))
  have h2 : (twoQ (2 * n + 1) : ℝ) ≤ (237081600 : ℝ) ^ (2 * n + 1) := by
    exact_mod_cast twoQ_le (2 * n + 1)
  push_cast
  calc (lcmUpTo (6 * (2 * n + 1)) : ℝ) * (twoQ (2 * n + 1) : ℝ)
      ≤ (C_lcm * (2848 / 1000 : ℝ) ^ (6 * (2 * n + 1))) * (237081600 : ℝ) ^ (2 * n + 1) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (C_lcm * D6Beukers * 237081600) * QBeukers ^ n := by
        unfold QBeukers D6Beukers
        rw [pow_mul, mul_assoc C_lcm, ← mul_pow ((2848 / 1000 : ℝ) ^ 6) 237081600 (2 * n + 1),
          ← pow_mul, pow_succ]
        ring

private lemma two_err_bound_beukers {C_lcm : ℝ} (hcl : 1 ≤ C_lcm)
    (hlcm : ∀ n : ℕ, (lcmUpTo n : ℝ) ≤ C_lcm * (2848 / 1000 : ℝ) ^ n)
    (ν : ℕ) (x m : ℝ) (hx : |x| ≤ m * (1 / 3815 : ℝ) ^ ν) (hm : m ≤ 11 / 8) :
    (lcmUpTo (6 * ν) : ℝ) * |x| ≤ C_lcm * (11 / 8) * (D6Beukers / 3815 : ℝ) ^ ν := by
  have hcl_nn : 0 ≤ C_lcm := le_trans zero_le_one hcl
  have h1 := hlcm (6 * ν)
  have hp : (0 : ℝ) ≤ (1 / 3815 : ℝ) ^ ν := by positivity
  have h2 : |x| ≤ 11 / 8 * (1 / 3815 : ℝ) ^ ν :=
    le_trans hx (mul_le_mul_of_nonneg_right hm hp)
  calc (lcmUpTo (6 * ν) : ℝ) * |x|
      ≤ (C_lcm * (2848 / 1000 : ℝ) ^ (6 * ν)) * (11 / 8 * (1 / 3815 : ℝ) ^ ν) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = C_lcm * (11 / 8) * (D6Beukers / 3815 : ℝ) ^ ν := by
        unfold D6Beukers
        rw [pow_mul, show (2848 / 1000 : ℝ) ^ 6 / 3815 = (2848 / 1000 : ℝ) ^ 6 * (1 / 3815) by ring,
          mul_pow]
        ring

private lemma two_decay_form_beukers {C_lcm : ℝ} (hcl : 1 ≤ C_lcm)
    (n : ℕ) (y : ℝ)
    (hy : y ≤ C_lcm * (11 / 8) * (D6Beukers / 3815 : ℝ) ^ (2 * n + 1)) :
    y ≤ C_lcm / σBeukers ^ n := by
  have hsig : σBeukers ^ n = ((D6Beukers / 3815 : ℝ) ^ (2 * n))⁻¹ := by
    unfold σBeukers
    rw [pow_mul, ← inv_pow]
    congr 1
    rw [← inv_pow, inv_div]
  have hcl_nn : 0 ≤ C_lcm := le_trans zero_le_one hcl
  have hpow : (0 : ℝ) ≤ C_lcm * (D6Beukers / 3815 : ℝ) ^ (2 * n) := by
    unfold D6Beukers; positivity
  rw [hsig, div_inv_eq_mul]
  calc y ≤ C_lcm * (11 / 8) * (D6Beukers / 3815 : ℝ) ^ (2 * n + 1) := hy
    _ = (11 / 8 * (D6Beukers / 3815)) * (C_lcm * (D6Beukers / 3815 : ℝ) ^ (2 * n)) := by
        rw [pow_succ]; ring
    _ ≤ 1 * (C_lcm * (D6Beukers / 3815 : ℝ) ^ (2 * n)) :=
        mul_le_mul_of_nonneg_right d6_beukers_bound hpow
    _ = C_lcm * (D6Beukers / 3815 : ℝ) ^ (2 * n) := one_mul _

private lemma twop_decay_beukers {C_lcm : ℝ} (hcl : 1 ≤ C_lcm)
    (hlcm : ∀ n : ℕ, (lcmUpTo n : ℝ) ≤ C_lcm * (2848 / 1000 : ℝ) ^ n) (n : ℕ) :
    |(twoq n : ℝ) * Real.log 2 - (twop n : ℝ)| ≤ C_lcm / σBeukers ^ n := by
  apply two_decay_form_beukers hcl
  rw [twop_spec, abs_neg, abs_mul, abs_of_pos (lcm_cast_pos _)]
  apply two_err_bound_beukers hcl hlcm (2 * n + 1) _ (7 / 8) _ (by norm_num)
  have h1 := twoJ1_abs_le_3815 (2 * n + 1)
  have h2 := twoJ2_abs_le_3815 (2 * n + 1)
  have h3 := abs_add_le (twoJ1 (2 * n + 1)) (2 * twoJ2 (2 * n + 1))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h3
  linarith

private lemma twor_decay_beukers {C_lcm : ℝ} (hcl : 1 ≤ C_lcm)
    (hlcm : ∀ n : ℕ, (lcmUpTo n : ℝ) ≤ C_lcm * (2848 / 1000 : ℝ) ^ n) (n : ℕ) :
    |(twoq n : ℝ) * Real.log 3 - (twor n : ℝ)| ≤ C_lcm / σBeukers ^ n := by
  apply two_decay_form_beukers hcl
  rw [twor_spec, abs_neg, abs_mul, abs_of_pos (lcm_cast_pos _)]
  apply two_err_bound_beukers hcl hlcm (2 * n + 1) _ (11 / 8) _ le_rfl
  have h1 := twoJ1_abs_le_3815 (2 * n + 1)
  have h2 := twoJ2_abs_le_3815 (2 * n + 1)
  have h3 := abs_add_le (2 * twoJ1 (2 * n + 1)) (3 * twoJ2 (2 * n + 1))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h3
  linarith

private lemma q_beukers_le_sigma_13 : QBeukers ≤ σBeukers ^ 13 := by
  unfold QBeukers σBeukers
  have h13 : D6Beukers * 237081600 ≤ (3815 / D6Beukers) ^ 13 := by
    rw [div_pow, le_div_iff₀ (by unfold D6Beukers; positivity)]
    unfold D6Beukers
    have hnum : (2848 : ℝ) ^ 84 * 237081600 ≤ 3815 ^ 13 * 1000 ^ 84 := by norm_num
    have hdiv : ((2848 : ℝ) / 1000) ^ 84 * 237081600 ≤ 3815 ^ 13 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    calc ((2848 / 1000 : ℝ) ^ 6 * 237081600) * ((2848 / 1000 : ℝ) ^ 6) ^ 13
        = ((2848 / 1000 : ℝ) ^ 6 * ((2848 / 1000 : ℝ) ^ 6) ^ 13) * 237081600 := by ring
      _ = ((2848 : ℝ) / 1000) ^ 84 * 237081600 := by
          rw [← pow_mul, ← pow_add, show 6 + 6 * 13 = 84 by decide]
      _ ≤ 3815 ^ 13 := hdiv
  have hsq : (D6Beukers * 237081600) ^ 2 ≤ ((3815 / D6Beukers) ^ 13) ^ 2 := by
    refine pow_le_pow_left₀ ?_ h13 2
    unfold D6Beukers; positivity
  rw [← pow_mul, mul_comm 13 2, pow_mul] at hsq
  exact hsq

/-- **Theorem 15 (`linear_form_two_log_kappa13_unconditional`):**
Unconditional sharpening `κ = 14 → 13` for `|S * log 2 - A * log 3|` using Gear-3 `L = 27720`
(`b = 2848/1000 < 2.848247`). -/
theorem linear_form_two_log_kappa13_unconditional :
    ∃ C₁₃ : ℝ, HasTwoLogMeasure 13 C₁₃ := by
  obtain ⟨C_lcm, hcl, hlcm⟩ := exists_lcm_2848
  have hcl_pos : 0 < C_lcm := lt_of_lt_of_le zero_lt_one hcl
  have hD6_pos : 0 < D6Beukers := by unfold D6Beukers; positivity
  have hσ : (1 : ℝ) < σBeukers := by unfold σBeukers D6Beukers; norm_num
  have hQ : (1 : ℝ) ≤ QBeukers := by unfold QBeukers D6Beukers; norm_num
  have hc1 : 1 ≤ 4 * C_lcm := by linarith
  let C0 : ℝ := C_lcm * D6Beukers * 237081600
  have hC0 : 0 < C0 := mul_pos (mul_pos hcl_pos hD6_pos) (by norm_num)
  let approx : Approximants C0 C_lcm QBeukers σBeukers :=
    { q := twoq
      p := twop
      r := twor
      growth := twoq_growth_beukers hcl hlcm
      decay2 := twop_decay_beukers hcl hlcm
      decay3 := twor_decay_beukers hcl hlcm
      nondeg := two_nondeg }
  let C₁₃ : ℝ := 2 * C0 * (4 * C_lcm * σBeukers ^ 2) ^ 13
  have hσ_pos : 0 < σBeukers := lt_trans zero_lt_one hσ
  have hC₁₃_pos : 0 < C₁₃ :=
    mul_pos (mul_pos two_pos hC0)
      (pow_pos (mul_pos (mul_pos (by norm_num) hcl_pos) (sq_pos_of_pos hσ_pos)) 13)
  refine ⟨C₁₃, by norm_num, hC₁₃_pos, fun S A hS hAS => ?_⟩
  have h := linear_form_poly_bound approx hσ hQ hC0 hc1 13
    q_beukers_le_sigma_13 S A hS hAS
  rw [show (S : ℝ) ^ (13 : ℝ) = (S : ℝ) ^ (13 : ℕ) by norm_cast]
  exact h

private lemma prod_lt_prod_nat_local {A : ℕ} (f g : Fin A → ℕ) (hA : 1 ≤ A)
    (hle : ∀ j, f j ≤ g j) (hlt : ∀ j, f j < g j) :
    ∏ j : Fin A, f j < ∏ j : Fin A, g j := by
  induction A with
  | zero => omega
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    rcases eq_or_ne k 0 with rfl | hk
    · simp; exact hlt 0
    · have ihk := ih (fun j => f j.succ) (fun j => g j.succ) (by omega)
        (fun j => hle j.succ) (fun j => hlt j.succ)
      have h0 := hlt 0
      exact mul_lt_mul'' h0 ihk (Nat.zero_le _) (Nat.zero_le _)

/-- **Theorem 16 (`collatz_cycle_kappa13_and_parametric_min_cap`):**
Every `HasTwoLogMeasure κ C_κ` (`κ > 0`) imposes `n ≤ (C_κ / 3) * S^(κ + 1)` on Collatz cycle
minima `HasCollatzCycleWith n A S`; instantiating `κ = 13` unconditionally yields `n ≤ (C₁₃ / 3) * S^14`,
while `κ = 8` (`Rhin 1987`) yields `O(S^9)` and `κ = 5` yields `O(S^6)`. -/
theorem collatz_cycle_kappa13_and_parametric_min_cap :
    (∀ κ C_κ : ℝ, HasTwoLogMeasure κ C_κ →
      ∀ n A S : ℕ, HasCollatzCycleWith n A S →
        3 ^ A < 2 ^ S ∧ (n : ℝ) ≤ (C_κ / 3) * (S : ℝ) ^ (κ + 1)) ∧
    (∃ C₁₃ : ℝ, 0 < C₁₃ ∧
      ∀ n A S : ℕ, HasCollatzCycleWith n A S →
        3 ^ A < 2 ^ S ∧ (n : ℝ) ≤ (C₁₃ / 3) * (S : ℝ) ^ (14 : ℝ)) := by
  have hparam : ∀ κ C_κ : ℝ, HasTwoLogMeasure κ C_κ →
      ∀ n A S : ℕ, HasCollatzCycleWith n A S →
        3 ^ A < 2 ^ S ∧ (n : ℝ) ≤ (C_κ / 3) * (S : ℝ) ^ (κ + 1) := by
    intro κ C_κ ⟨hκ_pos, hC_pos, hmeas⟩ n A S hcyc
    rcases hcyc with ⟨hn, hA, hS, x, hx, hprod⟩
    have hpx_pos : 0 < ∏ j : Fin A, x j :=
      Finset.prod_pos fun j _ => Nat.lt_of_lt_of_le hn (hx j)
    have h3_lt_2 : 3 ^ A < 2 ^ S := by
      have hpx_lt : ∏ j : Fin A, (3 * x j) < ∏ j : Fin A, (3 * x j + 1) :=
        prod_lt_prod_nat_local (fun j => 3 * x j) (fun j => 3 * x j + 1) hA
          (fun j => by omega) (fun j => by omega)
      have h3eq : ∏ j : Fin A, (3 * x j) = 3 ^ A * ∏ j : Fin A, x j := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod, h3eq] at hpx_lt
      exact (Nat.mul_lt_mul_right hpx_pos).mp hpx_lt
    have hAS : A ≤ S := by
      by_contra hlt
      have hge : S + 1 ≤ A := by omega
      have h1 : 2 ^ S ≤ 3 ^ S := Nat.pow_le_pow_left (by decide) S
      have h2 : 3 ^ S < 3 ^ A := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    have hprodR : ∏ j : Fin A, ((1 : ℝ) + 1 / (3 * (x j : ℝ))) = (2 : ℝ) ^ S / (3 : ℝ) ^ A := by
      have hxR : ∀ j : Fin A, (0 : ℝ) < (x j : ℝ) := fun j => by
        exact_mod_cast Nat.lt_of_lt_of_le hn (hx j)
      have hp_pos : (0 : ℝ) < ∏ j : Fin A, (3 * (x j : ℝ)) :=
        Finset.prod_pos fun j _ => by positivity [hxR j]
      have hnum : (∏ j : Fin A, ((3 * (x j : ℝ) + 1))) =
          (2 : ℝ) ^ S * ∏ j : Fin A, (x j : ℝ) := by
        exact_mod_cast hprod
      have hden : ∏ j : Fin A, (3 * (x j : ℝ)) = (3 : ℝ) ^ A * ∏ j : Fin A, (x j : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc ∏ j : Fin A, ((1 : ℝ) + 1 / (3 * (x j : ℝ)))
          = ∏ j : Fin A, ((3 * (x j : ℝ) + 1) / (3 * (x j : ℝ))) := by
              refine Finset.prod_congr rfl fun j _ => ?_
              have := hxR j
              field_simp
        _ = (∏ j : Fin A, (3 * (x j : ℝ) + 1)) / (∏ j : Fin A, (3 * (x j : ℝ))) := by
              rw [Finset.prod_div_distrib (s := Finset.univ)]
        _ = ((2 : ℝ) ^ S * ∏ j : Fin A, (x j : ℝ)) /
              ((3 : ℝ) ^ A * ∏ j : Fin A, (x j : ℝ)) := by rw [hnum, hden]
        _ = (2 : ℝ) ^ S / (3 : ℝ) ^ A := by
              have hp0 : (∏ j : Fin A, (x j : ℝ)) ≠ 0 :=
                ne_of_gt (Finset.prod_pos fun j _ => hxR j)
              field_simp
    have hlog_eq : ∑ j : Fin A, Real.log (1 + 1 / (3 * (x j : ℝ))) =
        (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 := by
      rw [← Real.log_prod]
      · rw [hprodR, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      · intro j _
        have : (0 : ℝ) < (x j : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le hn (hx j)
        positivity
    have hsum_le : ∑ j : Fin A, Real.log (1 + 1 / (3 * (x j : ℝ))) ≤
        (A : ℝ) / (3 * (n : ℝ)) := by
      have hterm : ∀ j : Fin A, Real.log (1 + 1 / (3 * (x j : ℝ))) ≤ 1 / (3 * (n : ℝ)) := by
        intro j
        have hxj : (n : ℝ) ≤ (x j : ℝ) := by exact_mod_cast hx j
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have h1 : Real.log (1 + 1 / (3 * (x j : ℝ))) ≤ 1 / (3 * (x j : ℝ)) :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
        have h2 : 1 / (3 * (x j : ℝ)) ≤ 1 / (3 * (n : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        exact h1.trans h2
      calc ∑ j : Fin A, Real.log (1 + 1 / (3 * (x j : ℝ)))
          ≤ ∑ _j : Fin A, (1 / (3 * (n : ℝ))) := Finset.sum_le_sum fun j _ => hterm j
        _ = (A : ℝ) / (3 * (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hlog_nonneg : 0 ≤ (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 := by
      have hltR : (3 : ℝ) ^ A < (2 : ℝ) ^ S := by exact_mod_cast h3_lt_2
      have hlog := Real.log_lt_log (by positivity) hltR
      rw [Real.log_pow, Real.log_pow] at hlog
      linarith
    have hmeas_SA := hmeas S A hS hAS
    rw [abs_of_nonneg hlog_nonneg] at hmeas_SA
    have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
    have hSk_pos : (0 : ℝ) < (S : ℝ) ^ κ := Real.rpow_pos_of_pos hS_posR _
    have hCS_pos : 0 < C_κ * (S : ℝ) ^ κ := mul_pos hC_pos hSk_pos
    have hlow : 1 / (C_κ * (S : ℝ) ^ κ) ≤ (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 :=
      (div_le_iff₀ hCS_pos).mpr (by linarith)
    have hcomb : 1 / (C_κ * (S : ℝ) ^ κ) ≤ (A : ℝ) / (3 * (n : ℝ)) :=
      hlow.trans (hlog_eq ▸ hsum_le)
    have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn_le_A : (n : ℝ) ≤ (A : ℝ) * C_κ * (S : ℝ) ^ κ / 3 := by
      have hcross : 3 * (n : ℝ) ≤ (A : ℝ) * (C_κ * (S : ℝ) ^ κ) := by
        rw [div_le_div_iff₀ hCS_pos (by positivity), one_mul] at hcomb
        exact hcomb
      linarith
    have hA_le_S : (A : ℝ) ≤ (S : ℝ) := by exact_mod_cast hAS
    have hn_le_S : (n : ℝ) ≤ (S : ℝ) * C_κ * (S : ℝ) ^ κ / 3 := by
      refine hn_le_A.trans ?_
      have : 0 ≤ C_κ * (S : ℝ) ^ κ / 3 := by positivity
      nlinarith
    refine ⟨h3_lt_2, hn_le_S.trans_eq ?_⟩
    rw [Real.rpow_add hS_posR, Real.rpow_one]
    ring
  rcases linear_form_two_log_kappa13_unconditional with ⟨C₁₃, h13⟩
  refine ⟨hparam, C₁₃, h13.2.1, fun n A S hcyc => ?_⟩
  have hres := hparam 13 C₁₃ h13 n A S hcyc
  simpa [show (13 : ℝ) + 1 = 14 by norm_num] using hres

end CollatzAnalytic
