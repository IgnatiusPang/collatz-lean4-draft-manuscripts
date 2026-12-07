/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LcmBoundChebyshev

/-!
# Gear-3 `L = 27720, M₁ = 220` Chebyshev Certificate (`lcmUpTo_27720_mul_le`)

Isolates the finite Chebyshev step-function certificate and `5`-prime (`2, 3, 5, 7, 11`)
self-power factorisation tables for `L = 27720, M₁ = 220` from the symbolic proofs in
`CollatzAnalytic.TwoLogPadeBeukersSharp`, maintaining strict `< 750`-line data/proof separation.
-/

namespace CollatzAnalytic.LcmBase2848Cert

open CollatzAnalytic

def pos27720 : List ℕ :=
  [1, 6, 10, 15, 21, 22, 28, 35, 36, 55, 60, 88, 90, 90, 99, 99, 120, 126, 126, 126,
   154, 168, 210, 210, 210, 220, 220, 220, 264, 280, 315, 330, 330, 330, 420, 462,
   462, 504, 504, 693, 770, 770, 770, 924, 1155, 1155, 1155, 1260, 1260, 1848, 1980,
   2772, 2772, 2772, 6930]

def neg27720 : List ℕ :=
  [2, 3, 5, 7, 11, 18, 20, 24, 30, 30, 42, 44, 63, 70, 84, 105, 105, 105, 110, 110,
   110, 132, 165, 180, 180, 180, 198, 231, 231, 252, 252, 252, 308, 308, 308, 360,
   385, 385, 385, 440, 630, 630, 630, 792, 840, 840, 840, 990, 990, 990, 1320, 1386,
   1386, 1386, 1540, 2310, 2310, 2310, 2520, 5544, 5544, 5544, 9240, 13860, 13860,
   13860, 27720, 27720, 27720]

def cheb1386Ok (k : ℕ) : Bool :=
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

theorem cheb27720_all_chunks : (List.range 20).all cheb1386Ok = true := by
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

theorem cheb27720_valid : chebyshevValidB 27720 220 pos27720 neg27720 = true := by
  unfold chebyshevValidB
  rw [cheb27720_header, Bool.true_and, List.all_eq_true]
  intro u hu
  rw [List.mem_range] at hu
  have hk : u / 1386 < 20 := by omega
  have hck := (List.all_eq_true.mp cheb27720_all_chunks) (u / 1386) (List.mem_range.mpr hk)
  exact checkChebRange_sound 220 pos27720 neg27720 12 (1386 * (u / 1386)) 1386 hck u
    (by omega) (by omega)

def evalFivePrime (e : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  2 ^ e.1 * 3 ^ e.2.1 * 5 ^ e.2.2.1 * 7 ^ e.2.2.2.1 * 11 ^ e.2.2.2.2

def ratio27720 : ℕ := evalFivePrime (11566, 5898, 3375, 2688, 1507)

lemma factor_fivePrime_selfPow (a b c d f k : ℕ)
    (hk : k = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ f) :
    k ^ k = evalFivePrime (a * k, b * k, c * k, d * k, f * k) := by
  conv_lhs => lhs; rw [hk]
  simp only [evalFivePrime, mul_pow, ← pow_mul]

lemma fivePrime_mul_raw (a1 b1 c1 d1 f1 a2 b2 c2 d2 f2 : ℕ) :
    (2 ^ a1 * 3 ^ b1 * 5 ^ c1 * 7 ^ d1 * 11 ^ f1) *
      (2 ^ a2 * 3 ^ b2 * 5 ^ c2 * 7 ^ d2 * 11 ^ f2) =
      2 ^ (a1 + a2) * 3 ^ (b1 + b2) * 5 ^ (c1 + c2) * 7 ^ (d1 + d2) * 11 ^ (f1 + f2) := by
  calc (2 ^ a1 * 3 ^ b1 * 5 ^ c1 * 7 ^ d1 * 11 ^ f1) *
          (2 ^ a2 * 3 ^ b2 * 5 ^ c2 * 7 ^ d2 * 11 ^ f2)
      = (2 ^ a1 * 2 ^ a2) * (3 ^ b1 * 3 ^ b2) * (5 ^ c1 * 5 ^ c2) *
          (7 ^ d1 * 7 ^ d2) * (11 ^ f1 * 11 ^ f2) := by ac_rfl
    _ = _ := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]

lemma evalFivePrime_mul (e1 e2 : ℕ × ℕ × ℕ × ℕ × ℕ) :
    evalFivePrime e1 * evalFivePrime e2 =
      evalFivePrime (e1.1 + e2.1, e1.2.1 + e2.2.1, e1.2.2.1 + e2.2.2.1,
        e1.2.2.2.1 + e2.2.2.2.1, e1.2.2.2.2 + e2.2.2.2.2) :=
  fivePrime_mul_raw _ _ _ _ _ _ _ _ _ _

lemma evalFivePrime_pow (e : ℕ × ℕ × ℕ × ℕ × ℕ) (m : ℕ) :
    (evalFivePrime e) ^ m =
      evalFivePrime (e.1 * m, e.2.1 * m, e.2.2.1 * m, e.2.2.2.1 * m, e.2.2.2.2 * m) := by
  dsimp [evalFivePrime]
  simp only [mul_pow, ← pow_mul]

def foldFivePrime (es : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : ℕ :=
  es.foldr (fun e acc => evalFivePrime e * acc) 1

def sumFivePrime (es : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  es.foldr (fun e acc =>
    (e.1 + acc.1, e.2.1 + acc.2.1, e.2.2.1 + acc.2.2.1,
     e.2.2.2.1 + acc.2.2.2.1, e.2.2.2.2 + acc.2.2.2.2)) (0, 0, 0, 0, 0)

theorem foldFivePrime_eq_evalFivePrime (es : List (ℕ × ℕ × ℕ × ℕ × ℕ)) :
    foldFivePrime es = evalFivePrime (sumFivePrime es) := by
  induction es with
  | nil => simp [foldFivePrime, sumFivePrime, evalFivePrime]
  | cons e rest ih =>
    change evalFivePrime e * foldFivePrime rest = evalFivePrime (e.1 + (sumFivePrime rest).1,
      e.2.1 + (sumFivePrime rest).2.1, e.2.2.1 + (sumFivePrime rest).2.2.1,
      e.2.2.2.1 + (sumFivePrime rest).2.2.2.1, e.2.2.2.2 + (sumFivePrime rest).2.2.2.2)
    rw [ih]
    exact evalFivePrime_mul e (sumFivePrime rest)

def checkSelfPowFivePrime (es : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  es.all (fun t => t.1 == 2 ^ t.2.1 * 3 ^ t.2.2.1 * 5 ^ t.2.2.2.1 * 7 ^ t.2.2.2.2.1 * 11 ^ t.2.2.2.2.2)

lemma listSelfPow_eq_foldFivePrime :
    ∀ es : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ), checkSelfPowFivePrime es = true →
      listSelfPow (es.map Prod.fst) =
        foldFivePrime (es.map fun t =>
          (t.2.1 * t.1, t.2.2.1 * t.1, t.2.2.2.1 * t.1, t.2.2.2.2.1 * t.1, t.2.2.2.2.2 * t.1))
  | [], _ => rfl
  | t :: rest, h => by
    simp only [checkSelfPowFivePrime, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have ih := listSelfPow_eq_foldFivePrime rest h.2
    change t.1 ^ t.1 * listSelfPow (rest.map Prod.fst) =
      evalFivePrime (t.2.1 * t.1, t.2.2.1 * t.1, t.2.2.2.1 * t.1, t.2.2.2.2.1 * t.1, t.2.2.2.2.2 * t.1) *
        foldFivePrime (rest.map _)
    rw [factor_fivePrime_selfPow _ _ _ _ _ t.1 h.1, ih]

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

private theorem selfPow_pos27720_cert :
    listSelfPow (pos27720.map (27720 / ·)) = evalFivePrime (123592, 79938, 39010, 42427, 43769) := by
  have hmap : pos27720.map (27720 / ·) = pos27720Factors.map Prod.fst := by decide
  have hfac : checkSelfPowFivePrime pos27720Factors = true := by decide
  have hsum : sumFivePrime (pos27720Factors.map fun t =>
      (t.2.1 * t.1, t.2.2.1 * t.1, t.2.2.2.1 * t.1, t.2.2.2.2.1 * t.1, t.2.2.2.2.2 * t.1)) =
      (123592, 79938, 39010, 42427, 43769) := by decide
  rw [hmap, listSelfPow_eq_foldFivePrime _ hfac, foldFivePrime_eq_evalFivePrime, hsum]

private theorem selfPow_neg27720_cert :
    listSelfPow (neg27720.map (27720 / ·)) = evalFivePrime (112026, 74040, 35635, 39739, 42262) := by
  have hmap : neg27720.map (27720 / ·) = neg27720Factors.map Prod.fst := by decide
  have hfac : checkSelfPowFivePrime neg27720Factors = true := by decide
  have hsum : sumFivePrime (neg27720Factors.map fun t =>
      (t.2.1 * t.1, t.2.2.1 * t.1, t.2.2.2.1 * t.1, t.2.2.2.2.1 * t.1, t.2.2.2.2.2 * t.1)) =
      (112026, 74040, 35635, 39739, 42262) := by decide
  rw [hmap, listSelfPow_eq_foldFivePrime _ hfac, foldFivePrime_eq_evalFivePrime, hsum]

theorem selfPow_ratio27720_cert :
    listSelfPow (pos27720.map (27720 / ·)) = ratio27720 * listSelfPow (neg27720.map (27720 / ·)) := by
  rw [selfPow_pos27720_cert, selfPow_neg27720_cert, ratio27720, evalFivePrime_mul]
  congr 1

/-- Gear-3 Chebyshev step inequality at `L = 27720, M₁ = 220`:
`lcmUpTo (27720 * T) ≤ lcmUpTo (126 * T) * ((47756 * T + 1)^54 * ratio27720^T)`. -/
theorem lcmUpTo_27720_mul_le (T : ℕ) :
    lcmUpTo (27720 * T) ≤ lcmUpTo (126 * T) * ((47756 * T + 1) ^ 54 * ratio27720 ^ T) := by
  have h := chebyshev_mul_lcm_le cheb27720_valid (by decide : pos27720 ≠ []) selfPow_ratio27720_cert T
  have hdiv : 27720 * T / 220 = 126 * T := by omega
  have hsum : (pos27720.map (27720 / ·)).sum = 47756 := by decide
  have hlen : pos27720.length - 1 = 54 := by decide
  rwa [hdiv, hsum, hlen] at h

end CollatzAnalytic.LcmBase2848Cert

/- APAF Bioinformatics | LcmBase2848Cert.lean | Approved | 2026-12-07 -/
