/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LcmBoundChebyshev

/-!
# Gear-3 `L = 27720, M₁ = 220` Chebyshev Certificate & `2.848^n` `lcmUpTo` Bound

Isolates the static `L = 27720, M₁ = 220` Chebyshev divisor tables, chunked `decide`
verification proofs (`cheb_c0`..`cheb_c19`), `2-3-5-7-11`-smooth prime-power factorisations,
and polynomial dominance inductions extracted from `CollatzAnalytic.TwoLogPadeBeukersSharp`.

Exports:
- `lcmUpTo_le_2848_div_1000_pow`: `lcm(1, ..., n) ≤ Clcm2848 * (2848 / 1000)^n` for all `n : ℕ`.
- `exists_lcm_2848`: existential packaging consumed by `TwoLogPadeBeukersSharp`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace CollatzAnalytic

/-! ## 1. Gear-3 `L = 27720, M₁ = 220` Chebyshev Certificate -/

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

/-! ## 2. Smooth `2-3-5-7-11` Factorisation & Ratio `R27720` -/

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

/-! ## 3. Polynomial Dominance & Unconditional `2.848^n` Bound -/

private theorem R27720_piece_q :
    eval235711 (91, 46, 26, 21, 11) * 291 * 1000 ^ 214 ≤ 2848 ^ 214 * 100 := by
  norm_num [eval235711]

private theorem R27720_piece_r1 :
    eval235711 (16, 17, 16, 7, 20) * 1000 ^ 112 ≤ 2848 ^ 112 := by
  norm_num [eval235711]

private theorem R27720_piece_r2 :
    eval235711 (20, 17, 19, 7, 21) * 1000 ^ 142 ≤ 2848 ^ 142 := by
  norm_num [eval235711]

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

theorem exists_lcm_2848 :
    ∃ C_lcm : ℝ, 1 ≤ C_lcm ∧ ∀ n : ℕ, (lcmUpTo n : ℝ) ≤ C_lcm * (2848 / 1000 : ℝ) ^ n :=
  ⟨Clcm2848, clcm2848_ge_one, lcmUpTo_le_2848_div_1000_pow⟩

end CollatzAnalytic

/- APAF Bioinformatics | TwoLogPadeBeukersCert.lean | Approved | 2026-12-26 -/
