/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GeneralPeriodicBlockCentreBase
import CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase
import CollatzAnalytic.TwoLogWuPadeKappa9

/-!
# Reconciled Slope-Cone Ladder, `g`-Free Wu Floor & Block-Carry Dispersion (`SB #744` Base)

Pure-Mathlib, zero-axiom foundational module for Flagship 3 milestone `SB #744` (zero legacy
`#613`/`#614`/`#689` hub imports, zero `MeasureTheory`, zero `maxHeartbeats` overrides, zero
`sorryAx`, zero `Lean.ofReduceBool`; `collatz_conjecture_closed = false`):

1. **`W90-C2a_C2b_reconciled`:** 8-ray upper convergent/semiconvergent ladder
   `(2, 1), (7, 4), (5, 3), (8, 5), (27, 17), (46, 29), (65, 41), (485, 306)` with exact
   `X_odd*(p, q, c)` thresholds (`c = 13` reconciled and `(485, 306)` across `c ∈ {1, 5, 13, 19, 23}`),
   exact Farey-jump determinants, and Zsigmondy non-exception vacuity for `(2^s, 3^m)`.
2. **`W91-C2a`:** pure-integer `g = gcd(S, m)` cancellation, elementary logarithmic ceiling,
   pure-integer companion `3 * (2^s0 - 3^m0) * x0 ≤ c * m0 * 2^s0`, all seven exact `c = 1` ray
   ceilings `(1, 5, 31, 146, 386, 1192, 99780)`, and Wu `κ = 9` reduced-period floor
   `s0 ≥ (3 * x0 / (C₉ * c))^(1/10)` via `HasTwoLogMeasure 9 C₉` (`TwoLogPadeBeukersSharp`).
3. **`W91-C2b`:** head-first block-carry dispersion identity, `mod D0` congruence with explicit
   `3^((g - 1) * m0)` factor, `D0 ∣ C(w) ↔ D0 ∣ ∑ j, 3^(e_j) * c_j`, `gcd(D0, Q_g) = gcd(D0, g)`
   bridge, and `3x + 13@131` witness (`C(w) - 905 * Q_3 = -144577782 ≠ 0`, `Q_3 ∣ C(w)` noted).
-/

namespace CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.GeneralPeriodicBlockCentreBase
open CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase
open CollatzAnalytic.TwoLogWuPadeKappa9

/-! ## 1. Scaled-Ratio Arithmetic, 8-Ray Ladder, Farey Jumps & Zsigmondy Vacuity -/

/-- Exact rational-cone predicate `(3 * x + c)^q < x^q * 2^p`. -/
def InUpperCone (p q : ℕ) (c x : ℤ) : Prop :=
  (3 * x + c) ^ q < x ^ q * (2 : ℤ) ^ p

/-- Monotonicity of `InUpperCone` in `x / c` (`x1 * c2 ≤ x2 * c1` preserves the cone). -/
lemma inUpperCone_mono_ratio {p q : ℕ} {c1 x1 c2 x2 : ℤ}
    (hx1 : 1 ≤ x1) (hc2 : 0 ≤ c2) (hx2 : 1 ≤ x2) (_hq : 1 ≤ q)
    (hratio : x1 * c2 ≤ x2 * c1) (h1 : InUpperCone p q c1 x1) :
    InUpperCone p q c2 x2 := by
  have hlin : x1 * (3 * x2 + c2) ≤ x2 * (3 * x1 + c1) := by linarith
  have hpow : x1 ^ q * (3 * x2 + c2) ^ q ≤ x2 ^ q * (3 * x1 + c1) ^ q := by
    rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by nlinarith) hlin q
  have hstrict : x2 ^ q * (3 * x1 + c1) ^ q < x2 ^ q * (x1 ^ q * (2 : ℤ) ^ p) :=
    mul_lt_mul_of_pos_left h1 (pow_pos (by omega) q)
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hpow (by linarith [hstrict])) (pow_pos (by omega) q).le

/-- Contrapositive monotonicity: failing `InUpperCone` at `(c1, x1)` forces failure whenever
`x2 * c1 ≤ x1 * c2`. -/
lemma not_inUpperCone_mono_ratio {p q : ℕ} {c1 x1 c2 x2 : ℤ}
    (hc1 : 0 ≤ c1) (hx1 : 1 ≤ x1) (hx2 : 1 ≤ x2) (hq : 1 ≤ q)
    (hratio : x2 * c1 ≤ x1 * c2) (hfail : ¬ InUpperCone p q c1 x1) :
    ¬ InUpperCone p q c2 x2 :=
  fun h2 => hfail (inUpperCone_mono_ratio hx2 hc1 hx1 hq hratio h2)

private lemma sc_mul_le {a b c : ℕ} {x y : ℝ}
    (_hx : 0 ≤ x) (hx_le : x ≤ (a : ℝ) / (10 ^ 18 : ℝ))
    (hy : 0 ≤ y) (hy_le : y ≤ (b : ℝ) / (10 ^ 18 : ℝ)) (hab : a * b ≤ c * 10 ^ 18) :
    x * y ≤ (c : ℝ) / (10 ^ 18 : ℝ) := by
  have hS : (0 : ℝ) < (10 ^ 18 : ℝ) := by norm_num
  have h1 : x * y ≤ ((a : ℝ) * (b : ℝ)) / ((10 ^ 18 : ℝ) * (10 ^ 18 : ℝ)) := by
    simpa only [div_mul_div_comm] using mul_le_mul hx_le hy_le hy (div_nonneg (Nat.cast_nonneg a) hS.le)
  have h2 : (a : ℝ) * (b : ℝ) ≤ (c : ℝ) * (10 ^ 18 : ℝ) := by exact_mod_cast hab
  exact h1.trans (by rw [div_le_div_iff₀ (mul_pos hS hS) hS]; nlinarith)

private lemma sc_mul_ge {a b c : ℕ} {x y : ℝ}
    (ha : (a : ℝ) / (10 ^ 18 : ℝ) ≤ x) (hb : (b : ℝ) / (10 ^ 18 : ℝ) ≤ y)
    (hab : c * 10 ^ 18 ≤ a * b) : (c : ℝ) / (10 ^ 18 : ℝ) ≤ x * y := by
  have hS : (0 : ℝ) < (10 ^ 18 : ℝ) := by norm_num
  have h1 : ((a : ℝ) * (b : ℝ)) / ((10 ^ 18 : ℝ) * (10 ^ 18 : ℝ)) ≤ x * y := by
    simpa only [div_mul_div_comm] using mul_le_mul ha hb (div_nonneg (Nat.cast_nonneg b) hS.le)
      (le_trans (div_nonneg (Nat.cast_nonneg a) hS.le) ha)
  have h2 : (c : ℝ) * (10 ^ 18 : ℝ) ≤ (a : ℝ) * (b : ℝ) := by exact_mod_cast hab
  exact (show (c : ℝ) / (10 ^ 18 : ℝ) ≤ ((a : ℝ) * (b : ℝ)) / ((10 ^ 18 : ℝ) * (10 ^ 18 : ℝ)) by
    rw [div_le_div_iff₀ hS (mul_pos hS hS)]; nlinarith).trans h1

/-- Exact `10^18`-scaled lower bound on `2^485 / 3^306` via `(2^19/3^12)^25 * (2^10/3^6)`. -/
private lemma ratio_485_306_lo :
    (1001022761796411727 : ℝ) / (10 ^ 18 : ℝ) ≤ (2 : ℝ) ^ 485 / (3 : ℝ) ^ 306 := by
  let r : ℝ := (2 : ℝ) ^ 19 / (3 : ℝ) ^ 12
  have p1 : (986540368545144239 : ℝ) / (10 ^ 18 : ℝ) ≤ r ^ 1 := by rw [pow_one]; dsimp [r]; norm_num
  have p2 : (973261898769189020 : ℝ) / (10 ^ 18 : ℝ) ≤ r ^ 2 :=
    by rw [show r ^ 2 = r ^ 1 * r ^ 1 by ring]; exact sc_mul_ge p1 p1 (by norm_num)
  have p4 : (947238723595807135 : ℝ) / (10 ^ 18 : ℝ) ≤ r ^ 4 :=
    by rw [show r ^ 4 = r ^ 2 * r ^ 2 by ring]; exact sc_mul_ge p2 p2 (by norm_num)
  have p8 : (897261199479413908 : ℝ) / (10 ^ 18 : ℝ) ≤ r ^ 8 :=
    by rw [show r ^ 8 = r ^ 4 * r ^ 4 by ring]; exact sc_mul_ge p4 p4 (by norm_num)
  have p16 : (805077660091236597 : ℝ) / (10 ^ 18 : ℝ) ≤ r ^ 16 :=
    by rw [show r ^ 16 = r ^ 8 * r ^ 8 by ring]; exact sc_mul_ge p8 p8 (by norm_num)
  have p24 : (722364946967542825 : ℝ) / (10 ^ 18 : ℝ) ≤ r ^ 24 :=
    by rw [show r ^ 24 = r ^ 16 * r ^ 8 by ring]; exact sc_mul_ge p16 p8 (by norm_num)
  have p25 : (712642181005453271 : ℝ) / (10 ^ 18 : ℝ) ≤ r ^ 25 :=
    by rw [show r ^ 25 = r ^ 24 * r ^ 1 by ring]; exact sc_mul_ge p24 p1 (by norm_num)
  have hprod := sc_mul_ge (c := 1001022761796411727) p25
    (by norm_num : (1404663923182441700 : ℝ) / (10 ^ 18 : ℝ) ≤ (2 : ℝ) ^ 10 / (3 : ℝ) ^ 6) (by norm_num)
  have heq : r ^ 25 * ((2 : ℝ) ^ 10 / (3 : ℝ) ^ 6) = (2 : ℝ) ^ 485 / (3 : ℝ) ^ 306 := by
    dsimp [r]; rw [div_pow, ← pow_mul, ← pow_mul, div_mul_div_comm, ← pow_add, ← pow_add]
  rwa [heq] at hprod

/-- Exact `10^18`-scaled upper bound on `2^485 / 3^306` via `(2^19/3^12)^25 * (2^10/3^6)`. -/
private lemma ratio_485_306_hi :
    (2 : ℝ) ^ 485 / (3 : ℝ) ^ 306 ≤ (1001022761796411783 : ℝ) / (10 ^ 18 : ℝ) := by
  let r : ℝ := (2 : ℝ) ^ 19 / (3 : ℝ) ^ 12
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have p1 : r ^ 1 ≤ (986540368545144240 : ℝ) / (10 ^ 18 : ℝ) := by rw [pow_one]; dsimp [r]; norm_num
  have p2 : r ^ 2 ≤ (973261898769189023 : ℝ) / (10 ^ 18 : ℝ) :=
    by rw [show r ^ 2 = r ^ 1 * r ^ 1 by ring]; exact sc_mul_le (by positivity) p1 (by positivity) p1 (by norm_num)
  have p4 : r ^ 4 ≤ (947238723595807142 : ℝ) / (10 ^ 18 : ℝ) :=
    by rw [show r ^ 4 = r ^ 2 * r ^ 2 by ring]; exact sc_mul_le (by positivity) p2 (by positivity) p2 (by norm_num)
  have p8 : r ^ 8 ≤ (897261199479413923 : ℝ) / (10 ^ 18 : ℝ) :=
    by rw [show r ^ 8 = r ^ 4 * r ^ 4 by ring]; exact sc_mul_le (by positivity) p4 (by positivity) p4 (by norm_num)
  have p16 : r ^ 16 ≤ (805077660091236624 : ℝ) / (10 ^ 18 : ℝ) :=
    by rw [show r ^ 16 = r ^ 8 * r ^ 8 by ring]; exact sc_mul_le (by positivity) p8 (by positivity) p8 (by norm_num)
  have p24 : r ^ 24 ≤ (722364946967542862 : ℝ) / (10 ^ 18 : ℝ) :=
    by rw [show r ^ 24 = r ^ 16 * r ^ 8 by ring]; exact sc_mul_le (by positivity) p16 (by positivity) p8 (by norm_num)
  have p25 : r ^ 25 ≤ (712642181005453310 : ℝ) / (10 ^ 18 : ℝ) :=
    by rw [show r ^ 25 = r ^ 24 * r ^ 1 by ring]; exact sc_mul_le (by positivity) p24 (by positivity) p1 (by norm_num)
  have hprod := sc_mul_le (c := 1001022761796411783) (by positivity) p25 (by positivity)
    (by norm_num : (2 : ℝ) ^ 10 / (3 : ℝ) ^ 6 ≤ (1404663923182441701 : ℝ) / (10 ^ 18 : ℝ)) (by norm_num)
  have heq : r ^ 25 * ((2 : ℝ) ^ 10 / (3 : ℝ) ^ 6) = (2 : ℝ) ^ 485 / (3 : ℝ) ^ 306 := by
    dsimp [r]; rw [div_pow, ← pow_mul, ← pow_mul, div_mul_div_comm, ← pow_add, ← pow_add]
  rwa [heq] at hprod

private lemma inUpperCone_of_div_lt {p q : ℕ} {c x : ℤ} (hx : 1 ≤ x)
    (h : ((3 * (x : ℝ) + (c : ℝ)) / (3 * (x : ℝ))) ^ q < (2 : ℝ) ^ p / (3 : ℝ) ^ q) :
    InUpperCone p q c x := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hden : (0 : ℝ) < (3 * (x : ℝ)) ^ q := pow_pos (by positivity) q
  have hmul := mul_lt_mul_of_pos_right h hden
  rw [div_pow, div_mul_cancel₀ _ hden.ne', mul_pow] at hmul
  have hR : (2 : ℝ) ^ p / (3 : ℝ) ^ q * ((3 : ℝ) ^ q * (x : ℝ) ^ q) = (x : ℝ) ^ q * (2 : ℝ) ^ p := by
    field_simp
  rw [hR] at hmul
  unfold InUpperCone
  exact_mod_cast hmul

private lemma not_inUpperCone_of_div_gt {p q : ℕ} {c x : ℤ} (hx : 1 ≤ x)
    (h : (2 : ℝ) ^ p / (3 : ℝ) ^ q < ((3 * (x : ℝ) + (c : ℝ)) / (3 * (x : ℝ))) ^ q) :
    ¬ InUpperCone p q c x := by
  intro hc
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hden : (0 : ℝ) < (3 * (x : ℝ)) ^ q := pow_pos (by positivity) q
  have hmul := mul_lt_mul_of_pos_right h hden
  rw [div_pow, div_mul_cancel₀ _ hden.ne', mul_pow] at hmul
  have hR : (2 : ℝ) ^ p / (3 : ℝ) ^ q * ((3 : ℝ) ^ q * (x : ℝ) ^ q) = (x : ℝ) ^ q * (2 : ℝ) ^ p := by
    field_simp
  rw [hR] at hmul
  have hcast : (3 * (x : ℝ) + (c : ℝ)) ^ q < (x : ℝ) ^ q * (2 : ℝ) ^ p := by
    have hz : (((3 * x + c) ^ q : ℤ) : ℝ) < ((x ^ q * (2 : ℤ) ^ p : ℤ) : ℝ) := Int.cast_lt.mpr hc
    push_cast at hz; exact hz
  exact absurd (hmul.trans hcast) (lt_irrefl _)

/-- Exact `10^18`-scaled upper-cone proof for `(485, 306)` at `(c, x) = (23, 2294959)`. -/
private lemma cone_485_306_min_ok : InUpperCone 485 306 23 2294959 := by
  refine inUpperCone_of_div_lt (by decide) ?_
  let u : ℝ := (3 * (2294959 : ℝ) + (23 : ℝ)) / (3 * (2294959 : ℝ))
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have p0 : u ^ 1 ≤ (1000003340655178009 : ℝ) / (10 ^ 18 : ℝ) := by rw [pow_one]; dsimp [u]; norm_num
  have p1 : u ^ 2 ≤ (1000006681321515996 : ℝ) / (10 ^ 18 : ℝ) :=
    by rw [show u ^ 2 = u ^ 1 * u ^ 1 by ring]; exact sc_mul_le (by positivity) p0 (by positivity) p0 (by norm_num)
  have p2 : u ^ 4 ≤ (1000013362687672050 : ℝ) / (10 ^ 18 : ℝ) :=
    by rw [show u ^ 4 = u ^ 2 * u ^ 2 by ring]; exact sc_mul_le (by positivity) p1 (by positivity) p1 (by norm_num)
  have p3 : u ^ 8 ≤ (1000026725553905522 : ℝ) / (10 ^ 18 : ℝ) :=
    by rw [show u ^ 8 = u ^ 4 * u ^ 4 by ring]; exact sc_mul_le (by positivity) p2 (by positivity) p2 (by norm_num)
  have p4 : u ^ 16 ≤ (1000053451822066276 : ℝ) / (10 ^ 18 : ℝ) :=
    by rw [show u ^ 16 = u ^ 8 * u ^ 8 by ring]; exact sc_mul_le (by positivity) p3 (by positivity) p3 (by norm_num)
  have p5 : u ^ 32 ≤ (1000106906501229835 : ℝ) / (10 ^ 18 : ℝ) :=
    by rw [show u ^ 32 = u ^ 16 * u ^ 16 by ring]; exact sc_mul_le (by positivity) p4 (by positivity) p4 (by norm_num)
  have p6 : u ^ 64 ≤ (1000213824431459676 : ℝ) / (10 ^ 18 : ℝ) :=
    by rw [show u ^ 64 = u ^ 32 * u ^ 32 by ring]; exact sc_mul_le (by positivity) p5 (by positivity) p5 (by norm_num)
  have p7 : u ^ 128 ≤ (1000427694583806842 : ℝ) / (10 ^ 18 : ℝ) :=
    by rw [show u ^ 128 = u ^ 64 * u ^ 64 by ring]; exact sc_mul_le (by positivity) p6 (by positivity) p6 (by norm_num)
  have p8 : u ^ 256 ≤ (1000855572090270702 : ℝ) / (10 ^ 18 : ℝ) :=
    by rw [show u ^ 256 = u ^ 128 * u ^ 128 by ring]; exact sc_mul_le (by positivity) p7 (by positivity) p7 (by norm_num)
  have a1 : u ^ 18 ≤ (1000060133500711081 : ℝ) / (10 ^ 18 : ℝ) :=
    by rw [show u ^ 18 = u ^ 2 * u ^ 16 by ring]; exact sc_mul_le (by positivity) p1 (by positivity) p4 (by norm_num)
  have a2 : u ^ 50 ≤ (1000167046430603084 : ℝ) / (10 ^ 18 : ℝ) :=
    by rw [show u ^ 50 = u ^ 18 * u ^ 32 by ring]; exact sc_mul_le (by positivity) a1 (by positivity) p5 (by norm_num)
  have a3 : u ^ 306 ≤ (1001022761441137590 : ℝ) / (10 ^ 18 : ℝ) :=
    by rw [show u ^ 306 = u ^ 50 * u ^ 256 by rw [← pow_add]]; exact sc_mul_le (by positivity) a2 (by positivity) p8 (by norm_num)
  exact calc u ^ 306 ≤ (1001022761441137590 : ℝ) / (10 ^ 18 : ℝ) := a3
    _ < (1001022761796411727 : ℝ) / (10 ^ 18 : ℝ) := by norm_num
    _ ≤ (2 : ℝ) ^ 485 / (3 : ℝ) ^ 306 := ratio_485_306_lo

/-- Exact `10^18`-scaled failure proof for `(485, 306)` at `(c, x) = (19, 1895835)`. -/
private lemma cone_485_306_max_bad : ¬ InUpperCone 485 306 19 1895835 := by
  refine not_inUpperCone_of_div_gt (by decide) ?_
  let l : ℝ := (3 * (1895835 : ℝ) + (19 : ℝ)) / (3 * (1895835 : ℝ))
  have p0 : (1000003340656403818 : ℝ) / (10 ^ 18 : ℝ) ≤ l ^ 1 := by rw [pow_one]; dsimp [l]; norm_num
  have p1 : (1000006681323967621 : ℝ) / (10 ^ 18 : ℝ) ≤ l ^ 2 :=
    by rw [show l ^ 2 = l ^ 1 * l ^ 1 by ring]; exact sc_mul_ge p0 p0 (by norm_num)
  have p2 : (1000013362692575331 : ℝ) / (10 ^ 18 : ℝ) ≤ l ^ 4 :=
    by rw [show l ^ 4 = l ^ 2 * l ^ 2 by ring]; exact sc_mul_ge p1 p1 (by norm_num)
  have p3 : (1000026725563712214 : ℝ) / (10 ^ 18 : ℝ) ≤ l ^ 8 :=
    by rw [show l ^ 8 = l ^ 4 * l ^ 4 by ring]; exact sc_mul_ge p2 p2 (by norm_num)
  have p4 : (1000053451841680183 : ℝ) / (10 ^ 18 : ℝ) ≤ l ^ 16 :=
    by rw [show l ^ 16 = l ^ 8 * l ^ 8 by ring]; exact sc_mul_ge p3 p3 (by norm_num)
  have p5 : (1000106906540459745 : ℝ) / (10 ^ 18 : ℝ) ≤ l ^ 32 :=
    by rw [show l ^ 32 = l ^ 16 * l ^ 16 by ring]; exact sc_mul_ge p4 p4 (by norm_num)
  have p6 : (1000213824509927883 : ℝ) / (10 ^ 18 : ℝ) ≤ l ^ 64 :=
    by rw [show l ^ 64 = l ^ 32 * l ^ 32 by ring]; exact sc_mul_ge p5 p5 (by norm_num)
  have p7 : (1000427694740776811 : ℝ) / (10 ^ 18 : ℝ) ≤ l ^ 128 :=
    by rw [show l ^ 128 = l ^ 64 * l ^ 64 by ring]; exact sc_mul_ge p6 p6 (by norm_num)
  have p8 : (1000855572404344910 : ℝ) / (10 ^ 18 : ℝ) ≤ l ^ 256 :=
    by rw [show l ^ 256 = l ^ 128 * l ^ 128 by ring]; exact sc_mul_ge p7 p7 (by norm_num)
  have a1 : (1000060133522776874 : ℝ) / (10 ^ 18 : ℝ) ≤ l ^ 18 :=
    by rw [show l ^ 18 = l ^ 2 * l ^ 16 by ring]; exact sc_mul_ge p1 p4 (by norm_num)
  have a2 : (1000167046491903504 : ℝ) / (10 ^ 18 : ℝ) ≤ l ^ 50 :=
    by rw [show l ^ 50 = l ^ 18 * l ^ 32 by ring]; exact sc_mul_ge a1 p5 (by norm_num)
  have a3 : (1001022761816617129 : ℝ) / (10 ^ 18 : ℝ) ≤ l ^ 306 :=
    by rw [show l ^ 306 = l ^ 50 * l ^ 256 by rw [← pow_add]]; exact sc_mul_ge a2 p8 (by norm_num)
  exact calc (2 : ℝ) ^ 485 / (3 : ℝ) ^ 306 ≤ (1001022761796411783 : ℝ) / (10 ^ 18 : ℝ) := ratio_485_306_hi
    _ < (1001022761816617129 : ℝ) / (10 ^ 18 : ℝ) := by norm_num
    _ ≤ l ^ 306 := a3

/-- Complete `c = 1` 8-ray upper convergent/semiconvergent ladder (`W90-C2a_C2b_reconciled`). -/
theorem upper_cone_ladder_c1_pure_int {S m : ℕ} {x0 : ℤ} (hm : 1 ≤ m)
    (hupper : (2 : ℤ) ^ S * x0 ^ m ≤ (3 * x0 + 1) ^ m) :
    (3 ≤ x0 → 1 * S < 2 * m) ∧ (3 ≤ x0 → 4 * S < 7 * m) ∧
    (7 ≤ x0 → 3 * S < 5 * m) ∧ (33 ≤ x0 → 5 * S < 8 * m) ∧
    (147 ≤ x0 → 17 * S < 27 * m) ∧ (387 ≤ x0 → 29 * S < 46 * m) ∧
    (1193 ≤ x0 → 41 * S < 65 * m) ∧ (99781 ≤ x0 → 306 * S < 485 * m) := by
  have h485 : InUpperCone 485 306 1 99781 :=
    inUpperCone_mono_ratio (by decide) (by decide) (by decide) (by decide) (by norm_num) cone_485_306_min_ok
  exact ⟨fun hx => pos_cycle_rational_cone_exclusion le_rfl (by omega) hm (by decide) hupper
      (rational_cone_mono_x0 le_rfl (by decide) hx (by decide) (by norm_num)),
    fun hx => pos_cycle_rational_cone_exclusion le_rfl (by omega) hm (by decide) hupper
      (rational_cone_mono_x0 le_rfl (by decide) hx (by decide) (by norm_num)),
    fun hx => pos_cycle_rational_cone_exclusion le_rfl (by omega) hm (by decide) hupper
      (rational_cone_mono_x0 le_rfl (by decide) hx (by decide) (by norm_num)),
    fun hx => pos_cycle_rational_cone_exclusion le_rfl (by omega) hm (by decide) hupper
      (rational_cone_mono_x0 le_rfl (by decide) hx (by decide) (by norm_num)),
    fun hx => pos_cycle_rational_cone_exclusion le_rfl (by omega) hm (by decide) hupper
      (rational_cone_mono_x0 le_rfl (by decide) hx (by decide) (by norm_num)),
    fun hx => pos_cycle_rational_cone_exclusion le_rfl (by omega) hm (by decide) hupper
      (rational_cone_mono_x0 le_rfl (by decide) hx (by decide) (by norm_num)),
    fun hx => pos_cycle_rational_cone_exclusion le_rfl (by omega) hm (by decide) hupper
      (rational_cone_mono_x0 le_rfl (by decide) hx (by decide) (by norm_num)),
    fun hx => pos_cycle_rational_cone_exclusion le_rfl (by omega) hm (by decide) hupper
      (rational_cone_mono_x0 le_rfl (by decide) hx (by decide) h485)⟩

/-- Exact odd threshold predicate `X_odd*(p, q, c)`. -/
def IsExactOddThreshold (p q : ℕ) (c x : ℤ) : Prop :=
  x % 2 = 1 ∧ InUpperCone p q c x ∧ (3 ≤ x → ¬ InUpperCone p q c (x - 2))

/-- Exact reconciled `X_odd*(p, q, 13)` table across all 8 rays (fixing all 5 Wave 90 defects:
`15, 37, 5023, 15499, 1297151`) and `(485, 306)` across `c ∈ {1, 5, 13, 19, 23}`. -/
theorem reconciled_x_odd_c13_and_485_306_table :
    IsExactOddThreshold 2 1 13 15 ∧ IsExactOddThreshold 7 4 13 37 ∧
    IsExactOddThreshold 5 3 13 75 ∧ IsExactOddThreshold 8 5 13 415 ∧
    IsExactOddThreshold 27 17 13 1909 ∧ IsExactOddThreshold 46 29 13 5023 ∧
    IsExactOddThreshold 65 41 13 15499 ∧
    IsExactOddThreshold 485 306 1 99781 ∧ IsExactOddThreshold 485 306 5 498905 ∧
    IsExactOddThreshold 485 306 13 1297151 ∧ IsExactOddThreshold 485 306 19 1895837 ∧
    IsExactOddThreshold 485 306 23 2294959 := by
  have hmk : ∀ (c x : ℤ), 0 ≤ c → 3 ≤ x → x % 2 = 1 →
      2294959 * c ≤ 23 * x → 19 * (x - 2) ≤ 1895835 * c → IsExactOddThreshold 485 306 c x :=
    fun c x hc hx ho hok hbd => ⟨ho,
      inUpperCone_mono_ratio (by decide) hc (by omega) (by decide) (by linarith) cone_485_306_min_ok,
      fun _ => not_inUpperCone_mono_ratio (by decide) (by decide) (by omega) (by decide) (by linarith) cone_485_306_max_bad⟩
  exact ⟨⟨by decide, by unfold InUpperCone; norm_num, fun _ => by unfold InUpperCone; norm_num⟩,
    ⟨by decide, by unfold InUpperCone; norm_num, fun _ => by unfold InUpperCone; norm_num⟩,
    ⟨by decide, by unfold InUpperCone; norm_num, fun _ => by unfold InUpperCone; norm_num⟩,
    ⟨by decide, by unfold InUpperCone; norm_num, fun _ => by unfold InUpperCone; norm_num⟩,
    ⟨by decide, by unfold InUpperCone; norm_num, fun _ => by unfold InUpperCone; norm_num⟩,
    ⟨by decide, by unfold InUpperCone; norm_num, fun _ => by unfold InUpperCone; norm_num⟩,
    ⟨by decide, by unfold InUpperCone; norm_num, fun _ => by unfold InUpperCone; norm_num⟩,
    hmk 1 99781 (by decide) (by decide) (by decide) (by norm_num) (by norm_num),
    hmk 5 498905 (by decide) (by decide) (by decide) (by norm_num) (by norm_num),
    hmk 13 1297151 (by decide) (by decide) (by decide) (by norm_num) (by norm_num),
    hmk 19 1895837 (by decide) (by decide) (by decide) (by norm_num) (by norm_num),
    hmk 23 2294959 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)⟩

/-- Exact Farey-jump determinants along the 8-ray ladder (`1, 1, 1, 1, 1, 1, 5`). -/
theorem farey_jump_determinants_eight_ray_ladder :
    (2 * 4 - 7 * 1 : ℤ) = 1 ∧ (7 * 3 - 5 * 4 : ℤ) = 1 ∧ (5 * 5 - 8 * 3 : ℤ) = 1 ∧
    (8 * 17 - 27 * 5 : ℤ) = 1 ∧ (27 * 29 - 46 * 17 : ℤ) = 1 ∧ (46 * 41 - 65 * 29 : ℤ) = 1 ∧
    (65 * 306 - 485 * 41 : ℤ) = 5 := by norm_num

/-- **Zsigmondy non-exception theorem for `(2^s, 3^m)` (`W90-C2b`):**
For every `s ≥ 1, m ≥ 1`, `(max (2^s) (3^m), min (2^s) (3^m))` is coprime, never equals
`(2, 1)`, and has odd sum `≥ 5` (never a power of `2`). -/
theorem zsigmondy_exceptions_vacuous_for_two_pow_three_pow {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) :
    let a : ℕ := max (2 ^ s) (3 ^ m)
    let b : ℕ := min (2 ^ s) (3 ^ m)
    Nat.Coprime a b ∧ ¬ (a = 2 ∧ b = 1) ∧ (a + b) % 2 = 1 ∧ 5 ≤ a + b ∧
    ∀ k : ℕ, a + b ≠ 2 ^ k := by
  intro a b
  have h2_ge2 : 2 ≤ 2 ^ s := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs
  have h3_ge3 : 3 ≤ 3 ^ m := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hm
  have h2_ev : (2 ^ s) % 2 = 0 := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0); rw [ht, pow_succ']; omega
  have h3_od : (3 ^ m) % 2 = 1 := by
    induction m with
    | zero => omega
    | succ t ih => cases t with | zero => norm_num | succ _ => rw [pow_succ']; have := ih (by omega); omega
  have hcop23 : Nat.Coprime (2 ^ s) (3 ^ m) := (show Nat.Coprime 2 3 by decide).pow s m
  have hcop : Nat.Coprime a b := by
    dsimp [a, b]; rcases le_total (2 ^ s) (3 ^ m) with h | h
    · rw [max_eq_right h, min_eq_left h]; exact hcop23.symm
    · rw [max_eq_left h, min_eq_right h]; exact hcop23
  have hsum_eq : a + b = 2 ^ s + 3 ^ m := max_add_min _ _
  refine ⟨hcop, fun ⟨_, hb⟩ => by dsimp [b] at hb; omega, by rw [hsum_eq]; omega,
    by rw [hsum_eq]; omega, fun k hk => ?_⟩
  cases k with | zero => simp at hk; omega | succ _ => rw [pow_succ'] at hk; omega

/-! ## 2. Exact `g`-Cancellation & Wu `κ = 9` Reduced-Period Floor (`W91-C2a`) -/

/-- **Pure-integer `g = gcd(S, m)` cancellation (`W91-C2a`):**
Cancelling any `g ≥ 1` (`S = g * s0, m = g * m0`) drops `g` from both cycle inequalities. -/
theorem reduced_ray_pure_int_g_cancellation
    {c x0 : ℤ} {g s0 m0 : ℕ} (hc : 1 ≤ c) (hx0 : 1 ≤ x0) (hg : 1 ≤ g)
    (hlo : (3 : ℤ) ^ (g * m0) < (2 : ℤ) ^ (g * s0))
    (hhi : (2 : ℤ) ^ (g * s0) * x0 ^ (g * m0) ≤ (3 * x0 + c) ^ (g * m0)) :
    (3 : ℤ) ^ m0 < (2 : ℤ) ^ s0 ∧ (2 : ℤ) ^ s0 * x0 ^ m0 ≤ (3 * x0 + c) ^ m0 := by
  have hlo' : ((3 : ℤ) ^ m0) ^ g < ((2 : ℤ) ^ s0) ^ g := by
    rwa [← pow_mul, ← pow_mul, mul_comm m0 g, mul_comm s0 g]
  have h3_lt_2 : (3 : ℤ) ^ m0 < (2 : ℤ) ^ s0 := by
    by_contra hge; push Not at hge
    exact absurd hlo' (not_lt_of_ge (pow_le_pow_left₀ (by positivity) hge g))
  have hhi' : ((2 : ℤ) ^ s0 * x0 ^ m0) ^ g ≤ ((3 * x0 + c) ^ m0) ^ g := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm s0 g, mul_comm m0 g]; exact hhi
  exact ⟨h3_lt_2, le_of_pow_le_pow_left₀ (by omega) (by positivity) hhi'⟩

/-- **Elementary logarithmic ceiling & pure-integer companion (`W91-C2a`).** -/
theorem reduced_ray_log_and_int_ceiling
    {c x0 : ℤ} {s0 m0 : ℕ} (hc : 1 ≤ c) (hx0 : 1 ≤ x0) (hm0 : 1 ≤ m0)
    (hlo : (3 : ℤ) ^ m0 < (2 : ℤ) ^ s0)
    (hhi : (2 : ℤ) ^ s0 * x0 ^ m0 ≤ (3 * x0 + c) ^ m0) :
    let gap : ℝ := (s0 : ℝ) * Real.log 2 - (m0 : ℝ) * Real.log 3
    0 < gap ∧ (x0 : ℝ) ≤ ((c : ℝ) * (m0 : ℝ)) / (3 * gap) ∧
    3 * ((2 : ℤ) ^ s0 - (3 : ℤ) ^ m0) * x0 ≤ c * (m0 : ℤ) * (2 : ℤ) ^ s0 := by
  intro gap
  have hx0_pos : (0 : ℝ) < (x0 : ℝ) := by exact_mod_cast (by omega : 0 < x0)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hgap_pos : 0 < gap := by
    have h := Real.log_lt_log (by positivity) (by exact_mod_cast hlo : (3 : ℝ) ^ m0 < (2 : ℝ) ^ s0)
    rw [Real.log_pow, Real.log_pow] at h; dsimp [gap]; linarith
  have hlog_ub : gap ≤ (m0 : ℝ) * ((c : ℝ) / (3 * (x0 : ℝ))) := by
    have hlg := Real.log_le_log (by positivity)
      (by exact_mod_cast hhi : (2 : ℝ) ^ s0 * (x0 : ℝ) ^ m0 ≤ (3 * (x0 : ℝ) + (c : ℝ)) ^ m0)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlg
    have hratio : Real.log (3 * (x0 : ℝ) + (c : ℝ)) - Real.log (x0 : ℝ) =
        Real.log 3 + Real.log (1 + (c : ℝ) / (3 * (x0 : ℝ))) := by
      have h3x : 3 * (x0 : ℝ) + (c : ℝ) = (x0 : ℝ) * (3 * (1 + (c : ℝ) / (3 * (x0 : ℝ)))) := by
        field_simp [hx0_pos.ne']
      rw [h3x, Real.log_mul hx0_pos.ne' (by positivity), Real.log_mul (by norm_num) (by positivity)]; ring
    have hstep := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (c : ℝ) / (3 * (x0 : ℝ)))
    have hmul : (m0 : ℝ) * (Real.log (3 * (x0 : ℝ) + (c : ℝ)) - Real.log (x0 : ℝ)) ≤
        (m0 : ℝ) * (Real.log 3 + (c : ℝ) / (3 * (x0 : ℝ))) := by
      rw [hratio]; exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m0)
    dsimp [gap]; linarith
  have hx0_log : (x0 : ℝ) ≤ ((c : ℝ) * (m0 : ℝ)) / (3 * gap) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) hgap_pos)]
    have h1 := mul_le_mul_of_nonneg_left hlog_ub (by positivity : (0 : ℝ) ≤ 3 * (x0 : ℝ))
    have h2 : 3 * (x0 : ℝ) * ((m0 : ℝ) * ((c : ℝ) / (3 * (x0 : ℝ)))) = (c : ℝ) * (m0 : ℝ) := by
      field_simp [hx0_pos.ne']
    linarith
  have hlog_lb : ((2 : ℝ) ^ s0 - (3 : ℝ) ^ m0) / (2 : ℝ) ^ s0 ≤ gap := by
    have hstep := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ m0 / (2 : ℝ) ^ s0)
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hstep
    have hrhs : 1 - (3 : ℝ) ^ m0 / (2 : ℝ) ^ s0 = ((2 : ℝ) ^ s0 - (3 : ℝ) ^ m0) / (2 : ℝ) ^ s0 := by field_simp
    dsimp [gap]; linarith
  have hintR : 3 * ((2 : ℝ) ^ s0 - (3 : ℝ) ^ m0) * (x0 : ℝ) ≤ (c : ℝ) * (m0 : ℝ) * (2 : ℝ) ^ s0 := by
    have hmul := mul_le_mul_of_nonneg_left (hlog_lb.trans hlog_ub)
      (by positivity : (0 : ℝ) ≤ 3 * (x0 : ℝ) * (2 : ℝ) ^ s0)
    have hL : 3 * (x0 : ℝ) * (2 : ℝ) ^ s0 * (((2 : ℝ) ^ s0 - (3 : ℝ) ^ m0) / (2 : ℝ) ^ s0) =
        3 * ((2 : ℝ) ^ s0 - (3 : ℝ) ^ m0) * (x0 : ℝ) := by field_simp
    have hR : 3 * (x0 : ℝ) * (2 : ℝ) ^ s0 * ((m0 : ℝ) * ((c : ℝ) / (3 * (x0 : ℝ)))) =
        (c : ℝ) * (m0 : ℝ) * (2 : ℝ) ^ s0 := by field_simp [hx0_pos.ne']
    linarith
  exact ⟨hgap_pos, hx0_log, by exact_mod_cast hintR⟩

/-- Exact `c = 1` integer ceiling predicate on reduced ray `(s0, m0)`. -/
def IsExactRayCeilingC1 (s0 m0 : ℕ) (x_max : ℤ) : Prop :=
  (2 : ℤ) ^ s0 * x_max ^ m0 ≤ (3 * x_max + 1) ^ m0 ∧ InUpperCone s0 m0 1 (x_max + 1)

/-- All seven exact `c = 1` `g`-independent reduced-ray ceilings
`(1, 5, 31, 146, 386, 1192, 99780)`. -/
theorem reduced_ray_c1_exact_ceilings :
    IsExactRayCeilingC1 2 1 1 ∧ IsExactRayCeilingC1 5 3 5 ∧ IsExactRayCeilingC1 8 5 31 ∧
    IsExactRayCeilingC1 27 17 146 ∧ IsExactRayCeilingC1 46 29 386 ∧
    IsExactRayCeilingC1 65 41 1192 ∧ IsExactRayCeilingC1 485 306 99780 := by
  refine ⟨⟨by norm_num, by unfold InUpperCone; norm_num⟩, ⟨by norm_num, by unfold InUpperCone; norm_num⟩,
    ⟨by norm_num, by unfold InUpperCone; norm_num⟩, ⟨by norm_num, by unfold InUpperCone; norm_num⟩,
    ⟨by norm_num, by unfold InUpperCone; norm_num⟩, ⟨by norm_num, by unfold InUpperCone; norm_num⟩,
    ⟨?_, inUpperCone_mono_ratio (by decide) (by decide) (by decide) (by decide)
      (by norm_num : (2294959 : ℤ) * 1 ≤ 99781 * 23) cone_485_306_min_ok⟩⟩
  have h := not_inUpperCone_mono_ratio (by decide) (by decide) (by decide) (by decide)
    (by decide : (99780 : ℤ) * 19 ≤ 1895835 * 1) cone_485_306_max_bad
  exact le_of_not_gt fun hgt => h (by
    change (3 * (99780 : ℤ) + 1) ^ 306 < (99780 : ℤ) ^ 306 * (2 : ℤ) ^ 485
    have hmc : (2 : ℤ) ^ 485 * (99780 : ℤ) ^ 306 = (99780 : ℤ) ^ 306 * (2 : ℤ) ^ 485 := mul_comm _ _
    exact hmc ▸ hgt)

/-- **Exact Wu `κ = 9` `g`-independent reduced-period floor (`W91-C2a`, `0` axioms):**
Uses `HasTwoLogMeasure 9 C₉R` directly from `TwoLogPadeBeukersSharp` (denominator `C₉R * s0^9`). -/
theorem reduced_ray_wu_kappa9_period_floor
    {C₉R : ℝ} {c x0 : ℤ} {g s0 m0 : ℕ}
    (hmeas : HasTwoLogMeasure 9 C₉R) (hc : 1 ≤ c) (hx0 : 1 ≤ x0) (_hg : 1 ≤ g)
    (hm0 : 1 ≤ m0) (hm_le : m0 ≤ s0)
    (hlo : (3 : ℤ) ^ m0 < (2 : ℤ) ^ s0)
    (hhi : (2 : ℤ) ^ s0 * x0 ^ m0 ≤ (3 * x0 + c) ^ m0) :
    let base : ℝ := (3 * (x0 : ℝ)) / (C₉R * (c : ℝ))
    0 < base ∧ (x0 : ℝ) ≤ (C₉R * (c : ℝ) / 3) * (s0 : ℝ) ^ (10 : ℕ) ∧
    base ^ ((1 : ℝ) / 10) ≤ (s0 : ℝ) ∧ base ^ ((1 : ℝ) / 10) - 1 ≤ (s0 : ℝ) ∧
    (g : ℝ) ≤ ((g * s0 : ℕ) : ℝ) / (base ^ ((1 : ℝ) / 10)) := by
  have _ := hmeas.1; have hC9_pos : 0 < C₉R := hmeas.2.1
  have hs0_pos : 1 ≤ s0 := le_trans hm0 hm_le
  have hs0R : (0 : ℝ) < (s0 : ℝ) := Nat.cast_pos.mpr hs0_pos
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hx0R : (0 : ℝ) < (x0 : ℝ) := by exact_mod_cast (by omega : 0 < x0)
  have hlog := reduced_ray_log_and_int_ceiling hc hx0 hm0 hlo hhi
  have hgap_pos : 0 < (s0 : ℝ) * Real.log 2 - (m0 : ℝ) * Real.log 3 := hlog.1
  have hwu := hmeas.2.2 s0 m0 hs0_pos hm_le
  rw [abs_of_pos hgap_pos, show (s0 : ℝ) ^ (9 : ℝ) = (s0 : ℝ) ^ (9 : ℕ) by norm_cast] at hwu
  have hbase_pos : 0 < (3 * (x0 : ℝ)) / (C₉R * (c : ℝ)) := by positivity
  have hx_bd : (x0 : ℝ) ≤ (C₉R * (c : ℝ) / 3) * (s0 : ℝ) ^ (10 : ℕ) := by
    have hx_log : (x0 : ℝ) * (3 * ((s0 : ℝ) * Real.log 2 - (m0 : ℝ) * Real.log 3)) ≤ (c : ℝ) * (m0 : ℝ) :=
      (le_div_iff₀ (mul_pos (by norm_num) hgap_pos)).mp hlog.2.1
    have hmul := mul_le_mul_of_nonneg_left hwu (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hx0R.le)
    have h1 : 3 * (x0 : ℝ) ≤ (C₉R * (s0 : ℝ) ^ (9 : ℕ)) * ((c : ℝ) * (m0 : ℝ)) := by nlinarith
    have hm_mul : (C₉R * (s0 : ℝ) ^ (9 : ℕ)) * ((c : ℝ) * (m0 : ℝ)) ≤
        (C₉R * (s0 : ℝ) ^ (9 : ℕ)) * ((c : ℝ) * (s0 : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm_le) hcR.le) (by positivity)
    rw [show (s0 : ℝ) ^ (10 : ℕ) = (s0 : ℝ) ^ (9 : ℕ) * (s0 : ℝ) by rw [pow_succ]]
    linarith
  have hs0_floor : ((3 * (x0 : ℝ)) / (C₉R * (c : ℝ))) ^ ((1 : ℝ) / 10) ≤ (s0 : ℝ) := by
    have hle10 : (3 * (x0 : ℝ)) / (C₉R * (c : ℝ)) ≤ (s0 : ℝ) ^ (10 : ℕ) :=
      (div_le_iff₀ (mul_pos hC9_pos hcR)).mpr (by linarith)
    have hr := Real.rpow_le_rpow hbase_pos.le hle10 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 10)
    have hpow : ((s0 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) = (s0 : ℝ) := by
      rw [← Real.rpow_natCast (s0 : ℝ) 10, ← Real.rpow_mul hs0R.le]; norm_num
    rwa [hpow] at hr
  have hg_bd : (g : ℝ) ≤ ((g * s0 : ℕ) : ℝ) / (((3 * (x0 : ℝ)) / (C₉R * (c : ℝ))) ^ ((1 : ℝ) / 10)) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hbase_pos _), Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hs0_floor (Nat.cast_nonneg g)
  exact ⟨hbase_pos, hx_bd, hs0_floor, by linarith, hg_bd⟩

/-- Unconditional existential corollary instantiating `linear_form_two_log_kappa9_unconditional`. -/
theorem exists_wu_kappa9_reduced_period_floor :
    ∃ C₉ : ℝ, HasTwoLogMeasure 9 C₉ ∧
      ∀ (c x0 : ℤ) (g s0 m0 : ℕ), 1 ≤ c → 1 ≤ x0 → 1 ≤ g → 1 ≤ m0 → m0 ≤ s0 →
        (3 : ℤ) ^ m0 < (2 : ℤ) ^ s0 → (2 : ℤ) ^ s0 * x0 ^ m0 ≤ (3 * x0 + c) ^ m0 →
        let base : ℝ := (3 * (x0 : ℝ)) / (C₉ * (c : ℝ))
        0 < base ∧ base ^ ((1 : ℝ) / 10) ≤ (s0 : ℝ) ∧
        (g : ℝ) ≤ ((g * s0 : ℕ) : ℝ) / (base ^ ((1 : ℝ) / 10)) := by
  obtain ⟨C₉, hmeas⟩ := linear_form_two_log_kappa9_unconditional
  exact ⟨C₉, hmeas, fun c x0 g s0 m0 hc hx0 hg hm0 hm_le hlo hhi => by
    have h := reduced_ray_wu_kappa9_period_floor hmeas hc hx0 hg hm0 hm_le hlo hhi
    exact ⟨h.1, h.2.2.1, h.2.2.2.2⟩⟩

/-! ## 3. Head-First Cyclotomic Block-Carry Dispersion (`W91-C2b`) -/

/-- Exact append law for head-first `blockCarry`. -/
lemma blockCarry_append (B R : List Bool) :
    blockCarry (B ++ R) = (2 : ℤ) ^ B.length * blockCarry R + (3 : ℤ) ^ blockOnes R * blockCarry B := by
  have hones : ∀ l1 l2 : List Bool, blockOnes (l1 ++ l2) = blockOnes l1 + blockOnes l2 := fun l1 l2 => by
    induction l1 with
    | nil => simp [blockOnes]
    | cons b bs ih => simp only [List.cons_append, blockOnes, ih]; omega
  induction B with
  | nil => simp [blockCarry]
  | cons b bs ih =>
      simp only [List.cons_append, blockCarry, List.length_cons, pow_succ', ih]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hones bs R, pow_add] <;> ring

/-- Tail odd-step count `∑_{i > j} blockOnes (blocks[i])`. -/
def tailOnes : List (List Bool) → ℕ → ℕ
  | [], _ => 0
  | _ :: bs, 0 => blockOnes bs.flatten
  | _ :: bs, j + 1 => tailOnes bs j

/-- Head-first cyclotomic block-carry dispersion sum. -/
def blockDispersion (s0 : ℕ) : List (List Bool) → ℤ
  | [] => 0
  | B :: bs => (3 : ℤ) ^ blockOnes bs.flatten * blockCarry B + (2 : ℤ) ^ s0 * blockDispersion s0 bs

/-- Exact head-first block-carry dispersion matching `blockCarry blocks.flatten`. -/
theorem blockCarry_flatten_eq_dispersion (s0 : ℕ) :
    ∀ blocks : List (List Bool), (∀ B ∈ blocks, B.length = s0) →
      blockCarry blocks.flatten = blockDispersion s0 blocks
  | [], _ => by simp [blockCarry, blockDispersion]
  | B :: bs, hlen => by
      simp only [List.flatten_cons, blockDispersion]
      rw [blockCarry_append, hlen B (List.mem_cons_self ..),
        blockCarry_flatten_eq_dispersion s0 bs (fun B' h => hlen B' (List.mem_cons_of_mem _ h))]; ring

/-- Indexed sum form of `blockDispersion`. -/
theorem blockDispersion_eq_sum (s0 : ℕ) :
    ∀ blocks : List (List Bool),
      blockDispersion s0 blocks = ∑ j : Fin blocks.length,
        ((2 : ℤ) ^ s0) ^ j.1 * (3 : ℤ) ^ tailOnes blocks j.1 * blockCarry (blocks.get j)
  | [] => by simp [blockDispersion]
  | B :: bs => by
      simp only [blockDispersion, List.length_cons, Fin.sum_univ_succ]
      rw [blockDispersion_eq_sum s0 bs, Finset.mul_sum]; congr 1
      · simp [tailOnes]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.val_succ, pow_succ', tailOnes, List.get_eq_getElem, List.getElem_cons_succ]; ring

/-- Block-periodic collapse `blockCarry (replicate g B0).flatten = blockCarry B0 * Q_g`. -/
theorem blockCarry_replicate_eq_mul_cyclotomicQuot (B0 : List Bool) :
    ∀ g : ℕ, blockCarry (List.replicate g B0).flatten =
      blockCarry B0 * cyclotomicQuot g ((2 : ℤ) ^ B0.length) ((3 : ℤ) ^ blockOnes B0)
  | 0 => by simp [blockCarry, cyclotomicQuot]
  | g + 1 => by
      have ih := blockCarry_replicate_eq_mul_cyclotomicQuot B0 g
      have hones_rep : ∀ k : ℕ, blockOnes (List.replicate k B0).flatten = k * blockOnes B0 := fun k => by
        induction k with
        | zero => simp [blockOnes]
        | succ k ihk =>
            have happ : ∀ l1 l2 : List Bool, blockOnes (l1 ++ l2) = blockOnes l1 + blockOnes l2 := fun l1 l2 => by
              induction l1 with
              | nil => simp [blockOnes]
              | cons b bs ihb => simp only [List.cons_append, blockOnes, ihb]; omega
            simp only [List.replicate_succ, List.flatten_cons, happ, ihk]; ring
      have hQ : cyclotomicQuot (g + 1) ((2 : ℤ) ^ B0.length) ((3 : ℤ) ^ blockOnes B0) =
          ((3 : ℤ) ^ blockOnes B0) ^ g +
            (2 : ℤ) ^ B0.length * cyclotomicQuot g ((2 : ℤ) ^ B0.length) ((3 : ℤ) ^ blockOnes B0) := by
        unfold cyclotomicQuot
        rw [Finset.sum_range_succ', pow_zero, one_mul, show g + 1 - 1 - 0 = g by omega,
          Finset.mul_sum, add_comm]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [show g + 1 - 1 - (i + 1) = g - 1 - i by omega, pow_succ']; ring
      simp only [List.replicate_succ, List.flatten_cons]
      rw [blockCarry_append, ih, hones_rep g, hQ, mul_comm g (blockOnes B0), pow_mul]; ring

/-- **Exact `mod D0` dispersion congruence with explicit `3^((g - 1) * m0)` factor (`W91-C2b`).** -/
theorem blockCarry_dispersion_mod_D0_and_dvd_iff
    (s0 m0 M : ℕ) (hm0 : 1 ≤ m0) (blocks : List (List Bool))
    (hlen : ∀ B ∈ blocks, B.length = s0)
    (hM : ∀ j : Fin blocks.length, (blocks.length - 1 - j.1) * m0 ≤ tailOnes blocks j.1 + M) :
    let g := blocks.length
    let D0 : ℤ := (2 : ℤ) ^ s0 - (3 : ℤ) ^ m0
    let S_res : ℤ := ∑ j : Fin g,
      (3 : ℤ) ^ (tailOnes blocks j.1 + M - (g - 1 - j.1) * m0) * blockCarry (blocks.get j)
    (3 : ℤ) ^ M * blockCarry blocks.flatten ≡ (3 : ℤ) ^ ((g - 1) * m0) * S_res [ZMOD D0] ∧
    (D0 ∣ blockCarry blocks.flatten ↔ D0 ∣ S_res) ∧
    Int.gcd D0 (cyclotomicQuot g ((2 : ℤ) ^ s0) ((3 : ℤ) ^ m0)) = Int.gcd D0 (g : ℤ) := by
  intro g D0 S_res
  set a : ℤ := (2 : ℤ) ^ s0; set b : ℤ := (3 : ℤ) ^ m0
  have hdisp : (3 : ℤ) ^ M * blockCarry blocks.flatten =
      ∑ j : Fin g, a ^ j.1 * (3 : ℤ) ^ (tailOnes blocks j.1 + M) * blockCarry (blocks.get j) := by
    rw [blockCarry_flatten_eq_dispersion s0 blocks hlen, blockDispersion_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
  have hmod_term : ∀ j : Fin g,
      a ^ j.1 * (3 : ℤ) ^ (tailOnes blocks j.1 + M) * blockCarry (blocks.get j) ≡
      (3 : ℤ) ^ ((g - 1) * m0) *
        ((3 : ℤ) ^ (tailOnes blocks j.1 + M - (g - 1 - j.1) * m0) * blockCarry (blocks.get j))
        [ZMOD D0] := fun j => by
    have hMj : (g - 1 - j.1) * m0 ≤ tailOnes blocks j.1 + M := hM j
    have hexp : (g - 1) * m0 + (tailOnes blocks j.1 + M - (g - 1 - j.1) * m0) =
        m0 * j.1 + (tailOnes blocks j.1 + M) := by
      have hsub : (g - 1 - j.1) * m0 + j.1 * m0 = (g - 1) * m0 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by have := j.2; omega)]
      rw [mul_comm m0 j.1]
      calc (g - 1) * m0 + (tailOnes blocks j.1 + M - (g - 1 - j.1) * m0)
          = ((g - 1 - j.1) * m0 + j.1 * m0) + (tailOnes blocks j.1 + M - (g - 1 - j.1) * m0) := by rw [hsub]
        _ = j.1 * m0 + ((g - 1 - j.1) * m0 + (tailOnes blocks j.1 + M - (g - 1 - j.1) * m0)) := by ring
        _ = j.1 * m0 + (tailOnes blocks j.1 + M) := by rw [Nat.add_sub_of_le hMj]
    have hsplit : (3 : ℤ) ^ ((g - 1) * m0) * (3 : ℤ) ^ (tailOnes blocks j.1 + M - (g - 1 - j.1) * m0) =
        b ^ j.1 * (3 : ℤ) ^ (tailOnes blocks j.1 + M) := by
      dsimp [b]; rw [← pow_mul, ← pow_add, ← pow_add, hexp]
    rw [Int.modEq_iff_dvd, show (3 : ℤ) ^ ((g - 1) * m0) *
          ((3 : ℤ) ^ (tailOnes blocks j.1 + M - (g - 1 - j.1) * m0) * blockCarry (blocks.get j)) -
        a ^ j.1 * (3 : ℤ) ^ (tailOnes blocks j.1 + M) * blockCarry (blocks.get j) =
        -(a ^ j.1 - b ^ j.1) * ((3 : ℤ) ^ (tailOnes blocks j.1 + M) * blockCarry (blocks.get j)) by
      have := congrArg (· * blockCarry (blocks.get j)) hsplit; linarith]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr (by rw [pow_sub_pow_eq_mul_cyclotomicQuot]; exact dvd_mul_right _ _)) _
  have hcong : (3 : ℤ) ^ M * blockCarry blocks.flatten ≡ (3 : ℤ) ^ ((g - 1) * m0) * S_res [ZMOD D0] := by
    rw [hdisp, Finset.mul_sum, Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun j _ => Int.modEq_iff_dvd.mp (hmod_term j)
  have hcop3_D0 : IsCoprime (3 : ℤ) D0 := by
    have h2m : ∀ k : ℕ, (2 : ℤ) ^ k % 3 = 1 ∨ (2 : ℤ) ^ k % 3 = 2 := fun k => by
      induction k with | zero => left; norm_num | succ _ ih =>
        rw [pow_succ']; rcases ih with h | h <;> [right; left] <;> omega
    have h2s := h2m s0
    have h3m : (3 : ℤ) ^ m0 % 3 = 0 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m0 ≠ 0); rw [hk, pow_succ']; omega
    have : D0 % 3 = 1 ∨ D0 % 3 = 2 := by dsimp [D0]; omega
    rcases this with h | h <;> [exact ⟨-(D0 / 3), 1, by omega⟩; exact ⟨D0 / 3 + 1, -1, by omega⟩]
  have hdvd_iff : D0 ∣ blockCarry blocks.flatten ↔ D0 ∣ S_res := by
    have h0 : D0 ∣ (3 : ℤ) ^ M * blockCarry blocks.flatten ↔ D0 ∣ (3 : ℤ) ^ ((g - 1) * m0) * S_res := by
      have hd := Int.modEq_iff_dvd.mp hcong
      exact ⟨fun h => by simpa using dvd_add h hd, fun h => by simpa using dvd_sub h hd⟩
    exact ⟨fun h => (hcop3_D0.symm.pow_right).dvd_of_dvd_mul_left (h0.mp (dvd_mul_of_dvd_right h _)),
      fun h => (hcop3_D0.symm.pow_right).dvd_of_dvd_mul_left (h0.mpr (dvd_mul_of_dvd_right h _))⟩
  exact ⟨hcong, hdvd_iff, (cyclotomic_base_quotient_gcd_eq g s0 m0).2⟩

/-- Exact `3`-block decomposition of `word3x13at131` (`g = 3, s0 = 8, m0 = 5`). -/
def blocks3x13at131 : List (List Bool) :=
  [word3x13at131.take 8, (word3x13at131.drop 8).take 8, word3x13at131.drop 16]

/-- Concrete `3x + 13@131` dispersion & `mod 13` witness (`W91-C2b`, Caveats 1 & 2). -/
theorem witness_3x13_at_131_dispersion_and_mod_D0 :
    blocks3x13at131.flatten = word3x13at131 ∧
    blocks3x13at131.map blockCarry = [905, 745, 23] ∧
    blockCarry word3x13at131 = 24469883 ∧
    blockCarry word3x13at131 - 905 * cyclotomicQuot 3 ((2 : ℤ) ^ 8) ((3 : ℤ) ^ 5) = -144577782 ∧
    (3 : ℤ) ^ 2 * blockCarry word3x13at131 ≡
      (3 : ℤ) ^ 10 * ((3 : ℤ) ^ 1 * 905 + (3 : ℤ) ^ 0 * 745 + (3 : ℤ) ^ 2 * 23) [ZMOD 13] ∧
    ¬ ((13 : ℤ) ∣ blockCarry word3x13at131) ∧
    cyclotomicQuot 3 ((2 : ℤ) ^ 8) ((3 : ℤ) ^ 5) ∣ blockCarry word3x13at131 := by
  decide

end

end CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase

/- APAF Bioinformatics | UniversalSlopeConesGFloorAndDispersionBase.lean | Approved | 2026-12-30 -/
