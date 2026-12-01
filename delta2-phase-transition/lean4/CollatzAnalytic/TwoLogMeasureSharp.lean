/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.TwoLogMeasure
import CollatzAnalytic.LcmBoundChebyshev

/-!
# Phase 52B: Unconditional `κ = 14` Padé Two-Logarithm Measure (`TwoLogMeasureSharp`)

Combines:
1. The sharpened `1 / 3815` Padé kernel bound on `[-12, -8]` (`kernel_bound_3815`, verified via
   exact dyadic `4096`-grid rational subdivisions checked by kernel `decide`), and
2. The `2.91 ^ n` two-gear Chebyshev `lcm(1..n)` bound (`lcmUpTo_le_291_div_100_pow` from
   `LcmBoundChebyshev.lean`)

to sharpen Phase 40's `ScaledRhinForm23 (11801 ^ 28) 85` exponent by `6×` down to
`κ = 14` (`scaledRhinForm23_kappa14 : ScaledRhinForm23 (11801 ^ 22890) 14`) unconditionally,
with zero unproved obligations, zero `ofReduceBool`, and zero custom axioms.
-/

namespace CollatzAnalytic

open Real

/-! ## 1. Sharpened `1 / 3815` Kernel Inequality on `[8, 12]` -/

private def checkAdjPairs (P : ℕ → ℕ → Bool) : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && P a b && checkAdjPairs P (b :: rest)

private theorem checkAdjPairs_cover (P : ℕ → ℕ → Bool) :
    ∀ (a₀ : ℕ) (rest : List ℕ), rest ≠ [] →
      checkAdjPairs P (a₀ :: rest) = true →
      ∀ x : ℝ, (a₀ : ℝ) ≤ x → x ≤ ((a₀ :: rest).getLast (by simp) : ℝ) →
        ∃ a b : ℕ, a ≤ b ∧ P a b = true ∧ (a : ℝ) ≤ x ∧ x ≤ (b : ℝ)
  | _, [], hne, _, _, _, _ => absurd rfl hne
  | a₀, [b], _, hck, x, ha, hb => by
    dsimp only [checkAdjPairs] at hck
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hck
    rw [List.getLast_cons_cons, List.getLast_singleton] at hb
    exact ⟨a₀, b, hck.1.1, hck.1.2, ha, hb⟩
  | a₀, b :: c :: rest, _, hck, x, ha, hc => by
    dsimp only [checkAdjPairs] at hck
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hck
    rcases le_or_gt x (b : ℝ) with hxb | hbx
    · exact ⟨a₀, b, hck.1.1, hck.1.2, ha, hxb⟩
    · exact checkAdjPairs_cover P b (c :: rest) (by simp) hck.2 x hbx.le (by simpa using hc)

private def cellLoB (a b : ℕ) : Bool :=
  decide (32768 ≤ a && b ≤ 36864 &&
    3815 * (b - 32768) ^ 2 * (36864 - a) ^ 3 * (49152 - a) ^ 6 ≤ 4096 ^ 5 * a ^ 6)

private def cellHiB (a b : ℕ) : Bool :=
  decide (36864 ≤ a && b ≤ 49152 &&
    3815 * (b - 32768) ^ 2 * (b - 36864) ^ 3 * (49152 - a) ^ 6 ≤ 4096 ^ 5 * a ^ 6)

private def ptsLo : List ℕ :=
  [32768, 33298, 33524, 33656, 33748, 33818, 33877, 33929, 33978,
   34026, 34076, 34131, 34195, 34274, 34380, 34538, 34813, 35446, 36864]

private def ptsHi : List ℕ :=
  [36864, 38705, 39458, 39872, 40135, 40318, 40453, 40557, 40639, 40706, 40762, 40810,
   40851, 40887, 40918, 40946, 40971, 40994, 41015, 41034, 41051, 41067, 41082, 41096,
   41109, 41122, 41134, 41145, 41156, 41166, 41176, 41185, 41194, 41203, 41212, 41220,
   41228, 41236, 41244, 41252, 41260, 41267, 41274, 41281, 41288, 41295, 41302, 41309,
   41316, 41323, 41330, 41337, 41344, 41352, 41360, 41368, 41376, 41384, 41392, 41401,
   41410, 41419, 41428, 41438, 41448, 41459, 41470, 41482, 41494, 41507, 41521, 41536,
   41552, 41569, 41588, 41608, 41630, 41654, 41681, 41711, 41745, 41784, 41829, 41882,
   41945, 42021, 42115, 42235, 42393, 42611, 42933, 43455, 44448, 47044, 49152]

private theorem ptsLo_valid : checkAdjPairs cellLoB ptsLo = true := by decide
private theorem ptsHi_valid : checkAdjPairs cellHiB ptsHi = true := by decide
private theorem ptsLo_last : (32768 :: ptsLo.tail).getLast (by simp) = 36864 := by decide
private theorem ptsHi_last : (36864 :: ptsHi.tail).getLast (by simp) = 49152 := by decide

private lemma kernel_piece_lo_4096 {a b : ℕ} (hab : a ≤ b) (ha : 32768 ≤ a) (hb : b ≤ 36864)
    (hcell : 3815 * (b - 32768) ^ 2 * (36864 - a) ^ 3 * (49152 - a) ^ 6 ≤ 4096 ^ 5 * a ^ 6)
    (u : ℝ) (hau : (a : ℝ) ≤ 4096 * u) (hub : 4096 * u ≤ (b : ℝ)) :
    3815 * ((u - 8) ^ 2 * |u - 9| ^ 3 * (12 - u) ^ 6) ≤ u ^ 6 := by
  have haR : (32768 : ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (b : ℝ) ≤ 36864 := by exact_mod_cast hb
  have h1 : (4096 * u - 32768) ^ 2 ≤ ((b - 32768 : ℕ) : ℝ) ^ 2 := by
    rw [Nat.cast_sub (by omega)]
    exact pow_le_pow_left₀ (by linarith) (by push_cast; linarith) 2
  have h2 : |4096 * u - 36864| ^ 3 ≤ ((36864 - a : ℕ) : ℝ) ^ 3 := by
    rw [abs_of_nonpos (by linarith), Nat.cast_sub (by omega)]
    exact pow_le_pow_left₀ (by linarith) (by push_cast; linarith) 3
  have h3 : (49152 - 4096 * u) ^ 6 ≤ ((49152 - a : ℕ) : ℝ) ^ 6 := by
    rw [Nat.cast_sub (by omega)]
    exact pow_le_pow_left₀ (by linarith) (by push_cast; linarith) 6
  have h4 : (a : ℝ) ^ 6 ≤ (4096 * u) ^ 6 :=
    pow_le_pow_left₀ (by linarith) hau 6
  have hcellR : (3815 : ℝ) * ((b - 32768 : ℕ) : ℝ) ^ 2 * ((36864 - a : ℕ) : ℝ) ^ 3 *
      ((49152 - a : ℕ) : ℝ) ^ 6 ≤ 4096 ^ 5 * (a : ℝ) ^ 6 := by
    exact_mod_cast hcell
  have h_prod : (4096 * u - 32768) ^ 2 * |4096 * u - 36864| ^ 3 * (49152 - 4096 * u) ^ 6 ≤
      ((b - 32768 : ℕ) : ℝ) ^ 2 * ((36864 - a : ℕ) : ℝ) ^ 3 * ((49152 - a : ℕ) : ℝ) ^ 6 :=
    mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
      (by positivity) (by positivity)
  have h_scaled : 3815 * ((4096 * u - 32768) ^ 2 * |4096 * u - 36864| ^ 3 *
      (49152 - 4096 * u) ^ 6) ≤ 4096 ^ 5 * (4096 * u) ^ 6 := by
    calc 3815 * ((4096 * u - 32768) ^ 2 * |4096 * u - 36864| ^ 3 * (49152 - 4096 * u) ^ 6)
        ≤ 3815 * (((b - 32768 : ℕ) : ℝ) ^ 2 * ((36864 - a : ℕ) : ℝ) ^ 3 *
            ((49152 - a : ℕ) : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_left h_prod (by norm_num)
      _ = (3815 : ℝ) * ((b - 32768 : ℕ) : ℝ) ^ 2 * ((36864 - a : ℕ) : ℝ) ^ 3 *
            ((49152 - a : ℕ) : ℝ) ^ 6 := by ring
      _ ≤ 4096 ^ 5 * (a : ℝ) ^ 6 := hcellR
      _ ≤ 4096 ^ 5 * (4096 * u) ^ 6 := mul_le_mul_of_nonneg_left h4 (by positivity)
  have hL : 4096 ^ 11 * (3815 * ((u - 8) ^ 2 * |u - 9| ^ 3 * (12 - u) ^ 6)) =
      3815 * ((4096 * u - 32768) ^ 2 * |4096 * u - 36864| ^ 3 * (49152 - 4096 * u) ^ 6) := by
    have e_abs : |4096 * u - 36864| = 4096 * |u - 9| := by
      rw [show 4096 * u - 36864 = 4096 * (u - 9) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4096)]
    rw [e_abs]
    ring
  have hR : 4096 ^ 11 * u ^ 6 = 4096 ^ 5 * (4096 * u) ^ 6 := by ring
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 4096 ^ 11)
  rw [hL, hR]
  exact h_scaled

private lemma kernel_piece_hi_4096 {a b : ℕ} (hab : a ≤ b) (ha : 36864 ≤ a) (hb : b ≤ 49152)
    (hcell : 3815 * (b - 32768) ^ 2 * (b - 36864) ^ 3 * (49152 - a) ^ 6 ≤ 4096 ^ 5 * a ^ 6)
    (u : ℝ) (hau : (a : ℝ) ≤ 4096 * u) (hub : 4096 * u ≤ (b : ℝ)) :
    3815 * ((u - 8) ^ 2 * |u - 9| ^ 3 * (12 - u) ^ 6) ≤ u ^ 6 := by
  have haR : (36864 : ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (b : ℝ) ≤ 49152 := by exact_mod_cast hb
  have h1 : (4096 * u - 32768) ^ 2 ≤ ((b - 32768 : ℕ) : ℝ) ^ 2 := by
    rw [Nat.cast_sub (by omega)]
    exact pow_le_pow_left₀ (by linarith) (by push_cast; linarith) 2
  have h2 : |4096 * u - 36864| ^ 3 ≤ ((b - 36864 : ℕ) : ℝ) ^ 3 := by
    rw [abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]
    exact pow_le_pow_left₀ (by linarith) (by push_cast; linarith) 3
  have h3 : (49152 - 4096 * u) ^ 6 ≤ ((49152 - a : ℕ) : ℝ) ^ 6 := by
    rw [Nat.cast_sub (by omega)]
    exact pow_le_pow_left₀ (by linarith) (by push_cast; linarith) 6
  have h4 : (a : ℝ) ^ 6 ≤ (4096 * u) ^ 6 :=
    pow_le_pow_left₀ (by linarith) hau 6
  have hcellR : (3815 : ℝ) * ((b - 32768 : ℕ) : ℝ) ^ 2 * ((b - 36864 : ℕ) : ℝ) ^ 3 *
      ((49152 - a : ℕ) : ℝ) ^ 6 ≤ 4096 ^ 5 * (a : ℝ) ^ 6 := by
    exact_mod_cast hcell
  have h_prod : (4096 * u - 32768) ^ 2 * |4096 * u - 36864| ^ 3 * (49152 - 4096 * u) ^ 6 ≤
      ((b - 32768 : ℕ) : ℝ) ^ 2 * ((b - 36864 : ℕ) : ℝ) ^ 3 * ((49152 - a : ℕ) : ℝ) ^ 6 :=
    mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
      (by positivity) (by positivity)
  have h_scaled : 3815 * ((4096 * u - 32768) ^ 2 * |4096 * u - 36864| ^ 3 *
      (49152 - 4096 * u) ^ 6) ≤ 4096 ^ 5 * (4096 * u) ^ 6 := by
    calc 3815 * ((4096 * u - 32768) ^ 2 * |4096 * u - 36864| ^ 3 * (49152 - 4096 * u) ^ 6)
        ≤ 3815 * (((b - 32768 : ℕ) : ℝ) ^ 2 * ((b - 36864 : ℕ) : ℝ) ^ 3 *
            ((49152 - a : ℕ) : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_left h_prod (by norm_num)
      _ = (3815 : ℝ) * ((b - 32768 : ℕ) : ℝ) ^ 2 * ((b - 36864 : ℕ) : ℝ) ^ 3 *
            ((49152 - a : ℕ) : ℝ) ^ 6 := by ring
      _ ≤ 4096 ^ 5 * (a : ℝ) ^ 6 := hcellR
      _ ≤ 4096 ^ 5 * (4096 * u) ^ 6 := mul_le_mul_of_nonneg_left h4 (by positivity)
  have hL : 4096 ^ 11 * (3815 * ((u - 8) ^ 2 * |u - 9| ^ 3 * (12 - u) ^ 6)) =
      3815 * ((4096 * u - 32768) ^ 2 * |4096 * u - 36864| ^ 3 * (49152 - 4096 * u) ^ 6) := by
    have e_abs : |4096 * u - 36864| = 4096 * |u - 9| := by
      rw [show 4096 * u - 36864 = 4096 * (u - 9) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4096)]
    rw [e_abs]
    ring
  have hR : 4096 ^ 11 * u ^ 6 = 4096 ^ 5 * (4096 * u) ^ 6 := by ring
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 4096 ^ 11)
  rw [hL, hR]
  exact h_scaled

/-- **Sharpened kernel inequality (`1 / 3815`)** on `[8, 12]`. -/
theorem kernel_bound_3815 (u : ℝ) (h8 : 8 ≤ u) (h12 : u ≤ 12) :
    3815 * ((u - 8) ^ 2 * |u - 9| ^ 3 * (12 - u) ^ 6) ≤ u ^ 6 := by
  rcases le_or_gt u 9 with h9 | h9
  · have h_end : 4096 * u ≤ ((32768 :: ptsLo.tail).getLast (by simp) : ℝ) := by
      rw [ptsLo_last]; push_cast; linarith
    obtain ⟨a, b, hab, hcellB, hau, hub⟩ :=
      checkAdjPairs_cover cellLoB 32768 ptsLo.tail (by decide) ptsLo_valid (4096 * u)
        (by push_cast; linarith) h_end
    unfold cellLoB at hcellB
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcellB
    exact kernel_piece_lo_4096 hab hcellB.1.1 hcellB.1.2 hcellB.2 u hau hub
  · have h_end : 4096 * u ≤ ((36864 :: ptsHi.tail).getLast (by simp) : ℝ) := by
      rw [ptsHi_last]; push_cast; linarith
    obtain ⟨a, b, hab, hcellB, hau, hub⟩ :=
      checkAdjPairs_cover cellHiB 36864 ptsHi.tail (by decide) ptsHi_valid (4096 * u)
        (by push_cast; linarith) h_end
    unfold cellHiB at hcellB
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcellB
    exact kernel_piece_hi_4096 hab hcellB.1.1 hcellB.1.2 hcellB.2 u hau hub

/-! ## 2. Sharpened `twoK`, `twoJ1`, and `twoJ2` Bounds -/

theorem twoK_abs_le_3815 (t : ℝ) (h1 : -12 ≤ t) (h2 : t ≤ -8) : |twoK t| ≤ 1 / 3815 := by
  have hk := kernel_bound_3815 (-t) (by linarith) (by linarith)
  have ht6 : 0 < t ^ 6 := Even.pow_pos ⟨3, rfl⟩ (ne_of_lt (by linarith))
  unfold twoK
  rw [abs_div, abs_of_pos ht6, div_le_iff₀ ht6, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  have e1 : |t + 8| ^ 2 = (-t - 8) ^ 2 := by rw [sq_abs]; ring
  have e2 : |t + 9| = |-t - 9| := by rw [← abs_neg]; congr 1; ring
  have e3 : |t + 12| ^ 6 = (12 - -t) ^ 6 := by rw [abs_of_nonneg (by linarith)]; ring
  have e4 : (-t) ^ 6 = t ^ 6 := by ring
  rw [e1, e2, e3]
  rw [e4] at hk
  linarith

theorem twoG_abs_le_3815 (ν : ℕ) (t : ℝ) (h1 : -12 ≤ t) (h2 : t ≤ -8) :
    |twoG ν t| ≤ (1 / 3815 : ℝ) ^ ν / 8 := by
  rw [twoG_eq, abs_div, abs_pow, abs_of_neg (by linarith : t < 0)]
  exact div_le_div₀ (by positivity)
    (pow_le_pow_left₀ (abs_nonneg _) (twoK_abs_le_3815 t h1 h2) ν) (by norm_num) (by linarith)

theorem twoJ1_abs_le_3815 (ν : ℕ) : |twoJ1 ν| ≤ (1 / 3815 : ℝ) ^ ν / 8 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-9 : ℝ)) (b := -8)
    (f := fun t => twoG ν t) (C := (1 / 3815 : ℝ) ^ ν / 8) (by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num)] at ht
      rw [Real.norm_eq_abs]
      exact twoG_abs_le_3815 ν t (by linarith [ht.1]) ht.2)
  rw [Real.norm_eq_abs] at h
  unfold twoJ1
  have e : |(-8 : ℝ) - -9| = 1 := by norm_num
  rw [e, mul_one] at h
  exact h

theorem twoJ2_abs_le_3815 (ν : ℕ) : |twoJ2 ν| ≤ (1 / 3815 : ℝ) ^ ν / 8 * 3 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-12 : ℝ)) (b := -9)
    (f := fun t => twoG ν t) (C := (1 / 3815 : ℝ) ^ ν / 8) (by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num)] at ht
      rw [Real.norm_eq_abs]
      exact twoG_abs_le_3815 ν t (by linarith [ht.1]) (by linarith [ht.2]))
  rw [Real.norm_eq_abs] at h
  unfold twoJ2
  have e : |(-9 : ℝ) - -12| = 3 := by norm_num
  rw [e] at h
  exact h

/-! ## 3. Sharpened Approximants (`κ = 14`) & Main Unconditional Theorems -/

noncomputable def D6Sharp : ℝ := (291 / 100 : ℝ) ^ 6
noncomputable def C0Sharp : ℝ := D6Sharp * 237081600
noncomputable def c0Sharp : ℝ := 11 / 8 * (D6Sharp / 3815)
noncomputable def QSharp : ℝ := C0Sharp ^ 2
noncomputable def σSharp : ℝ := (3815 / D6Sharp) ^ 2

private noncomputable def hideReal (x : ℝ) : ℝ := Classical.choose (⟨x, rfl⟩ : ∃ y : ℝ, y = x)
private lemma hideReal_eq (x : ℝ) : hideReal x = x := Classical.choose_spec (⟨x, rfl⟩ : ∃ y : ℝ, y = x)
private noncomputable def L1525 : ℝ := hideReal (11801 ^ 1525 : ℝ)

theorem twoq_growth_sharp (n : ℕ) :
    |(twoq n : ℝ)| ≤ ((11801 ^ 1525 : ℝ) * C0Sharp) * QSharp ^ n := by
  unfold twoq
  rw [abs_of_nonneg (by positivity)]
  have h1 := lcmUpTo_le_291_div_100_pow (6 * (2 * n + 1))
  have h2 : (twoQ (2 * n + 1) : ℝ) ≤ (237081600 : ℝ) ^ (2 * n + 1) := by
    exact_mod_cast twoQ_le (2 * n + 1)
  push_cast
  calc (lcmUpTo (6 * (2 * n + 1)) : ℝ) * (twoQ (2 * n + 1) : ℝ)
      ≤ ((11801 ^ 1525 : ℝ) * (291 / 100 : ℝ) ^ (6 * (2 * n + 1))) *
          (237081600 : ℝ) ^ (2 * n + 1) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = ((11801 ^ 1525 : ℝ) * C0Sharp) * QSharp ^ n := by
        unfold QSharp C0Sharp D6Sharp
        generalize (11801 ^ 1525 : ℝ) = L
        rw [pow_mul, mul_assoc L, ← mul_pow, ← pow_mul, pow_succ]
        ring

theorem two_err_bound_sharp (ν : ℕ) (x m : ℝ) (hx : |x| ≤ m * (1 / 3815 : ℝ) ^ ν)
    (hm : m ≤ 11 / 8) :
    (lcmUpTo (6 * ν) : ℝ) * |x| ≤ (11801 ^ 1525 : ℝ) * (11 / 8 * (D6Sharp / 3815 : ℝ) ^ ν) := by
  have h1 := lcmUpTo_le_291_div_100_pow (6 * ν)
  have hp : (0 : ℝ) ≤ (1 / 3815 : ℝ) ^ ν := by positivity
  have h2 : |x| ≤ 11 / 8 * (1 / 3815 : ℝ) ^ ν :=
    le_trans hx (mul_le_mul_of_nonneg_right hm hp)
  calc (lcmUpTo (6 * ν) : ℝ) * |x|
      ≤ ((11801 ^ 1525 : ℝ) * (291 / 100 : ℝ) ^ (6 * ν)) * (11 / 8 * (1 / 3815 : ℝ) ^ ν) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = (11801 ^ 1525 : ℝ) * (11 / 8 * (D6Sharp / 3815 : ℝ) ^ ν) := by
        unfold D6Sharp
        generalize (11801 ^ 1525 : ℝ) = L
        rw [pow_mul, show (291 / 100 : ℝ) ^ 6 / 3815 = (291 / 100 : ℝ) ^ 6 * (1 / 3815) by ring,
          mul_pow]
        ring

theorem two_decay_form_sharp (n : ℕ) (y : ℝ)
    (hy : y ≤ (11801 ^ 1525 : ℝ) * (11 / 8 * (D6Sharp / 3815 : ℝ) ^ (2 * n + 1))) :
    y ≤ ((11801 ^ 1525 : ℝ) * c0Sharp) / σSharp ^ n := by
  have hsig : σSharp ^ n = ((D6Sharp / 3815 : ℝ) ^ (2 * n))⁻¹ := by
    unfold σSharp
    rw [pow_mul, ← inv_pow]
    congr 1
    rw [← inv_pow, inv_div]
  rw [hsig, div_inv_eq_mul]
  calc y ≤ (11801 ^ 1525 : ℝ) * (11 / 8 * (D6Sharp / 3815 : ℝ) ^ (2 * n + 1)) := hy
    _ = ((11801 ^ 1525 : ℝ) * c0Sharp) * (D6Sharp / 3815 : ℝ) ^ (2 * n) := by
        unfold c0Sharp
        generalize (11801 ^ 1525 : ℝ) = L
        rw [pow_succ]
        ring

theorem twop_decay_sharp (n : ℕ) :
    |(twoq n : ℝ) * log 2 - (twop n : ℝ)| ≤ ((11801 ^ 1525 : ℝ) * c0Sharp) / σSharp ^ n := by
  apply two_decay_form_sharp
  rw [twop_spec, abs_neg, abs_mul, abs_of_pos (lcm_cast_pos _)]
  apply two_err_bound_sharp (2 * n + 1) _ (7 / 8) _ (by norm_num)
  have h1 := twoJ1_abs_le_3815 (2 * n + 1)
  have h2 := twoJ2_abs_le_3815 (2 * n + 1)
  have h3 := abs_add_le (twoJ1 (2 * n + 1)) (2 * twoJ2 (2 * n + 1))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h3
  linarith

theorem twor_decay_sharp (n : ℕ) :
    |(twoq n : ℝ) * log 3 - (twor n : ℝ)| ≤ ((11801 ^ 1525 : ℝ) * c0Sharp) / σSharp ^ n := by
  apply two_decay_form_sharp
  rw [twor_spec, abs_neg, abs_mul, abs_of_pos (lcm_cast_pos _)]
  apply two_err_bound_sharp (2 * n + 1) _ (11 / 8) _ le_rfl
  have h1 := twoJ1_abs_le_3815 (2 * n + 1)
  have h2 := twoJ2_abs_le_3815 (2 * n + 1)
  have h3 := abs_add_le (2 * twoJ1 (2 * n + 1)) (3 * twoJ2 (2 * n + 1))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h3
  linarith

/-- Sharpened simultaneous approximations of `log 2` and `log 3` achieving `κ = 14`. -/
private noncomputable def twoLogApproximantsSharp :
    Approximants (L1525 * C0Sharp) (L1525 * c0Sharp) QSharp σSharp where
  q := twoq
  p := twop
  r := twor
  growth n := by rw [L1525, hideReal_eq]; exact twoq_growth_sharp n
  decay2 n := by rw [L1525, hideReal_eq]; exact twop_decay_sharp n
  decay3 n := by rw [L1525, hideReal_eq]; exact twor_decay_sharp n
  nondeg := two_nondeg

private lemma sigma_sharp_gt_one : (1 : ℝ) < σSharp := by
  unfold σSharp D6Sharp; norm_num

private lemma q_sharp_ge_one : (1 : ℝ) ≤ QSharp := by
  unfold QSharp C0Sharp D6Sharp; norm_num

private lemma c0_sharp_pos : (0 : ℝ) < C0Sharp := by
  unfold C0Sharp D6Sharp; norm_num

private lemma L1525_ge : (11801 : ℝ) ≤ L1525 := by
  rw [L1525, hideReal_eq]
  exact le_self_pow₀ (by norm_num) (by norm_num)

private lemma L1525_pos : (0 : ℝ) < L1525 :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 11801) L1525_ge

private lemma c_sharp_ge_one : (1 : ℝ) ≤ 4 * (L1525 * c0Sharp) := by
  have h0 : (1 : ℝ) ≤ 4 * ((11801 : ℝ) * c0Sharp) := by
    unfold c0Sharp D6Sharp; norm_num
  have hc0 : (0 : ℝ) ≤ 4 * c0Sharp := by unfold c0Sharp D6Sharp; norm_num
  have hmul := mul_le_mul_of_nonneg_right L1525_ge hc0
  calc (1 : ℝ) ≤ 4 * ((11801 : ℝ) * c0Sharp) := h0
    _ = 11801 * (4 * c0Sharp) := by ring
    _ ≤ L1525 * (4 * c0Sharp) := hmul
    _ = 4 * (L1525 * c0Sharp) := by ring

private lemma q_sharp_le_sigma_14 : QSharp ≤ σSharp ^ 14 := by
  unfold QSharp σSharp C0Sharp D6Sharp; norm_num

private lemma C_sharp_pos : (0 : ℝ) < L1525 * C0Sharp :=
  mul_pos L1525_pos c0_sharp_pos

private lemma scale_hK (L C0 c0 σ K0 : ℝ) (hL : 0 ≤ L)
    (h0 : 2 * C0 * (4 * c0 * σ ^ 2) ^ 14 ≤ K0) :
    2 * (L * C0) * (4 * (L * c0) * σ ^ 2) ^ 14 ≤ L ^ 15 * K0 := by
  calc 2 * (L * C0) * (4 * (L * c0) * σ ^ 2) ^ 14
      = L ^ 15 * (2 * C0 * (4 * c0 * σ ^ 2) ^ 14) := by ring
    _ ≤ L ^ 15 * K0 := mul_le_mul_of_nonneg_left h0 (pow_nonneg hL 15)

private lemma hK_sharp_bound :
    2 * (L1525 * C0Sharp) * (4 * (L1525 * c0Sharp) * σSharp ^ 2) ^ 14 ≤
      ((11801 ^ 22890 : ℕ) : ℝ) := by
  have h0 : 2 * C0Sharp * (4 * c0Sharp * σSharp ^ 2) ^ 14 ≤ (11801 : ℝ) ^ 15 := by
    unfold C0Sharp c0Sharp σSharp D6Sharp; norm_num
  have hs := scale_hK L1525 C0Sharp c0Sharp σSharp ((11801 : ℝ) ^ 15) L1525_pos.le h0
  have heq : L1525 ^ 15 * (11801 : ℝ) ^ 15 = ((11801 ^ 22890 : ℕ) : ℝ) := by
    rw [L1525, hideReal_eq, ← pow_mul, ← pow_add, show 1525 * 15 + 15 = 22890 by decide,
      Nat.cast_pow, Nat.cast_ofNat]
  exact le_trans hs (le_of_eq heq)

/-- **Phase 52 Main Unconditional Result (`κ = 14`, zero hypothesis):**
For every `A ≥ 11801` and `3 ^ A < 2 ^ S`,
`3 ^ A ≤ (2 ^ S - 3 ^ A) * (11801 ^ 22890 * S ^ 14)`. -/
theorem scaledRhinForm23_kappa14 : ScaledRhinForm23 (11801 ^ 22890) 14 :=
  scaledRhinForm_of_approximants twoLogApproximantsSharp sigma_sharp_gt_one q_sharp_ge_one
    C_sharp_pos c_sharp_ge_one 14 q_sharp_le_sigma_14 (11801 ^ 22890) hK_sharp_bound

/-- **Explicit Unconditional `κ = 14` Linear-Form Lower Bound:**
For every `1 ≤ S` and `A ≤ S`:
`1 ≤ |S * log 2 - A * log 3| * (11801 ^ 22890 * S ^ 14)`. -/
theorem linear_form_kappa14_unconditional (S A : ℕ) (hS : 1 ≤ S) (hAS : A ≤ S) :
    (1 : ℝ) ≤ |(S : ℝ) * log 2 - (A : ℝ) * log 3| * ((11801 ^ 22890 : ℝ) * (S : ℝ) ^ 14) := by
  have h := linear_form_poly_bound twoLogApproximantsSharp sigma_sharp_gt_one q_sharp_ge_one
    C_sharp_pos c_sharp_ge_one 14 q_sharp_le_sigma_14 S A hS hAS
  have hS14 : (0 : ℝ) ≤ (S : ℝ) ^ 14 := pow_nonneg (Nat.cast_nonneg S) 14
  have hK : 2 * (L1525 * C0Sharp) *
      (4 * (L1525 * c0Sharp) * σSharp ^ 2) ^ 14 ≤ (11801 ^ 22890 : ℝ) := by
    have hk := hK_sharp_bound
    rw [Nat.cast_pow, Nat.cast_ofNat] at hk
    exact hk
  calc (1 : ℝ)
      ≤ |(S : ℝ) * log 2 - (A : ℝ) * log 3| *
          (2 * (L1525 * C0Sharp) *
            (4 * (L1525 * c0Sharp) * σSharp ^ 2) ^ 14 * (S : ℝ) ^ 14) := h
    _ ≤ |(S : ℝ) * log 2 - (A : ℝ) * log 3| * ((11801 ^ 22890 : ℝ) * (S : ℝ) ^ 14) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK hS14) (abs_nonneg _)

/-! ## 4. Phase 69A: prefactor-free `κ = 14` measure

`lcmUpTo_le_291_div_100_pow_tight` removes the `11801 ^ 1525` prefactor from the lcm bound, so the
approximants satisfy `Approximants C0Sharp (1 / 4) QSharp σSharp` (the decay constant `c0Sharp`
is below `1 / 4`, and `1 / 4` is the smallest value the criterion's side condition `1 ≤ 4 * c`
admits). The resulting constant is `2 * C0Sharp * σSharp ^ 28 ≤ 15 * 10 ^ 55 < 11801 ^ 14`. -/

theorem twoq_growth_tight (n : ℕ) : |(twoq n : ℝ)| ≤ C0Sharp * QSharp ^ n := by
  unfold twoq
  rw [abs_of_nonneg (by positivity)]
  have h1 := lcmUpTo_le_291_div_100_pow_tight (6 * (2 * n + 1))
  have h2 : (twoQ (2 * n + 1) : ℝ) ≤ (237081600 : ℝ) ^ (2 * n + 1) := by
    exact_mod_cast twoQ_le (2 * n + 1)
  push_cast
  calc (lcmUpTo (6 * (2 * n + 1)) : ℝ) * (twoQ (2 * n + 1) : ℝ)
      ≤ (291 / 100 : ℝ) ^ (6 * (2 * n + 1)) * (237081600 : ℝ) ^ (2 * n + 1) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = C0Sharp * QSharp ^ n := by
        unfold QSharp C0Sharp D6Sharp
        rw [pow_mul, ← mul_pow, ← pow_mul, pow_succ]
        ring

theorem two_err_bound_tight (ν : ℕ) (x m : ℝ) (hx : |x| ≤ m * (1 / 3815 : ℝ) ^ ν)
    (hm : m ≤ 11 / 8) :
    (lcmUpTo (6 * ν) : ℝ) * |x| ≤ 11 / 8 * (D6Sharp / 3815 : ℝ) ^ ν := by
  have h1 := lcmUpTo_le_291_div_100_pow_tight (6 * ν)
  have hp : (0 : ℝ) ≤ (1 / 3815 : ℝ) ^ ν := by positivity
  have h2 : |x| ≤ 11 / 8 * (1 / 3815 : ℝ) ^ ν :=
    le_trans hx (mul_le_mul_of_nonneg_right hm hp)
  calc (lcmUpTo (6 * ν) : ℝ) * |x|
      ≤ (291 / 100 : ℝ) ^ (6 * ν) * (11 / 8 * (1 / 3815 : ℝ) ^ ν) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = 11 / 8 * (D6Sharp / 3815 : ℝ) ^ ν := by
        unfold D6Sharp
        rw [pow_mul, show (291 / 100 : ℝ) ^ 6 / 3815 = (291 / 100 : ℝ) ^ 6 * (1 / 3815) by ring,
          mul_pow]
        ring

theorem two_decay_form_tight (n : ℕ) (y : ℝ)
    (hy : y ≤ 11 / 8 * (D6Sharp / 3815 : ℝ) ^ (2 * n + 1)) :
    y ≤ (1 / 4 : ℝ) / σSharp ^ n := by
  have hsig : σSharp ^ n = ((D6Sharp / 3815 : ℝ) ^ (2 * n))⁻¹ := by
    unfold σSharp
    rw [pow_mul, ← inv_pow]
    congr 1
    rw [← inv_pow, inv_div]
  have hc : c0Sharp ≤ 1 / 4 := by unfold c0Sharp D6Sharp; norm_num
  have hpow : (0 : ℝ) ≤ (D6Sharp / 3815 : ℝ) ^ (2 * n) := by unfold D6Sharp; positivity
  rw [hsig, div_inv_eq_mul]
  calc y ≤ 11 / 8 * (D6Sharp / 3815 : ℝ) ^ (2 * n + 1) := hy
    _ = c0Sharp * (D6Sharp / 3815 : ℝ) ^ (2 * n) := by
        unfold c0Sharp
        rw [pow_succ]
        ring
    _ ≤ 1 / 4 * (D6Sharp / 3815 : ℝ) ^ (2 * n) := mul_le_mul_of_nonneg_right hc hpow

theorem twop_decay_tight (n : ℕ) :
    |(twoq n : ℝ) * log 2 - (twop n : ℝ)| ≤ (1 / 4 : ℝ) / σSharp ^ n := by
  apply two_decay_form_tight
  rw [twop_spec, abs_neg, abs_mul, abs_of_pos (lcm_cast_pos _)]
  apply two_err_bound_tight (2 * n + 1) _ (7 / 8) _ (by norm_num)
  have h1 := twoJ1_abs_le_3815 (2 * n + 1)
  have h2 := twoJ2_abs_le_3815 (2 * n + 1)
  have h3 := abs_add_le (twoJ1 (2 * n + 1)) (2 * twoJ2 (2 * n + 1))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h3
  linarith

theorem twor_decay_tight (n : ℕ) :
    |(twoq n : ℝ) * log 3 - (twor n : ℝ)| ≤ (1 / 4 : ℝ) / σSharp ^ n := by
  apply two_decay_form_tight
  rw [twor_spec, abs_neg, abs_mul, abs_of_pos (lcm_cast_pos _)]
  apply two_err_bound_tight (2 * n + 1) _ (11 / 8) _ le_rfl
  have h1 := twoJ1_abs_le_3815 (2 * n + 1)
  have h2 := twoJ2_abs_le_3815 (2 * n + 1)
  have h3 := abs_add_le (2 * twoJ1 (2 * n + 1)) (3 * twoJ2 (2 * n + 1))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h3
  linarith

/-- Prefactor-free simultaneous approximations of `log 2` and `log 3`. -/
private noncomputable def twoLogApproximantsTight :
    Approximants C0Sharp (1 / 4) QSharp σSharp where
  q := twoq
  p := twop
  r := twor
  growth := twoq_growth_tight
  decay2 := twop_decay_tight
  decay3 := twor_decay_tight
  nondeg := two_nondeg

private lemma hK_tight_bound :
    2 * C0Sharp * (4 * (1 / 4 : ℝ) * σSharp ^ 2) ^ 14 ≤ ((15 * 10 ^ 55 : ℕ) : ℝ) := by
  unfold C0Sharp σSharp D6Sharp; norm_num

private lemma scaledRhinForm23_mono {K K' κ : ℕ} (hK : K ≤ K') (h : ScaledRhinForm23 K κ) :
    ScaledRhinForm23 K' κ := fun A S hA hlt =>
  le_trans (h A S hA hlt) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK))

/-- **Phase 69A (`κ = 14`, smallest constant the construction gives):**
`ScaledRhinForm23 (15 * 10 ^ 55) 14`. -/
theorem scaledRhinForm23_kappa14_tight_small : ScaledRhinForm23 (15 * 10 ^ 55) 14 :=
  scaledRhinForm_of_approximants twoLogApproximantsTight sigma_sharp_gt_one q_sharp_ge_one
    c0_sharp_pos (by norm_num) 14 q_sharp_le_sigma_14 (15 * 10 ^ 55) hK_tight_bound

/-- **Phase 69A:** `ScaledRhinForm23 (11801 ^ 14) 14`. -/
theorem scaledRhinForm23_kappa14_tight_14 : ScaledRhinForm23 (11801 ^ 14) 14 :=
  scaledRhinForm23_mono (by norm_num) scaledRhinForm23_kappa14_tight_small

/-- **Phase 69A Main Result (`κ = 14`, constant `11801 ^ 15` instead of `11801 ^ 22890`):**
For every `A ≥ 11801` and `3 ^ A < 2 ^ S`, `3 ^ A ≤ (2 ^ S - 3 ^ A) * (11801 ^ 15 * S ^ 14)`. -/
theorem scaledRhinForm23_kappa14_tight : ScaledRhinForm23 (11801 ^ 15) 14 :=
  scaledRhinForm23_mono (by norm_num) scaledRhinForm23_kappa14_tight_small

/-- **Phase 69A linear form, smallest constant:** for `1 ≤ S` and `A ≤ S`,
`1 ≤ |S * log 2 - A * log 3| * (15 * 10 ^ 55 * S ^ 14)`. -/
-- [Manuscript: Section 4, Theorem 4.2 (thm:baker-rhin-tower)]
theorem linear_form_kappa14_tight_small (S A : ℕ) (hS : 1 ≤ S) (hAS : A ≤ S) :
    (1 : ℝ) ≤ |(S : ℝ) * log 2 - (A : ℝ) * log 3| * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) := by
  have h := linear_form_poly_bound twoLogApproximantsTight sigma_sharp_gt_one q_sharp_ge_one
    c0_sharp_pos (by norm_num) 14 q_sharp_le_sigma_14 S A hS hAS
  have hS14 : (0 : ℝ) ≤ (S : ℝ) ^ 14 := pow_nonneg (Nat.cast_nonneg S) 14
  have hK : 2 * C0Sharp * (4 * (1 / 4 : ℝ) * σSharp ^ 2) ^ 14 ≤ (15 * 10 ^ 55 : ℝ) :=
    le_trans hK_tight_bound (le_of_eq (by norm_num))
  exact le_trans h
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK hS14) (abs_nonneg _))

/-- **Phase 69A linear form (`K = 11801 ^ 15`):** for `1 ≤ S` and `A ≤ S`,
`1 ≤ |S * log 2 - A * log 3| * (11801 ^ 15 * S ^ 14)`. -/
theorem linear_form_kappa14_tight (S A : ℕ) (hS : 1 ≤ S) (hAS : A ≤ S) :
    (1 : ℝ) ≤ |(S : ℝ) * log 2 - (A : ℝ) * log 3| * ((11801 ^ 15 : ℝ) * (S : ℝ) ^ 14) := by
  have h := linear_form_kappa14_tight_small S A hS hAS
  have hS14 : (0 : ℝ) ≤ (S : ℝ) ^ 14 := pow_nonneg (Nat.cast_nonneg S) 14
  have hK : (15 * 10 ^ 55 : ℝ) ≤ (11801 ^ 15 : ℝ) := by norm_num
  exact le_trans h
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK hS14) (abs_nonneg _))

/-- Non-vacuity: `A = 11801`, `S = 18705` meets both hypotheses of `ScaledRhinForm23`
(`3 ^ 11801 < 2 ^ 18705`), so the tight form has a concrete instance at the threshold. -/
example : (3 : ℕ) ^ 11801 ≤ (2 ^ 18705 - 3 ^ 11801) * (11801 ^ 15 * 18705 ^ 14) :=
  scaledRhinForm23_kappa14_tight 11801 18705 le_rfl (by decide +kernel)

end CollatzAnalytic

#print axioms CollatzAnalytic.scaledRhinForm23_kappa14_tight_small
#print axioms CollatzAnalytic.scaledRhinForm23_kappa14_tight_14
#print axioms CollatzAnalytic.scaledRhinForm23_kappa14_tight
#print axioms CollatzAnalytic.linear_form_kappa14_tight_small
#print axioms CollatzAnalytic.linear_form_kappa14_tight
