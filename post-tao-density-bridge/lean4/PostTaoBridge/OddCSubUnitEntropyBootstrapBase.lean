/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import PostTaoBridge.OddCFixedFloorCheckpointCore

/-!
# Odd-`c` Sub-Unit Orbit Entropy Bootstrap Base (`#244` Base)

Generalises `ZeroPremiseSubUnitOrbitEntropyBootstrapBase` (`#539`) unconditionally to every
odd offset `c ≥ 1` inside `post-tao-density-bridge/lean4/`:

1. **Elementary `t`-step bound & parity-word injectivity (`0` axioms):**
   - `parityVecC c k x : Fin k → Bool` and `onesCountC c k x : ℕ`.
   - `parityVecC_eq_imp_modEq`: `parityVecC c k a = parityVecC c k b → a ≡ b [MOD 2 ^ k]`.
   - `iterCollatzShortcutC_two_pow_mul_le`:
     `2 ^ t * (collatzShortcutC c)^[t] x ≤ 3 ^ onesCountC c t x * (x + c * 2 ^ t)`.
   - `iterCollatzShortcutC_lt_of_lt`:
     `x < 2 ^ (K + 1) → (collatzShortcutC c)^[K] x < (c + 2) * 3 ^ onesCountC c K x`.
2. **Zero-Stirling Chernoff binomial entropy bound:**
   - `binaryEntropyC`, `bool_words_high_ones_card_le_odd_c`, and
     `binaryEntropyC_log3_two_lt_nineteen_twentieths : binaryEntropyC (log 2 / log 3) < 19 / 20`.
3. **Universal odd-`c` forward-invariant injective prefix & power-sum bounds:**
   - `forward_invariant_inj_prefix_card_bound_odd_c`
   - `forward_invariant_inj_finset_rpow_sum_le_odd_c`
   - `forward_invariant_inj_rpow_summable_odd_c`
-/

namespace PostTaoBridge.OddCSubUnitEntropyBootstrapBase

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.OddCFixedFloorCheckpointCore

/-! ## 1. Odd-`c` Parity Vector, Injectivity, & Elementary `t`-Step Upper Bound -/

/-- First `k` parity bits along the odd-`c` shortcut orbit of `x`. -/
def parityVecC (c k x : ℕ) : Fin k → Bool :=
  fun i => (Nat.iterate (collatzShortcutC c) i.1 x % 2 == 1)

/-- Number of odd steps among the first `k` odd-`c` shortcut steps from `x`. -/
def onesCountC (c k x : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin k => parityVecC c k x i = true)).card

lemma onesCountC_zero (c x : ℕ) : onesCountC c 0 x = 0 := by
  simp [onesCountC]

lemma onesCountC_succ_right (c t x : ℕ) :
    onesCountC c (t + 1) x =
      onesCountC c t x + if Nat.iterate (collatzShortcutC c) t x % 2 = 1 then 1 else 0 := by
  unfold onesCountC
  rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
  have hpref : (Finset.univ.filter (fun i : Fin t => parityVecC c (t + 1) x i.castSucc = true)) =
      Finset.univ.filter (fun i : Fin t => parityVecC c t x i = true) := by
    ext i; simp [parityVecC]
  rw [hpref]
  congr 1
  simp only [parityVecC, Fin.val_last]
  by_cases h : Nat.iterate (collatzShortcutC c) t x % 2 = 1 <;> simp [h]

lemma parityVecC_eq_imp_modEq {c : ℕ} (hc_odd : c % 2 = 1) :
    ∀ (k a b : ℕ), parityVecC c k a = parityVecC c k b → a ≡ b [MOD 2 ^ k]
  | 0, _, _, _ => by simp [Nat.ModEq, Nat.mod_one]
  | k + 1, a, b, heq => by
      have h0 : (a % 2 == 1) = (b % 2 == 1) := by
        simpa [parityVecC] using congrFun heq 0
      have htail : parityVecC c k (collatzShortcutC c a) = parityVecC c k (collatzShortcutC c b) := by
        funext i
        simpa [parityVecC, Function.iterate_succ_apply] using congrFun heq i.succ
      have ih := parityVecC_eq_imp_modEq hc_odd k (collatzShortcutC c a) (collatzShortcutC c b) htail
      have h2m : 2 * collatzShortcutC c a ≡ 2 * collatzShortcutC c b [MOD 2 ^ (k + 1)] := by
        rw [pow_succ']
        exact ih.mul_left' 2
      by_cases ha : a % 2 = 0
      · have hb : b % 2 = 0 := by
          have : ¬(a % 2 = 1) := by omega
          by_cases h1 : b % 2 = 1
          · simp [this, h1] at h0
          · omega
        have hxa : 2 * collatzShortcutC c a = a := by unfold collatzShortcutC; simp [ha]; omega
        have hxb : 2 * collatzShortcutC c b = b := by unfold collatzShortcutC; simp [hb]; omega
        rwa [hxa, hxb] at h2m
      · have ha1 : a % 2 = 1 := by omega
        have hb1 : b % 2 = 1 := by
          by_contra h1
          simp [ha1, h1] at h0
        have hxa : 2 * collatzShortcutC c a = 3 * a + c := by
          unfold collatzShortcutC; simp [show a % 2 ≠ 0 by omega]; omega
        have hxb : 2 * collatzShortcutC c b = 3 * b + c := by
          unfold collatzShortcutC; simp [show b % 2 ≠ 0 by omega]; omega
        rw [hxa, hxb] at h2m
        have h3 : 3 * a ≡ 3 * b [MOD 2 ^ (k + 1)] := Nat.ModEq.add_right_cancel' c h2m
        exact h3.cancel_left_of_coprime ((by decide : Nat.Coprime 2 3).pow_left (k + 1))

/-- Exact `t`-step affine upper bound for every odd `c ≥ 1`:
`2 ^ t * (collatzShortcutC c)^[t] x ≤ 3 ^ onesCountC c t x * (x + c * 2 ^ t)`. -/
theorem iterCollatzShortcutC_two_pow_mul_le {c : ℕ} (hc_odd : c % 2 = 1) (t x : ℕ) :
    2 ^ t * Nat.iterate (collatzShortcutC c) t x ≤
      3 ^ onesCountC c t x * (x + c * 2 ^ t) := by
  induction t with
  | zero => simp [onesCountC_zero]
  | succ t ih =>
      rw [Function.iterate_succ_apply', onesCountC_succ_right]
      let y := Nat.iterate (collatzShortcutC c) t x
      let s := onesCountC c t x
      by_cases hev : y % 2 = 0
      · have hne1 : ¬(y % 2 = 1) := by omega
        have hstep : collatzShortcutC c y = y / 2 := by unfold collatzShortcutC; simp [hev]
        simp only [y, hne1, ↓reduceIte, add_zero]
        rw [hstep, pow_succ, mul_assoc, show 2 * (y / 2) = y by omega]
        exact ih.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
          (Nat.mul_le_mul_left c (Nat.le_mul_of_pos_right (2 ^ t) (by decide : 0 < 2))) x))
      · have hodd : y % 2 = 1 := by omega
        have hstep : collatzShortcutC c y = (3 * y + c) / 2 := by
          unfold collatzShortcutC; simp [hev]
        have h2d : 2 * ((3 * y + c) / 2) = 3 * y + c := by omega
        simp only [y, hodd, ↓reduceIte]
        rw [hstep, pow_succ, mul_assoc, h2d]
        have h1 : 1 ≤ 3 ^ (s + 1) := Nat.one_le_pow _ 3 (by decide)
        calc 2 ^ t * (3 * y + c)
            = 3 * (2 ^ t * y) + c * 2 ^ t := by ring
          _ ≤ 3 * (3 ^ s * (x + c * 2 ^ t)) + c * 2 ^ t := by gcongr
          _ = 3 ^ (s + 1) * (x + c * 2 ^ t) + 1 * (c * 2 ^ t) := by rw [pow_succ']; ring
          _ ≤ 3 ^ (s + 1) * (x + c * 2 ^ t) + 3 ^ (s + 1) * (c * 2 ^ t) := by gcongr
          _ = 3 ^ (s + 1) * (x + c * 2 ^ (t + 1)) := by rw [pow_succ']; ring

/-- Shell corollary: if `x < 2 ^ (K + 1)`, then
`(collatzShortcutC c)^[K] x < (c + 2) * 3 ^ onesCountC c K x`. -/
lemma iterCollatzShortcutC_lt_of_lt {c K x : ℕ} (hc_odd : c % 2 = 1) (hx : x < 2 ^ (K + 1)) :
    Nat.iterate (collatzShortcutC c) K x < (c + 2) * 3 ^ onesCountC c K x := by
  have hle := iterCollatzShortcutC_two_pow_mul_le hc_odd K x
  have h2k_pos : 0 < 2 ^ K := Nat.pow_pos (by decide)
  have hlt : 2 ^ K * Nat.iterate (collatzShortcutC c) K x <
      3 ^ onesCountC c K x * ((c + 2) * 2 ^ K) :=
    lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_left
      (by rw [pow_succ'] at hx; nlinarith) (Nat.pow_pos (by decide)))
  nlinarith

/-! ## 2. Zero-Stirling Chernoff Binomial Entropy Bound & `H₂(log₃ 2) < 19 / 20` -/

/-- Binary Shannon entropy `H₂(p) = -(p log p + (1 - p) log(1 - p)) / log 2`. -/
noncomputable def binaryEntropyC (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2

private lemma sum_bool_word_rpow_ones_c (K : ℕ) {r : ℝ} :
    ∑ w : Fin K → Bool, r ^ ((Finset.univ.filter (fun i : Fin K => w i = true)).card : ℝ) =
      (1 + r) ^ K := by
  have hterm : ∀ w : Fin K → Bool,
      r ^ ((Finset.univ.filter (fun i : Fin K => w i = true)).card : ℝ) =
        ∏ i : Fin K, (if w i = true then r else 1) := fun w => by
    rw [Real.rpow_natCast, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin K) (b : Bool) => if b = true then r else 1)]
  simp [add_comm]

/-- **Zero-Stirling Chernoff Binomial Entropy Bound:** for `1 / 2 < p < 1`, at most
`2 ^ (binaryEntropyC p * K)` words `w : Fin K → Bool` satisfy `p * K ≤ ones(w)`. -/
theorem bool_words_high_ones_card_le_odd_c {K : ℕ} {p : ℝ} (hp_half : 1 / 2 < p) (hp_lt : p < 1) :
    (((Finset.univ : Finset (Fin K → Bool)).filter (fun w =>
      p * (K : ℝ) ≤ ((Finset.univ.filter (fun i => w i = true)).card : ℝ))).card : ℝ) ≤
      (2 : ℝ) ^ (binaryEntropyC p * (K : ℝ)) := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < 1 - p := by linarith
  let r : ℝ := p / (1 - p)
  have hr_ge1 : 1 < r := (one_lt_div hq_pos).mpr (by linarith)
  have hr_pos : 0 < r := by positivity
  let S_hi := (Finset.univ : Finset (Fin K → Bool)).filter
    (fun w => p * (K : ℝ) ≤ ((Finset.univ.filter (fun i => w i = true)).card : ℝ))
  have hterm : ∀ w ∈ S_hi,
      r ^ (p * (K : ℝ)) ≤ r ^ ((Finset.univ.filter (fun i : Fin K => w i = true)).card : ℝ) :=
    fun _ hw => Real.rpow_le_rpow_of_exponent_le hr_ge1.le (Finset.mem_filter.mp hw).2
  have hsum_hi : (S_hi.card : ℝ) * r ^ (p * (K : ℝ)) ≤ (1 + r) ^ K := by
    calc (S_hi.card : ℝ) * r ^ (p * (K : ℝ))
        = ∑ _w ∈ S_hi, r ^ (p * (K : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ S_hi, r ^ ((Finset.univ.filter (fun i : Fin K => w i = true)).card : ℝ) :=
            Finset.sum_le_sum hterm
      _ ≤ ∑ w : Fin K → Bool, r ^ ((Finset.univ.filter (fun i : Fin K => w i = true)).card : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      _ = (1 + r) ^ K := sum_bool_word_rpow_ones_c K
  have hdiv : (S_hi.card : ℝ) ≤ (1 + r) ^ K * r ^ (-(p * (K : ℝ))) := by
    rw [Real.rpow_neg hr_pos.le]
    have hmul := mul_le_mul_of_nonneg_right hsum_hi (inv_pos.mpr (Real.rpow_pos_of_pos hr_pos (p * (K : ℝ)))).le
    rwa [mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hr_pos (p * (K : ℝ))).ne', mul_one] at hmul
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrhs_eq : (1 + r) ^ K * r ^ (-(p * (K : ℝ))) = (2 : ℝ) ^ (binaryEntropyC p * (K : ℝ)) := by
    have h1r : 1 + r = (1 - p)⁻¹ := by dsimp [r]; field_simp [hq_pos.ne']; ring
    rw [h1r, ← Real.rpow_natCast ((1 - p)⁻¹) K]
    rw [Real.rpow_def_of_pos (inv_pos.mpr hq_pos), Real.rpow_def_of_pos hr_pos,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.exp_add]; congr 1
    rw [Real.log_inv, Real.log_div hp_pos.ne' hq_pos.ne']
    unfold binaryEntropyC
    field_simp [hl2.ne']; ring
  exact hdiv.trans_eq hrhs_eq

private lemma neg_quad_le_log_one_sub_c {r : ℝ} (hr0 : 0 ≤ r) (hr_le : r ≤ 1 / 55) :
    -(r + (51 / 100 : ℝ) * r ^ 2) ≤ Real.log (1 - r) := by
  let y : ℝ := r + (51 / 100 : ℝ) * r ^ 2
  have hy_nn : 0 ≤ y := by dsimp [y]; positivity
  have h1r_pos : 0 < 1 - r := by linarith
  have hexp_sum := Real.sum_le_exp_of_nonneg hy_nn 3
  have hsum3 : ∑ i ∈ Finset.range 3, y ^ i / (Nat.factorial i : ℝ) = 1 + y + y ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum3] at hexp_sum
  have hquad_pos : 0 ≤ (1 / 100 : ℝ) - (1 / 2 : ℝ) * r - (7599 / 20000 : ℝ) * r ^ 2 - (2601 / 20000 : ℝ) * r ^ 3 := by
    have hr2 : r ^ 2 ≤ (1 / 55 : ℝ) ^ 2 := by nlinarith
    have hr3 : r ^ 3 ≤ (1 / 55 : ℝ) ^ 3 := by nlinarith
    linarith
  have hdiff_eq : (1 - r) * (1 + y + y ^ 2 / 2) - 1 =
      r ^ 2 * ((1 / 100 : ℝ) - (1 / 2 : ℝ) * r - (7599 / 20000 : ℝ) * r ^ 2 - (2601 / 20000 : ℝ) * r ^ 3) := by
    dsimp [y]; ring
  have hprod_ge : 1 ≤ (1 - r) * Real.exp y :=
    (by linarith [mul_nonneg (sq_nonneg r) hquad_pos, hdiff_eq] : 1 ≤ (1 - r) * (1 + y + y ^ 2 / 2)).trans
      (mul_le_mul_of_nonneg_left hexp_sum h1r_pos.le)
  have hexp_neg_le : Real.exp (-y) ≤ 1 - r := by
    have hm := mul_le_mul_of_nonneg_right hprod_ge (Real.exp_pos (-y)).le
    rwa [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
  have hlog := Real.log_le_log (Real.exp_pos (-y)) hexp_neg_le
  rwa [Real.log_exp] at hlog

/-- Exact entropy separation below `19 / 20`. -/
theorem binaryEntropyC_log3_two_lt_nineteen_twentieths :
    binaryEntropyC (Real.log 2 / Real.log 3) < 19 / 20 := by
  have hl2_lo : (693147180 / 1000000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < (693147181 / 1000000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hl3_lo : (1098612288 / 1000000000 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hl3_hi : Real.log 3 < (1098612289 / 1000000000 : ℝ) := by linarith [Real.log_three_lt_d9]
  let p₀ : ℝ := Real.log 2 / Real.log 3
  let q₀ : ℝ := 1 - p₀
  have hp_lo : (6309297 / 10000000 : ℝ) < p₀ := (lt_div_iff₀ (by linarith)).mpr (by nlinarith)
  have hp_hi : p₀ < (6309298 / 10000000 : ℝ) := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
  let r₁ : ℝ := 1 - (128 / 81 : ℝ) * p₀
  let r₂ : ℝ := 1 - (8 / 3 : ℝ) * q₀
  have hr1_lo : (0 : ℝ) < r₁ := by dsimp [r₁]; linarith
  have hr1_hi : r₁ < (2976 / 1000000 : ℝ) := by dsimp [r₁]; linarith
  have hr2_lo : (0 : ℝ) < r₂ := by dsimp [r₂, q₀]; linarith
  have hr2_hi : r₂ < (15814 / 1000000 : ℝ) := by dsimp [r₂, q₀]; linarith
  have hp_pos : 0 < p₀ := by linarith
  have hq_pos : 0 < q₀ := by dsimp [q₀]; linarith
  have hlog_p : 4 * Real.log 3 - 7 * Real.log 2 - (r₁ + (51 / 100 : ℝ) * r₁ ^ 2) ≤ Real.log p₀ := by
    have hq1 := neg_quad_le_log_one_sub_c hr1_lo.le (by linarith : r₁ ≤ 1 / 55)
    rw [show 1 - r₁ = (128 / 81 : ℝ) * p₀ by dsimp [r₁]; ring, Real.log_mul (by norm_num) hp_pos.ne',
      show (128 / 81 : ℝ) = (2 : ℝ) ^ 7 / (3 : ℝ) ^ 4 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hq1
    push_cast at hq1; linarith
  have hlog_q : Real.log 3 - 3 * Real.log 2 - (r₂ + (51 / 100 : ℝ) * r₂ ^ 2) ≤ Real.log q₀ := by
    have hq2 := neg_quad_le_log_one_sub_c hr2_lo.le (by linarith : r₂ ≤ 1 / 55)
    rw [show 1 - r₂ = (8 / 3 : ℝ) * q₀ by dsimp [r₂]; ring, Real.log_mul (by norm_num) hq_pos.ne',
      show (8 / 3 : ℝ) = (2 : ℝ) ^ 3 / (3 : ℝ) by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow] at hq2
    push_cast at hq2; linarith
  have hr1_sq : r₁ ^ 2 < (2976 / 1000000 : ℝ) ^ 2 := by nlinarith
  have hr2_sq : r₂ ^ 2 < (15814 / 1000000 : ℝ) ^ 2 := by nlinarith
  have hpl2_eq : p₀ * Real.log 3 = Real.log 2 := div_mul_cancel₀ _ (by linarith)
  have hnum_gt : -(19 / 20 : ℝ) * Real.log 2 < p₀ * Real.log p₀ + q₀ * Real.log q₀ := by
    have h1 := mul_le_mul_of_nonneg_left hlog_p hp_pos.le
    have h2 := mul_le_mul_of_nonneg_left hlog_q hq_pos.le
    have hid : p₀ * (4 * Real.log 3 - 7 * Real.log 2) + q₀ * (Real.log 3 - 3 * Real.log 2) =
        Real.log 3 - 4 * p₀ * Real.log 2 := by
      dsimp [q₀]
      rw [show p₀ * (4 * Real.log 3 - 7 * Real.log 2) + (1 - p₀) * (Real.log 3 - 3 * Real.log 2) =
        Real.log 3 - 4 * p₀ * Real.log 2 + 3 * (p₀ * Real.log 3 - Real.log 2) by ring, hpl2_eq]
      ring
    have hp_ub : p₀ * (r₁ + (51 / 100 : ℝ) * r₁ ^ 2) <
        (6309298 / 10000000 : ℝ) * (2976 / 1000000 + (51 / 100 : ℝ) * (2976 / 1000000) ^ 2) := by nlinarith
    have hq_ub : q₀ * (r₂ + (51 / 100 : ℝ) * r₂ ^ 2) <
        (3690703 / 10000000 : ℝ) * (15814 / 1000000 + (51 / 100 : ℝ) * (15814 / 1000000) ^ 2) := by
      dsimp [q₀]; nlinarith
    have hcomb_lin : -(19 / 20 : ℝ) * Real.log 2 <
        Real.log 3 - 4 * p₀ * Real.log 2 -
          ((6309298 / 10000000 : ℝ) * (2976 / 1000000 + (51 / 100 : ℝ) * (2976 / 1000000) ^ 2) +
           (3690703 / 10000000 : ℝ) * (15814 / 1000000 + (51 / 100 : ℝ) * (15814 / 1000000) ^ 2)) := by
      nlinarith [mul_lt_mul_of_pos_right hp_hi (by linarith : 0 < 4 * Real.log 2)]
    linarith [h1, h2, hid]
  unfold binaryEntropyC
  change -(p₀ * Real.log p₀ + q₀ * Real.log q₀) / Real.log 2 < 19 / 20
  exact (div_lt_iff₀ (by linarith)).mpr (by linarith)

/-! ## 3. Universal Odd-`c` Forward-Invariant Injective Prefix & Power-Sum Bootstrap -/

lemma binaryEntropyC_pos_of_mem {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < binaryEntropyC p := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp : Real.log p < 0 := Real.log_neg hp0 hp1
  have hlogq : Real.log (1 - p) < 0 := Real.log_neg (sub_pos.mpr hp1) (by linarith)
  unfold binaryEntropyC; exact div_pos (by nlinarith) hl2

private lemma binaryEntropyC_continuousAt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ContinuousAt binaryEntropyC p := by
  unfold binaryEntropyC
  refine (ContinuousAt.neg (ContinuousAt.add ?_ ?_)).div_const (Real.log 2)
  · exact continuousAt_id.mul (Real.continuousAt_log hp0.ne')
  · exact (continuous_const.sub continuous_id).continuousAt.mul
      ((Real.continuousAt_log (sub_pos.mpr hp1).ne').comp (continuous_const.sub continuous_id).continuousAt)

private lemma inj_collatzShortcutC_iter (c : ℕ) (A : Set ℕ)
    (hinv : ∀ x ∈ A, collatzShortcutC c x ∈ A) (hinj : Set.InjOn (collatzShortcutC c) A) :
    ∀ k : ℕ, (∀ x ∈ A, Nat.iterate (collatzShortcutC c) k x ∈ A) ∧
      Set.InjOn (Nat.iterate (collatzShortcutC c) k) A
  | 0 => ⟨fun _ hx => hx, fun _ _ _ _ heq => heq⟩
  | k + 1 => by
      obtain ⟨hinv_k, hinj_k⟩ := inj_collatzShortcutC_iter c A hinv hinj k
      refine ⟨fun x hx => ?_, fun x hx y hy heq => ?_⟩
      · simpa only [Function.iterate_succ_apply] using hinv_k (collatzShortcutC c x) (hinv x hx)
      · exact hinj hx hy (hinj_k (hinv x hx) (hinv y hy)
          (by simpa only [Function.iterate_succ_apply] using heq))

private lemma prefix_shell_bad_card_le_odd_c {c : ℕ} (hc_odd : c % 2 = 1) (k : ℕ)
    {p : ℝ} (hp_half : 1 / 2 < p) (hp_lt : p < 1) (A : Set ℕ) :
    (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun x => x ∈ A ∧ p * (k : ℝ) ≤ (onesCountC c k x : ℝ))).card : ℝ) ≤
      (2 : ℝ) ^ (binaryEntropyC p * (k : ℝ)) := by
  let S_bad := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
    (fun x => x ∈ A ∧ p * (k : ℝ) ≤ (onesCountC c k x : ℝ))
  let W_hi := (Finset.univ : Finset (Fin k → Bool)).filter
    (fun w => p * (k : ℝ) ≤ ((Finset.univ.filter (fun i => w i = true)).card : ℝ))
  have hmaps : Set.MapsTo (parityVecC c k) (S_bad : Set ℕ) (W_hi : Set (Fin k → Bool)) := fun x hx =>
    Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.2⟩)
  have hinj : Set.InjOn (parityVecC c k) (S_bad : Set ℕ) := fun a ha b hb heq => by
    have ha_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
    have hb_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
    have hmod := parityVecC_eq_imp_modEq hc_odd k a b heq
    have ha_sub : a - 2 ^ k < 2 ^ k := by rw [pow_succ'] at ha_ico; omega
    have hb_sub : b - 2 ^ k < 2 ^ k := by rw [pow_succ'] at hb_ico; omega
    have ha_m : a % 2 ^ k = (a - 2 ^ k) % 2 ^ k := by
      conv_lhs => rw [show a = (a - 2 ^ k) + 2 ^ k by omega, Nat.add_mod_right]
    have hb_m : b % 2 ^ k = (b - 2 ^ k) % 2 ^ k := by
      conv_lhs => rw [show b = (b - 2 ^ k) + 2 ^ k by omega, Nat.add_mod_right]
    have hsub_eq : (a - 2 ^ k) % 2 ^ k = (b - 2 ^ k) % 2 ^ k := by
      have : a % 2 ^ k = b % 2 ^ k := hmod; linarith
    rw [Nat.mod_eq_of_lt ha_sub, Nat.mod_eq_of_lt hb_sub] at hsub_eq; omega
  exact (by exact_mod_cast Finset.card_le_card_of_injOn (parityVecC c k) hmaps hinj :
    (S_bad.card : ℝ) ≤ (W_hi.card : ℝ)).trans (bool_words_high_ones_card_le_odd_c hp_half hp_lt)

/-- **Universal Odd-`c` Forward-Invariant Injective Prefix Bootstrap (`0` Axioms).** -/
theorem forward_invariant_inj_prefix_card_bound_odd_c {c : ℕ} (hc_odd : c % 2 = 1) {β : ℝ}
    (hβ : binaryEntropyC (Real.log 2 / Real.log 3) < β) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (A : Set ℕ), (∀ x ∈ A, collatzShortcutC c x ∈ A) → Set.InjOn (collatzShortcutC c) A →
        ∀ K : ℕ, (((Finset.range (2 ^ K)).filter (· ∈ A)).card : ℝ) ≤ C₀ * (2 : ℝ) ^ (β * (K : ℝ)) := by
  let p₀ : ℝ := Real.log 2 / Real.log 3
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp0_half : 1 / 2 < p₀ := (lt_div_iff₀ hl3).mpr (by
    have hl := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 1 < (2 : ℝ) ^ 2)
    rw [Real.log_pow, Real.log_pow] at hl; norm_cast at hl; linarith)
  have hp0_lt1 : p₀ < 1 := (div_lt_one hl3).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have hcont := (binaryEntropyC_continuousAt (by linarith) hp0_lt1).eventually (eventually_lt_nhds hβ)
  rw [Metric.eventually_nhds_iff] at hcont
  obtain ⟨δ, hδ_pos, hball⟩ := hcont
  let p : ℝ := max (3 / 5 : ℝ) (p₀ - min (δ / 2) ((p₀ - 1 / 2) / 2))
  have h35_lt_p0 : (3 / 5 : ℝ) < p₀ := by
    dsimp [p₀]; rw [div_lt_div_iff₀ (by norm_num) hl3]
    have hl := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 3 < (2 : ℝ) ^ 5)
    rw [Real.log_pow, Real.log_pow] at hl; norm_cast at hl; linarith
  have hp_lt_p0 : p < p₀ := max_lt h35_lt_p0 (by
    have hm : 0 < min (δ / 2) ((p₀ - 1 / 2) / 2) := lt_min (by positivity) (by linarith)
    linarith)
  have hp_half : 1 / 2 < p := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hp_lt1 : p < 1 := hp_lt_p0.trans hp0_lt1
  have hHp_lt : binaryEntropyC p < β := hball (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hp_lt_p0)]
    linarith [le_max_right (3 / 5 : ℝ) (p₀ - min (δ / 2) ((p₀ - 1 / 2) / 2)),
      min_le_left (δ / 2) ((p₀ - 1 / 2) / 2)])
  have hβ_pos : 0 < β := (binaryEntropyC_pos_of_mem (by linarith) hp_lt1).trans hHp_lt
  let γ : ℝ := p * (Real.log 3 / Real.log 2)
  have hγ_nn : 0 ≤ γ := by positivity
  have hγ_lt1 : γ < 1 := by
    have hp_mul := mul_lt_mul_of_pos_right hp_lt_p0 (div_pos hl3 hl2)
    have hid : p₀ * (Real.log 3 / Real.log 2) = 1 := by dsimp [p₀]; field_simp [hl2.ne', hl3.ne']
    linarith
  let pad_c : ℕ := Nat.log 2 (c + 2) + 2
  have hc2_lt_pad : (c + 2 : ℝ) < (2 : ℝ) ^ (pad_c - 1) := by
    have hnat : c + 2 < 2 ^ (Nat.log 2 (c + 2) + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    have hpe : pad_c - 1 = Nat.log 2 (c + 2) + 1 := by dsimp [pad_c]
    rw [hpe]; exact_mod_cast hnat
  have hpad_c_ge : 2 ≤ pad_c := by dsimp [pad_c]; omega
  let gap1 : ℝ := (1 - (2 : ℝ) ^ (-β)) / 4
  have hgap1_pos : 0 < gap1 := by
    have hlt1 : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    dsimp [gap1]; linarith
  have htend_good : Tendsto (fun k : ℕ => (2 : ℝ) ^ (β * ((pad_c : ℝ) - (1 - γ) * (k : ℝ)))) atTop (nhds 0) := by
    let qg : ℝ := (2 : ℝ) ^ (-(β * (1 - γ)))
    have hqg_lt1 : qg < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (neg_lt_zero.mpr (mul_pos hβ_pos (by linarith)))
    have heq : (fun k : ℕ => (2 : ℝ) ^ (β * ((pad_c : ℝ) - (1 - γ) * (k : ℝ)))) =
        fun k : ℕ => (2 : ℝ) ^ (β * (pad_c : ℝ)) * qg ^ k := by
      funext k; rw [← Real.rpow_natCast qg k, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    rw [heq, ← mul_zero ((2 : ℝ) ^ (β * (pad_c : ℝ)))]
    exact tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hqg_lt1)
  have htend_bad : Tendsto (fun k : ℕ => (2 : ℝ) ^ ((binaryEntropyC p - β) * (k : ℝ) - β)) atTop (nhds 0) := by
    let qb : ℝ := (2 : ℝ) ^ (binaryEntropyC p - β)
    have hqb_lt1 : qb < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have heq : (fun k : ℕ => (2 : ℝ) ^ ((binaryEntropyC p - β) * (k : ℝ) - β)) =
        fun k : ℕ => (2 : ℝ) ^ (-β) * qb ^ k := by
      funext k; rw [← Real.rpow_natCast qb k, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    rw [heq, ← mul_zero ((2 : ℝ) ^ (-β))]
    exact tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hqb_lt1)
  obtain ⟨K3, hK3_gt⟩ := exists_nat_gt (((pad_c : ℝ) + 1) / (1 - γ))
  have hK3 : ∀ k : ℕ, K3 ≤ k → (pad_c : ℝ) + 1 ≤ (1 - γ) * (k : ℝ) := fun k hk => by
    have h1 : ((pad_c : ℝ) + 1) / (1 - γ) < (k : ℝ) := lt_of_lt_of_le hK3_gt (by exact_mod_cast hk)
    linarith [(div_lt_iff₀ (by linarith : 0 < 1 - γ)).mp h1]
  rw [Metric.tendsto_atTop] at htend_good htend_bad
  obtain ⟨K1, hK1⟩ := htend_good gap1 hgap1_pos
  obtain ⟨K2, hK2⟩ := htend_bad gap1 hgap1_pos
  let K_base : ℕ := max (max K1 K2) K3
  let C₀ : ℝ := (2 : ℝ) ^ K_base
  refine ⟨C₀, by positivity, fun A hinv hinj K => ?_⟩
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    by_cases hK_le : K ≤ K_base
    · calc (((Finset.range (2 ^ K)).filter (· ∈ A)).card : ℝ)
          ≤ (2 : ℝ) ^ K := by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range (2 ^ K))
        _ ≤ C₀ := pow_le_pow_right₀ (by norm_num) hK_le
        _ ≤ C₀ * (2 : ℝ) ^ (β * (K : ℝ)) := le_mul_of_one_le_right (by positivity)
            (Real.one_le_rpow (by norm_num) (by positivity))
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, K = k + 1 := ⟨K - 1, by omega⟩
      have hk_ge : K_base ≤ k := by omega
      let P_k := (Finset.range (2 ^ k)).filter (· ∈ A)
      let O_bad := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun x => x ∈ A ∧ p * (k : ℝ) ≤ (onesCountC c k x : ℝ))
      let O_good := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun x => x ∈ A ∧ (onesCountC c k x : ℝ) < p * (k : ℝ))
      have hcard_split : ((Finset.range (2 ^ (k + 1))).filter (· ∈ A)).card ≤
          P_k.card + O_bad.card + O_good.card := by
        have hsub : (Finset.range (2 ^ (k + 1))).filter (· ∈ A) ⊆ P_k ∪ (O_bad ∪ O_good) := fun x hx => by
          have ⟨hxl, hxA⟩ := Finset.mem_filter.mp hx
          have hxr := Finset.mem_range.mp hxl
          rcases lt_or_ge x (2 ^ k) with h1 | h1
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, hxA⟩)
          · by_cases ho : p * (k : ℝ) ≤ (onesCountC c k x : ℝ)
            · exact Finset.mem_union_right _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, hxr⟩, hxA, ho⟩))
            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, hxr⟩, hxA, lt_of_not_ge ho⟩))
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le P_k (O_bad ∪ O_good)
        have h3 := Finset.card_union_le O_bad O_good
        omega
      let m_sub : ℕ := Nat.floor (γ * (k : ℝ)) + pad_c
      have hm_lt : m_sub < k + 1 := by
        have hk3 := hK3 k ((le_max_right _ _).trans hk_ge)
        have hfl : (Nat.floor (γ * (k : ℝ)) : ℝ) ≤ γ * (k : ℝ) := Nat.floor_le (by positivity)
        have hmR : (m_sub : ℝ) < (k : ℝ) := by dsimp [m_sub]; push_cast; linarith
        exact_mod_cast lt_trans hmR (by exact_mod_cast Nat.lt_succ_self k : (k : ℝ) < ((k + 1 : ℕ) : ℝ))
      obtain ⟨hinv_k, hinj_k⟩ := inj_collatzShortcutC_iter c A hinv hinj k
      have hmaps_good : Set.MapsTo (Nat.iterate (collatzShortcutC c) k) (O_good : Set ℕ)
          (((Finset.range (2 ^ m_sub)).filter (· ∈ A)) : Set ℕ) := fun x hx => by
        have hxm := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        have hx_ico := Finset.mem_Ico.mp hxm.1
        have hiter_lt := iterCollatzShortcutC_lt_of_lt hc_odd hx_ico.2
        have h3_lt_2 : (3 : ℝ) ^ (onesCountC c k x : ℝ) < (2 : ℝ) ^ (γ * (k : ℝ)) := by
          have h3p := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) hxm.2.2
          have hbe : (3 : ℝ) ^ (p * (k : ℝ)) = (2 : ℝ) ^ (γ * (k : ℝ)) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
              Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            congr 1; dsimp [γ]; field_simp [hl2.ne']
          exact h3p.trans_eq hbe
        have hpad_lt : (c + 2 : ℝ) * (2 : ℝ) ^ (γ * (k : ℝ)) < (2 : ℝ) ^ (m_sub : ℝ) := by
          have hlt_fl : γ * (k : ℝ) + ((pad_c - 1 : ℕ) : ℝ) < (m_sub : ℝ) := by
            have hpe : (pad_c : ℝ) = ((pad_c - 1 : ℕ) : ℝ) + 1 := by
              exact_mod_cast (by omega : pad_c = (pad_c - 1) + 1)
            dsimp [m_sub]; push_cast; linarith [Nat.lt_floor_add_one (γ * (k : ℝ))]
          have h2p := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt_fl
          rw [Real.rpow_add (by norm_num), Real.rpow_natCast] at h2p
          nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (γ * (k : ℝ))]
        have hlt_2m : Nat.iterate (collatzShortcutC c) k x < 2 ^ m_sub := by
          have h1 : ((Nat.iterate (collatzShortcutC c) k x : ℕ) : ℝ) < (c + 2 : ℝ) * (3 : ℝ) ^ (onesCountC c k x : ℝ) := by
            have := (by exact_mod_cast hiter_lt : ((Nat.iterate (collatzShortcutC c) k x : ℕ) : ℝ) <
              ((c + 2) * 3 ^ onesCountC c k x : ℝ))
            simpa [Real.rpow_natCast] using this
          have h2R : ((Nat.iterate (collatzShortcutC c) k x : ℕ) : ℝ) < (2 : ℝ) ^ m_sub := by
            rw [← Real.rpow_natCast (2 : ℝ) m_sub]; nlinarith
          exact_mod_cast h2R
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_2m, hinv_k x hxm.2.1⟩)
      have hGood_le : (O_good.card : ℝ) ≤ C₀ * (2 : ℝ) ^ (β * (m_sub : ℝ)) := by
        have hc : (O_good.card : ℝ) ≤ (((Finset.range (2 ^ m_sub)).filter (· ∈ A)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card_of_injOn (Nat.iterate (collatzShortcutC c) k) hmaps_good
            fun x hx y hy heq => hinj_k (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.1
              (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.1 heq
        exact hc.trans (ih m_sub hm_lt)
      have hP_le : (P_k.card : ℝ) ≤ C₀ * (2 : ℝ) ^ (β * (k : ℝ)) := ih k (by omega)
      have hBad_le : (O_bad.card : ℝ) ≤ (2 : ℝ) ^ (binaryEntropyC p * (k : ℝ)) :=
        prefix_shell_bad_card_le_odd_c hc_odd k hp_half hp_lt1 A
      have hC0_ge1 : (1 : ℝ) ≤ C₀ := one_le_pow₀ (by norm_num)
      have hinv2 : (0 : ℝ) < (2 : ℝ) ^ (β * ((k + 1 : ℕ) : ℝ)) := by positivity
      have hterm1 : (2 : ℝ) ^ (β * (k : ℝ)) / (2 : ℝ) ^ (β * ((k + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-β) := by
        rw [← Real.rpow_sub (by norm_num), Nat.cast_add, Nat.cast_one]; congr 1; ring
      have hterm2 : (2 : ℝ) ^ (β * (m_sub : ℝ)) / (2 : ℝ) ^ (β * ((k + 1 : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (β * ((pad_c : ℝ) - (1 - γ) * (k : ℝ))) := by
        have hm_le : (m_sub : ℝ) ≤ γ * (k : ℝ) + (pad_c : ℝ) := by
          dsimp [m_sub]; push_cast; linarith [Nat.floor_le (mul_nonneg hγ_nn (Nat.cast_nonneg k))]
        rw [← Real.rpow_sub (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by
            have hfl : (Nat.floor (γ * (k : ℝ)) : ℝ) ≤ γ * (k : ℝ) := Nat.floor_le (mul_nonneg hγ_nn (Nat.cast_nonneg k))
            push_cast; nlinarith [hβ_pos])
      have hterm3 : (2 : ℝ) ^ (binaryEntropyC p * (k : ℝ)) / (2 : ℝ) ^ (β * ((k + 1 : ℕ) : ℝ)) =
          (2 : ℝ) ^ ((binaryEntropyC p - β) * (k : ℝ) - β) := by
        rw [← Real.rpow_sub (by norm_num), Nat.cast_add, Nat.cast_one]; congr 1; ring
      have hg_gap : (2 : ℝ) ^ (β * ((pad_c : ℝ) - (1 - γ) * (k : ℝ))) < gap1 := by
        have hd := hK1 k ((le_max_left _ _).trans ((le_max_left _ _).trans hk_ge))
        rwa [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)] at hd
      have hb_gap : (2 : ℝ) ^ ((binaryEntropyC p - β) * (k : ℝ) - β) < gap1 := by
        have hd := hK2 k ((le_max_right _ _).trans ((le_max_left _ _).trans hk_ge))
        rwa [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)] at hd
      have hsum_coeff : (2 : ℝ) ^ (-β) + (2 : ℝ) ^ (β * ((pad_c : ℝ) - (1 - γ) * (k : ℝ))) +
          (2 : ℝ) ^ ((binaryEntropyC p - β) * (k : ℝ) - β) ≤ 1 := by
        have hlt1 : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
        dsimp [gap1] at *; linarith
      calc (((Finset.range (2 ^ (k + 1))).filter (· ∈ A)).card : ℝ)
          ≤ (P_k.card : ℝ) + (O_bad.card : ℝ) + (O_good.card : ℝ) := by exact_mod_cast hcard_split
        _ ≤ C₀ * (2 : ℝ) ^ (β * (k : ℝ)) + (2 : ℝ) ^ (binaryEntropyC p * (k : ℝ)) +
            C₀ * (2 : ℝ) ^ (β * (m_sub : ℝ)) := by linarith
        _ ≤ C₀ * ((2 : ℝ) ^ (β * (k : ℝ)) + (2 : ℝ) ^ (binaryEntropyC p * (k : ℝ)) +
            (2 : ℝ) ^ (β * (m_sub : ℝ))) := by
              nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (binaryEntropyC p * (k : ℝ))]
        _ = C₀ * (2 : ℝ) ^ (β * ((k + 1 : ℕ) : ℝ)) *
            ((2 : ℝ) ^ (β * (k : ℝ)) / (2 : ℝ) ^ (β * ((k + 1 : ℕ) : ℝ)) +
             (2 : ℝ) ^ (β * (m_sub : ℝ)) / (2 : ℝ) ^ (β * ((k + 1 : ℕ) : ℝ)) +
             (2 : ℝ) ^ (binaryEntropyC p * (k : ℝ)) / (2 : ℝ) ^ (β * ((k + 1 : ℕ) : ℝ))) := by
              field_simp [hinv2.ne']; ring
        _ ≤ C₀ * (2 : ℝ) ^ (β * ((k + 1 : ℕ) : ℝ)) * 1 := by
              gcongr; linarith [hterm1, hterm2, hterm3, hsum_coeff]
        _ = C₀ * (2 : ℝ) ^ (β * ((k + 1 : ℕ) : ℝ)) := mul_one _

private lemma rpow_sub_norm_eq_c (C₀ β σ : ℝ) (K : ℕ) :
    C₀ * (2 : ℝ) ^ (β * ((K + 1 : ℕ) : ℝ)) / ((2 : ℝ) ^ K) ^ σ =
      C₀ * (2 : ℝ) ^ β * ((2 : ℝ) ^ (β - σ)) ^ K := by
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul h2_pos.le,
    ← Real.rpow_natCast ((2 : ℝ) ^ (β - σ)) K, ← Real.rpow_mul h2_pos.le,
    div_eq_mul_inv, mul_assoc C₀, ← Real.rpow_neg h2_pos.le, ← Real.rpow_add h2_pos]
  rw [show β * ((K + 1 : ℕ) : ℝ) + -((K : ℝ) * σ) = β + (β - σ) * (K : ℝ) by
    rw [Nat.cast_add, Nat.cast_one]; ring, Real.rpow_add h2_pos]
  ring

/-- **Uniform Odd-`c` Finite-Set Power Sum Bound (`0` Axioms).** -/
theorem forward_invariant_inj_finset_rpow_sum_le_odd_c {c : ℕ} (hc_odd : c % 2 = 1) {σ : ℝ}
    (hσ : binaryEntropyC (Real.log 2 / Real.log 3) < σ) :
    ∃ C_σ : ℝ, 0 < C_σ ∧
      ∀ (A : Set ℕ), (∀ x ∈ A, 1 ≤ x) →
        (∀ x ∈ A, collatzShortcutC c x ∈ A) → Set.InjOn (collatzShortcutC c) A →
        ∀ (S : Finset ℕ), (∀ x ∈ S, x ∈ A) →
          ∑ x ∈ S, (1 : ℝ) / (x : ℝ) ^ σ ≤ C_σ := by
  let β : ℝ := (binaryEntropyC (Real.log 2 / Real.log 3) + σ) / 2
  obtain ⟨C₀, hC0_pos, hpref⟩ := forward_invariant_inj_prefix_card_bound_odd_c hc_odd (β := β) (by dsimp [β]; linarith)
  let q : ℝ := (2 : ℝ) ^ (β - σ)
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by dsimp [β]; linarith)
  let C_σ : ℝ := C₀ * (2 : ℝ) ^ β / (1 - q)
  have hσ_pos : 0 < σ := by
    have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hl3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    linarith [binaryEntropyC_pos_of_mem (div_pos hl2 hl3)
      ((div_lt_one hl3).mpr (Real.log_lt_log (by norm_num) (by norm_num)))]
  refine ⟨C_σ, div_pos (mul_pos hC0_pos (by positivity)) (by linarith), fun A hA1 hinv hinj S hSA => ?_⟩
  let Kmax := Nat.log 2 (S.sup id) + 1
  let S_sh : ℕ → Finset ℕ := fun K => S.filter (fun x => 2 ^ K ≤ x ∧ x < 2 ^ (K + 1))
  have hcov : S = (Finset.range Kmax).biUnion S_sh := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, S_sh]
    refine ⟨fun hx => ⟨Nat.log 2 x,
      Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (Finset.le_sup (f := id) hx)),
      hx, Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp (hA1 x (hSA x hx))),
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) _⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range Kmax : Set ℕ) S_sh := by
    intro K₁ _ K₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : K₁ + 1 ≤ K₂); omega
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : K₂ + 1 ≤ K₁); omega
  have hsh_le : ∀ K : ℕ, ∑ x ∈ S_sh K, (1 : ℝ) / (x : ℝ) ^ σ ≤ C₀ * (2 : ℝ) ^ β * q ^ K := fun K => by
    have hsub : S_sh K ⊆ (Finset.range (2 ^ (K + 1))).filter (· ∈ A) := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hx).2.2,
        hSA x (Finset.mem_filter.mp hx).1⟩
    have hcard_R : ((S_sh K).card : ℝ) ≤ C₀ * (2 : ℝ) ^ (β * ((K + 1 : ℕ) : ℝ)) :=
      (by exact_mod_cast Finset.card_le_card hsub : ((S_sh K).card : ℝ) ≤ _).trans
        (hpref A hinv hinj (K + 1))
    have hterm : ∑ x ∈ S_sh K, (1 : ℝ) / (x : ℝ) ^ σ ≤ ((S_sh K).card : ℝ) / ((2 : ℝ) ^ K) ^ σ := by
      calc _ ≤ ∑ _x ∈ S_sh K, (1 : ℝ) / ((2 : ℝ) ^ K) ^ σ := Finset.sum_le_sum fun x hx =>
              one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
                (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (Finset.mem_filter.mp hx).2.1) hσ_pos.le)
        _ = ((S_sh K).card : ℝ) / ((2 : ℝ) ^ K) ^ σ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    exact hterm.trans ((div_le_div_of_nonneg_right hcard_R (by positivity)).trans_eq
      (rpow_sub_norm_eq_c C₀ β σ K))
  have hgeom : ∑ K ∈ Finset.range Kmax, q ^ K ≤ (1 - q)⁻¹ := by
    rw [geom_sum_eq hq_lt1.ne,
      show (q ^ Kmax - 1) / (q - 1) = (1 - q ^ Kmax) / (1 - q) by
        field_simp [sub_ne_zero.mpr hq_lt1.ne]; ring, sub_div, inv_eq_one_div]
    linarith [div_nonneg (pow_nonneg hq_nn Kmax) (by linarith : 0 ≤ 1 - q)]
  calc ∑ x ∈ S, (1 : ℝ) / (x : ℝ) ^ σ
      = ∑ K ∈ Finset.range Kmax, ∑ x ∈ S_sh K, (1 : ℝ) / (x : ℝ) ^ σ := by
          conv_lhs => rw [hcov]
          exact Finset.sum_biUnion hdisj
    _ ≤ ∑ K ∈ Finset.range Kmax, C₀ * (2 : ℝ) ^ β * q ^ K := Finset.sum_le_sum fun K _ => hsh_le K
    _ = C₀ * (2 : ℝ) ^ β * ∑ K ∈ Finset.range Kmax, q ^ K := by rw [← Finset.mul_sum]
    _ ≤ C₀ * (2 : ℝ) ^ β * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = C_σ := by dsimp [C_σ]; rw [div_eq_mul_inv]

/-- **Uniform Odd-`c` Power Summability for Forward-Invariant `collatzShortcutC c`-Injective Sequences.** -/
theorem forward_invariant_inj_rpow_summable_odd_c {c : ℕ} (hc_odd : c % 2 = 1) {σ : ℝ}
    (hσ : binaryEntropyC (Real.log 2 / Real.log 3) < σ) :
    ∃ C_σ : ℝ, 0 < C_σ ∧
      ∀ (A : Set ℕ), (∀ x ∈ A, 1 ≤ x) →
        (∀ x ∈ A, collatzShortcutC c x ∈ A) → Set.InjOn (collatzShortcutC c) A →
        ∀ (y : ℕ → ℕ), (∀ n, y n ∈ A) → Function.Injective y →
          Summable (fun n : ℕ => (1 : ℝ) / (y n : ℝ) ^ σ) ∧
          ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / (y n : ℝ) ^ σ ≤ C_σ := by
  obtain ⟨C_σ, hCσ_pos, hfin⟩ := forward_invariant_inj_finset_rpow_sum_le_odd_c hc_odd hσ
  refine ⟨C_σ, hCσ_pos, fun A hA1 hinv hinj y hyA hy_inj => ?_⟩
  have hrange_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / (y n : ℝ) ^ σ ≤ C_σ := fun N => by
    have heq : ∑ n ∈ Finset.range N, (1 : ℝ) / (y n : ℝ) ^ σ =
        ∑ x ∈ (Finset.range N).image y, (1 : ℝ) / (x : ℝ) ^ σ :=
      (Finset.sum_image (f := fun x : ℕ => (1 : ℝ) / (x : ℝ) ^ σ) fun _ _ _ _ heq => hy_inj heq).symm
    rw [heq]; exact hfin A hA1 hinv hinj _ fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩; exact hyA n
  exact ⟨summable_of_sum_range_le (fun _ => by positivity) hrange_le, hrange_le⟩

end PostTaoBridge.OddCSubUnitEntropyBootstrapBase

/- APAF Bioinformatics | OddCSubUnitEntropyBootstrapBase.lean | Approved | 2026-12-24 -/
