/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import CollatzAnalytic.BoundedAndLinearZeroZeroDecayCore
import CollatzAnalytic.K00CyclicShiftAndBinomLowerBase

/-!
# Sharp `k_00` Phase Threshold `ρ*`, Generating-Function Upper Bound, & Lipschitz Base (`#620` Base)

Modular helper base for `SharpK00PhaseTransitionCore.lean`:
1. `alphaBallot` (`log 2 / log 3`) and 8-digit rational bracket via `2 log 2 - log 3 = log (4 / 3)`
   and `Real.exp_bound`.
2. Closed-form `rhoCritK00`, square-root-free quadratic equivalence `rho_lt_rhoCritK00_iff`, and
   exact rational bracket `95642 / 1000000 < rhoCritK00 < 95643 / 1000000`.
3. Affine generating-function upper bound `k00Slice_card_le_exp_gfVal`, `u log u` Mean-Value
   Lipschitz bound `sliceRate_lipschitz_box`, `sliceRate_bounds_in_simplex`, and
   `ballotMinM_real_approx`.

Honest scope: helper base for `#620`; does **not** close the Collatz conjecture.
-/

namespace CollatzAnalytic.SharpK00PhaseTransitionBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase
open CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase
open CollatzAnalytic.K00CyclicShiftAndBinomLowerBase

/-! ## 1. `alphaBallot`, `rhoCritK00`, & Exact Decimal Brackets -/

/-- Critical ballot slope `α₀ = log 2 / log 3`. -/
def alphaBallot : ℝ := Real.log 2 / Real.log 3

/-- Exact closed-form critical `00`-pair density `ρ* ≈ 0.0956425305`. -/
def rhoCritK00 : ℝ :=
  (Real.sqrt (alphaBallot * (1 - alphaBallot)) - (2 * alphaBallot - 1)) /
    (1 + Real.sqrt (alphaBallot / (1 - alphaBallot)))

private lemma log_four_thirds_bracket :
    (287682071 : ℝ) / 10 ^ 9 < Real.log (4 / 3 : ℝ) ∧
    Real.log (4 / 3 : ℝ) < (287682074 : ℝ) / 10 ^ 9 := by
  have hsum_eval : ∀ x : ℝ,
      ∑ m ∈ Finset.range 9, x ^ m / (m.factorial : ℝ) =
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
        x ^ 6 / 720 + x ^ 7 / 5040 + x ^ 8 / 40320 := fun x => by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  constructor
  · set u : ℝ := (287682071 : ℝ) / 10 ^ 9
    have hb := Real.exp_bound (x := u) (n := 9) (by dsimp only [u]; rw [abs_of_pos (by norm_num)]; norm_num) (by decide)
    have hhi := (abs_le.mp hb).2
    rw [hsum_eval u, abs_of_pos (by dsimp only [u]; norm_num)] at hhi
    have hnum : (∑ m ∈ Finset.range 9, u ^ m / (m.factorial : ℝ)) +
        u ^ 9 * (((9 : ℕ).succ : ℝ) / (((9 : ℕ).factorial : ℝ) * (9 : ℕ))) < (4 / 3 : ℝ) := by
      rw [hsum_eval u]; dsimp only [u]; norm_num [Nat.factorial]
    have hlt : Real.exp u < (4 / 3 : ℝ) := by linarith [hhi, hnum]
    calc u = Real.log (Real.exp u) := (Real.log_exp u).symm
      _ < Real.log (4 / 3 : ℝ) := Real.log_lt_log (Real.exp_pos u) hlt
  · set v : ℝ := (287682074 : ℝ) / 10 ^ 9
    have hb := Real.exp_bound (x := v) (n := 9) (by dsimp only [v]; rw [abs_of_pos (by norm_num)]; norm_num) (by decide)
    have hlo := (abs_le.mp hb).1
    rw [hsum_eval v, abs_of_pos (by dsimp only [v]; norm_num)] at hlo
    have hnum : (4 / 3 : ℝ) < (∑ m ∈ Finset.range 9, v ^ m / (m.factorial : ℝ)) -
        v ^ 9 * (((9 : ℕ).succ : ℝ) / (((9 : ℕ).factorial : ℝ) * (9 : ℕ))) := by
      rw [hsum_eval v]; dsimp only [v]; norm_num [Nat.factorial]
    have hlt : (4 / 3 : ℝ) < Real.exp v := by linarith [hlo, hnum]
    calc Real.log (4 / 3 : ℝ) < Real.log (Real.exp v) := Real.log_lt_log (by norm_num) hlt
      _ = v := Real.log_exp v

lemma alphaBallot_bracket :
    (63092974 / 10 ^ 8 : ℝ) < alphaBallot ∧ alphaBallot < (63092976 / 10 ^ 8 : ℝ) := by
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have ⟨hl43_lo, hl43_hi⟩ := log_four_thirds_bracket
  have hrel : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl3_lo : (10986122866 : ℝ) / 10 ^ 10 < Real.log 3 := by linarith
  have hl3_hi : Real.log 3 < (10986122906 : ℝ) / 10 ^ 10 := by linarith
  have hlog3 : 0 < Real.log 3 := by linarith
  unfold alphaBallot
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hlog3]; nlinarith
  · rw [div_lt_div_iff₀ hlog3 (by norm_num)]; nlinarith

lemma alphaBallot_pos : 0 < alphaBallot :=
  lt_trans (by norm_num) alphaBallot_bracket.1

lemma alphaBallot_lt_one : alphaBallot < 1 :=
  lt_trans alphaBallot_bracket.2 (by norm_num)

lemma alphaBallot_gt_half : (1 / 2 : ℝ) < alphaBallot :=
  lt_trans (by norm_num) alphaBallot_bracket.1

private lemma sqrt_alpha_ratio_mul (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    Real.sqrt (a / (1 - a)) * (1 - a) = Real.sqrt (a * (1 - a)) := by
  have h1a : 0 < 1 - a := by linarith
  calc Real.sqrt (a / (1 - a)) * (1 - a)
      = Real.sqrt (a / (1 - a)) * Real.sqrt ((1 - a) ^ 2) := by rw [Real.sqrt_sq h1a.le]
    _ = Real.sqrt (a / (1 - a) * (1 - a) ^ 2) := (Real.sqrt_mul (by positivity) _).symm
    _ = Real.sqrt (a * (1 - a)) := by congr 1; field_simp [h1a.ne']

/-- Exact square-root-free quadratic characterisation of `r < rhoCritK00` on `[0, 1 - α₀)`. -/
theorem rho_lt_rhoCritK00_iff {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1 - alphaBallot) :
    r < rhoCritK00 ↔
      (1 - alphaBallot) * (2 * alphaBallot - 1 + r) ^ 2 <
        alphaBallot * (1 - alphaBallot - r) ^ 2 := by
  set a := alphaBallot
  have ha0 : 0 < a := alphaBallot_pos
  have ha1 : a < 1 := alphaBallot_lt_one
  have ha_half : 1 / 2 < a := alphaBallot_gt_half
  have h1a : 0 < 1 - a := by linarith
  set s := Real.sqrt (a / (1 - a))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos ha0 h1a)
  have hden : 0 < 1 + s := by linarith
  have hmul_s : s * (1 - a) = Real.sqrt (a * (1 - a)) := sqrt_alpha_ratio_mul a ha0 ha1
  have hlin : r < rhoCritK00 ↔ 2 * a - 1 + r < s * (1 - a - r) := by
    unfold rhoCritK00
    change r < (Real.sqrt (a * (1 - a)) - (2 * a - 1)) / (1 + s) ↔ _
    rw [lt_div_iff₀ hden, ← hmul_s]
    constructor <;> intro h <;> linarith
  have hsq_eq : (s * (1 - a - r)) ^ 2 = (a / (1 - a)) * (1 - a - r) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_pos ha0 h1a).le]
  have hlhs_pos : 0 < 2 * a - 1 + r := by linarith
  have hrhs_pos : 0 < s * (1 - a - r) := mul_pos hs_pos (by linarith)
  rw [hlin]
  constructor
  · intro h
    have hsq := pow_lt_pow_left₀ h hlhs_pos.le (by decide : 2 ≠ 0)
    rw [hsq_eq] at hsq
    have hm := mul_lt_mul_of_pos_left hsq h1a
    have hrw : (1 - a) * (a / (1 - a) * (1 - a - r) ^ 2) = a * (1 - a - r) ^ 2 := by
      field_simp [h1a.ne']
    linarith
  · intro h
    have hsq : (2 * a - 1 + r) ^ 2 < (s * (1 - a - r)) ^ 2 := by
      rw [hsq_eq]
      have : (1 - a) * (2 * a - 1 + r) ^ 2 < a * (1 - a - r) ^ 2 := h
      rw [show a / (1 - a) * (1 - a - r) ^ 2 = a * (1 - a - r) ^ 2 / (1 - a) by ring,
        lt_div_iff₀' h1a]
      exact this
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ hrhs_pos.le hge 2
    linarith

lemma rhoCritK00_le_iff {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1 - alphaBallot) :
    rhoCritK00 ≤ r ↔
      alphaBallot * (1 - alphaBallot - r) ^ 2 ≤
        (1 - alphaBallot) * (2 * alphaBallot - 1 + r) ^ 2 := by
  have := rho_lt_rhoCritK00_iff hr0 hr1
  exact ⟨fun h => not_lt.mp (mt this.mpr (not_lt.mpr h)),
    fun h => not_lt.mp (mt this.mp (not_lt.mpr h))⟩

lemma rhoCritK00_decimal_bracket :
    (95642 / 1000000 : ℝ) < rhoCritK00 ∧ rhoCritK00 < (95643 / 1000000 : ℝ) := by
  have ⟨hlo, hhi⟩ := alphaBallot_bracket
  set a := alphaBallot
  have hdec : ∀ x y r : ℝ, 0.63 ≤ x → x ≤ y → y ≤ 0.632 → 0.095 ≤ r → r ≤ 0.096 →
      y * (1 - y - r) ^ 2 - (1 - y) * (2 * y - 1 + r) ^ 2 ≤
        x * (1 - x - r) ^ 2 - (1 - x) * (2 * x - 1 + r) ^ 2 := by
    intro x y r hx hxy hy hr0 hr1
    have hfac :
        (x * (1 - x - r) ^ 2 - (1 - x) * (2 * x - 1 + r) ^ 2) -
        (y * (1 - y - r) ^ 2 - (1 - y) * (2 * y - 1 + r) ^ 2) =
        (y - x) * (-2 * r ^ 2 - 6 * r * x - 6 * r * y + 8 * r - 5 * x ^ 2 - 5 * x * y +
          10 * x - 5 * y ^ 2 + 10 * y - 6) := by ring
    nlinarith [show 0 ≤ y - x by linarith,
      show 0 ≤ -2 * r ^ 2 - 6 * r * x - 6 * r * y + 8 * r - 5 * x ^ 2 - 5 * x * y +
        10 * x - 5 * y ^ 2 + 10 * y - 6 by nlinarith]
  have hq_lo_pos : (0 : ℝ) < (63092976 / 10 ^ 8 : ℝ) * (1 - 63092976 / 10 ^ 8 - 95642 / 1000000) ^ 2 -
      (1 - 63092976 / 10 ^ 8) * (2 * (63092976 / 10 ^ 8) - 1 + 95642 / 1000000) ^ 2 := by norm_num
  have hq_hi_neg : (63092974 / 10 ^ 8 : ℝ) * (1 - 63092974 / 10 ^ 8 - 95643 / 1000000) ^ 2 -
      (1 - 63092974 / 10 ^ 8) * (2 * (63092974 / 10 ^ 8) - 1 + 95643 / 1000000) ^ 2 < 0 := by norm_num
  constructor
  · rw [rho_lt_rhoCritK00_iff (by norm_num) (by linarith)]
    have hm := hdec a (63092976 / 10 ^ 8) (95642 / 1000000) (by linarith) hhi.le (by norm_num) (by norm_num) (by norm_num)
    linarith
  · have hr1 : (95643 / 1000000 : ℝ) < 1 - a := by linarith
    have hm := hdec (63092974 / 10 ^ 8) a (95643 / 1000000) (by norm_num) hlo.le (by linarith) (by norm_num) (by norm_num)
    have hlt_neg : a * (1 - a - 95643 / 1000000) ^ 2 <
        (1 - a) * (2 * a - 1 + 95643 / 1000000) ^ 2 := by linarith
    have hle := (rhoCritK00_le_iff (r := 95643 / 1000000) (by norm_num) hr1).mpr hlt_neg.le
    refine lt_of_le_of_ne hle fun heq => ?_
    have hlin_zero : Real.sqrt (a / (1 - a)) * (1 - a - 95643 / 1000000) = 2 * a - 1 + 95643 / 1000000 := by
      have h1a : 0 < 1 - a := by linarith
      have hs_pos : 0 < Real.sqrt (a / (1 - a)) := Real.sqrt_pos.mpr (div_pos alphaBallot_pos h1a)
      have hms := sqrt_alpha_ratio_mul a alphaBallot_pos alphaBallot_lt_one
      unfold rhoCritK00 at heq
      change (Real.sqrt (a * (1 - a)) - (2 * a - 1)) / (1 + Real.sqrt (a / (1 - a))) = _ at heq
      rw [div_eq_iff (by linarith), ← hms] at heq; linarith
    have hsq_eq : a * (1 - a - 95643 / 1000000) ^ 2 =
        (1 - a) * (2 * a - 1 + 95643 / 1000000) ^ 2 := by
      have h1a : 0 < 1 - a := by linarith
      have hs := congrArg (fun t : ℝ => t ^ 2) hlin_zero
      rw [mul_pow, Real.sq_sqrt (div_pos alphaBallot_pos h1a).le] at hs
      have hm2 := congrArg (fun t : ℝ => (1 - a) * t) hs
      field_simp [h1a.ne'] at hm2; linarith
    linarith

lemma rhoCritK00_lt_sq_one_sub : rhoCritK00 < (1 - alphaBallot) ^ 2 := by
  have h1 := rhoCritK00_decimal_bracket.2
  have h2 := alphaBallot_bracket.2
  nlinarith

/-! ## 2. Generating-Function Upper Bound, Lipschitz Bound, & Ballot Approximation -/

def gfVal (m r x y : ℝ) : ℝ :=
  m * Real.log (1 + x) + (1 - m) * Real.log (1 + y) - (1 - m - r) * Real.log x - r * Real.log y

lemma gfVal_affine_diff (m r m₀ r₀ x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    gfVal m r x y =
      gfVal m₀ r₀ x y +
        (m - m₀) * Real.log (x * (1 + x) / (1 + y)) +
        (r - r₀) * Real.log (x / y) := by
  unfold gfVal
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul hx.ne' (by positivity),
    Real.log_div hx.ne' hy.ne']
  ring

lemma k00Slice_card_le_exp_gfVal {L m k : ℕ} (hL : 1 ≤ L) (hm : m < L)
    (hk : k ≤ L - m - 1) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ((k00Slice L m k).card : ℝ) ≤
      ((1 + x) / (1 + y)) * Real.exp ((L : ℝ) * gfVal ((m : ℝ) / (L : ℝ)) ((k : ℝ) / (L : ℝ)) x y) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  refine (k00_slice_card_le_two_var_rat hm hk hx hy).trans (le_of_eq ?_)
  have he : ∀ (a : ℝ) (n : ℕ), 0 < a → a ^ n = Real.exp ((n : ℝ) * Real.log a) := fun a n ha => by
    rw [mul_comm, Real.exp_mul, Real.exp_log ha, Real.rpow_natCast]
  have hL_mul : (L : ℝ) * gfVal ((m : ℝ) / (L : ℝ)) ((k : ℝ) / (L : ℝ)) x y =
      (m : ℝ) * Real.log (1 + x) + ((L - m : ℕ) : ℝ) * Real.log (1 + y) -
        ((L - m - k : ℕ) : ℝ) * Real.log x - (k : ℝ) * Real.log y := by
    unfold gfVal
    rw [Nat.cast_sub (by omega : m ≤ L), Nat.cast_sub (by omega : k ≤ L - m),
      Nat.cast_sub (by omega : m ≤ L)]
    field_simp [hL_pos.ne']
  have h1x_pow : (1 + x) ^ (m + 1) = (1 + x) * (1 + x) ^ m := by rw [pow_succ']
  have h1y_pow : (1 + y) ^ (L - m) = (1 + y) * (1 + y) ^ (L - m - 1) := by
    conv_lhs => rw [show L - m = (L - m - 1) + 1 by omega, pow_succ']
  have hrat_eq : (1 + x) ^ (m + 1) * (1 + y) ^ (L - m - 1) / (x ^ (L - m - k) * y ^ k) =
      ((1 + x) / (1 + y)) * ((1 + x) ^ m * (1 + y) ^ (L - m) / (x ^ (L - m - k) * y ^ k)) := by
    rw [h1x_pow, h1y_pow]; field_simp [show (1 + y) ≠ 0 by linarith]
  rw [hrat_eq, hL_mul]
  congr 1
  rw [show (m : ℝ) * Real.log (1 + x) + ((L - m : ℕ) : ℝ) * Real.log (1 + y) -
        ((L - m - k : ℕ) : ℝ) * Real.log x - (k : ℝ) * Real.log y =
      ((m : ℝ) * Real.log (1 + x) + ((L - m : ℕ) : ℝ) * Real.log (1 + y)) -
        (((L - m - k : ℕ) : ℝ) * Real.log x + (k : ℝ) * Real.log y) by ring,
    Real.exp_sub, Real.exp_add, Real.exp_add,
    ← he (1 + x) m (by linarith), ← he (1 + y) (L - m) (by linarith),
    ← he x (L - m - k) hx, ← he y k hy]

lemma abs_mul_log_sub_le {δ u v : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hu0 : δ ≤ u) (hu1 : u ≤ 1) (hv0 : δ ≤ v) (hv1 : v ≤ 1) :
    |u * Real.log u - v * Real.log v| ≤ (|Real.log δ| + 1) * |u - v| := by
  have hgen : ∀ a b : ℝ, δ ≤ a → a ≤ b → b ≤ 1 →
      |b * Real.log b - a * Real.log a| ≤ (|Real.log δ| + 1) * (b - a) := by
    intro a b ha hab hb
    by_cases heq : a = b
    · subst heq; simp
    · have hlt : a < b := lt_of_le_of_ne hab heq
      have hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s : ℝ => s * Real.log s) (Real.log t + 1) t := by
        intro t ht
        have htp : 0 < t := lt_of_lt_of_le hδ0 (ha.trans ht.1)
        exact Real.hasDerivAt_mul_log htp.ne'
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => s * Real.log s)
        (fun t => Real.log t + 1) hlt
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
      have hc_lo : δ ≤ c := ha.trans hc.1.le
      have hc_hi : c ≤ 1 := hc.2.le.trans hb
      have hlog_le : Real.log δ ≤ Real.log c := Real.log_le_log hδ0 hc_lo
      have hlog_hi : Real.log c ≤ 0 := Real.log_nonpos (lt_of_lt_of_le hδ0 hc_lo).le hc_hi
      have hbound : |Real.log c + 1| ≤ |Real.log δ| + 1 := by
        have h1 : |Real.log c| ≤ |Real.log δ| := by
          rw [abs_of_nonpos hlog_hi, abs_of_nonpos (Real.log_nonpos hδ0.le hδ1)]; linarith
        exact (abs_add_le _ _).trans (by simpa using add_le_add_right h1 1)
      have hdiff : b * Real.log b - a * Real.log a = (Real.log c + 1) * (b - a) := by
        have hba : b - a ≠ 0 := by linarith
        field_simp [hba] at hslope; linarith
      rw [hdiff, abs_mul, abs_of_pos (by linarith : 0 < b - a)]
      exact mul_le_mul_of_nonneg_right hbound (by linarith)
  rcases le_total u v with h | h
  · rw [abs_sub_comm (u * Real.log u), abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hgen u v hu0 h hv1
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hgen v u hv0 h hu1

lemma sliceRate_lipschitz_box {δ m₁ r₁ m₂ r₂ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hm₁ : δ ≤ m₁ ∧ m₁ ≤ 1 - δ) (hr₁ : δ ≤ r₁ ∧ r₁ ≤ 1 - δ)
    (ha₁ : δ ≤ 1 - m₁ - r₁) (hb₁ : δ ≤ 2 * m₁ - 1 + r₁)
    (hm₂ : δ ≤ m₂ ∧ m₂ ≤ 1 - δ) (hr₂ : δ ≤ r₂ ∧ r₂ ≤ 1 - δ)
    (ha₂ : δ ≤ 1 - m₂ - r₂) (hb₂ : δ ≤ 2 * m₂ - 1 + r₂) :
    |sliceRate m₁ r₁ - sliceRate m₂ r₂| ≤
      12 * (|Real.log δ| + 1) * (|m₁ - m₂| + |r₁ - r₂|) := by
  set K := |Real.log δ| + 1
  have hK : 0 ≤ K := by positivity
  have t1 := abs_mul_log_sub_le hδ0 hδ1 hm₁.1 (by linarith) hm₂.1 (by linarith)
  have t2 := abs_mul_log_sub_le hδ0 hδ1 (by linarith : δ ≤ 1 - m₁) (by linarith) (by linarith : δ ≤ 1 - m₂) (by linarith)
  have t3 := abs_mul_log_sub_le hδ0 hδ1 ha₁ (by linarith) ha₂ (by linarith)
  have t4 := abs_mul_log_sub_le hδ0 hδ1 hb₁ (by linarith) hb₂ (by linarith)
  have t5 := abs_mul_log_sub_le hδ0 hδ1 hr₁.1 (by linarith) hr₂.1 (by linarith)
  have hs2 : |(1 - m₁) - (1 - m₂)| = |m₁ - m₂| := by rw [show (1 - m₁) - (1 - m₂) = -(m₁ - m₂) by ring, abs_neg]
  have hs3 : |(1 - m₁ - r₁) - (1 - m₂ - r₂)| ≤ |m₁ - m₂| + |r₁ - r₂| := by
    rw [show (1 - m₁ - r₁) - (1 - m₂ - r₂) = -((m₁ - m₂) + (r₁ - r₂)) by ring, abs_neg]
    exact abs_add_le _ _
  have hs4 : |(2 * m₁ - 1 + r₁) - (2 * m₂ - 1 + r₂)| ≤ 2 * |m₁ - m₂| + |r₁ - r₂| := by
    rw [show (2 * m₁ - 1 + r₁) - (2 * m₂ - 1 + r₂) = 2 * (m₁ - m₂) + (r₁ - r₂) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
  have htri : |sliceRate m₁ r₁ - sliceRate m₂ r₂| ≤
      |m₁ * Real.log m₁ - m₂ * Real.log m₂| +
      |(1 - m₁) * Real.log (1 - m₁) - (1 - m₂) * Real.log (1 - m₂)| +
      2 * |(1 - m₁ - r₁) * Real.log (1 - m₁ - r₁) - (1 - m₂ - r₂) * Real.log (1 - m₂ - r₂)| +
      |(2 * m₁ - 1 + r₁) * Real.log (2 * m₁ - 1 + r₁) - (2 * m₂ - 1 + r₂) * Real.log (2 * m₂ - 1 + r₂)| +
      |r₁ * Real.log r₁ - r₂ * Real.log r₂| := by
    unfold sliceRate
    have heq :
        (m₁ * Real.log m₁ + (1 - m₁) * Real.log (1 - m₁) - 2 * (1 - m₁ - r₁) * Real.log (1 - m₁ - r₁) -
            (2 * m₁ - 1 + r₁) * Real.log (2 * m₁ - 1 + r₁) - r₁ * Real.log r₁) -
        (m₂ * Real.log m₂ + (1 - m₂) * Real.log (1 - m₂) - 2 * (1 - m₂ - r₂) * Real.log (1 - m₂ - r₂) -
            (2 * m₂ - 1 + r₂) * Real.log (2 * m₂ - 1 + r₂) - r₂ * Real.log r₂) =
        (m₁ * Real.log m₁ - m₂ * Real.log m₂) +
        ((1 - m₁) * Real.log (1 - m₁) - (1 - m₂) * Real.log (1 - m₂)) +
        (-2 * ((1 - m₁ - r₁) * Real.log (1 - m₁ - r₁) - (1 - m₂ - r₂) * Real.log (1 - m₂ - r₂))) +
        (-((2 * m₁ - 1 + r₁) * Real.log (2 * m₁ - 1 + r₁) - (2 * m₂ - 1 + r₂) * Real.log (2 * m₂ - 1 + r₂))) +
        (-(r₁ * Real.log r₁ - r₂ * Real.log r₂)) := by ring
    rw [heq]
    have h1 := abs_add_le
      ((m₁ * Real.log m₁ - m₂ * Real.log m₂) + ((1 - m₁) * Real.log (1 - m₁) - (1 - m₂) * Real.log (1 - m₂)) +
        (-2 * ((1 - m₁ - r₁) * Real.log (1 - m₁ - r₁) - (1 - m₂ - r₂) * Real.log (1 - m₂ - r₂))) +
        (-((2 * m₁ - 1 + r₁) * Real.log (2 * m₁ - 1 + r₁) - (2 * m₂ - 1 + r₂) * Real.log (2 * m₂ - 1 + r₂))))
      (-(r₁ * Real.log r₁ - r₂ * Real.log r₂))
    have h2 := abs_add_le
      ((m₁ * Real.log m₁ - m₂ * Real.log m₂) + ((1 - m₁) * Real.log (1 - m₁) - (1 - m₂) * Real.log (1 - m₂)) +
        (-2 * ((1 - m₁ - r₁) * Real.log (1 - m₁ - r₁) - (1 - m₂ - r₂) * Real.log (1 - m₂ - r₂))))
      (-((2 * m₁ - 1 + r₁) * Real.log (2 * m₁ - 1 + r₁) - (2 * m₂ - 1 + r₂) * Real.log (2 * m₂ - 1 + r₂)))
    have h3 := abs_add_le
      ((m₁ * Real.log m₁ - m₂ * Real.log m₂) + ((1 - m₁) * Real.log (1 - m₁) - (1 - m₂) * Real.log (1 - m₂)))
      (-2 * ((1 - m₁ - r₁) * Real.log (1 - m₁ - r₁) - (1 - m₂ - r₂) * Real.log (1 - m₂ - r₂)))
    have h4 := abs_add_le
      (m₁ * Real.log m₁ - m₂ * Real.log m₂)
      ((1 - m₁) * Real.log (1 - m₁) - (1 - m₂) * Real.log (1 - m₂))
    have hneg2 : |-2 * ((1 - m₁ - r₁) * Real.log (1 - m₁ - r₁) - (1 - m₂ - r₂) * Real.log (1 - m₂ - r₂))| =
        2 * |(1 - m₁ - r₁) * Real.log (1 - m₁ - r₁) - (1 - m₂ - r₂) * Real.log (1 - m₂ - r₂)| := by
      rw [abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0)]; ring
    rw [abs_neg] at h1 h2
    rw [hneg2] at h3
    linarith
  rw [hs2] at t2
  nlinarith [t1, t2, t3, t4, t5, hs3, hs4, hK, abs_nonneg (m₁ - m₂), abs_nonneg (r₁ - r₂)]

lemma sliceRate_bounds_in_simplex {m r : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hr0 : 0 < r) (ha : 0 < 1 - m - r) (hb : 0 < 2 * m - 1 + r) :
    0 ≤ sliceRate m r ∧ sliceRate m r ≤ 2 := by
  have hbin : ∀ p : ℝ, 0 < p → p < 1 →
      0 ≤ -(p * Real.log p + (1 - p) * Real.log (1 - p)) ∧
      -(p * Real.log p + (1 - p) * Real.log (1 - p)) ≤ 1 := fun p hp0 hp1 => by
    constructor
    · have h1 := mul_nonpos_of_nonneg_of_nonpos hp0.le (Real.log_nonpos hp0.le hp1.le)
      have h2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - p by linarith)
        (Real.log_nonpos (show 0 ≤ 1 - p by linarith) (show 1 - p ≤ 1 by linarith))
      linarith
    · have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * p) by positivity)
      have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * (1 - p)) by positivity)
      have hm1' := mul_le_mul_of_nonneg_left h1 hp0.le
      have hm2' := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - p)
      have he1 : p * (1 / (2 * p) - 1) = 1 / 2 - p := by field_simp [hp0.ne']
      have he2 : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by
        field_simp [(show 1 - p ≠ 0 by linarith)]
      have hrw1 : Real.log (1 / (2 * p)) = -Real.log 2 - Real.log p := by
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hp0.ne']; ring
      have hrw2 : Real.log (1 / (2 * (1 - p))) = -Real.log 2 - Real.log (1 - p) := by
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (show 1 - p ≠ 0 by linarith)]; ring
      rw [hrw1, he1] at hm1'
      rw [hrw2, he2] at hm2'
      linarith [Real.log_two_lt_d9]
  set p₁ := (1 - m - r) / m
  set p₂ := r / (1 - m)
  have h1m : 0 < 1 - m := by linarith
  have hsum_eq : sliceRate m r =
      m * (-(p₁ * Real.log p₁ + (1 - p₁) * Real.log (1 - p₁))) +
      (1 - m) * (-(p₂ * Real.log p₂ + (1 - p₂) * Real.log (1 - p₂))) := by
    have h1p1 : 1 - p₁ = (2 * m - 1 + r) / m := by dsimp only [p₁]; field_simp [hm0.ne']; ring
    have h1p2 : 1 - p₂ = (1 - m - r) / (1 - m) := by dsimp only [p₂]; field_simp [h1m.ne']
    rw [h1p1, h1p2, show p₁ = (1 - m - r) / m from rfl, show p₂ = r / (1 - m) from rfl,
      Real.log_div ha.ne' hm0.ne', Real.log_div hb.ne' hm0.ne',
      Real.log_div hr0.ne' h1m.ne', Real.log_div ha.ne' h1m.ne']
    unfold sliceRate; field_simp [hm0.ne', h1m.ne']; ring
  have ⟨h1l, h1u⟩ := hbin p₁ (div_pos ha hm0) ((div_lt_one hm0).mpr (by linarith))
  have ⟨h2l, h2u⟩ := hbin p₂ (div_pos hr0 h1m) ((div_lt_one h1m).mpr (by linarith))
  rw [hsum_eq]; constructor <;> nlinarith

lemma ballotMinM_real_approx {L : ℕ} (_hL : 1 ≤ L) :
    alphaBallot * (L : ℝ) < (ballotMinM L : ℝ) ∧ (ballotMinM L : ℝ) ≤ alphaBallot * (L : ℝ) + 1 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hgt : (2 : ℝ) ^ L < (3 : ℝ) ^ ballotMinM L := by
    exact_mod_cast two_pow_lt_three_pow_ballotMinM L
  have hlo : alphaBallot * (L : ℝ) < (ballotMinM L : ℝ) := by
    have hl := Real.log_lt_log (by positivity) hgt
    rw [Real.log_pow, Real.log_pow] at hl
    unfold alphaBallot; rw [div_mul_eq_mul_div, div_lt_iff₀ hlog3]; linarith
  have hhi : (ballotMinM L : ℝ) ≤ alphaBallot * (L : ℝ) + 1 := by
    by_cases hm0 : ballotMinM L = 0
    · rw [hm0]; have := alphaBallot_pos; positivity
    · have hprev_not : 3 ^ (ballotMinM L - 1) ≤ 2 ^ L := by
        by_contra hlt; push Not at hlt
        have := ballotMinM_le_of_lt hlt; omega
      have hpr : (3 : ℝ) ^ (ballotMinM L - 1) ≤ (2 : ℝ) ^ L := by exact_mod_cast hprev_not
      have hl := Real.log_le_log (by positivity) hpr
      rw [Real.log_pow, Real.log_pow, Nat.cast_sub (by omega : 1 ≤ ballotMinM L), Nat.cast_one] at hl
      unfold alphaBallot; rw [div_mul_eq_mul_div]
      have : ((ballotMinM L : ℝ) - 1) ≤ (L : ℝ) * Real.log 2 / Real.log 3 :=
        (le_div_iff₀ hlog3).mpr (by linarith)
      have hcomm : Real.log 2 * (L : ℝ) / Real.log 3 = (L : ℝ) * Real.log 2 / Real.log 3 := by ring
      linarith
  exact ⟨hlo, hhi⟩

lemma card_k00Slice_le_one_of_ge {L m k : ℕ} (hm : L ≤ m) :
    (k00Slice L m k).card ≤ 1 := by
  by_cases hmeq : m = L
  · refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
    have hfull : ∀ w : Fin L → Bool, finOnes L w = L → ∀ i : Fin L, w i = true := fun w hw i => by
      by_contra hne; have hf : w i = false := Bool.eq_false_iff.mpr hne
      have hlt : finOnes L w < L := by
        change (Finset.filter (fun j => extWord L w j = true) (Finset.range L)).card < L
        have hlt_c : ((Finset.range L).filter (fun j => extWord L w j = true)).card < (Finset.range L).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
          intro heq
          have hmem : i.val ∈ (Finset.range L).filter (fun j => extWord L w j = true) := by
            rw [heq]; exact Finset.mem_range.mpr i.isLt
          have ht := (Finset.mem_filter.mp hmem).2
          simp [extWord, i.isLt, hf] at ht
        exact hlt_c.trans_eq (Finset.card_range L)
      omega
    funext i
    rw [hfull w₁ ((Finset.mem_filter.mp hw₁).2.1.trans hmeq) i,
        hfull w₂ ((Finset.mem_filter.mp hw₂).2.1.trans hmeq) i]
  · have : k00Slice L m k = ∅ := by
      ext w; simp only [k00Slice, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨hwm, _⟩
      have hle : finOnes L w ≤ L := by
        change (Finset.filter (fun j => extWord L w j = true) (Finset.range L)).card ≤ L
        exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range L)
      omega
    simp [this]

lemma k00BallotFinset_card_pos (L K : ℕ) : 0 < (k00BallotFinset L K).card := by
  refine Finset.card_pos.mpr ⟨fun _ => true,
    CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase.no00BallotFinset_subset_k00BallotFinset L K ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_⟩,
    fun _ _ h => by cases h⟩
  have ho : onesTotal (s.val + 1) (extWord L (fun _ => true)) = s.val + 1 := by
    have hg : ∀ j ≤ L, onesTotal j (extWord L (fun _ => true)) = j := fun j hj => by
      induction j with
      | zero => rfl
      | succ r ih =>
          rw [onesTotal_succ, ih (by omega),
            show extWord L (fun _ => true) r = true by simp [extWord, show r < L by omega]]
          simp
    exact hg (s.val + 1) (by omega)
  simp only [zero_add]; rw [ho]
  exact Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega : s.val + 1 ≠ 0)

end

end CollatzAnalytic.SharpK00PhaseTransitionBase

/- APAF Bioinformatics | SharpK00PhaseTransitionBase.lean | Approved | 2026-12-23 -/
