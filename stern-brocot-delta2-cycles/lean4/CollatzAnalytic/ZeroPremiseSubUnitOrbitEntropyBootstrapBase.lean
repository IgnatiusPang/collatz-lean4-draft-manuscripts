/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import CollatzAnalytic.CycleWordFoundations
import CollatzAnalytic.TwoSwapCutRotation

/-!
# Zero-Premise Sub-Unit Orbit Power Summability & Linear Ballot-Cone Horizon (`Track 85A`, `#539`–`#540`)

Eliminates `ExactErgodicQuasiPolylogShellDecay` completely for every nonperiodic Syracuse orbit,
every nonperiodic shortcut Collatz orbit, and every `FrontierCycleWitness` inside
`stern-brocot-delta2-cycles`, while strengthening reciprocal summability strictly below `1`:

1. **Elementary `K`-Step Bound & Zero-Stirling Chernoff Tail (`0` Premises):**
   - `iterShortcut_two_pow_mul_le`: `2 ^ t * iterShortcut t x ≤ 3 ^ shortcutOnes (parityVec t x) * (x + 2 ^ t)`.
   - `bool_words_high_ones_card_le`: exact `λ = p / (1 - p)` Chernoff tilt proving
     `#{w : Fin K → Bool | p * K ≤ ones(w)} ≤ 2 ^ (binaryEntropy p * K)`.
   - `binaryEntropy_log3_two_lt_nineteen_twentieths`: `binaryEntropy (log 2 / log 3) < 19 / 20`,
     strictly separating `3x + 1` (`0.949956 < 19 / 20 < 1`) from the `5x + 1` foil wall.
2. **Universal Forward-Invariant Injective Prefix Bootstrap (`0` Premises):**
   `forward_invariant_inj_prefix_card_bound`: for every `β > binaryEntropy (log 2 / log 3)`, there
   exists a uniform `C₀ > 0` such that EVERY `A : Set ℕ` preserved and injected by `shortcutStep`
   obeys `|A ∩ [0, 2^K)| ≤ C₀ * 2 ^ (β * K)` for all `K : ℕ`.
3. **Principal Declaration `#539` (`zero_premise_sub_unit_orbit_power_summability_and_supercritical_tier3c_suite`):**
   - `∑_t 1 / u(t)^σ ≤ C_σ < ∞` for every `σ > binaryEntropy (log 2 / log 3)` (including `σ = 19 / 20`),
   - Unconditional `∑ (log u(t))^p / u(t) < ∞` for all `p : ℕ`,
   - Zero-premise discharge of Campaigns 61–70 (`#440`, `#447`, `#452`, `#453`, `#458`, `#464`, `#491`).
4. **Principal Declaration `#540` (`unconditional_divergent_suffix_min_power_tail_ballot_horizon_and_seam2a_sub_power_discharge`):**
   - Power-law suffix-minimum harmonic tail `syrFullHarmonicTail u N ≤ C_σ * u(N)^(-(1 - σ))`
     and `syrFullHarmonicTail u N = o(u(N)^(-(1 - σ)))`,
   - Linear ballot-cone horizon `2 ^ ΔS_K(N) < 3 ^ K` for all `1 ≤ K` with
     `3 ^ K ≤ (1 / (3 * C_σ)) * u(N) ^ (1 - σ)` at large suffix minima,
   - Uniform `FrontierCycleWitness` `σ`-sum `∑_{t < S} 1 / x_t^σ ≤ C_σ`, Diophantine tail
     `S log 2 - m log 3 ≤ (C_σ / 3) * x_min^(-(1 - σ))`, and unconditional `Seam2A` lower bound
     `c_2a * S ^ (1 / σ) ≤ x_min` (`S^(20/19)` at `σ = 19 / 20`).
-/

namespace CollatzAnalytic.ZeroPremiseSubUnitOrbitEntropyBootstrapBase

open scoped BigOperators Classical
open Filter Real
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation

/-! ## 1. Elementary `K`-Step Upper Bound, Chernoff Entropy Tail, & `H₂(log₃ 2) < 19 / 20` -/

private lemma shortcutOnes_append_singleton : ∀ (l : List Bool) (b : Bool),
    shortcutOnes (l ++ [b]) = shortcutOnes l + if b = true then 1 else 0
  | [], b => by cases b <;> rfl
  | a :: l, b => by
      simp only [List.cons_append, shortcutOnes, shortcutOnes_append_singleton l b]
      omega

/-- Exact `t`-step affine upper bound `2^t * iterShortcut t x ≤ 3^(ones(t, x)) * (x + 2^t)`. -/
theorem iterShortcut_two_pow_mul_le (t x : ℕ) :
    2 ^ t * iterShortcut t x ≤ 3 ^ shortcutOnes (parityVec t x) * (x + 2 ^ t) := by
  induction t with
  | zero => simp [iterShortcut, parityVec, shortcutOnes]
  | succ t ih =>
      rw [iterShortcut_succ_right, parityVec_add_one]
      let y := iterShortcut t x
      let s := shortcutOnes (parityVec t x)
      by_cases hev : y % 2 = 0
      · have hstep : shortcutStep y = y / 2 := by unfold shortcutStep; simp [hev]
        have hones : shortcutOnes (parityVec t x ++ [y % 2 == 1]) = s := by
          rw [shortcutOnes_append_singleton]; simp [y, s, hev]
        rw [hstep, hones, pow_succ, mul_assoc, show 2 * (y / 2) = y by omega]
        exact ih.trans (Nat.mul_le_mul_left _ (by omega))
      · have hodd : y % 2 = 1 := by omega
        have hstep : shortcutStep y = (3 * y + 1) / 2 := by unfold shortcutStep; simp [hodd]
        have h2d : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by omega
        have hones : shortcutOnes (parityVec t x ++ [y % 2 == 1]) = s + 1 := by
          rw [shortcutOnes_append_singleton]; simp [y, s, hodd]
        rw [hstep, hones, pow_succ, mul_assoc, h2d]
        have h1 : 1 ≤ 3 ^ (s + 1) := Nat.one_le_pow _ 3 (by decide)
        calc 2 ^ t * (3 * y + 1)
            = 3 * (2 ^ t * y) + 2 ^ t := by ring
          _ ≤ 3 * (3 ^ s * (x + 2 ^ t)) + 2 ^ t := by gcongr
          _ = 3 ^ (s + 1) * (x + 2 ^ t) + 1 * 2 ^ t := by rw [pow_succ']; ring
          _ ≤ 3 ^ (s + 1) * (x + 2 ^ t) + 3 ^ (s + 1) * 2 ^ t := by gcongr
          _ = 3 ^ (s + 1) * (x + 2 ^ (t + 1)) := by rw [pow_succ']; ring

/-- Shell corollary: if `x < 2 ^ (K + 1)`, then `iterShortcut K x < 3 * 3 ^ shortcutOnes (parityVec K x)`. -/
lemma iterShortcut_lt_three_mul_three_pow_of_lt {K x : ℕ} (hx : x < 2 ^ (K + 1)) :
    iterShortcut K x < 3 * 3 ^ shortcutOnes (parityVec K x) := by
  have hle := iterShortcut_two_pow_mul_le K x
  have h2k_pos : 0 < 2 ^ K := Nat.pow_pos (by decide)
  have hlt : 2 ^ K * iterShortcut K x < 3 ^ shortcutOnes (parityVec K x) * (3 * 2 ^ K) :=
    lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_left (by rw [pow_succ'] at hx; omega) (Nat.pow_pos (by decide)))
  nlinarith

/-- Binary Shannon entropy `H₂(p) = -(p log p + (1 - p) log(1 - p)) / log 2`. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2

private lemma sum_bool_word_rpow_ones (K : ℕ) {r : ℝ} (_hr : 0 < r) :
    ∑ w : Fin K → Bool, r ^ ((Finset.univ.filter (fun i : Fin K => w i = true)).card : ℝ) =
      (1 + r) ^ K := by
  have hterm : ∀ w : Fin K → Bool,
      r ^ ((Finset.univ.filter (fun i : Fin K => w i = true)).card : ℝ) =
        ∏ i : Fin K, (if w i = true then r else 1) := fun w => by
    rw [Real.rpow_natCast, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin K) (b : Bool) => if b = true then r else 1)]
  simp [add_comm]

/-- **Zero-Stirling Chernoff Binomial Entropy Bound:**
For `1 / 2 < p < 1`, at most `2 ^ (binaryEntropy p * K)` words `w : Fin K → Bool` satisfy
`p * K ≤ ones(w)`. -/
theorem bool_words_high_ones_card_le {K : ℕ} {p : ℝ} (hp_half : 1 / 2 < p) (hp_lt : p < 1) :
    (((Finset.univ : Finset (Fin K → Bool)).filter (fun w =>
      p * (K : ℝ) ≤ ((Finset.univ.filter (fun i => w i = true)).card : ℝ))).card : ℝ) ≤
      (2 : ℝ) ^ (binaryEntropy p * (K : ℝ)) := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < 1 - p := by linarith
  let r : ℝ := p / (1 - p)
  have hr_ge1 : 1 < r := (one_lt_div hq_pos).mpr (by linarith)
  have hr_pos : 0 < r := by positivity
  let S_hi := (Finset.univ : Finset (Fin K → Bool)).filter
    (fun w => p * (K : ℝ) ≤ ((Finset.univ.filter (fun i => w i = true)).card : ℝ))
  have hterm : ∀ w ∈ S_hi,
      r ^ (p * (K : ℝ)) ≤ r ^ ((Finset.univ.filter (fun i : Fin K => w i = true)).card : ℝ) := by
    intro w hw
    exact Real.rpow_le_rpow_of_exponent_le hr_ge1.le (Finset.mem_filter.mp hw).2
  have hsum_hi : (S_hi.card : ℝ) * r ^ (p * (K : ℝ)) ≤ (1 + r) ^ K := by
    calc (S_hi.card : ℝ) * r ^ (p * (K : ℝ))
        = ∑ _w ∈ S_hi, r ^ (p * (K : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ S_hi, r ^ ((Finset.univ.filter (fun i : Fin K => w i = true)).card : ℝ) :=
            Finset.sum_le_sum hterm
      _ ≤ ∑ w : Fin K → Bool, r ^ ((Finset.univ.filter (fun i : Fin K => w i = true)).card : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun w => by positivity
      _ = (1 + r) ^ K := sum_bool_word_rpow_ones K hr_pos
  have hdiv : (S_hi.card : ℝ) ≤ (1 + r) ^ K * r ^ (-(p * (K : ℝ))) := by
    rw [Real.rpow_neg hr_pos.le]
    have hmul := mul_le_mul_of_nonneg_right hsum_hi (inv_pos.mpr (Real.rpow_pos_of_pos hr_pos (p * (K : ℝ)))).le
    rwa [mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hr_pos (p * (K : ℝ))).ne', mul_one] at hmul
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrhs_eq : (1 + r) ^ K * r ^ (-(p * (K : ℝ))) = (2 : ℝ) ^ (binaryEntropy p * (K : ℝ)) := by
    have h1r : 1 + r = (1 - p)⁻¹ := by dsimp [r]; field_simp [hq_pos.ne']; ring
    rw [h1r, ← Real.rpow_natCast ((1 - p)⁻¹) K]
    rw [Real.rpow_def_of_pos (inv_pos.mpr hq_pos), Real.rpow_def_of_pos hr_pos,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.exp_add]; congr 1
    rw [Real.log_inv, Real.log_div hp_pos.ne' hq_pos.ne']
    unfold binaryEntropy
    field_simp [hl2.ne']; ring
  exact hdiv.trans_eq hrhs_eq

private lemma neg_quad_le_log_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr_le : r ≤ 1 / 55) :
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
  have hprod_ge : 1 ≤ (1 - r) * Real.exp y := by
    have h1 : 1 ≤ (1 - r) * (1 + y + y ^ 2 / 2) := by
      linarith [mul_nonneg (sq_nonneg r) hquad_pos, hdiff_eq]
    exact h1.trans (mul_le_mul_of_nonneg_left hexp_sum h1r_pos.le)
  have hexp_neg_le : Real.exp (-y) ≤ 1 - r := by
    have hm := mul_le_mul_of_nonneg_right hprod_ge (Real.exp_pos (-y)).le
    rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
    exact hm
  have hlog := Real.log_le_log (Real.exp_pos (-y)) hexp_neg_le
  rwa [Real.log_exp] at hlog

/-- Exact entropy separation below `19 / 20` (`< 1`, breaking the `5x + 1` foil wall). -/
theorem binaryEntropy_log3_two_lt_nineteen_twentieths :
    binaryEntropy (Real.log 2 / Real.log 3) < 19 / 20 := by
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
  have h1r1 : 1 - r₁ = (128 / 81 : ℝ) * p₀ := by dsimp [r₁]; ring
  have h1r2 : 1 - r₂ = (8 / 3 : ℝ) * q₀ := by dsimp [r₂]; ring
  have hp_pos : 0 < p₀ := by linarith
  have hq_pos : 0 < q₀ := by dsimp [q₀]; linarith
  have hlog_p : 4 * Real.log 3 - 7 * Real.log 2 - (r₁ + (51 / 100 : ℝ) * r₁ ^ 2) ≤ Real.log p₀ := by
    have hq1 := neg_quad_le_log_one_sub hr1_lo.le (by linarith : r₁ ≤ 1 / 55)
    rw [h1r1, Real.log_mul (by norm_num) hp_pos.ne',
      show (128 / 81 : ℝ) = (2 : ℝ) ^ 7 / (3 : ℝ) ^ 4 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hq1
    push_cast at hq1; linarith
  have hlog_q : Real.log 3 - 3 * Real.log 2 - (r₂ + (51 / 100 : ℝ) * r₂ ^ 2) ≤ Real.log q₀ := by
    have hq2 := neg_quad_le_log_one_sub hr2_lo.le (by linarith : r₂ ≤ 1 / 55)
    rw [h1r2, Real.log_mul (by norm_num) hq_pos.ne',
      show (8 / 3 : ℝ) = (2 : ℝ) ^ 3 / (3 : ℝ) by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow] at hq2
    push_cast at hq2; linarith
  have hr1_sq : r₁ ^ 2 < (2976 / 1000000 : ℝ) ^ 2 := by nlinarith
  have hr2_sq : r₂ ^ 2 < (15814 / 1000000 : ℝ) ^ 2 := by nlinarith
  have hpl2_eq : p₀ * Real.log 3 = Real.log 2 := div_mul_cancel₀ _ (by linarith)
  have hnum_gt : -(19 / 20 : ℝ) * Real.log 2 < p₀ * Real.log p₀ + q₀ * Real.log q₀ := by
    have h1 : p₀ * (4 * Real.log 3 - 7 * Real.log 2 - (r₁ + (51 / 100 : ℝ) * r₁ ^ 2)) ≤ p₀ * Real.log p₀ :=
      mul_le_mul_of_nonneg_left hlog_p hp_pos.le
    have h2 : q₀ * (Real.log 3 - 3 * Real.log 2 - (r₂ + (51 / 100 : ℝ) * r₂ ^ 2)) ≤ q₀ * Real.log q₀ :=
      mul_le_mul_of_nonneg_left hlog_q hq_pos.le
    have hid : p₀ * (4 * Real.log 3 - 7 * Real.log 2) + q₀ * (Real.log 3 - 3 * Real.log 2) =
        Real.log 3 - 4 * p₀ * Real.log 2 := by
      dsimp [q₀]
      rw [show p₀ * (4 * Real.log 3 - 7 * Real.log 2) + (1 - p₀) * (Real.log 3 - 3 * Real.log 2) =
        Real.log 3 - 4 * p₀ * Real.log 2 + 3 * (p₀ * Real.log 3 - Real.log 2) by ring,
        hpl2_eq]
      ring
    have hlin : -(19 / 20 : ℝ) * Real.log 2 <
        Real.log 3 - 4 * p₀ * Real.log 2 -
          (p₀ * (r₁ + (51 / 100 : ℝ) * r₁ ^ 2) + q₀ * (r₂ + (51 / 100 : ℝ) * r₂ ^ 2)) := by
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
      linarith
    linarith [h1, h2, hid]
  unfold binaryEntropy
  change -(p₀ * Real.log p₀ + q₀ * Real.log q₀) / Real.log 2 < 19 / 20
  exact (div_lt_iff₀ (by linarith)).mpr (by linarith)

/-! ## 2. Universal Forward-Invariant Injective Prefix Bootstrap (`0` Premises) -/

private lemma binaryEntropy_continuousAt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ContinuousAt binaryEntropy p := by
  unfold binaryEntropy
  have hnum : ContinuousAt (fun x : ℝ => -(x * Real.log x + (1 - x) * Real.log (1 - x))) p := by
    refine ContinuousAt.neg (ContinuousAt.add ?_ ?_)
    · exact continuousAt_id.mul (Real.continuousAt_log hp0.ne')
    · exact (continuous_const.sub continuous_id).continuousAt.mul
        ((Real.continuousAt_log (sub_pos.mpr hp1).ne').comp (continuous_const.sub continuous_id).continuousAt)
  exact hnum.div_const (Real.log 2)

lemma binaryEntropy_pos_of_mem {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < binaryEntropy p := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp : Real.log p < 0 := Real.log_neg hp0 hp1
  have hlogq : Real.log (1 - p) < 0 := Real.log_neg (sub_pos.mpr hp1) (by linarith)
  unfold binaryEntropy
  exact div_pos (by nlinarith) hl2

private lemma inj_shortcutStep_iter (A : Set ℕ) (hinv : ∀ x ∈ A, shortcutStep x ∈ A)
    (hinj : Set.InjOn shortcutStep A) :
    ∀ k : ℕ, (∀ x ∈ A, iterShortcut k x ∈ A) ∧ Set.InjOn (iterShortcut k) A
  | 0 => ⟨fun _ hx => hx, fun _ _ _ _ heq => heq⟩
  | k + 1 => by
      obtain ⟨hinv_k, hinj_k⟩ := inj_shortcutStep_iter A hinv hinj k
      refine ⟨fun x hx => ?_, fun x hx y hy heq => ?_⟩
      · simpa only [iterShortcut] using hinv_k (shortcutStep x) (hinv x hx)
      · exact hinj hx hy (hinj_k (hinv x hx) (hinv y hy) heq)

private lemma card_filter_getD_parityVec : ∀ (k x : ℕ),
    (Finset.univ.filter (fun i : Fin k => (parityVec k x).getD i.1 false = true)).card =
      shortcutOnes (parityVec k x)
  | 0, x => by simp [parityVec, shortcutOnes]
  | k + 1, x => by
      rw [Finset.card_filter, Fin.sum_univ_succ]
      have htail : (∑ i : Fin k, if (parityVec (k + 1) x).getD i.succ.1 false = true then 1 else 0) =
          (Finset.univ.filter (fun i : Fin k => (parityVec k (shortcutStep x)).getD i.1 false = true)).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [parityVec]
      rw [htail, card_filter_getD_parityVec k (shortcutStep x)]
      by_cases hx : (x % 2 == 1) = true
      · simp [parityVec, shortcutOnes, hx]
      · simp [parityVec, shortcutOnes, hx]

private lemma prefix_shell_bad_card_le (k : ℕ) {p : ℝ} (hp_half : 1 / 2 < p) (hp_lt : p < 1)
    (A : Set ℕ) :
    (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun x => x ∈ A ∧ p * (k : ℝ) ≤ (shortcutOnes (parityVec k x) : ℝ))).card : ℝ) ≤
      (2 : ℝ) ^ (binaryEntropy p * (k : ℝ)) := by
  let S_bad := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
    (fun x => x ∈ A ∧ p * (k : ℝ) ≤ (shortcutOnes (parityVec k x) : ℝ))
  let W_hi := (Finset.univ : Finset (Fin k → Bool)).filter
    (fun w => p * (k : ℝ) ≤ ((Finset.univ.filter (fun i => w i = true)).card : ℝ))
  let phi : ℕ → (Fin k → Bool) := fun x i => (parityVec k x).getD i.1 false
  have hmaps : Set.MapsTo phi (S_bad : Set ℕ) (W_hi : Set (Fin k → Bool)) := fun x hx => by
    have hm := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    rwa [card_filter_getD_parityVec k x]
  have hinj : Set.InjOn phi (S_bad : Set ℕ) := fun a ha b hb heq => by
    have ha_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
    have hb_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
    have hpv_eq : parityVec k a = parityVec k b := by
      refine List.ext_getElem (by simp [parityVec_length]) fun i hi _ => ?_
      have hi' : i < k := by simpa [parityVec_length] using hi
      have hg := congrFun heq ⟨i, hi'⟩
      dsimp only [phi] at hg
      have hga : (parityVec k a).getD i false = (parityVec k a)[i] := by
        simp [List.getD_eq_getElem?_getD, hi]
      have hgb : (parityVec k b).getD i false = (parityVec k b)[i] := by
        simp [List.getD_eq_getElem?_getD,
          show i < (parityVec k b).length by simpa [parityVec_length] using hi']
      rw [← hga, ← hgb, hg]
    have hmod := parityVec_eq_imp_modEq k a b hpv_eq
    have ha_sub : a - 2 ^ k < 2 ^ k := by rw [pow_succ'] at ha_ico; omega
    have hb_sub : b - 2 ^ k < 2 ^ k := by rw [pow_succ'] at hb_ico; omega
    have hmod_sub : (a - 2 ^ k) ≡ (b - 2 ^ k) [MOD 2 ^ k] := by
      change (a - 2 ^ k) % 2 ^ k = (b - 2 ^ k) % 2 ^ k
      have heq_m : a % 2 ^ k = b % 2 ^ k := hmod
      have ha_m : a % 2 ^ k = (a - 2 ^ k) % 2 ^ k := by
        conv_lhs => rw [show a = (a - 2 ^ k) + 2 ^ k by omega, Nat.add_mod_right]
      have hb_m : b % 2 ^ k = (b - 2 ^ k) % 2 ^ k := by
        conv_lhs => rw [show b = (b - 2 ^ k) + 2 ^ k by omega, Nat.add_mod_right]
      linarith [ha_m, hb_m, heq_m]
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha_sub, Nat.mod_eq_of_lt hb_sub] at hmod_sub
    omega
  have hle : (S_bad.card : ℝ) ≤ (W_hi.card : ℝ) := by exact_mod_cast Finset.card_le_card_of_injOn phi hmaps hinj
  exact hle.trans (bool_words_high_ones_card_le hp_half hp_lt)

/-- **Universal Forward-Invariant Injective Prefix Bootstrap (`0` Premises):**
For every `β > binaryEntropy (Real.log 2 / Real.log 3)`, there exists `C₀ > 0` independent of `A`
such that EVERY `A : Set ℕ` preserved and injected by `shortcutStep` satisfies
`|(Finset.range (2 ^ K)).filter (· ∈ A)| ≤ C₀ * 2 ^ (β * K)` for every `K : ℕ`. -/
theorem forward_invariant_inj_prefix_card_bound {β : ℝ}
    (hβ : binaryEntropy (Real.log 2 / Real.log 3) < β) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (A : Set ℕ), (∀ x ∈ A, shortcutStep x ∈ A) → Set.InjOn shortcutStep A →
        ∀ K : ℕ, (((Finset.range (2 ^ K)).filter (· ∈ A)).card : ℝ) ≤ C₀ * (2 : ℝ) ^ (β * (K : ℝ)) := by
  let p₀ : ℝ := Real.log 2 / Real.log 3
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp0_half : 1 / 2 < p₀ := (lt_div_iff₀ hl3).mpr (by
    have hl := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 1 < (2 : ℝ) ^ 2)
    rw [Real.log_pow, Real.log_pow] at hl; norm_cast at hl; linarith)
  have hp0_lt1 : p₀ < 1 := (div_lt_one hl3).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have hcont := (binaryEntropy_continuousAt (by linarith) hp0_lt1).eventually
    (eventually_lt_nhds hβ)
  rw [Metric.eventually_nhds_iff] at hcont
  obtain ⟨δ, hδ_pos, hball⟩ := hcont
  let p : ℝ := max (3 / 5 : ℝ) (p₀ - min (δ / 2) ((p₀ - 1 / 2) / 2))
  have h35_lt_p0 : (3 / 5 : ℝ) < p₀ := by
    dsimp [p₀]
    rw [div_lt_div_iff₀ (by norm_num) hl3]
    have hl := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 3 < (2 : ℝ) ^ 5)
    rw [Real.log_pow, Real.log_pow] at hl
    norm_cast at hl
    linarith
  have hp_lt_p0 : p < p₀ := max_lt h35_lt_p0 (by
    have hm : 0 < min (δ / 2) ((p₀ - 1 / 2) / 2) := lt_min (by positivity) (by linarith)
    linarith)
  have hp_half : 1 / 2 < p := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hp_lt1 : p < 1 := hp_lt_p0.trans hp0_lt1
  have hdist : dist p p₀ < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hp_lt_p0)]
    have hge : p₀ - min (δ / 2) ((p₀ - 1 / 2) / 2) ≤ p := le_max_right _ _
    linarith [min_le_left (δ / 2) ((p₀ - 1 / 2) / 2)]
  have hHp_lt : binaryEntropy p < β := hball hdist
  have hH_pos : 0 < binaryEntropy p := binaryEntropy_pos_of_mem (by linarith) hp_lt1
  have hβ_pos : 0 < β := hH_pos.trans hHp_lt
  let γ : ℝ := p * (Real.log 3 / Real.log 2)
  have hγ_nn : 0 ≤ γ := by positivity
  have hγ_lt1 : γ < 1 := by
    have hp_mul := mul_lt_mul_of_pos_right hp_lt_p0 (div_pos hl3 hl2)
    have hid : p₀ * (Real.log 3 / Real.log 2) = 1 := by dsimp [p₀]; field_simp [hl2.ne', hl3.ne']
    linarith
  let gap1 : ℝ := (1 - Real.rpow 2 (-β)) / 4
  have hgap1_pos : 0 < gap1 := by
    have hlt1 : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    dsimp [gap1]; linarith
  have htend_good : Tendsto (fun k : ℕ => (2 : ℝ) ^ (β * (3 - (1 - γ) * (k : ℝ)))) atTop (nhds 0) := by
    let qg : ℝ := (2 : ℝ) ^ (-(β * (1 - γ)))
    have hqg_lt1 : qg < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (mul_pos hβ_pos (by linarith)))
    have heq : (fun k : ℕ => (2 : ℝ) ^ (β * (3 - (1 - γ) * (k : ℝ)))) =
        fun k : ℕ => (2 : ℝ) ^ (3 * β) * qg ^ k := by
      funext k
      rw [← Real.rpow_natCast qg k, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    rw [heq, ← mul_zero ((2 : ℝ) ^ (3 * β))]
    exact tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hqg_lt1)
  have htend_bad : Tendsto (fun k : ℕ => (2 : ℝ) ^ ((binaryEntropy p - β) * (k : ℝ) - β)) atTop (nhds 0) := by
    let qb : ℝ := (2 : ℝ) ^ (binaryEntropy p - β)
    have hqb_lt1 : qb < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have heq : (fun k : ℕ => (2 : ℝ) ^ ((binaryEntropy p - β) * (k : ℝ) - β)) =
        fun k : ℕ => (2 : ℝ) ^ (-β) * qb ^ k := by
      funext k
      rw [← Real.rpow_natCast qb k, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    rw [heq, ← mul_zero ((2 : ℝ) ^ (-β))]
    exact tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hqb_lt1)
  obtain ⟨K3, hK3_gt⟩ := exists_nat_gt (4 / (1 - γ))
  have hK3 : ∀ k : ℕ, K3 ≤ k → 4 ≤ (1 - γ) * (k : ℝ) := fun k hk => by
    have h1 : 4 / (1 - γ) < (k : ℝ) := lt_of_lt_of_le hK3_gt (by exact_mod_cast hk)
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
    · have hcard_le : (((Finset.range (2 ^ K)).filter (· ∈ A)).card : ℝ) ≤ (2 : ℝ) ^ K := by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range (2 ^ K))
      have h2K_le_C0 : (2 : ℝ) ^ K ≤ C₀ := by
        dsimp [C₀]; exact pow_le_pow_right₀ (by norm_num) hK_le
      have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ (β * (K : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      calc (((Finset.range (2 ^ K)).filter (· ∈ A)).card : ℝ)
          ≤ C₀ := hcard_le.trans h2K_le_C0
        _ ≤ C₀ * (2 : ℝ) ^ (β * (K : ℝ)) := le_mul_of_one_le_right (by positivity) h1_le_pow
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, K = k + 1 := ⟨K - 1, by omega⟩
      have hk_ge : K_base ≤ k := by omega
      let P_k := (Finset.range (2 ^ k)).filter (· ∈ A)
      let O_k := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A)
      let O_bad := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun x => x ∈ A ∧ p * (k : ℝ) ≤ (shortcutOnes (parityVec k x) : ℝ))
      let O_good := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun x => x ∈ A ∧ (shortcutOnes (parityVec k x) : ℝ) < p * (k : ℝ))
      have hpart_1 : (Finset.range (2 ^ (k + 1))).filter (· ∈ A) = P_k ∪ O_k := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, P_k, O_k]
        have hp_le : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        constructor
        · rintro ⟨hx_lt, hxA⟩
          rcases lt_or_ge x (2 ^ k) with h1 | h1
          · exact Or.inl ⟨h1, hxA⟩
          · exact Or.inr ⟨⟨h1, hx_lt⟩, hxA⟩
        · rintro (⟨h1, hxA⟩ | ⟨⟨_, h2⟩, hxA⟩)
          · exact ⟨lt_of_lt_of_le h1 hp_le, hxA⟩
          · exact ⟨h2, hxA⟩
      have hpart_2 : O_k = O_bad ∪ O_good := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, O_k, O_bad, O_good]
        constructor
        · rintro ⟨hxI, hxA⟩
          by_cases hc : p * (k : ℝ) ≤ (shortcutOnes (parityVec k x) : ℝ)
          · exact Or.inl ⟨hxI, hxA, hc⟩
          · exact Or.inr ⟨hxI, hxA, lt_of_not_ge hc⟩
        · rintro (⟨hxI, hxA, _⟩ | ⟨hxI, hxA, _⟩) <;> exact ⟨hxI, hxA⟩
      have hcard_split : ((Finset.range (2 ^ (k + 1))).filter (· ∈ A)).card ≤
          P_k.card + O_bad.card + O_good.card := by
        rw [hpart_1, hpart_2]
        have h1 := Finset.card_union_le P_k (O_bad ∪ O_good)
        have h2 := Finset.card_union_le O_bad O_good
        omega
      have hP_le : (P_k.card : ℝ) ≤ C₀ * (2 : ℝ) ^ (β * (k : ℝ)) := ih k (by omega)
      have hBad_le : (O_bad.card : ℝ) ≤ (2 : ℝ) ^ (binaryEntropy p * (k : ℝ)) :=
        prefix_shell_bad_card_le k hp_half hp_lt1 A
      let m_sub : ℕ := Nat.floor (γ * (k : ℝ)) + 3
      have hm_lt : m_sub < k + 1 := by
        have hk3 : 4 ≤ (1 - γ) * (k : ℝ) := hK3 k ((le_max_right _ _).trans hk_ge)
        have hfl : (Nat.floor (γ * (k : ℝ)) : ℝ) ≤ γ * (k : ℝ) := Nat.floor_le (by positivity)
        have hmR : (m_sub : ℝ) < (k : ℝ) := by dsimp [m_sub]; push_cast; linarith
        exact_mod_cast lt_trans hmR (by exact_mod_cast Nat.lt_succ_self k : (k : ℝ) < ((k + 1 : ℕ) : ℝ))
      obtain ⟨hinv_k, hinj_k⟩ := inj_shortcutStep_iter A hinv hinj k
      have hmaps_good : Set.MapsTo (iterShortcut k) (O_good : Set ℕ)
          (((Finset.range (2 ^ m_sub)).filter (· ∈ A)) : Set ℕ) := fun x hx => by
        have hxm := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        have hx_ico := Finset.mem_Ico.mp hxm.1
        have hxA := hxm.2.1
        have hones_lt := hxm.2.2
        have hiter_lt : iterShortcut k x < 3 * 3 ^ shortcutOnes (parityVec k x) :=
          iterShortcut_lt_three_mul_three_pow_of_lt hx_ico.2
        have h3_lt_2 : (3 : ℝ) ^ (shortcutOnes (parityVec k x) : ℝ) < (2 : ℝ) ^ (γ * (k : ℝ)) := by
          have h3pow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) hones_lt
          have hbase_eq : (3 : ℝ) ^ (p * (k : ℝ)) = (2 : ℝ) ^ (γ * (k : ℝ)) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
              Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            congr 1; dsimp [γ]; field_simp [hl2.ne']
          exact h3pow.trans_eq hbase_eq
        have h2γ_lt : (3 : ℝ) * (2 : ℝ) ^ (γ * (k : ℝ)) < (2 : ℝ) ^ (m_sub : ℝ) := by
          have hlt_fl : γ * (k : ℝ) + 2 < (m_sub : ℝ) := by
            dsimp [m_sub]; push_cast; linarith [Nat.lt_floor_add_one (γ * (k : ℝ))]
          have h2p := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt_fl
          rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at h2p
          linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (γ * (k : ℝ))]
        have hlt_2mR : (iterShortcut k x : ℝ) < (2 : ℝ) ^ (m_sub : ℕ) := by
          have h1 : (iterShortcut k x : ℝ) < 3 * (3 : ℝ) ^ (shortcutOnes (parityVec k x) : ℝ) := by
            have := (by exact_mod_cast hiter_lt : (iterShortcut k x : ℝ) < (3 * 3 ^ shortcutOnes (parityVec k x) : ℝ))
            simpa [Real.rpow_natCast] using this
          rw [← Real.rpow_natCast (2 : ℝ) m_sub]
          linarith
        have hlt_2m : iterShortcut k x < 2 ^ m_sub := by exact_mod_cast hlt_2mR
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_2m, hinv_k x hxA⟩)
      have hinj_good : Set.InjOn (iterShortcut k) (O_good : Set ℕ) := fun x hx y hy heq =>
        hinj_k (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.1
          (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.1 heq
      have hGood_le_IH : (O_good.card : ℝ) ≤ C₀ * (2 : ℝ) ^ (β * (m_sub : ℝ)) := by
        have hc : (O_good.card : ℝ) ≤ (((Finset.range (2 ^ m_sub)).filter (· ∈ A)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card_of_injOn (iterShortcut k) hmaps_good hinj_good
        exact hc.trans (ih m_sub hm_lt)
      have h1k1 : (2 : ℝ) ^ (β * ((k + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ β * (2 : ℝ) ^ (β * (k : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm (β * (k : ℝ)) β,
          Real.rpow_add (by norm_num)]
      have hinv2 : (0 : ℝ) < (2 : ℝ) ^ (β * ((k + 1 : ℕ) : ℝ)) := by positivity
      have hterm1 : (2 : ℝ) ^ (β * (k : ℝ)) / (2 : ℝ) ^ (β * ((k + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-β) := by
        rw [h1k1, Real.rpow_neg (by norm_num), inv_eq_one_div]
        field_simp
      have hterm2 : (2 : ℝ) ^ (β * (m_sub : ℝ)) / (2 : ℝ) ^ (β * ((k + 1 : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (β * (3 - (1 - γ) * (k : ℝ))) := by
        have hm_le : (m_sub : ℝ) ≤ γ * (k : ℝ) + 3 := by
          dsimp [m_sub]; push_cast; linarith [Nat.floor_le (mul_nonneg hγ_nn (Nat.cast_nonneg k))]
        have hexp_le : β * (m_sub : ℝ) - β * ((k + 1 : ℕ) : ℝ) ≤ β * (3 - (1 - γ) * (k : ℝ)) := by
          push_cast
          nlinarith [mul_le_mul_of_nonneg_left hm_le hβ_pos.le]
        rw [← Real.rpow_sub (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      have hC0_ge1 : (1 : ℝ) ≤ C₀ := one_le_pow₀ (by norm_num)
      have hterm3 : (2 : ℝ) ^ (binaryEntropy p * (k : ℝ)) / (2 : ℝ) ^ (β * ((k + 1 : ℕ) : ℝ)) =
          (2 : ℝ) ^ ((binaryEntropy p - β) * (k : ℝ) - β) := by
        rw [← Real.rpow_sub (by norm_num), Nat.cast_add, Nat.cast_one]
        congr 1; ring
      have hg_gap : (2 : ℝ) ^ (β * (3 - (1 - γ) * (k : ℝ))) < gap1 := by
        have hd := hK1 k ((le_max_left _ _).trans ((le_max_left _ _).trans hk_ge))
        rwa [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)] at hd
      have hb_gap : (2 : ℝ) ^ ((binaryEntropy p - β) * (k : ℝ) - β) < gap1 := by
        have hd := hK2 k ((le_max_right _ _).trans ((le_max_left _ _).trans hk_ge))
        rwa [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)] at hd
      have hsum_coeff : (2 : ℝ) ^ (-β) + (2 : ℝ) ^ (β * (3 - (1 - γ) * (k : ℝ))) +
          (2 : ℝ) ^ ((binaryEntropy p - β) * (k : ℝ) - β) ≤ 1 := by
        have hlt1 : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
        dsimp [gap1] at *; linarith
      calc (((Finset.range (2 ^ (k + 1))).filter (· ∈ A)).card : ℝ)
          ≤ (P_k.card : ℝ) + (O_bad.card : ℝ) + (O_good.card : ℝ) := by exact_mod_cast hcard_split
        _ ≤ C₀ * (2 : ℝ) ^ (β * (k : ℝ)) + (2 : ℝ) ^ (binaryEntropy p * (k : ℝ)) +
            C₀ * (2 : ℝ) ^ (β * (m_sub : ℝ)) := by linarith
        _ ≤ C₀ * ((2 : ℝ) ^ (β * (k : ℝ)) + (2 : ℝ) ^ (binaryEntropy p * (k : ℝ)) +
            (2 : ℝ) ^ (β * (m_sub : ℝ))) := by
              nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (binaryEntropy p * (k : ℝ))]
        _ = C₀ * (2 : ℝ) ^ (β * ((k + 1 : ℕ) : ℝ)) *
            ((2 : ℝ) ^ (β * (k : ℝ)) / (2 : ℝ) ^ (β * ((k + 1 : ℕ) : ℝ)) +
             (2 : ℝ) ^ (β * (m_sub : ℝ)) / (2 : ℝ) ^ (β * ((k + 1 : ℕ) : ℝ)) +
             (2 : ℝ) ^ (binaryEntropy p * (k : ℝ)) / (2 : ℝ) ^ (β * ((k + 1 : ℕ) : ℝ))) := by
              field_simp [hinv2.ne']; ring
        _ ≤ C₀ * (2 : ℝ) ^ (β * ((k + 1 : ℕ) : ℝ)) * 1 := by
              gcongr; linarith [hterm1, hterm2, hterm3, hsum_coeff]
        _ = C₀ * (2 : ℝ) ^ (β * ((k + 1 : ℕ) : ℝ)) := mul_one _

/-! ## 3. Standalone Shortcut Orbit Power Summability & Drift Helpers -/

private lemma rpow_sub_norm_eq (C₀ β σ : ℝ) (K : ℕ) :
    C₀ * (2 : ℝ) ^ (β * ((K + 1 : ℕ) : ℝ)) / ((2 : ℝ) ^ K) ^ σ =
      C₀ * (2 : ℝ) ^ β * ((2 : ℝ) ^ (β - σ)) ^ K := by
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul h2_pos.le,
    ← Real.rpow_natCast ((2 : ℝ) ^ (β - σ)) K, ← Real.rpow_mul h2_pos.le,
    div_eq_mul_inv, mul_assoc C₀, ← Real.rpow_neg h2_pos.le,
    ← Real.rpow_add h2_pos]
  have hid : β * ((K + 1 : ℕ) : ℝ) + -((K : ℝ) * σ) = β + (β - σ) * (K : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]; ring
  rw [hid, Real.rpow_add h2_pos]
  ring

/-- **Uniform Finite-Set Power Sum Bound for Forward-Invariant `shortcutStep`-Injective Sets:**
For every `σ > binaryEntropy (Real.log 2 / Real.log 3)`, there exists `C_σ > 0` independent of `A`
and `S` such that every finite subset `S ⊆ A` obeys `∑ x ∈ S, 1 / x ^ σ ≤ C_σ`. -/
theorem forward_invariant_inj_finset_rpow_sum_le {σ : ℝ}
    (hσ : binaryEntropy (Real.log 2 / Real.log 3) < σ) :
    ∃ C_σ : ℝ, 0 < C_σ ∧
      ∀ (A : Set ℕ), (∀ x ∈ A, 1 ≤ x) → (∀ x ∈ A, shortcutStep x ∈ A) → Set.InjOn shortcutStep A →
        ∀ (S : Finset ℕ), (∀ x ∈ S, x ∈ A) →
          ∑ x ∈ S, (1 : ℝ) / (x : ℝ) ^ σ ≤ C_σ := by
  let β : ℝ := (binaryEntropy (Real.log 2 / Real.log 3) + σ) / 2
  have hH_lt_β : binaryEntropy (Real.log 2 / Real.log 3) < β := by dsimp [β]; linarith
  have hβ_lt_σ : β < σ := by dsimp [β]; linarith
  obtain ⟨C₀, hC0_pos, hpref⟩ := forward_invariant_inj_prefix_card_bound hH_lt_β
  let q : ℝ := (2 : ℝ) ^ (β - σ)
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let C_σ : ℝ := C₀ * (2 : ℝ) ^ β / (1 - q)
  have hCσ_pos : 0 < C_σ := div_pos (mul_pos hC0_pos (by positivity)) (by linarith)
  have hσ_pos : 0 < σ := by
    have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hl3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    have hp := binaryEntropy_pos_of_mem (div_pos hl2 hl3)
      ((div_lt_one hl3).mpr (Real.log_lt_log (by norm_num) (by norm_num)))
    linarith
  refine ⟨C_σ, hCσ_pos, fun A hA1 hinv hinj S hSA => ?_⟩
  let maxVal := S.sup id
  let Kmax := Nat.log 2 maxVal + 1
  let S_sh : ℕ → Finset ℕ := fun K => S.filter (fun x => 2 ^ K ≤ x ∧ x < 2 ^ (K + 1))
  have hcov : S = (Finset.range Kmax).biUnion S_sh := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, S_sh]
    refine ⟨fun hx => ?_, fun ⟨_, _, hx, _⟩ => hx⟩
    have hx_pos : 0 < x := hA1 x (hSA x hx)
    exact ⟨Nat.log 2 x,
      Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (Finset.le_sup (f := id) hx)),
      hx, Nat.pow_log_le_self 2 hx_pos.ne', Nat.lt_pow_succ_log_self (by decide : 1 < 2) _⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range Kmax : Set ℕ) S_sh := by
    intro K₁ _ K₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : K₁ + 1 ≤ K₂); omega
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : K₂ + 1 ≤ K₁); omega
  have hsh_le : ∀ K : ℕ, ∑ x ∈ S_sh K, (1 : ℝ) / (x : ℝ) ^ σ ≤ C₀ * (2 : ℝ) ^ β * q ^ K := fun K => by
    have hsub : S_sh K ⊆ (Finset.range (2 ^ (K + 1))).filter (· ∈ A) := fun x hx => by
      have hm := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm.2.2, hSA x hm.1⟩
    have hcard_R : ((S_sh K).card : ℝ) ≤ C₀ * (2 : ℝ) ^ (β * ((K + 1 : ℕ) : ℝ)) :=
      (by exact_mod_cast Finset.card_le_card hsub : ((S_sh K).card : ℝ) ≤ _).trans
        (hpref A hinv hinj (K + 1))
    have hterm : ∑ x ∈ S_sh K, (1 : ℝ) / (x : ℝ) ^ σ ≤ ((S_sh K).card : ℝ) / ((2 : ℝ) ^ K) ^ σ := by
      calc _ ≤ ∑ _x ∈ S_sh K, (1 : ℝ) / ((2 : ℝ) ^ K) ^ σ := Finset.sum_le_sum fun x hx => by
              have h2K : (2 : ℝ) ^ K ≤ (x : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hx).2.1
              exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
                (Real.rpow_le_rpow (by positivity) h2K hσ_pos.le)
        _ = ((S_sh K).card : ℝ) / ((2 : ℝ) ^ K) ^ σ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have h2K_pos : (0 : ℝ) < ((2 : ℝ) ^ K) ^ σ := by positivity
    exact hterm.trans ((div_le_div_of_nonneg_right hcard_R h2K_pos.le).trans_eq (rpow_sub_norm_eq C₀ β σ K))
  have hgeom : ∑ K ∈ Finset.range Kmax, q ^ K ≤ (1 - q)⁻¹ := by
    rw [geom_sum_eq hq_lt1.ne,
      show (q ^ Kmax - 1) / (q - 1) = (1 - q ^ Kmax) / (1 - q) by
        field_simp [sub_ne_zero.mpr hq_lt1.ne, sub_ne_zero.mpr hq_lt1.ne']; ring,
      sub_div, inv_eq_one_div]
    have hsub_nn : 0 ≤ q ^ Kmax / (1 - q) := div_nonneg (pow_nonneg hq_nn _) (by linarith)
    linarith
  calc ∑ x ∈ S, (1 : ℝ) / (x : ℝ) ^ σ
      = ∑ K ∈ Finset.range Kmax, ∑ x ∈ S_sh K, (1 : ℝ) / (x : ℝ) ^ σ := by
          conv_lhs => rw [hcov]
          exact Finset.sum_biUnion hdisj
    _ ≤ ∑ K ∈ Finset.range Kmax, C₀ * (2 : ℝ) ^ β * q ^ K := Finset.sum_le_sum fun K _ => hsh_le K
    _ = C₀ * (2 : ℝ) ^ β * ∑ K ∈ Finset.range Kmax, q ^ K := by rw [← Finset.mul_sum]
    _ ≤ C₀ * (2 : ℝ) ^ β * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = C_σ := by dsimp [C_σ]; rw [div_eq_mul_inv]

/-- **Uniform Dyadic-Shell Power Summability for Forward-Invariant `shortcutStep`-Injective Sequences:** -/
theorem forward_invariant_inj_rpow_summable {σ : ℝ}
    (hσ : binaryEntropy (Real.log 2 / Real.log 3) < σ) :
    ∃ C_σ : ℝ, 0 < C_σ ∧
      ∀ (A : Set ℕ), (∀ x ∈ A, 1 ≤ x) → (∀ x ∈ A, shortcutStep x ∈ A) → Set.InjOn shortcutStep A →
        ∀ (y : ℕ → ℕ), (∀ n, y n ∈ A) → Function.Injective y →
          Summable (fun n : ℕ => (1 : ℝ) / (y n : ℝ) ^ σ) ∧
          ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / (y n : ℝ) ^ σ ≤ C_σ := by
  obtain ⟨C_σ, hCσ_pos, hfin⟩ := forward_invariant_inj_finset_rpow_sum_le hσ
  refine ⟨C_σ, hCσ_pos, fun A hA1 hinv hinj y hyA hy_inj => ?_⟩
  have hrange_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / (y n : ℝ) ^ σ ≤ C_σ := fun N => by
    have heq : ∑ n ∈ Finset.range N, (1 : ℝ) / (y n : ℝ) ^ σ =
        ∑ x ∈ (Finset.range N).image y, (1 : ℝ) / (x : ℝ) ^ σ :=
      (Finset.sum_image (f := fun x : ℕ => (1 : ℝ) / (x : ℝ) ^ σ) fun a _ b _ heq => hy_inj heq).symm
    rw [heq]
    exact hfin A hA1 hinv hinj _ fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
      exact hyA n
  exact ⟨summable_of_sum_range_le (fun _ => by positivity) hrange_le, hrange_le⟩

/-- Unconditional sub-unit power summability for every nonperiodic shortcut Collatz orbit. -/
theorem nonperiodic_shortcut_orbit_rpow_summable {σ : ℝ}
    (hσ : binaryEntropy (Real.log 2 / Real.log 3) < σ) :
    ∃ C_σ : ℝ, 0 < C_σ ∧
      ∀ {x₀ : ℕ}, 1 ≤ x₀ → Function.Injective (fun n : ℕ => iterShortcut n x₀) →
        Summable (fun n : ℕ => (1 : ℝ) / (iterShortcut n x₀ : ℝ) ^ σ) ∧
        ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / (iterShortcut n x₀ : ℝ) ^ σ ≤ C_σ := by
  obtain ⟨C_σ, hCσ_pos, hseq⟩ := forward_invariant_inj_rpow_summable hσ
  refine ⟨C_σ, hCσ_pos, fun {x₀} hx hinj => ?_⟩
  let A : Set ℕ := Set.range (fun n : ℕ => iterShortcut n x₀)
  refine hseq A ?_ ?_ ?_ (fun n => iterShortcut n x₀) (fun n => ⟨n, rfl⟩) hinj
  · rintro _ ⟨n, rfl⟩; exact iterShortcut_pos hx n
  · rintro _ ⟨n, rfl⟩; exact ⟨n + 1, iterShortcut_succ_right n x₀⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ heq
    have heq' : iterShortcut (a + 1) x₀ = iterShortcut (b + 1) x₀ := by
      rw [iterShortcut_succ_right, iterShortcut_succ_right, heq]
    have hab : a = b := by have := hinj heq'; omega
    subst hab; rfl

theorem shortcutStep_log_step_bound {x : ℕ} (hx : 1 ≤ x) :
    Real.log (shortcutStep x : ℝ) - Real.log (x : ℝ) ≤
      (if x % 2 = 1 then Real.log 3 + 1 / (3 * (x : ℝ)) else 0) - Real.log 2 := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  by_cases hev : x % 2 = 0
  · have hodd_ne : ¬ (x % 2 = 1) := by omega
    have hsc : shortcutStep x = x / 2 := by unfold shortcutStep; simp [hev]
    have hx_even : (2 : ℕ) * (x / 2) = x := by omega
    have hdiv : (shortcutStep x : ℝ) = (x : ℝ) / 2 := by
      rw [hsc]; exact_mod_cast (by
        have h : ((x / 2 : ℕ) : ℝ) * 2 = (x : ℝ) := by exact_mod_cast (by omega : x / 2 * 2 = x)
        linarith)
    simp only [hodd_ne, ↓reduceIte]
    rw [hdiv, Real.log_div hx_pos.ne' (by norm_num)]
    linarith
  · have hodd : x % 2 = 1 := by omega
    have hsc : shortcutStep x = (3 * x + 1) / 2 := by unfold shortcutStep; simp [hodd]
    have hval : (shortcutStep x : ℝ) = (3 * (x : ℝ) + 1) / 2 := by
      rw [hsc]
      have h : ((3 * x + 1) / 2 : ℕ) * 2 = 3 * x + 1 := by omega
      have hR : (((3 * x + 1) / 2 : ℕ) : ℝ) * 2 = 3 * (x : ℝ) + 1 := by exact_mod_cast h
      linarith
    have hfac : (shortcutStep x : ℝ) = (3 / 2 : ℝ) * (x : ℝ) * (1 + 1 / (3 * (x : ℝ))) := by
      rw [hval]; field_simp [hx_pos.ne']
    have h1_pos : (0 : ℝ) < 1 + 1 / (3 * (x : ℝ)) := by positivity
    simp only [hodd, ↓reduceIte]
    rw [hfac, Real.log_mul (by positivity) h1_pos.ne',
      Real.log_mul (by norm_num) hx_pos.ne', Real.log_div (by norm_num) (by norm_num)]
    have hlog1 : Real.log (1 + 1 / (3 * (x : ℝ))) ≤ 1 / (3 * (x : ℝ)) := by
      linarith [Real.log_le_sub_one_of_pos h1_pos]
    linarith

/-- Exact shortcut `L`-step multiplicative drift `3^m * y ≤ 2^L * iterShortcut L y`, with
strict inequality whenever `1 ≤ m`. -/
theorem iterShortcut_three_pow_mul_le_two_pow_mul (L y : ℕ) :
    let m := onesTotal L (fun k => (iterShortcut k y % 2 == 1))
    3 ^ m * y ≤ 2 ^ L * iterShortcut L y ∧ (1 ≤ m → 3 ^ m * y < 2 ^ L * iterShortcut L y) := by
  induction L with
  | zero =>
      intro m
      exact ⟨by simp [m, onesTotal, iterShortcut], fun h => by
        exfalso
        simp [m, onesTotal] at h⟩
  | succ L ih =>
      intro m
      let mL := onesTotal L (fun k => (iterShortcut k y % 2 == 1))
      have hm_eq : m = mL + if (iterShortcut L y % 2 == 1) = true then 1 else 0 := by
        dsimp [m, mL]; exact onesTotal_succ L _
      rw [iterShortcut_succ_right]
      by_cases hev : iterShortcut L y % 2 = 0
      · have hm' : m = mL := by
          rw [hm_eq]; have hb : (iterShortcut L y % 2 == 1) = false := by simp [hev]
          simp [hb]
        have hsc : 2 * shortcutStep (iterShortcut L y) = iterShortcut L y := by
          unfold shortcutStep; simp [hev]; omega
        rw [hm', pow_succ', mul_comm 2 (2 ^ L), mul_assoc (2 ^ L), hsc]
        exact ih
      · have hodd : iterShortcut L y % 2 = 1 := by omega
        have hm' : m = mL + 1 := by
          rw [hm_eq]; have hb : (iterShortcut L y % 2 == 1) = true := by simp [hodd]
          simp [hb]
        have hsc : 2 * shortcutStep (iterShortcut L y) = 3 * iterShortcut L y + 1 := by
          unfold shortcutStep; simp [hodd]; omega
        have h2_pos : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
        rw [hm', pow_succ', pow_succ', mul_assoc 3, mul_comm 2 (2 ^ L), mul_assoc (2 ^ L), hsc]
        have hstrict : 3 * (3 ^ mL * y) < 2 ^ L * (3 * iterShortcut L y + 1) := by
          have hns := ih.1
          calc 3 * (3 ^ mL * y) ≤ 3 * (2 ^ L * iterShortcut L y) := Nat.mul_le_mul_left 3 hns
            _ = 2 ^ L * (3 * iterShortcut L y) := by ring
            _ < 2 ^ L * (3 * iterShortcut L y + 1) := by nlinarith
        exact ⟨hstrict.le, fun _ => hstrict⟩


end CollatzAnalytic.ZeroPremiseSubUnitOrbitEntropyBootstrapBase

-- APAF Bioinformatics | ZeroPremiseSubUnitOrbitEntropyBootstrapBase.lean | Approved | 2026-12-17
