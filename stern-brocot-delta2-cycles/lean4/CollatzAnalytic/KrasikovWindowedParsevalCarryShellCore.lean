/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovWindowedParsevalCarryShellBase
import CollatzAnalytic.KrasikovConditionalSumTiltingAndCarryCapacityCore
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Windowed Parseval Carry-Shell Transfer & Shannon Capacity (`SB #714` Core)

Unconditional, non-closing Side-A Stage 2 `T0-L2` theorems powering `SB #712`'s Single-Speed
Hölder Reduction (`collatz_conjecture_closed = false`; pure `Finset`/`Real`/`Complex`/`ZMod`,
zero `MeasureTheory`, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides,
zero legacy `#613`/`#614`/`#686`/`#689` hub imports, zero private helper clones):

1. **General-`(p, α)` windowed `q = 2` diagonal slack recovery & four-regime dichotomy:**
   `geomShannonEntropy`, `geomShannonEntropy_strictMonoOn`, `shannonCap`,
   `general_windowed_q2_diag_bound`, and `shannonCap_four_regime_discrimination`
   (`(3, 1) > 1`, `(5, 65/100) > 1`, `(3, 2) < 1`, `(5, 1) < 1`).
2. **Exact carry-shell-ratio (`CSR_2 = p^d * carryEnergy / coarseEnergy`) to weighted Rényi-2
   transfer & Markov good-parent floor** (`carry_shell_ratio_to_weighted_renyi2`,
   `carry_shell_ratio_markov_good_parents`).
3. **Exact `SB #677` zero-carry maximal-excess (`CSR_2 = p^d - 1`) vs. uniform-carry
   zero-excess (`CSR_2 = 0`) contrast.**
4. **Three explicit non-vacuity witnesses and principal theorem `SB #714`.**
-/

namespace CollatzAnalytic.KrasikovWindowedParsevalCarryShellCore

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Base
open CollatzAnalytic.KrasikovWindowedParsevalCarryShellBase
open CollatzAnalytic.KrasikovConditionalSumTiltingAndCarryCapacityBase
open CollatzAnalytic.KrasikovConditionalSumTiltingAndCarryCapacityCore

/-! ## 1. General-`(p, α)` Windowed `q = 2` Diagonal Slack Recovery & Four-Regime Dichotomy -/

/-- Shannon entropy per step of `Geom(1 - q0)` (in nats). -/
noncomputable def geomShannonEntropy (q0 : ℝ) : ℝ :=
  (-(1 - q0) * Real.log (1 - q0) - q0 * Real.log q0) / (1 - q0)

/-- Normalised `Geom(1 - 2^{-α})` Shannon capacity in base `p`. -/
noncomputable def shannonCap (p : ℕ) (α : ℝ) : ℝ :=
  geomShannonEntropy ((2 : ℝ) ^ (-α)) / Real.log p

/-- Strict monotonicity of `geomShannonEntropy` on `(0, 1)`: its derivative is
`-log q / (1 - q)^2 > 0`. -/
theorem geomShannonEntropy_strictMonoOn :
    StrictMonoOn geomShannonEntropy (Set.Ioo (0 : ℝ) 1) := by
  have hderiv : ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt geomShannonEntropy (-Real.log q / (1 - q) ^ 2) q := by
    intro q hq
    have hq0 : 0 < q := hq.1
    have h1q : 0 < 1 - q := sub_pos.mpr hq.2
    have heq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        geomShannonEntropy x = -Real.log (1 - x) - x / (1 - x) * Real.log x := fun x hx => by
      unfold geomShannonEntropy
      have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
      field_simp [hx1]
    have hd_sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) q := by
      simpa using (hasDerivAt_id q).const_sub 1
    have hd_log1 : HasDerivAt (fun x : ℝ => -Real.log (1 - x)) (1 / (1 - q)) q := by
      have := (hd_sub.log h1q.ne').neg
      convert this using 1; field_simp [h1q.ne']
    have hd_frac : HasDerivAt (fun x : ℝ => x / (1 - x)) (1 / (1 - q) ^ 2) q := by
      have hdiv := (hasDerivAt_id q).div hd_sub h1q.ne'
      have hval : (1 * (1 - q) - id q * -1) / (1 - q) ^ 2 = 1 / (1 - q) ^ 2 := by
        dsimp only [id]; ring
      rw [hval] at hdiv
      exact hdiv
    have hd_logq : HasDerivAt Real.log q⁻¹ q := Real.hasDerivAt_log hq0.ne'
    have hd_prod : HasDerivAt (fun x : ℝ => x / (1 - x) * Real.log x)
        (1 / (1 - q) ^ 2 * Real.log q + 1 / (1 - q)) q := by
      have := hd_frac.mul hd_logq
      convert this using 1; field_simp [hq0.ne', h1q.ne']
    have hd_tot : HasDerivAt (fun x : ℝ => -Real.log (1 - x) - x / (1 - x) * Real.log x)
        (-Real.log q / (1 - q) ^ 2) q := by
      convert hd_log1.sub hd_prod using 1; field_simp [h1q.ne']; ring
    refine hd_tot.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hq] with x hx
    exact heq x hx
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · intro q hq; exact (hderiv q hq).continuousAt.continuousWithinAt
  · intro q hq
    rw [interior_Ioo] at hq
    rw [(hderiv q hq).deriv]
    exact div_pos (neg_pos.mpr (Real.log_neg hq.1 hq.2)) (pow_pos (sub_pos.mpr hq.2) 2)

/-- Exact pointwise decay bound for words in the lower-sum window `S_w ≥ b / (1 - q0) - J`. -/
theorem general_windowed_word_prob_le {p K b : ℕ} (hp : 2 ≤ p) {α J : ℝ} (hα : 0 < α)
    (w : Fin b → Fin K)
    (hwin : (b : ℝ) / (1 - (2 : ℝ) ^ (-α)) - J ≤ (wordSum w : ℝ)) :
    let q0 := (2 : ℝ) ^ (-α)
    (1 - q0) ^ b * q0 ^ (wordSum w - b) ≤
      q0 ^ (-J) * (p : ℝ) ^ (-(shannonCap p α) * (b : ℝ)) := by
  intro q0
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hlogp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < p))).ne'
  have hq0_pos : 0 < q0 := Real.rpow_pos_of_pos (by norm_num) (-α)
  have hq0_lt1 : q0 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1q0_pos : 0 < 1 - q0 := sub_pos.mpr hq0_lt1
  have hlogq0_neg : Real.log q0 < 0 := Real.log_neg hq0_pos hq0_lt1
  have hlhs_pos : 0 < (1 - q0) ^ b * q0 ^ (wordSum w - b) :=
    mul_pos (pow_pos h1q0_pos b) (pow_pos hq0_pos _)
  have hsub_cast : ((wordSum w - b : ℕ) : ℝ) = (wordSum w : ℝ) - (b : ℝ) :=
    Nat.cast_sub (wordSum_ge_b w)
  have hsub_ge : (b : ℝ) * (q0 / (1 - q0)) - J ≤ ((wordSum w - b : ℕ) : ℝ) := by
    rw [hsub_cast]
    have : (b : ℝ) / (1 - q0) - (b : ℝ) = (b : ℝ) * (q0 / (1 - q0)) := by
      field_simp [h1q0_pos.ne']; ring
    linarith
  have hlog_le : Real.log ((1 - q0) ^ b * q0 ^ (wordSum w - b)) ≤
      Real.log (q0 ^ (-J) * (p : ℝ) ^ (-(shannonCap p α) * (b : ℝ))) := by
    rw [Real.log_mul (pow_pos h1q0_pos b).ne' (pow_pos hq0_pos _).ne',
      Real.log_pow, Real.log_pow,
      Real.log_mul (Real.rpow_pos_of_pos hq0_pos _).ne' (Real.rpow_pos_of_pos hp_pos _).ne',
      Real.log_rpow hq0_pos, Real.log_rpow hp_pos]
    have hmul_le : ((wordSum w - b : ℕ) : ℝ) * Real.log q0 ≤
        ((b : ℝ) * (q0 / (1 - q0)) - J) * Real.log q0 :=
      mul_le_mul_of_nonpos_right hsub_ge hlogq0_neg.le
    have hcap_eq : -(shannonCap p α) * (b : ℝ) * Real.log p =
        (b : ℝ) * Real.log (1 - q0) + (b : ℝ) * (q0 / (1 - q0)) * Real.log q0 := by
      unfold shannonCap geomShannonEntropy
      have h1ne : 1 - (2 : ℝ) ^ (-α) ≠ 0 := h1q0_pos.ne'
      dsimp only [q0]
      field_simp [hlogp, h1ne]; ring
    linarith
  exact (Real.log_le_log_iff hlhs_pos
    (mul_pos (Real.rpow_pos_of_pos hq0_pos _) (Real.rpow_pos_of_pos hp_pos _))).mp hlog_le

/-- **General-`(p, α)` windowed `q = 2` diagonal slack recovery:**
for all `p ≥ 2`, `α > 0`, `K ≥ 1`, `b ≥ 1`, `d : ℕ`, `J : ℝ` with `q0 = 2^{-α}`:
1. `∑_{w ∈ W_low(J)} ((1 - q0)^b * q0^(S_w - b))^2 ≤ q0^(-J) * p^(-shannonCap(p, α) * b)`,
2. `p^(b + d) * ∑_{w ∈ W_low(J)} ((1 - q0)^b * q0^(S_w - b))^2 ≤ q0^(-J) * p^(d - (shannonCap(p, α) - 1) * b)`. -/
theorem general_windowed_q2_diag_bound {p K b d : ℕ} (hp : 2 ≤ p) (hK : 1 ≤ K)
    {α J : ℝ} (hα : 0 < α) :
    let q0 := (2 : ℝ) ^ (-α)
    let Wlow := Finset.univ.filter (fun w : Fin b → Fin K => (b : ℝ) / (1 - q0) - J ≤ (wordSum w : ℝ))
    let wProb : (Fin b → Fin K) → ℝ := fun w => (1 - q0) ^ b * q0 ^ (wordSum w - b)
    (∑ w ∈ Wlow, (wProb w) ^ 2 ≤ q0 ^ (-J) * (p : ℝ) ^ (-(shannonCap p α) * (b : ℝ))) ∧
    ((p : ℝ) ^ (b + d) * ∑ w ∈ Wlow, (wProb w) ^ 2 ≤
      q0 ^ (-J) * (p : ℝ) ^ ((d : ℝ) - (shannonCap p α - 1) * (b : ℝ))) := by
  intro q0 Wlow wProb
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hq0_pos : 0 < q0 := Real.rpow_pos_of_pos (by norm_num) (-α)
  have hq0_lt1 : q0 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1q0K_pos : 0 < 1 - q0 ^ K := sub_pos.mpr (pow_lt_one₀ hq0_pos.le hq0_lt1 (by omega))
  have hsum_le_one : ∑ w : Fin b → Fin K, wProb w ≤ 1 := by
    have hrew : ∀ w : Fin b → Fin K, wProb w = (1 - q0 ^ K) ^ b * geomWordProb q0 K w := fun w => by
      dsimp only [wProb, geomWordProb]
      rw [div_pow, ← mul_assoc, mul_div_cancel₀ _ (pow_pos h1q0K_pos b).ne']
    simp_rw [hrew, ← Finset.mul_sum, geomWordProb_sum_eq_one hq0_pos hq0_lt1 hK, mul_one]
    exact pow_le_one₀ h1q0K_pos.le (by linarith [pow_pos hq0_pos K])
  have hbound1 : ∑ w ∈ Wlow, (wProb w) ^ 2 ≤ q0 ^ (-J) * (p : ℝ) ^ (-(shannonCap p α) * (b : ℝ)) := by
    set C := q0 ^ (-J) * (p : ℝ) ^ (-(shannonCap p α) * (b : ℝ))
    have hC_nn : 0 ≤ C := mul_nonneg (Real.rpow_nonneg hq0_pos.le _) (Real.rpow_nonneg hp_pos.le _)
    calc ∑ w ∈ Wlow, (wProb w) ^ 2
        ≤ ∑ w ∈ Wlow, C * wProb w := Finset.sum_le_sum fun w hw => by
            have hle := general_windowed_word_prob_le hp hα w (Finset.mem_filter.mp hw).2
            have hnn : 0 ≤ wProb w := mul_nonneg (pow_nonneg (by linarith) b) (pow_nonneg hq0_pos.le _)
            rw [sq]; exact mul_le_mul_of_nonneg_right hle hnn
      _ = C * ∑ w ∈ Wlow, wProb w := (Finset.mul_sum ..).symm
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              mul_nonneg (pow_nonneg (by linarith) b) (pow_nonneg hq0_pos.le _)).trans hsum_le_one)
            hC_nn
      _ = C := mul_one _
  refine ⟨hbound1, ?_⟩
  calc (p : ℝ) ^ (b + d) * ∑ w ∈ Wlow, (wProb w) ^ 2
      ≤ (p : ℝ) ^ (b + d) * (q0 ^ (-J) * (p : ℝ) ^ (-(shannonCap p α) * (b : ℝ))) :=
          mul_le_mul_of_nonneg_left hbound1 (pow_nonneg hp_pos.le _)
    _ = q0 ^ (-J) * ((p : ℝ) ^ ((b + d : ℕ) : ℝ) * (p : ℝ) ^ (-(shannonCap p α) * (b : ℝ))) := by
          rw [Real.rpow_natCast]; ring
    _ = q0 ^ (-J) * (p : ℝ) ^ ((d : ℝ) - (shannonCap p α - 1) * (b : ℝ)) := by
          rw [← Real.rpow_add hp_pos]; congr 2; push_cast; ring

/-- **Unconditional four-regime discrimination of `shannonCap`:**
1. `shannonCap 3 1 = log 4 / log 3` and `1 < shannonCap 3 1` (unfrozen target),
2. `1 < shannonCap 5 (65 / 100)` (unfrozen `p5_twin` control via `5^20 < 2^47` & `8^8 > 3^3 * 5^8`),
3. `shannonCap 3 2 < 1` (frozen `p3_a2` control via `256 < 729`),
4. `shannonCap 5 1 < 1` (frozen `p5_a1` control via `4 < 5`). -/
theorem shannonCap_four_regime_discrimination :
    shannonCap 3 1 = Real.log 4 / Real.log 3 ∧
    1 < shannonCap 3 1 ∧
    1 < shannonCap 5 (65 / 100) ∧
    shannonCap 3 2 < 1 ∧
    shannonCap 5 1 < 1 := by
  have hh_half : geomShannonEntropy (1 / 2 : ℝ) = Real.log 4 := by
    unfold geomShannonEntropy
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num; ring
  have h2_neg1 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by norm_num
  have hcap31 : shannonCap 3 1 = Real.log 4 / Real.log 3 := by
    unfold shannonCap; rw [h2_neg1, hh_half]; push_cast; rfl
  have hcap31_gt : 1 < shannonCap 3 1 := by
    rw [hcap31, one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hcap5_twin : 1 < shannonCap 5 (65 / 100) := by
    unfold shannonCap
    rw [one_lt_div (Real.log_pos (by norm_num))]
    have hq_lo : (5 / 8 : ℝ) < (2 : ℝ) ^ (-(65 / 100 : ℝ)) := by
      have hpow_lt : ((5 / 8 : ℝ) ^ (20 : ℕ)) < ((2 : ℝ) ^ (-(65 / 100 : ℝ))) ^ (20 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(65 / 100 : ℝ))) 20,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 20 (Real.rpow_nonneg (by norm_num) _) hpow_lt
    have hq_hi : (2 : ℝ) ^ (-(65 / 100 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hmono : geomShannonEntropy (5 / 8 : ℝ) < geomShannonEntropy ((2 : ℝ) ^ (-(65 / 100 : ℝ))) :=
      geomShannonEntropy_strictMonoOn ⟨by norm_num, by norm_num⟩
        ⟨Real.rpow_pos_of_pos (by norm_num) _, hq_hi⟩ hq_lo
    have hbase : Real.log 5 < geomShannonEntropy (5 / 8 : ℝ) := by
      unfold geomShannonEntropy
      rw [show (1 - (5 / 8 : ℝ)) = 3 / 8 by norm_num]
      have hlog_cmp : Real.log ((3 : ℝ) ^ 3 * (5 : ℝ) ^ 8) < Real.log ((8 : ℝ) ^ 8) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow] at hlog_cmp
      rw [show (5 / 8 : ℝ) = 5 / 8 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
      push_cast at hlog_cmp
      linarith
    exact hbase.trans hmono
  have hcap32_lt : shannonCap 3 2 < 1 := by
    unfold shannonCap
    have h2_neg2 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by norm_num
    rw [h2_neg2, div_lt_one (Real.log_pos (by norm_num))]
    unfold geomShannonEntropy
    rw [show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num]
    have hlog_cmp : Real.log ((4 : ℝ) ^ 4) < Real.log ((3 : ℝ) ^ 6) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlog_cmp
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one, zero_sub]
    push_cast at hlog_cmp
    linarith
  have hcap51_lt : shannonCap 5 1 < 1 := by
    unfold shannonCap
    rw [h2_neg1, hh_half, div_lt_one (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  exact ⟨hcap31, hcap31_gt, hcap5_twin, hcap32_lt, hcap51_lt⟩

/-! ## 2. Carry-Shell-Ratio to Weighted Rényi-2 Transfer & Markov Good-Parent Floor -/

/-- Exact carry-shell-ratio (`CSR_2 = p^d * carryEnergy / coarseEnergy`) transfer to the
`ν^2`-weighted average carry Rényi-2 energy:
`(∑ x₀, ν(x₀)^2 * ∑ c, μ(x₀, c)^2) / coarseEnergy ≤ (1 + ε_c) / p^d`. -/
theorem carry_shell_ratio_to_weighted_renyi2 {κ γ : Type*} [Fintype κ] [Fintype γ]
    {P : κ × γ → ℝ} (hP : ∀ y, 0 ≤ P y) {p d : ℕ} {εc : ℝ}
    (hcoarse_pos : 0 < ∑ x₀ : κ, (∑ c : γ, P (x₀, c)) ^ 2)
    (hcsr : (∑ y : κ × γ, (P y) ^ 2 -
        (1 / (p : ℝ) ^ d) * ∑ x₀ : κ, (∑ c : γ, P (x₀, c)) ^ 2) ≤
      (εc / (p : ℝ) ^ d) * ∑ x₀ : κ, (∑ c : γ, P (x₀, c)) ^ 2) :
    let ν : κ → ℝ := fun x₀ => ∑ c : γ, P (x₀, c)
    let μ : κ → γ → ℝ := fun x₀ c => P (x₀, c) / ν x₀
    (∑ x₀ : κ, (ν x₀) ^ 2 * ∑ c : γ, (μ x₀ c) ^ 2) / (∑ x₀ : κ, (ν x₀) ^ 2) ≤
      (1 + εc) / (p : ℝ) ^ d := by
  intro ν μ
  have hdis := renyi_q_disintegration (q := 2) hP (by norm_num)
  have hdis_sq : ∑ x₀ : κ, (ν x₀) ^ 2 * ∑ c : γ, (μ x₀ c) ^ 2 = ∑ y : κ × γ, (P y) ^ 2 := by
    simpa only [Real.rpow_two] using hdis
  rw [hdis_sq, div_le_iff₀ hcoarse_pos]
  linarith [show (1 + εc) / (p : ℝ) ^ d * ∑ x₀ : κ, (ν x₀) ^ 2 =
    (1 / (p : ℝ) ^ d) * ∑ x₀ : κ, (ν x₀) ^ 2 +
      (εc / (p : ℝ) ^ d) * ∑ x₀ : κ, (ν x₀) ^ 2 by ring]

/-- Cauchy-Schwarz floor for any probability distribution on a fibre of size `p ^ d`. -/
private lemma fibre_renyi2_ge_inv_card {γ : Type*} [Fintype γ] {p d : ℕ}
    (hcard : Fintype.card γ = p ^ d) (hp : 1 ≤ p) {μ : γ → ℝ} (hsum : ∑ c : γ, μ c = 1) :
    1 / (p : ℝ) ^ d ≤ ∑ c : γ, (μ c) ^ 2 := by
  have hpd_ne : (p : ℝ) ^ d ≠ 0 := (pow_pos (Nat.cast_pos.mpr (by omega)) d).ne'
  have hnn : 0 ≤ ∑ c : γ, (μ c - 1 / (p : ℝ) ^ d) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ c : γ, (μ c - 1 / (p : ℝ) ^ d) ^ 2 =
      (∑ c : γ, (μ c) ^ 2) - 2 / (p : ℝ) ^ d * (∑ c : γ, μ c) +
        (Fintype.card γ : ℝ) * (1 / (p : ℝ) ^ d) ^ 2 := by
    have hpt : ∀ c : γ, (μ c - 1 / (p : ℝ) ^ d) ^ 2 =
        (μ c) ^ 2 - 2 / (p : ℝ) ^ d * μ c + (1 / (p : ℝ) ^ d) ^ 2 := fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hexp, hsum, hcard] at hnn
  push_cast at hnn
  have hsimp : 2 / (p : ℝ) ^ d * 1 - (p : ℝ) ^ d * (1 / (p : ℝ) ^ d) ^ 2 = 1 / (p : ℝ) ^ d := by
    field_simp [hpd_ne]; ring
  linarith

/-- **Markov good-parent floor from carry-shell ratio (`CSR_2 ≤ ε_c`):**
for any `η > 0` and `ε_c ≥ 0`, the `ν^2`-tilted probability of parents `x₀` satisfying
`∑ c, μ(x₀, c)^2 ≤ (1 + ε_c / η) / p^d` is at least `1 - η`, feeding directly into `SB #712`'s
`(R)` hypothesis at `q = 2` on windowed words. -/
theorem carry_shell_ratio_markov_good_parents {κ γ : Type*} [Fintype κ] [Fintype γ]
    {P : κ × γ → ℝ} (hP : ∀ y, 0 ≤ P y) {p d : ℕ} (hp : 1 ≤ p)
    (hcard : Fintype.card γ = p ^ d) {εc η : ℝ} (hεc : 0 ≤ εc) (hη : 0 < η)
    (hcoarse_pos : 0 < ∑ x₀ : κ, (∑ c : γ, P (x₀, c)) ^ 2)
    (hcsr : (∑ y : κ × γ, (P y) ^ 2 -
        (1 / (p : ℝ) ^ d) * ∑ x₀ : κ, (∑ c : γ, P (x₀, c)) ^ 2) ≤
      (εc / (p : ℝ) ^ d) * ∑ x₀ : κ, (∑ c : γ, P (x₀, c)) ^ 2) :
    let ν : κ → ℝ := fun x₀ => ∑ c : γ, P (x₀, c)
    let μ : κ → γ → ℝ := fun x₀ c => P (x₀, c) / ν x₀
    let good := Finset.univ.filter (fun x₀ : κ => ∑ c : γ, (μ x₀ c) ^ 2 ≤ (1 + εc / η) / (p : ℝ) ^ d)
    1 - η ≤ (∑ x₀ ∈ good, (ν x₀) ^ 2) / (∑ x₀ : κ, (ν x₀) ^ 2) := by
  intro ν μ good
  have hpd_pos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
  set E : κ → ℝ := fun x₀ => ∑ c : γ, (μ x₀ c) ^ 2 - 1 / (p : ℝ) ^ d
  have hE_nn : ∀ x₀ : κ, 0 < ν x₀ → 0 ≤ E x₀ := fun x₀ hν => by
    have hsum1 : ∑ c : γ, μ x₀ c = 1 := by
      dsimp only [μ]; rw [← Finset.sum_div]; exact div_self hν.ne'
    exact sub_nonneg.mpr (fibre_renyi2_ge_inv_card hcard hp hsum1)
  have hdis := renyi_q_disintegration (q := 2) hP (by norm_num)
  have hdis_sq : ∑ x₀ : κ, (ν x₀) ^ 2 * ∑ c : γ, (μ x₀ c) ^ 2 = ∑ y : κ × γ, (P y) ^ 2 := by
    simpa only [Real.rpow_two] using hdis
  have hsum_E : ∑ x₀ : κ, (ν x₀) ^ 2 * E x₀ ≤ (εc / (p : ℝ) ^ d) * ∑ x₀ : κ, (ν x₀) ^ 2 := by
    have heq : ∑ x₀ : κ, (ν x₀) ^ 2 * E x₀ =
        ∑ y : κ × γ, (P y) ^ 2 - (1 / (p : ℝ) ^ d) * ∑ x₀ : κ, (ν x₀) ^ 2 := by
      dsimp only [E]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hdis_sq]; ring
    linarith
  let bad := Finset.univ.filter (fun x₀ : κ => ¬ (∑ c : γ, (μ x₀ c) ^ 2 ≤ (1 + εc / η) / (p : ℝ) ^ d))
  have hbad_le : ∑ x₀ ∈ bad, (ν x₀) ^ 2 ≤ η * ∑ x₀ : κ, (ν x₀) ^ 2 := by
    rcases eq_or_lt_of_le hεc with rfl | hεc_pos
    · have hbad_zero : ∑ x₀ ∈ bad, (ν x₀) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun x₀ hx => ?_
        by_contra hne
        have hν_pos : 0 < ν x₀ :=
          lt_of_le_of_ne (Finset.sum_nonneg fun c _ => hP (x₀, c)) (by
            intro hz; exact hne (by simp [← hz]))
        have hE_gt : 0 < E x₀ := by
          have := not_le.mp (Finset.mem_filter.mp hx).2
          dsimp only [E]; rw [zero_div, add_zero] at this; linarith
        have hpos_term : 0 < (ν x₀) ^ 2 * E x₀ := mul_pos (pow_pos hν_pos 2) hE_gt
        have hle_sum : (ν x₀) ^ 2 * E x₀ ≤ ∑ x : κ, (ν x) ^ 2 * E x :=
          Finset.single_le_sum (f := fun x => (ν x) ^ 2 * E x) (fun x _ => by
            by_cases hx0 : ν x = 0
            · rw [hx0]; norm_num
            · exact mul_nonneg (sq_nonneg _) (hE_nn x (lt_of_le_of_ne
                (Finset.sum_nonneg fun c _ => hP (x, c)) (Ne.symm hx0)))) (Finset.mem_univ x₀)
        simp only [zero_div, zero_mul] at hsum_E
        linarith
      rw [hbad_zero]; exact mul_nonneg hη.le hcoarse_pos.le
    · have hcoef_pos : 0 < εc / (η * (p : ℝ) ^ d) := div_pos hεc_pos (mul_pos hη hpd_pos)
      have hmarkov : (εc / (η * (p : ℝ) ^ d)) * ∑ x₀ ∈ bad, (ν x₀) ^ 2 ≤
          ∑ x₀ : κ, (ν x₀) ^ 2 * E x₀ := by
        rw [Finset.mul_sum]
        calc ∑ x₀ ∈ bad, (εc / (η * (p : ℝ) ^ d)) * (ν x₀) ^ 2
            ≤ ∑ x₀ ∈ bad, (ν x₀) ^ 2 * E x₀ := Finset.sum_le_sum fun x₀ hx => by
                have hgt := not_le.mp (Finset.mem_filter.mp hx).2
                have hE_ge : εc / (η * (p : ℝ) ^ d) ≤ E x₀ := by
                  dsimp only [E]
                  have : (1 + εc / η) / (p : ℝ) ^ d - 1 / (p : ℝ) ^ d =
                      εc / (η * (p : ℝ) ^ d) := by field_simp [hη.ne', hpd_pos.ne']; ring
                  linarith
                linarith [mul_le_mul_of_nonneg_left hE_ge (sq_nonneg (ν x₀))]
          _ ≤ ∑ x₀ : κ, (ν x₀) ^ 2 * E x₀ := Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _) fun x _ _ => by
                  by_cases hx0 : ν x = 0
                  · rw [hx0]; norm_num
                  · exact mul_nonneg (sq_nonneg _) (hE_nn x (lt_of_le_of_ne
                      (Finset.sum_nonneg fun c _ => hP (x, c)) (Ne.symm hx0)))
      have hmul : (εc / (η * (p : ℝ) ^ d)) * ∑ x₀ ∈ bad, (ν x₀) ^ 2 ≤
          (εc / (η * (p : ℝ) ^ d)) * (η * ∑ x₀ : κ, (ν x₀) ^ 2) := by
        calc (εc / (η * (p : ℝ) ^ d)) * ∑ x₀ ∈ bad, (ν x₀) ^ 2
            ≤ (εc / (p : ℝ) ^ d) * ∑ x₀ : κ, (ν x₀) ^ 2 := hmarkov.trans hsum_E
          _ = (εc / (η * (p : ℝ) ^ d)) * (η * ∑ x₀ : κ, (ν x₀) ^ 2) := by
                field_simp [hη.ne', hpd_pos.ne']
      exact le_of_mul_le_mul_left hmul hcoef_pos
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x₀ : κ => ∑ c : γ, (μ x₀ c) ^ 2 ≤ (1 + εc / η) / (p : ℝ) ^ d)
    (fun x₀ => (ν x₀) ^ 2)
  rw [le_div_iff₀ hcoarse_pos]
  linarith

/-! ## 3. Exact `SB #677` Zero-Carry Maximal-Excess vs. Uniform-Carry Zero-Excess Contrast -/

/-- **Zero-carry maximal-excess contrast (`SB #677`):** if each coarse fibre `x₀` puts all mass
`ν x₀` on a single deterministic carry `f x₀`, then `carryEnergy = (1 - 1 / p^d) * coarseEnergy`
(i.e. `CSR_2 = p^d - 1` identically, maximal possible!). -/
theorem sb677_zero_carry_shell_ratio_eq_max {κ γ : Type*} [Fintype κ] [Fintype γ]
    (ν : κ → ℝ) (f : κ → γ) (p d : ℕ) :
    let P : κ × γ → ℝ := fun y => if y.2 = f y.1 then ν y.1 else 0
    ∑ y : κ × γ, (P y) ^ 2 - (1 / (p : ℝ) ^ d) * ∑ x₀ : κ, (ν x₀) ^ 2 =
      (1 - 1 / (p : ℝ) ^ d) * ∑ x₀ : κ, (ν x₀) ^ 2 := by
  intro P
  have hsum : ∑ y : κ × γ, (P y) ^ 2 = ∑ x₀ : κ, (ν x₀) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₀ _ => by
      dsimp only [P]
      rw [Finset.sum_eq_single (f x₀)]
      · simp
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ (f x₀)) h
  rw [hsum]; ring

/-- **Uniform-carry zero-excess contrast:** if `P(x₀, c) = ν(x₀) / p^d` on a fibre of size `p^d`,
then `carryEnergy = 0` (`CSR_2 = 0` identically). -/
theorem uniform_carry_shell_ratio_eq_zero {κ γ : Type*} [Fintype κ] [Fintype γ]
    (ν : κ → ℝ) {p d : ℕ} (hp : 1 ≤ p) (hcard : Fintype.card γ = p ^ d) :
    let P : κ × γ → ℝ := fun y => ν y.1 / (p : ℝ) ^ d
    ∑ y : κ × γ, (P y) ^ 2 - (1 / (p : ℝ) ^ d) * ∑ x₀ : κ, (ν x₀) ^ 2 = 0 := by
  intro P
  have hpd_ne : (p : ℝ) ^ d ≠ 0 := (pow_pos (Nat.cast_pos.mpr (by omega)) d).ne'
  have hsum : ∑ y : κ × γ, (P y) ^ 2 = (1 / (p : ℝ) ^ d) * ∑ x₀ : κ, (ν x₀) ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₀ _ => by
      dsimp only [P]
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      push_cast; field_simp [hpd_ne]
  rw [hsum, sub_self]

/-! ## 4. Non-Vacuity Witnesses (`example : ∃ ...`) -/

/-- Non-vacuity witness for additive carry-shell Parseval Pythagoras on `ZMod (3 ^ (1 + 1))`. -/
example :
    ∃ P : ZMod (3 ^ (1 + 1)) → ℝ,
      (∀ y, 0 ≤ P y) ∧
      0 < ∑ y : ZMod (3 ^ (1 + 1)), (P y) ^ 2 -
        (1 / (3 : ℝ) ^ 1) * ∑ x₀ : ZMod (3 ^ 1), (coarseMarginal 3 1 1 P x₀) ^ 2 := by
  let P : ZMod (3 ^ (1 + 1)) → ℝ := fun y => if y = 0 then 1 else 0
  refine ⟨P, fun y => by dsimp only [P]; split_ifs <;> norm_num, ?_⟩
  have h1 : ∑ y : ZMod (3 ^ (1 + 1)), (P y) ^ 2 = 1 := by
    dsimp only [P]; rw [Finset.sum_eq_single 0]
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have h2 : ∑ x₀ : ZMod (3 ^ 1), (coarseMarginal 3 1 1 P x₀) ^ 2 = 1 := by
    have hcm : ∀ x₀ : ZMod (3 ^ 1), coarseMarginal 3 1 1 P x₀ = if x₀ = 0 then 1 else 0 := fun x₀ => by
      unfold coarseMarginal; dsimp only [P]
      split_ifs with hx
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp [hx]⟩) h
      · exact Finset.sum_eq_zero fun y hy => by
          have hy0 : y ≠ 0 := fun h0 => hx (by
            have := (Finset.mem_filter.mp hy).2; rw [h0, map_zero] at this; exact this.symm)
          simp [hy0]
    simp_rw [hcm]; rw [Finset.sum_eq_single 0]
    · simp
    · intro x₀ _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ 0) h
  rw [h1, h2]; norm_num

/-- Non-vacuity witness for multiplicative Dirichlet-character carry-shell Pythagoras on
`(ZMod (3 ^ (1 + 1)))ˣ` (`p = 3, b = 1, d = 1`). -/
example :
    ∃ P : (ZMod (3 ^ (1 + 1)))ˣ → ℝ,
      ∑ y : (ZMod (3 ^ (1 + 1)))ˣ, (P y) ^ 2 -
        (1 / (3 : ℝ) ^ 1) * ∑ x₀ : (ZMod (3 ^ 1))ˣ, (unitCoarseMarginal 3 1 1 P x₀) ^ 2 =
      (1 / (Fintype.card (ZMod (3 ^ (1 + 1)))ˣ : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (3 ^ (1 + 1)) =>
          ¬ isCoarseChar 3 1 1 χ), ‖mulCharFT P χ‖ ^ 2 :=
  ⟨fun y => if y = 1 then 1 else 0,
    mul_carry_shell_parseval_pythagoras Nat.prime_three (by norm_num) _⟩

/-- Non-vacuity witness for `carry_shell_ratio_markov_good_parents` with `p = 3, d = 1, ε_c = 1/2,
η = 1/2` and uniform carry law on `Fin 2 × Fin 3`. -/
example :
    ∃ (P : Fin 2 × Fin 3 → ℝ),
      (∀ y, 0 ≤ P y) ∧
      0 < ∑ x₀ : Fin 2, (∑ c : Fin 3, P (x₀, c)) ^ 2 ∧
      (1 - (1 / 2 : ℝ)) ≤
        (∑ x₀ ∈ Finset.univ.filter (fun x₀ : Fin 2 =>
          ∑ c : Fin 3, (P (x₀, c) / ∑ c' : Fin 3, P (x₀, c')) ^ 2 ≤
            (1 + (1 / 2 : ℝ) / (1 / 2 : ℝ)) / (3 : ℝ) ^ 1),
          (∑ c : Fin 3, P (x₀, c)) ^ 2) /
        (∑ x₀ : Fin 2, (∑ c : Fin 3, P (x₀, c)) ^ 2) := by
  let P : Fin 2 × Fin 3 → ℝ := fun _ => (1 : ℝ) / (3 : ℝ) ^ 1
  have hP : ∀ y, 0 ≤ P y := fun _ => by norm_num [P]
  have hcoarse : 0 < ∑ x₀ : Fin 2, (∑ c : Fin 3, P (x₀, c)) ^ 2 := by norm_num [P]
  have hcsr : (∑ y : Fin 2 × Fin 3, (P y) ^ 2 -
      (1 / (3 : ℝ) ^ 1) * ∑ x₀ : Fin 2, (∑ c : Fin 3, P (x₀, c)) ^ 2) ≤
      ((1 / 2 : ℝ) / (3 : ℝ) ^ 1) * ∑ x₀ : Fin 2, (∑ c : Fin 3, P (x₀, c)) ^ 2 := by
    norm_num [P]
  exact ⟨P, hP, hcoarse,
    carry_shell_ratio_markov_good_parents hP (by norm_num) (Fintype.card_fin 3)
      (by norm_num) (by norm_num) hcoarse hcsr⟩

/-! ## 5. Principal Theorem (`SB #714`) -/

/-- **Principal Theorem (`SB #714`, `KrasikovWindowedParsevalCarryShellCore`):**
Unconditional, non-closing Side-A Stage 2 `T0-L2` synthesis
(`collatz_conjecture_closed = false`; pure `Finset`/`Real`/`Complex`/`ZMod`, zero circular
bridges) packaging:
1. Exact additive coarse-vs-carry Parseval Pythagoras on `ZMod (p ^ (b + d))`
   (`add_carry_shell_parseval_pythagoras`, `add_carry_shell_excess_nonneg`),
2. Exact multiplicative Dirichlet-character carry-shell Pythagoras on `(ZMod (p ^ (b + d)))ˣ`
   (`mul_carry_shell_parseval_pythagoras`),
3. Exact diagonal + off-diagonal word-collision split (`word_pushforward_l2_diag_offdiag`),
4. General-`(p, α)` windowed `q = 2` diagonal slack recovery (`general_windowed_q2_diag_bound`),
5. Unconditional four-regime `shannonCap` discrimination (`(3, 1) > 1`, `(5, 65/100) > 1`,
   `(3, 2) < 1`, `(5, 1) < 1`),
6. Carry-shell-ratio (`CSR_2 = p^d * carryEnergy / coarseEnergy`) transfer to weighted Rényi-2
   energy & Markov good-parent floor (`carry_shell_ratio_to_weighted_renyi2`,
   `carry_shell_ratio_markov_good_parents`), and
7. `SB #677` zero-carry maximal-excess (`p^d - 1`) vs. uniform-carry zero-excess (`0`) contrast. -/
theorem krasikov_windowed_parseval_carry_shell_core :
    (∀ (p b d : ℕ), 1 ≤ p → ∀ [NeZero (p ^ b)] [NeZero (p ^ (b + d))]
        (P : ZMod (p ^ (b + d)) → ℝ),
      ∑ y : ZMod (p ^ (b + d)), (P y) ^ 2 -
          (1 / (p : ℝ) ^ d) * ∑ x₀ : ZMod (p ^ b), (coarseMarginal p b d P x₀) ^ 2 =
        (1 / (p : ℝ) ^ (b + d)) *
          ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (p ^ (b + d)) => ¬ (p ^ d ∣ ξ.val)),
            ‖probAddFT (p ^ (b + d)) (fun y => (P y : ℂ)) ξ‖ ^ 2) ∧
    (∀ (p b d : ℕ), p.Prime → 1 ≤ b → ∀ [NeZero (p ^ b)] [NeZero (p ^ (b + d))]
        (P : (ZMod (p ^ (b + d)))ˣ → ℝ),
      ∑ y : (ZMod (p ^ (b + d)))ˣ, (P y) ^ 2 -
          (1 / (p : ℝ) ^ d) * ∑ x₀ : (ZMod (p ^ b))ˣ, (unitCoarseMarginal p b d P x₀) ^ 2 =
        (1 / (Fintype.card (ZMod (p ^ (b + d)))ˣ : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (p ^ (b + d)) =>
            ¬ isCoarseChar p b d χ), ‖mulCharFT P χ‖ ^ 2) ∧
    (∀ (p K b d : ℕ), 2 ≤ p → 1 ≤ K → ∀ (α J : ℝ), 0 < α →
      let q0 := (2 : ℝ) ^ (-α)
      let Wlow := Finset.univ.filter (fun w : Fin b → Fin K => (b : ℝ) / (1 - q0) - J ≤ (wordSum w : ℝ))
      let wProb : (Fin b → Fin K) → ℝ := fun w => (1 - q0) ^ b * q0 ^ (wordSum w - b)
      (p : ℝ) ^ (b + d) * ∑ w ∈ Wlow, (wProb w) ^ 2 ≤
        q0 ^ (-J) * (p : ℝ) ^ ((d : ℝ) - (shannonCap p α - 1) * (b : ℝ))) ∧
    (1 < shannonCap 3 1 ∧ 1 < shannonCap 5 (65 / 100) ∧
      shannonCap 3 2 < 1 ∧ shannonCap 5 1 < 1) ∧
    (∀ (κ γ : Type*) [Fintype κ] [Fintype γ] (P : κ × γ → ℝ),
      (∀ y, 0 ≤ P y) → ∀ (p d : ℕ), 1 ≤ p → Fintype.card γ = p ^ d →
      ∀ (εc η : ℝ), 0 ≤ εc → 0 < η →
      0 < ∑ x₀ : κ, (∑ c : γ, P (x₀, c)) ^ 2 →
      (∑ y : κ × γ, (P y) ^ 2 -
          (1 / (p : ℝ) ^ d) * ∑ x₀ : κ, (∑ c : γ, P (x₀, c)) ^ 2) ≤
        (εc / (p : ℝ) ^ d) * ∑ x₀ : κ, (∑ c : γ, P (x₀, c)) ^ 2 →
      let ν : κ → ℝ := fun x₀ => ∑ c : γ, P (x₀, c)
      let μ : κ → γ → ℝ := fun x₀ c => P (x₀, c) / ν x₀
      (∑ x₀ : κ, (ν x₀) ^ 2 * ∑ c : γ, (μ x₀ c) ^ 2) / (∑ x₀ : κ, (ν x₀) ^ 2) ≤
        (1 + εc) / (p : ℝ) ^ d ∧
      1 - η ≤ (∑ x₀ ∈ Finset.univ.filter (fun x₀ : κ =>
          ∑ c : γ, (μ x₀ c) ^ 2 ≤ (1 + εc / η) / (p : ℝ) ^ d), (ν x₀) ^ 2) /
        (∑ x₀ : κ, (ν x₀) ^ 2)) ∧
    (∀ (κ γ : Type*) [Fintype κ] [Fintype γ] (ν : κ → ℝ) (f : κ → γ) (p d : ℕ),
      1 ≤ p → Fintype.card γ = p ^ d →
      (∑ y : κ × γ, (if y.2 = f y.1 then ν y.1 else 0) ^ 2 -
          (1 / (p : ℝ) ^ d) * ∑ x₀ : κ, (ν x₀) ^ 2 =
        (1 - 1 / (p : ℝ) ^ d) * ∑ x₀ : κ, (ν x₀) ^ 2) ∧
      (∑ y : κ × γ, (ν y.1 / (p : ℝ) ^ d) ^ 2 -
          (1 / (p : ℝ) ^ d) * ∑ x₀ : κ, (ν x₀) ^ 2 = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p b d hp _ _ P; exact add_carry_shell_parseval_pythagoras hp P
  · intro p b d hp hb _ _ P; exact mul_carry_shell_parseval_pythagoras hp hb P
  · intro p K b d hp hK α J hα; exact (general_windowed_q2_diag_bound hp hK hα).2
  · exact ⟨shannonCap_four_regime_discrimination.2.1,
      shannonCap_four_regime_discrimination.2.2.1,
      shannonCap_four_regime_discrimination.2.2.2.1,
      shannonCap_four_regime_discrimination.2.2.2.2⟩
  · intro κ γ _ _ P hP p d hp hcard εc η hεc hη hcoarse hcsr
    exact ⟨carry_shell_ratio_to_weighted_renyi2 hP hcoarse hcsr,
      carry_shell_ratio_markov_good_parents hP hp hcard hεc hη hcoarse hcsr⟩
  · intro κ γ _ _ ν f p d hp hcard
    exact ⟨sb677_zero_carry_shell_ratio_eq_max ν f p d,
      uniform_carry_shell_ratio_eq_zero ν hp hcard⟩

end CollatzAnalytic.KrasikovWindowedParsevalCarryShellCore

/- APAF Bioinformatics | KrasikovWindowedParsevalCarryShellCore.lean | Approved | 2026-12-28 -/