/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.SpitzerBallotCore
import CollatzAnalytic.SpitzerBallotRenewalAndMeanderBound
import CollatzAnalytic.LowPassFourierCore
import CollatzAnalytic.SwapHypercubeCore

/-!
# Zero-Stirling `L^(-3/2)` Spitzer Ballot Lower Bound & Cramér Slope Constants

Supports `CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore`:
1. **`ballotWords_card_eq_ballotWordCount`:** Identifies Fourier `ballotWords L` with
   combinatorial `ballotPosWords L` from `SpitzerBallotCore`.
2. **`cramerP0`, `cramerQ0`, & `cramer_ballot_tilt_ge_two_pow_neg_binEntropy`:**
   Exact slope constants `p₀ = log 2 / log 3 ∈ (3 / 5, 2 / 3)` and pointwise strict-ballot tilt
   inequality `2 ^ (-(H₂(p₀) * L)) ≤ p₀ ^ A * q₀ ^ (L - A)` for all `2 ^ L < 3 ^ A`.
3. **`spitzer_ballot_k_inv_three_halves_lower_bound`:**
   Zero-Stirling `Ω(L^(-3/2) * 2^(H₂(p₀) * L))` lower bound directly from
   `spitzer_irrational_ballot_integer_convolution` via Binomial variance induction
   and unimodal Chebyshev concentration at `⌊(L + 1) * p₀⌋`.
-/

namespace CollatzAnalytic.SpitzerBallotLowerBoundCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.SwapHypercubeCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.SpitzerBallotRenewalAndMeanderBound

/-! ## 1. Ballot Word Correspondence -/

lemma finOnesPrefix_eq_onesTotal_extendWord {L t : ℕ} (ht : t ≤ L) (w : Fin L → Bool) :
    finOnesPrefix t w = onesTotal t (extendWord L w) := by
  have h1 : finOnesPrefix t w = onesTotal t (fun k => if hk : k < L then w ⟨k, hk⟩ else false) := by
    unfold finOnesPrefix onesTotal
    refine Finset.card_bij (fun i _ => i.val)
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_range, true_and] at hi ⊢
        refine ⟨hi.1, ?_⟩
        simp only [i.isLt, ↓reduceDIte, Fin.eta]
        exact hi.2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun k hk => by
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        refine ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1, ?_⟩, rfl⟩
        have hkL : k < L := by omega
        have hb := hk.2
        simp only [hkL, ↓reduceDIte] at hb
        exact hb)
  rw [h1]
  refine onesTotal_congr fun k hk => ?_
  have hkL : k < L := lt_of_lt_of_le hk ht
  simp [extendWord, hkL]

theorem ballotWords_eq_ballotPosWords (L : ℕ) :
    ballotWords L = ballotPosWords L := by
  ext w
  simp only [ballotWords, ballotPosWords, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h t ht1 htL
    have ht' : t - 1 < L := by omega
    have hb := h ⟨t - 1, ht'⟩
    have hidx : (⟨t - 1, ht'⟩ : Fin L).val + 1 = t := by simp only; omega
    rw [hidx, Nat.mul_one] at hb
    rw [finOnesPrefix_eq_onesTotal_extendWord htL]
    simpa [Nat.mul_one] using hb
  · intro h ⟨i, hi⟩
    have hi1 : 1 ≤ i + 1 := by omega
    have hiL : i + 1 ≤ L := by omega
    have hb := h (i + 1) hi1 hiL
    rw [finOnesPrefix_eq_onesTotal_extendWord hiL] at hb
    simpa [Nat.mul_one] using hb

theorem ballotWords_card_eq_ballotWordCount (L : ℕ) :
    (ballotWords L).card = ballotWordCount L := by
  rw [ballotWords_eq_ballotPosWords, ballotWordCount]

/-! ## 2. Cramér Slope Constants & Pointwise Strict-Ballot Tilt -/

/-- Exact Cramér ballot slope `p₀ = log 2 / log 3`. -/
noncomputable def cramerP0 : ℝ := Real.log 2 / Real.log 3

/-- Complementary Cramér slope `q₀ = 1 - log 2 / log 3`. -/
noncomputable def cramerQ0 : ℝ := 1 - cramerP0

lemma cramerP0_bounds : (3 / 5 : ℝ) < cramerP0 ∧ cramerP0 < 2 / 3 := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl1 : 3 * Real.log 3 < 5 * Real.log 2 := by
    have h := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 3 < 2 ^ 5)
    rw [Real.log_pow, Real.log_pow] at h; simpa using h
  have hl2 : 3 * Real.log 2 < 2 * Real.log 3 := by
    have h := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ 3 < 3 ^ 2)
    rw [Real.log_pow, Real.log_pow] at h; simpa using h
  unfold cramerP0
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hlog3_pos]; linarith
  · rw [div_lt_div_iff₀ hlog3_pos (by norm_num)]; linarith

lemma cramerQ0_bounds : (1 / 3 : ℝ) < cramerQ0 ∧ cramerQ0 < 2 / 5 := by
  unfold cramerQ0; rcases cramerP0_bounds with ⟨hlo, hhi⟩; constructor <;> linarith

lemma cramerP0_pos : 0 < cramerP0 := by linarith [cramerP0_bounds.1]

lemma cramerQ0_pos : 0 < cramerQ0 := by linarith [cramerQ0_bounds.1]

lemma cramerP0_add_cramerQ0 : cramerP0 + cramerQ0 = 1 := by unfold cramerQ0; ring

lemma one_fifth_le_three_p0_q0sq : (1 / 5 : ℝ) ≤ 3 * cramerP0 * cramerQ0 ^ 2 := by
  have hp := cramerP0_bounds.1; have hq := cramerQ0_bounds.1; nlinarith

lemma one_fifth_le_three_p0sq_q0 : (1 / 5 : ℝ) ≤ 3 * cramerP0 ^ 2 * cramerQ0 := by
  have hp := cramerP0_bounds.1; have hq := cramerQ0_bounds.1; nlinarith

lemma two_pow_neg_binEntropy_eq (L : ℕ) :
    (2 : ℝ) ^ (-(binEntropy cramerP0 * (L : ℝ))) = (cramerP0 ^ cramerP0 * cramerQ0 ^ cramerQ0) ^ L := by
  have hp_pos : 0 < cramerP0 := cramerP0_pos
  have hq_pos : 0 < cramerQ0 := cramerQ0_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbase : (2 : ℝ) ^ (-binEntropy cramerP0) = cramerP0 ^ cramerP0 * cramerQ0 ^ cramerQ0 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos hp_pos, Real.rpow_def_of_pos hq_pos, ← Real.exp_add]
    congr 1
    unfold binEntropy cramerQ0
    field_simp [hlog2.ne']
    ring
  calc (2 : ℝ) ^ (-(binEntropy cramerP0 * (L : ℝ)))
      = (2 : ℝ) ^ ((-binEntropy cramerP0) * (L : ℝ)) := by congr 1; ring
    _ = ((2 : ℝ) ^ (-binEntropy cramerP0)) ^ (L : ℝ) := Real.rpow_mul (by norm_num) (-binEntropy cramerP0) (L : ℝ)
    _ = (cramerP0 ^ cramerP0 * cramerQ0 ^ cramerQ0) ^ (L : ℝ) := by rw [hbase]
    _ = (cramerP0 ^ cramerP0 * cramerQ0 ^ cramerQ0) ^ L := Real.rpow_natCast _ L

lemma two_pow_neg_binEntropy_factorisation (L : ℕ) :
    (2 : ℝ) ^ (-(binEntropy cramerP0 * (L : ℝ))) =
      cramerQ0 ^ (L : ℝ) * (cramerP0 / cramerQ0) ^ (cramerP0 * (L : ℝ)) := by
  have hp_pos := cramerP0_pos
  have hq_pos := cramerQ0_pos
  rw [two_pow_neg_binEntropy_eq, ← Real.rpow_natCast (cramerP0 ^ cramerP0 * cramerQ0 ^ cramerQ0) L,
    Real.mul_rpow (Real.rpow_pos_of_pos hp_pos _).le (Real.rpow_pos_of_pos hq_pos _).le,
    ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hq_pos.le,
    Real.div_rpow hp_pos.le hq_pos.le]
  have hsum : cramerP0 * (L : ℝ) + cramerQ0 * (L : ℝ) = (L : ℝ) := by
    have : cramerP0 + cramerQ0 = 1 := cramerP0_add_cramerQ0
    calc cramerP0 * (L : ℝ) + cramerQ0 * (L : ℝ) = (cramerP0 + cramerQ0) * (L : ℝ) := by ring
      _ = (L : ℝ) := by rw [this, one_mul]
  have hq_prod : cramerQ0 ^ (L : ℝ) = cramerQ0 ^ (cramerP0 * (L : ℝ)) * cramerQ0 ^ (cramerQ0 * (L : ℝ)) := by
    rw [← Real.rpow_add hq_pos, hsum]
  rw [hq_prod]
  field_simp [(Real.rpow_pos_of_pos hq_pos _).ne']

lemma cramer_pow_factorisation {L A : ℕ} (hAL : A ≤ L) :
    cramerP0 ^ A * cramerQ0 ^ (L - A) =
      cramerQ0 ^ (L : ℝ) * (cramerP0 / cramerQ0) ^ (A : ℝ) := by
  have hp_pos := cramerP0_pos
  have hq_pos := cramerQ0_pos
  rw [← Real.rpow_natCast cramerP0 A, ← Real.rpow_natCast cramerQ0 (L - A), Nat.cast_sub hAL,
    Real.div_rpow hp_pos.le hq_pos.le, Real.rpow_sub hq_pos]
  field_simp [(Real.rpow_pos_of_pos hq_pos _).ne']

lemma cramer_ballot_tilt_ge_two_pow_neg_binEntropy {L A : ℕ} (hAL : A ≤ L)
    (hpow : 2 ^ L < 3 ^ A) :
    (2 : ℝ) ^ (-(binEntropy cramerP0 * (L : ℝ))) ≤ cramerP0 ^ A * cramerQ0 ^ (L - A) := by
  have hq_pos := cramerQ0_pos
  have hq_le_p : cramerQ0 ≤ cramerP0 := by linarith [cramerP0_bounds.1, cramerQ0_bounds.2]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hpow_r : (2 : ℝ) ^ L < (3 : ℝ) ^ A := by exact_mod_cast hpow
  have hlog_lt : (L : ℝ) * Real.log 2 < (A : ℝ) * Real.log 3 := by
    have hl := Real.log_lt_log (by positivity) hpow_r
    rw [Real.log_pow, Real.log_pow] at hl
    exact hl
  have hLp_lt_A : cramerP0 * (L : ℝ) ≤ (A : ℝ) := by
    unfold cramerP0
    rw [div_mul_eq_mul_div, div_le_iff₀ hlog3]
    linarith
  rw [two_pow_neg_binEntropy_factorisation, cramer_pow_factorisation hAL]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ((one_le_div hq_pos).mpr hq_le_p) hLp_lt_A)
    (Real.rpow_pos_of_pos hq_pos _).le

/-! ## 3. Zero-Stirling `L^(-3/2)` Spitzer Ballot Lower Bound -/

private lemma binom_sum_one (n : ℕ) (p q : ℝ) (hpq : p + q = 1) :
    ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * p ^ j * q ^ (n - j) = 1 := by
  have h := (Commute.all p q).add_pow n
  rw [hpq, one_pow] at h
  calc ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * p ^ j * q ^ (n - j)
      = ∑ j ∈ Finset.range (n + 1), p ^ j * q ^ (n - j) * (Nat.choose n j : ℝ) :=
        Finset.sum_congr rfl fun _ _ => by ring
    _ = 1 := h.symm

private lemma binom_sum_mean (n : ℕ) (p q : ℝ) (hpq : p + q = 1) :
    ∑ j ∈ Finset.range (n + 1), (j : ℝ) * ((Nat.choose n j : ℝ) * p ^ j * q ^ (n - j)) =
      (n : ℝ) * p := by
  rcases n with _ | m
  · simp
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        ((j + 1 : ℕ) : ℝ) * ((Nat.choose (m + 1) (j + 1) : ℝ) * p ^ (j + 1) * q ^ (m + 1 - (j + 1))) =
          ((m + 1 : ℕ) : ℝ) * p * ((Nat.choose m j : ℝ) * p ^ j * q ^ (m - j)) := by
      intro j _
      have hc := (Nat.add_one_mul_choose_eq m j).symm
      have hcr : (Nat.choose (m + 1) (j + 1) : ℝ) * ((j : ℝ) + 1) =
          ((m : ℝ) + 1) * (Nat.choose m j : ℝ) := by exact_mod_cast hc
      rw [show m + 1 - (j + 1) = m - j by omega, pow_succ p j]
      push_cast; linear_combination (p ^ j * q ^ (m - j) * p) * hcr
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, binom_sum_one m p q hpq, mul_one]

private lemma binom_sum_second_falling (n : ℕ) (p q : ℝ) (hpq : p + q = 1) :
    ∑ j ∈ Finset.range (n + 1),
        (j : ℝ) * ((j : ℝ) - 1) * ((Nat.choose n j : ℝ) * p ^ j * q ^ (n - j)) =
      (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 := by
  rcases n with _ | _ | m
  · simp
  · simp [Finset.sum_range_succ]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hterm : ∀ j ∈ Finset.range (m + 1),
        ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) *
          ((Nat.choose (m + 2) (j + 2) : ℝ) * p ^ (j + 2) * q ^ (m + 2 - (j + 2))) =
          ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * p ^ 2 *
            ((Nat.choose m j : ℝ) * p ^ j * q ^ (m - j)) := by
      intro j _
      have hc1 := (Nat.add_one_mul_choose_eq (m + 1) (j + 1)).symm
      have hc2 := (Nat.add_one_mul_choose_eq m j).symm
      have h1r : (Nat.choose (m + 2) (j + 2) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1) =
          (((m + 1 : ℕ) : ℝ) + 1) * (Nat.choose (m + 1) (j + 1) : ℝ) := by exact_mod_cast hc1
      have h2r : (Nat.choose (m + 1) (j + 1) : ℝ) * ((j : ℝ) + 1) =
          ((m : ℝ) + 1) * (Nat.choose m j : ℝ) := by exact_mod_cast hc2
      have hcr : (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1)) * (Nat.choose (m + 2) (j + 2) : ℝ) =
          (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1)) * (Nat.choose m j : ℝ) := by
        push_cast at h1r h2r ⊢
        calc (((j : ℝ) + 2) * (((j : ℝ) + 2) - 1)) * (Nat.choose (m + 2) (j + 2) : ℝ)
            = ((j : ℝ) + 1) * ((Nat.choose (m + 2) (j + 2) : ℝ) * (((j : ℝ) + 1) + 1)) := by ring
          _ = ((j : ℝ) + 1) * ((((m : ℝ) + 1) + 1) * (Nat.choose (m + 1) (j + 1) : ℝ)) := by rw [h1r]
          _ = ((m : ℝ) + 2) * ((Nat.choose (m + 1) (j + 1) : ℝ) * ((j : ℝ) + 1)) := by ring
          _ = ((m : ℝ) + 2) * (((m : ℝ) + 1) * (Nat.choose m j : ℝ)) := by rw [h2r]
          _ = (((m : ℝ) + 2) * (((m : ℝ) + 2) - 1)) * (Nat.choose m j : ℝ) := by ring
      rw [show m + 2 - (j + 2) = m - j by omega, show p ^ (j + 2) = p ^ 2 * p ^ j by ring]
      linear_combination (p ^ j * q ^ (m - j) * p ^ 2) * hcr
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, binom_sum_one m p q hpq, mul_one]
    norm_num
    left; ring

lemma binom_sum_variance (n : ℕ) (p q : ℝ) (hpq : p + q = 1) :
    ∑ j ∈ Finset.range (n + 1),
        ((j : ℝ) - (n : ℝ) * p) ^ 2 * ((Nat.choose n j : ℝ) * p ^ j * q ^ (n - j)) =
      (n : ℝ) * p * q := by
  have h1 := binom_sum_one n p q hpq
  have h2 := binom_sum_mean n p q hpq
  have h3 := binom_sum_second_falling n p q hpq
  have hexp : ∀ j ∈ Finset.range (n + 1),
      ((j : ℝ) - (n : ℝ) * p) ^ 2 * ((Nat.choose n j : ℝ) * p ^ j * q ^ (n - j)) =
        ((j : ℝ) * ((j : ℝ) - 1) * ((Nat.choose n j : ℝ) * p ^ j * q ^ (n - j))) +
          (1 - 2 * (n : ℝ) * p) * ((j : ℝ) * ((Nat.choose n j : ℝ) * p ^ j * q ^ (n - j))) +
          ((n : ℝ) * p) ^ 2 * ((Nat.choose n j : ℝ) * p ^ j * q ^ (n - j)) := by
    intro j _; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, h3, h2, h1]
  have hq : q = 1 - p := by linarith
  rw [hq]; ring

lemma binom_walk_up {L : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hmL : Nat.floor (((L : ℝ) + 1) * p) ≤ L) :
    ∀ k j : ℕ, j + k ≤ Nat.floor (((L : ℝ) + 1) * p) →
      (Nat.choose L j : ℝ) * p ^ j * q ^ (L - j) ≤
        (Nat.choose L (j + k) : ℝ) * p ^ (j + k) * q ^ (L - (j + k))
  | 0, j, _ => by simp
  | k + 1, j, hjk => by
      let m := Nat.floor (((L : ℝ) + 1) * p)
      have hm_le_r : (m : ℝ) ≤ ((L : ℝ) + 1) * p := Nat.floor_le (by positivity)
      have hjm : j + k < m := by omega
      have hjL : j + k < L := lt_of_lt_of_le hjm hmL
      have hjp1 : (j + k : ℝ) + 1 ≤ ((L : ℝ) + 1) * p :=
        le_trans (by exact_mod_cast hjm) hm_le_r
      have hcr : (Nat.choose L (j + k + 1) : ℝ) * (((j + k : ℕ) : ℝ) + 1) =
          (Nat.choose L (j + k) : ℝ) * ((L : ℝ) - ((j + k : ℕ) : ℝ)) := by
        have hc := Nat.choose_succ_right_eq L (j + k)
        have hcr' : (Nat.choose L (j + k + 1) : ℝ) * (((j + k : ℕ) : ℝ) + 1) =
            (Nat.choose L (j + k) : ℝ) * ((L - (j + k) : ℕ) : ℝ) := by exact_mod_cast hc
        rwa [Nat.cast_sub hjL.le] at hcr'
      have hq_eq : q = 1 - p := by linarith
      have hqp_ineq : (((j + k : ℕ) : ℝ) + 1) * q ≤ ((L : ℝ) - ((j + k : ℕ) : ℝ)) * p := by
        rw [hq_eq]; push_cast at hjp1 ⊢; nlinarith
      have hdiv : (((j + k : ℕ) : ℝ) + 1) * (q * (Nat.choose L (j + k) : ℝ)) ≤
          (((j + k : ℕ) : ℝ) + 1) * (p * (Nat.choose L (j + k + 1) : ℝ)) := by
        calc (((j + k : ℕ) : ℝ) + 1) * (q * (Nat.choose L (j + k) : ℝ))
            = ((((j + k : ℕ) : ℝ) + 1) * q) * (Nat.choose L (j + k) : ℝ) := by ring
          _ ≤ (((L : ℝ) - ((j + k : ℕ) : ℝ)) * p) * (Nat.choose L (j + k) : ℝ) :=
              mul_le_mul_of_nonneg_right hqp_ineq (Nat.cast_nonneg _)
          _ = p * ((Nat.choose L (j + k) : ℝ) * ((L : ℝ) - ((j + k : ℕ) : ℝ))) := by ring
          _ = p * ((Nat.choose L (j + k + 1) : ℝ) * (((j + k : ℕ) : ℝ) + 1)) := by rw [hcr]
          _ = _ := by ring
      have hqp : q * (Nat.choose L (j + k) : ℝ) ≤ p * (Nat.choose L (j + k + 1) : ℝ) :=
        le_of_mul_le_mul_left hdiv (by positivity : (0 : ℝ) < ((j + k : ℕ) : ℝ) + 1)
      have hstep : (Nat.choose L (j + k) : ℝ) * p ^ (j + k) * q ^ (L - (j + k)) ≤
          (Nat.choose L (j + k + 1) : ℝ) * p ^ (j + k + 1) * q ^ (L - (j + k + 1)) := by
        rw [show L - (j + k) = (L - (j + k + 1)) + 1 by omega, pow_succ q (L - (j + k + 1)),
          pow_succ p (j + k)]
        calc (Nat.choose L (j + k) : ℝ) * p ^ (j + k) * (q ^ (L - (j + k + 1)) * q)
            = (q * (Nat.choose L (j + k) : ℝ)) * (p ^ (j + k) * q ^ (L - (j + k + 1))) := by ring
          _ ≤ (p * (Nat.choose L (j + k + 1) : ℝ)) * (p ^ (j + k) * q ^ (L - (j + k + 1))) :=
              mul_le_mul_of_nonneg_right hqp (mul_nonneg (pow_nonneg hp.le _) (pow_nonneg hq.le _))
          _ = _ := by ring
      have ih := binom_walk_up hp hq hpq hmL k j (by omega)
      rw [show j + (k + 1) = j + k + 1 by omega]
      exact le_trans ih hstep

lemma binom_step_down_above_mode {L j : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hmj : Nat.floor (((L : ℝ) + 1) * p) ≤ j) (hjL : j < L) :
    (Nat.choose L (j + 1) : ℝ) * p ^ (j + 1) * q ^ (L - (j + 1)) ≤
      (Nat.choose L j : ℝ) * p ^ j * q ^ (L - j) := by
  let m := Nat.floor (((L : ℝ) + 1) * p)
  have hjp1 : ((L : ℝ) + 1) * p < (((j : ℕ) : ℝ) + 1) := by
    have hm1 : ((L : ℝ) + 1) * p < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm_le : (m : ℝ) ≤ (j : ℝ) := by dsimp [m]; exact_mod_cast hmj
    linarith
  have hcr : (Nat.choose L (j + 1) : ℝ) * ((j : ℝ) + 1) =
      (Nat.choose L j : ℝ) * ((L : ℝ) - (j : ℝ)) := by
    have hc := Nat.choose_succ_right_eq L j
    have hcr' : (Nat.choose L (j + 1) : ℝ) * ((j : ℝ) + 1) =
        (Nat.choose L j : ℝ) * ((L - j : ℕ) : ℝ) := by exact_mod_cast hc
    rwa [Nat.cast_sub hjL.le] at hcr'
  have hq_eq : q = 1 - p := by linarith
  have hpq_ineq : ((L : ℝ) - (j : ℝ)) * p ≤ ((j : ℝ) + 1) * q := by
    rw [hq_eq]; nlinarith
  have hdiv : ((j : ℝ) + 1) * (p * (Nat.choose L (j + 1) : ℝ)) ≤
      ((j : ℝ) + 1) * (q * (Nat.choose L j : ℝ)) := by
    calc ((j : ℝ) + 1) * (p * (Nat.choose L (j + 1) : ℝ))
        = p * ((Nat.choose L (j + 1) : ℝ) * ((j : ℝ) + 1)) := by ring
      _ = p * ((Nat.choose L j : ℝ) * ((L : ℝ) - (j : ℝ))) := by rw [hcr]
      _ = (((L : ℝ) - (j : ℝ)) * p) * (Nat.choose L j : ℝ) := by ring
      _ ≤ (((j : ℝ) + 1) * q) * (Nat.choose L j : ℝ) :=
          mul_le_mul_of_nonneg_right hpq_ineq (Nat.cast_nonneg _)
      _ = _ := by ring
  have hpq_le : p * (Nat.choose L (j + 1) : ℝ) ≤ q * (Nat.choose L j : ℝ) :=
    le_of_mul_le_mul_left hdiv (by positivity : (0 : ℝ) < (j : ℝ) + 1)
  rw [show L - j = (L - (j + 1)) + 1 by omega, pow_succ q (L - (j + 1)), pow_succ p j]
  calc (Nat.choose L (j + 1) : ℝ) * (p ^ j * p) * q ^ (L - (j + 1))
      = (p * (Nat.choose L (j + 1) : ℝ)) * (p ^ j * q ^ (L - (j + 1))) := by ring
    _ ≤ (q * (Nat.choose L j : ℝ)) * (p ^ j * q ^ (L - (j + 1))) :=
        mul_le_mul_of_nonneg_right hpq_le (mul_nonneg (pow_nonneg hp.le _) (pow_nonneg hq.le _))
    _ = _ := by ring

lemma binom_monotone_above_mode {L j₁ : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hmj : Nat.floor (((L : ℝ) + 1) * p) ≤ j₁) :
    ∀ k : ℕ, j₁ + k ≤ L →
      (Nat.choose L (j₁ + k) : ℝ) * p ^ (j₁ + k) * q ^ (L - (j₁ + k)) ≤
        (Nat.choose L j₁ : ℝ) * p ^ j₁ * q ^ (L - j₁)
  | 0, _ => by simp
  | k + 1, hkL => by
      have hstep := binom_step_down_above_mode (L := L) (j := j₁ + k) hp hq hpq (by omega) (by omega)
      have ih := binom_monotone_above_mode hp hq hpq hmj k (by omega)
      rw [show j₁ + (k + 1) = (j₁ + k) + 1 by omega]
      exact le_trans hstep ih

lemma binom_walk_down {L : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (k : ℕ) (hkL : Nat.floor (((L : ℝ) + 1) * p) + k ≤ L) :
    (Nat.choose L (Nat.floor (((L : ℝ) + 1) * p) + k) : ℝ) *
        p ^ (Nat.floor (((L : ℝ) + 1) * p) + k) *
        q ^ (L - (Nat.floor (((L : ℝ) + 1) * p) + k)) ≤
      (Nat.choose L (Nat.floor (((L : ℝ) + 1) * p)) : ℝ) *
        p ^ (Nat.floor (((L : ℝ) + 1) * p)) *
        q ^ (L - Nat.floor (((L : ℝ) + 1) * p)) :=
  binom_monotone_above_mode hp hq hpq le_rfl k hkL

lemma binom_unimodal_max_at_mode (L : ℕ) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    let m := Nat.floor (((L : ℝ) + 1) * p)
    m ≤ L ∧ ∀ j ≤ L,
      (Nat.choose L j : ℝ) * p ^ j * q ^ (L - j) ≤
        (Nat.choose L m : ℝ) * p ^ m * q ^ (L - m) := by
  intro m
  have hp1 : p < 1 := by linarith
  have hm_le : m ≤ L := by
    have hm_le_r : (m : ℝ) ≤ ((L : ℝ) + 1) * p := Nat.floor_le (by positivity)
    by_cases hL0 : L = 0
    · subst hL0
      simp only [Nat.cast_zero, zero_add, one_mul] at hm_le_r
      have : (m : ℝ) < 1 := by linarith
      exact (Nat.lt_one_iff.mp (by exact_mod_cast this)).le
    · have hm_lt : ((m : ℝ)) < (L : ℝ) + 1 := by nlinarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hm_lt)
  refine ⟨hm_le, fun j hjL => ?_⟩
  rcases le_or_gt j m with hjm | hmj
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hjm
    rw [hk]
    exact binom_walk_up hp hq hpq hm_le k j (by omega)
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hmj.le
    rw [hk] at hjL ⊢
    exact binom_walk_down hp hq hpq k hjL

lemma binom_mode_ge_three_div_twenty_sqrt (L : ℕ) (hL : 1 ≤ L) :
    (3 : ℝ) / (20 * Real.sqrt (L : ℝ)) ≤
      (Nat.choose L (Nat.floor (((L : ℝ) + 1) * cramerP0)) : ℝ) *
        cramerP0 ^ (Nat.floor (((L : ℝ) + 1) * cramerP0)) *
        cramerQ0 ^ (L - Nat.floor (((L : ℝ) + 1) * cramerP0)) := by
  let m := Nat.floor (((L : ℝ) + 1) * cramerP0)
  change (3 : ℝ) / (20 * Real.sqrt (L : ℝ)) ≤ (Nat.choose L m : ℝ) * cramerP0 ^ m * cramerQ0 ^ (L - m)
  let w : ℕ → ℝ := fun j => (Nat.choose L j : ℝ) * cramerP0 ^ j * cramerQ0 ^ (L - j)
  let I : Finset ℕ := (Finset.range (L + 1)).filter
    (fun j => ((j : ℝ) - (L : ℝ) * cramerP0) ^ 2 ≤ 4 * (L : ℝ) * cramerP0 * cramerQ0)
  have hw_nn : ∀ j, 0 ≤ w j := fun j =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg cramerP0_pos.le _))
      (pow_nonneg cramerQ0_pos.le _)
  have hvar := binom_sum_variance L cramerP0 cramerQ0 cramerP0_add_cramerQ0
  have hpos_v : 0 < (L : ℝ) * cramerP0 * cramerQ0 :=
    mul_pos (mul_pos (by exact_mod_cast hL) cramerP0_pos) cramerQ0_pos
  have hout : ∑ j ∈ (Finset.range (L + 1)) \ I, w j ≤ 1 / 4 := by
    have hle : ∀ j ∈ (Finset.range (L + 1)) \ I,
        (4 * (L : ℝ) * cramerP0 * cramerQ0) * w j ≤ ((j : ℝ) - (L : ℝ) * cramerP0) ^ 2 * w j := by
      intro j hj
      rw [Finset.mem_sdiff, Finset.mem_filter] at hj
      exact mul_le_mul_of_nonneg_right (le_of_not_ge fun hc => hj.2 ⟨hj.1, hc⟩) (hw_nn j)
    have hsum1 : (4 * (L : ℝ) * cramerP0 * cramerQ0) * ∑ j ∈ (Finset.range (L + 1)) \ I, w j ≤
        ∑ j ∈ (Finset.range (L + 1)) \ I, ((j : ℝ) - (L : ℝ) * cramerP0) ^ 2 * w j := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hle
    have hsum2 : ∑ j ∈ (Finset.range (L + 1)) \ I, ((j : ℝ) - (L : ℝ) * cramerP0) ^ 2 * w j ≤
        (L : ℝ) * cramerP0 * cramerQ0 := by
      calc _ ≤ ∑ j ∈ Finset.range (L + 1), ((j : ℝ) - (L : ℝ) * cramerP0) ^ 2 * w j :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              (fun j _ _ => mul_nonneg (sq_nonneg _) (hw_nn j))
        _ = (L : ℝ) * cramerP0 * cramerQ0 := hvar
    have hdiv : (4 * (L : ℝ) * cramerP0 * cramerQ0) * ∑ j ∈ (Finset.range (L + 1)) \ I, w j ≤
        (4 * (L : ℝ) * cramerP0 * cramerQ0) * (1 / 4) := by linarith
    exact le_of_mul_le_mul_left hdiv (by linarith)
  have hsum_I : 3 / 4 ≤ ∑ j ∈ I, w j := by
    have htot := binom_sum_one L cramerP0 cramerQ0 cramerP0_add_cramerQ0
    have hpart := Finset.sum_sdiff (f := w)
      (Finset.filter_subset (fun j : ℕ => ((j : ℝ) - (L : ℝ) * cramerP0) ^ 2 ≤ 4 * (L : ℝ) * cramerP0 * cramerQ0)
        (Finset.range (L + 1)))
    change ∑ j ∈ (Finset.range (L + 1)) \ I, w j + ∑ j ∈ I, w j = _ at hpart
    change ∑ j ∈ Finset.range (L + 1), w j = 1 at htot
    linarith
  have hcard_I : (I.card : ℝ) ≤ 5 * Real.sqrt (L : ℝ) := by
    have h4pq : 4 * cramerP0 * cramerQ0 ≤ 1 := by
      have : 0 ≤ (cramerP0 - cramerQ0) ^ 2 := sq_nonneg _
      have h1 : cramerP0 + cramerQ0 = 1 := cramerP0_add_cramerQ0
      nlinarith
    let a : ℤ := Int.ceil ((L : ℝ) * cramerP0 - Real.sqrt (L : ℝ))
    let b : ℤ := Int.floor ((L : ℝ) * cramerP0 + Real.sqrt (L : ℝ))
    have hI_sub : ∀ j ∈ I, (a ≤ (j : ℤ) ∧ (j : ℤ) ≤ b) := by
      intro j hj
      rw [Finset.mem_filter] at hj
      have hsq : ((j : ℝ) - (L : ℝ) * cramerP0) ^ 2 ≤ (L : ℝ) :=
        le_trans hj.2 (by nlinarith [show (0 : ℝ) ≤ L by positivity])
      have habs : |(j : ℝ) - (L : ℝ) * cramerP0| ≤ Real.sqrt (L : ℝ) := by
        rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]; exact Real.sqrt_le_sqrt hsq
      rw [abs_le] at habs
      exact ⟨Int.ceil_le.mpr (by simp; linarith), Int.le_floor.mpr (by simp; linarith)⟩
    have hsub_inj : I.card ≤ (Finset.Icc a b).card :=
      Finset.card_le_card_of_injOn (fun j : ℕ => (j : ℤ))
        (fun j hj => Finset.mem_coe.mpr (Finset.mem_Icc.mpr (hI_sub j hj)))
        (fun _ _ _ _ h => Int.ofNat.inj h)
    have hIcc_card : ((Finset.Icc a b).card : ℝ) ≤ 2 * Real.sqrt (L : ℝ) + 2 := by
      have ha_le_R : (a : ℝ) < (L : ℝ) * cramerP0 - Real.sqrt (L : ℝ) + 1 := Int.ceil_lt_add_one _
      have hb_ge_R : (L : ℝ) * cramerP0 + Real.sqrt (L : ℝ) - 1 < (b : ℝ) := Int.sub_one_lt_floor _
      have hsqrt1 : 1 ≤ Real.sqrt (L : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hL)
      have hnonneg : 0 ≤ b + 1 - a := by
        have : (0 : ℝ) < (b : ℝ) + 1 - (a : ℝ) := by linarith
        exact_mod_cast this.le
      have htn : ((b + 1 - a).toNat : ℤ) = b + 1 - a := Int.toNat_of_nonneg hnonneg
      have htn_r : (((b + 1 - a).toNat : ℕ) : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by exact_mod_cast htn
      rw [Int.card_Icc, htn_r]
      have ha_ge : (L : ℝ) * cramerP0 - Real.sqrt (L : ℝ) ≤ (a : ℝ) := Int.le_ceil _
      have hb_le : (b : ℝ) ≤ (L : ℝ) * cramerP0 + Real.sqrt (L : ℝ) := Int.floor_le _
      linarith
    have hsqrt1 : 1 ≤ Real.sqrt (L : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hL)
    have hcard_R : (I.card : ℝ) ≤ ((Finset.Icc a b).card : ℝ) := by exact_mod_cast hsub_inj
    exact le_trans hcard_R (by linarith)
  have hmode := binom_unimodal_max_at_mode L cramerP0 cramerQ0 cramerP0_pos cramerQ0_pos cramerP0_add_cramerQ0
  have hle_sum : ∑ j ∈ I, w j ≤ (I.card : ℝ) * w m :=
    le_trans (Finset.sum_le_sum fun j hj =>
      hmode.2 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)))
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hle_5sqrt : 3 / 4 ≤ (5 * Real.sqrt (L : ℝ)) * w m :=
    le_trans hsum_I (le_trans hle_sum (mul_le_mul_of_nonneg_right hcard_I (hw_nn m)))
  have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hL)
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma ballotWordCount_zero_eq_one : ballotWordCount 0 = 1 := by
  unfold ballotWordCount ballotPosWords
  have huniv : Finset.univ.filter (fun w : Fin 0 → Bool => ∀ t, 1 ≤ t → t ≤ 0 → 2 ^ t < 3 ^ finOnesPrefix t w) =
      {Fin.elim0} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ t ht1 ht0 => by omega⟩
  rw [huniv, Finset.card_singleton]

theorem spitzer_ballot_k_inv_three_halves_lower_bound :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ L : ℕ, 1 ≤ L →
      c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) / ((L : ℝ) * Real.sqrt (L : ℝ)) ≤
        ((ballotWords L).card : ℝ) := by
  let c₀ : ℝ := 9 / 16384
  refine ⟨c₀, by norm_num, fun L hL => ?_⟩
  rw [ballotWords_card_eq_ballotWordCount]
  by_cases hL10 : L < 10
  · have hbw1 : 1 ≤ ballotWordCount L := by
      have hconv := spitzer_irrational_ballot_integer_convolution.2 L hL
      have htail1 : 1 ≤ tailWordCount L := by
        unfold tailWordCount tailWords
        refine Finset.card_pos.mpr ⟨fun _ => true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hones : finOnesPrefix L (fun _ : Fin L => true) = L := by unfold finOnesPrefix; simp
        rw [hones]; exact Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)
      have hsum_ge := Finset.single_le_sum (f := fun n => tailWordCount n * ballotWordCount (L - n))
        (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hL, le_rfl⟩)
      simp only [Nat.sub_self, ballotWordCount_zero_eq_one, mul_one] at hsum_ge
      have hmul_ge : 1 ≤ L * ballotWordCount L := by linarith
      by_contra h0; have : ballotWordCount L = 0 := by omega
      rw [this, mul_zero] at hmul_ge; omega
    have hbw_r : (1 : ℝ) ≤ (ballotWordCount L : ℝ) := by exact_mod_cast hbw1
    have hH2_le1 : binEntropy cramerP0 ≤ 1 := by
      have hb := binEntropy_p0_bounds
      have hpos : 0 < binEntropy cramerP0 := by unfold cramerP0; exact hb.1
      have hinv : (10526 / 10000 : ℝ) < 1 / binEntropy cramerP0 := by
        unfold cramerP0; exact hb.2
      have hmul : (10526 / 10000 : ℝ) * binEntropy cramerP0 < 1 := (lt_div_iff₀ hpos).mp hinv
      linarith
    have h2L : (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) ≤ (2 : ℝ) ^ (9 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hL_le9 : (L : ℝ) ≤ 9 := by exact_mod_cast (by omega : L ≤ 9)
      have hb_pos : 0 < binEntropy cramerP0 := by unfold cramerP0; exact binEntropy_p0_bounds.1
      nlinarith
    have hden : 1 ≤ (L : ℝ) * Real.sqrt (L : ℝ) := by
      have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have h2 : (1 : ℝ) ≤ Real.sqrt (L : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
      nlinarith
    have hc_le : c₀ * (2 : ℝ) ^ (9 : ℝ) ≤ 1 := by dsimp [c₀]; norm_num
    calc c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) / ((L : ℝ) * Real.sqrt (L : ℝ))
        ≤ (c₀ * (2 : ℝ) ^ (9 : ℝ)) / 1 := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left h2L (by positivity)) (by norm_num) hden
      _ ≤ 1 := by linarith
      _ ≤ _ := hbw_r
  · have hL_ge10 : 10 ≤ L := Nat.le_of_not_lt hL10
    have hp0_nn : 0 ≤ cramerP0 := cramerP0_pos.le
    have hq0_nn : 0 ≤ cramerQ0 := cramerQ0_pos.le
    let m := Nat.floor (((L : ℝ) + 1) * cramerP0)
    let a := Nat.floor ((L : ℝ) * cramerP0) + 1
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlt_pow : 2 ^ L < 3 ^ a := by
      have hfloor_lt : (L : ℝ) * cramerP0 < (a : ℝ) := by
        dsimp [a]; push_cast; exact Nat.lt_floor_add_one _
      have hlog_lt : (L : ℝ) * Real.log 2 < (a : ℝ) * Real.log 3 := by
        unfold cramerP0 at hfloor_lt
        rw [← mul_div_assoc, div_lt_iff₀ hlog3] at hfloor_lt
        exact hfloor_lt
      have hr : (2 : ℝ) ^ L < (3 : ℝ) ^ a := by
        have := Real.exp_lt_exp.mpr hlog_lt
        simpa [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
          Real.exp_log (by norm_num : (0 : ℝ) < 3)] using this
      exact_mod_cast hr
    have ha_leL : a ≤ L := by
      have hfloor_le : ((Nat.floor ((L : ℝ) * cramerP0) : ℕ) : ℝ) ≤ (L : ℝ) * cramerP0 :=
        Nat.floor_le (by positivity)
      have ha_lt : (a : ℝ) < (L : ℝ) + 1 := by
        dsimp [a]; push_cast
        have hL10r : (10 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge10
        nlinarith [cramerP0_bounds.2]
      exact Nat.lt_succ_iff.mp (by exact_mod_cast ha_lt)
    have hm_le_a : m ≤ a := by
      have hma : (m : ℝ) ≤ ((L : ℝ) + 1) * cramerP0 := Nat.floor_le (by positivity)
      have hm_lt : (m : ℝ) < (a : ℝ) + 1 := by
        have hfl : (L : ℝ) * cramerP0 < (Nat.floor ((L : ℝ) * cramerP0) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        dsimp [a]; push_cast; linarith [cramerP0_bounds.2]
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hm_lt)
    have ha_le_msucc : a ≤ m + 1 := by
      have hma_lt : ((L : ℝ) + 1) * cramerP0 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have ha_lt2 : (a : ℝ) < (m : ℝ) + 2 := by
        have hfl : ((Nat.floor ((L : ℝ) * cramerP0) : ℕ) : ℝ) ≤ (L : ℝ) * cramerP0 :=
          Nat.floor_le (by positivity)
        dsimp [a]; push_cast; linarith [cramerP0_bounds.1]
      exact Nat.lt_succ_iff.mp (by exact_mod_cast ha_lt2)
    have hmode := binom_mode_ge_three_div_twenty_sqrt L hL
    change (3 : ℝ) / (20 * Real.sqrt (L : ℝ)) ≤
      (Nat.choose L m : ℝ) * cramerP0 ^ m * cramerQ0 ^ (L - m) at hmode
    have hpa_ge : ((3 / 8 : ℝ) * ((Nat.choose L m : ℝ) * cramerP0 ^ m * cramerQ0 ^ (L - m))) ≤
        (Nat.choose L a : ℝ) * cramerP0 ^ a * cramerQ0 ^ (L - a) := by
      rcases eq_or_lt_of_le hm_le_a with h_eq | hlt_m
      · rw [h_eq]
        have : (0 : ℝ) ≤ (Nat.choose L a : ℝ) * cramerP0 ^ a * cramerQ0 ^ (L - a) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0_nn _))
            (pow_nonneg hq0_nn _)
        linarith
      · have ha_eq : a = m + 1 := by omega
        rw [ha_eq]
        have hm_lt_L : m < L := by omega
        have hcr : (Nat.choose L (m + 1) : ℝ) * ((m : ℝ) + 1) =
            (Nat.choose L m : ℝ) * ((L : ℝ) - (m : ℝ)) := by
          have hc := Nat.choose_succ_right_eq L m
          have hcr' : (Nat.choose L (m + 1) : ℝ) * ((m : ℝ) + 1) = (Nat.choose L m : ℝ) * ((L - m : ℕ) : ℝ) := by
            exact_mod_cast hc
          rwa [Nat.cast_sub hm_lt_L.le] at hcr'
        have hratio : 3 * ((m : ℝ) + 1) * cramerQ0 ≤ 8 * ((L : ℝ) - (m : ℝ)) * cramerP0 := by
          have hm_r : (m : ℝ) ≤ 2 * (L : ℝ) / 3 + 2 / 3 := by
            have := Nat.floor_le (mul_nonneg (by positivity : (0 : ℝ) ≤ (L : ℝ) + 1) hp0_nn)
            nlinarith [cramerP0_bounds.2]
          have hL10r : (10 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge10
          nlinarith [cramerP0_bounds.1, cramerQ0_bounds.2]
        have hmul : ((m : ℝ) + 1) * (3 * cramerQ0 * (Nat.choose L m : ℝ)) ≤
            ((m : ℝ) + 1) * (8 * cramerP0 * (Nat.choose L (m + 1) : ℝ)) := by
          calc ((m : ℝ) + 1) * (3 * cramerQ0 * (Nat.choose L m : ℝ))
              = (3 * ((m : ℝ) + 1) * cramerQ0) * (Nat.choose L m : ℝ) := by ring
            _ ≤ (8 * ((L : ℝ) - (m : ℝ)) * cramerP0) * (Nat.choose L m : ℝ) :=
                mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
            _ = 8 * cramerP0 * ((Nat.choose L m : ℝ) * ((L : ℝ) - (m : ℝ))) := by ring
            _ = 8 * cramerP0 * ((Nat.choose L (m + 1) : ℝ) * ((m : ℝ) + 1)) := by rw [hcr]
            _ = _ := by ring
        have hqp : 3 * cramerQ0 * (Nat.choose L m : ℝ) ≤ 8 * cramerP0 * (Nat.choose L (m + 1) : ℝ) :=
          le_of_mul_le_mul_left hmul (by positivity : (0 : ℝ) < (m : ℝ) + 1)
        rw [show L - m = (L - (m + 1)) + 1 by omega, pow_succ cramerQ0 (L - (m + 1)), pow_succ cramerP0 m]
        have hfac : (0 : ℝ) ≤ cramerP0 ^ m * cramerQ0 ^ (L - (m + 1)) :=
          mul_nonneg (pow_nonneg hp0_nn _) (pow_nonneg hq0_nn _)
        nlinarith
    have htilt_ub : cramerP0 ^ a * cramerQ0 ^ (L - a) ≤ 2 * (2 : ℝ) ^ (-(binEntropy cramerP0 * (L : ℝ))) := by
      have ha_diff : (a : ℝ) ≤ cramerP0 * (L : ℝ) + 1 := by
        have hfl : ((Nat.floor ((L : ℝ) * cramerP0) : ℕ) : ℝ) ≤ (L : ℝ) * cramerP0 :=
          Nat.floor_le (by positivity)
        dsimp [a]; push_cast; linarith
      have hr_pos : 0 < cramerP0 / cramerQ0 := div_pos cramerP0_pos cramerQ0_pos
      have hr_le2 : cramerP0 / cramerQ0 ≤ 2 := by
        rw [div_le_iff₀ cramerQ0_pos]; linarith [cramerP0_bounds.2, cramerQ0_bounds.1]
      have hpow_le : (cramerP0 / cramerQ0) ^ (a : ℝ) ≤
          (cramerP0 / cramerQ0) ^ (cramerP0 * (L : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le
          ((one_le_div cramerQ0_pos).mpr (by linarith [cramerP0_bounds.1, cramerQ0_bounds.2])) ha_diff
      have hpow1 : (cramerP0 / cramerQ0) ^ (cramerP0 * (L : ℝ) + 1) =
          (cramerP0 / cramerQ0) ^ (cramerP0 * (L : ℝ)) * (cramerP0 / cramerQ0) := by
        rw [Real.rpow_add hr_pos, Real.rpow_one]
      have hqL_pos : 0 < cramerQ0 ^ (L : ℝ) := Real.rpow_pos_of_pos cramerQ0_pos _
      rw [cramer_pow_factorisation ha_leL, two_pow_neg_binEntropy_factorisation]
      calc cramerQ0 ^ (L : ℝ) * (cramerP0 / cramerQ0) ^ (a : ℝ)
          ≤ cramerQ0 ^ (L : ℝ) * ((cramerP0 / cramerQ0) ^ (cramerP0 * (L : ℝ)) * (cramerP0 / cramerQ0)) :=
            mul_le_mul_of_nonneg_left (hpow1 ▸ hpow_le) hqL_pos.le
        _ ≤ cramerQ0 ^ (L : ℝ) * ((cramerP0 / cramerQ0) ^ (cramerP0 * (L : ℝ)) * 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_le2 (by positivity)) hqL_pos.le
        _ = 2 * (cramerQ0 ^ (L : ℝ) * (cramerP0 / cramerQ0) ^ (cramerP0 * (L : ℝ))) := by ring
    have hchoose_ge : (9 / 320 : ℝ) * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) / Real.sqrt (L : ℝ) ≤
        (Nat.choose L a : ℝ) := by
      have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hL)
      have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) := by positivity
      have hneg_eq : (2 : ℝ) ^ (-(binEntropy cramerP0 * (L : ℝ))) *
          (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
      have h9eq : (9 / 160 : ℝ) / Real.sqrt (L : ℝ) = (3 / 8 : ℝ) * (3 / (20 * Real.sqrt (L : ℝ))) := by ring
      have hc1 : (9 / 160 : ℝ) / Real.sqrt (L : ℝ) ≤
          (Nat.choose L a : ℝ) * (2 * (2 : ℝ) ^ (-(binEntropy cramerP0 * (L : ℝ)))) := by
        have hch : (9 / 160 : ℝ) / Real.sqrt (L : ℝ) ≤
            (Nat.choose L a : ℝ) * cramerP0 ^ a * cramerQ0 ^ (L - a) := by
          rw [h9eq]
          exact le_trans (mul_le_mul_of_nonneg_left hmode (by norm_num : (0 : ℝ) ≤ 3 / 8)) hpa_ge
        exact le_trans hch (by
          rw [mul_assoc (Nat.choose L a : ℝ) (cramerP0 ^ a) (cramerQ0 ^ (L - a))]
          exact mul_le_mul_of_nonneg_left htilt_ub (Nat.cast_nonneg _))
      have h9half : (9 / 320 : ℝ) / Real.sqrt (L : ℝ) = ((9 / 160 : ℝ) / Real.sqrt (L : ℝ)) / 2 := by ring
      have hc2 : (9 / 320 : ℝ) / Real.sqrt (L : ℝ) ≤
          (Nat.choose L a : ℝ) * (2 : ℝ) ^ (-(binEntropy cramerP0 * (L : ℝ))) := by
        rw [h9half, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
        linarith
      calc (9 / 320 : ℝ) * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) / Real.sqrt (L : ℝ)
          = ((9 / 320 : ℝ) / Real.sqrt (L : ℝ)) * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) := by ring
        _ ≤ ((Nat.choose L a : ℝ) * (2 : ℝ) ^ (-(binEntropy cramerP0 * (L : ℝ)))) *
            (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) :=
            mul_le_mul_of_nonneg_right hc2 h2_pos.le
        _ = (Nat.choose L a : ℝ) := by rw [mul_assoc, hneg_eq, mul_one]
    have htail_ge : Nat.choose L a ≤ tailWordCount L := by
      unfold tailWordCount tailWords
      have hsub : Finset.univ.filter (fun w : Fin L → Bool => finOnesPrefix L w = a) ⊆
          Finset.univ.filter (fun w : Fin L → Bool => 2 ^ L < 3 ^ finOnesPrefix L w) := by
        intro w hw; rw [Finset.mem_filter] at hw ⊢
        refine ⟨hw.1, ?_⟩; rw [hw.2]; exact hlt_pow
      rw [← finOnesPrefix_card_eq_choose L a]
      exact Finset.card_le_card hsub
    have hbw_ge : tailWordCount L ≤ L * ballotWordCount L := by
      have hconv := spitzer_irrational_ballot_integer_convolution.2 L hL
      have hsum_ge := Finset.single_le_sum (f := fun n => tailWordCount n * ballotWordCount (L - n))
        (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hL, le_rfl⟩)
      simp only [Nat.sub_self, ballotWordCount_zero_eq_one, mul_one] at hsum_ge
      omega
    have hbw_r : (Nat.choose L a : ℝ) ≤ (L : ℝ) * (ballotWordCount L : ℝ) := by
      exact_mod_cast le_trans htail_ge hbw_ge
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hc₀_le : c₀ ≤ 9 / 320 := by dsimp [c₀]; norm_num
    rw [div_le_iff₀ (mul_pos hL_pos (Real.sqrt_pos.mpr hL_pos))]
    calc c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ))
        ≤ (9 / 320 : ℝ) * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) :=
          mul_le_mul_of_nonneg_right hc₀_le (by positivity)
      _ ≤ (Nat.choose L a : ℝ) * Real.sqrt (L : ℝ) := by
          rwa [div_le_iff₀ (Real.sqrt_pos.mpr hL_pos)] at hchoose_ge
      _ ≤ ((L : ℝ) * (ballotWordCount L : ℝ)) * Real.sqrt (L : ℝ) :=
          mul_le_mul_of_nonneg_right hbw_r (Real.sqrt_nonneg _)
      _ = (ballotWordCount L : ℝ) * ((L : ℝ) * Real.sqrt (L : ℝ)) := by ring

end CollatzAnalytic.SpitzerBallotLowerBoundCore

-- APAF Bioinformatics | SpitzerBallotLowerBoundCore.lean | Approved | 2026-12-11
