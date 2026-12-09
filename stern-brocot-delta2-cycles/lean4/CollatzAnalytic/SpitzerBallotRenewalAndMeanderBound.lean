/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.CycleWordFoundations
import CollatzAnalytic.TwoSwapCutRotation
import CollatzAnalytic.BidirectionalEntropyHeight
import CollatzAnalytic.LinearDefectPolyBoxExclusion
import CollatzAnalytic.Tier3CNoSkippingValleyLadder
import CollatzAnalytic.SharpEntropyValleyAndCarryModes
import CollatzAnalytic.TwoBucketPairCarryForcing
import CollatzAnalytic.SubExponentialSqrtValleySparsity
import CollatzAnalytic.SpitzerBallotCore

/-!
# Spitzer Ballot Renewal, Normalised Shell Summability, & `O(K^(-3/2))` Meander Bound

Builds on `CollatzAnalytic.SpitzerBallotCore` to prove the Brownian-meander `O(K^(-3/2))`
strict-valley sparsity upgrade for Tier 3C:
1. `spitzer_irrational_ballot_integer_convolution`
2. `ballot_normalised_series_summable_and_k_inv_three_halves`
3. `global_strict_valley_log_three_halves_power_saving`
-/

namespace CollatzAnalytic.SpitzerBallotRenewalAndMeanderBound

open scoped BigOperators Classical
open Real CollatzLean CollatzAnalytic.NoChristoffelCycles CollatzAnalytic.TwoSwapCutRotation
  CollatzAnalytic.CycleWordFoundations CollatzAnalytic.BidirectionalSubwordCollisionVise
  CollatzAnalytic.LinearDefectPolyBoxExclusion CollatzAnalytic.Tier3CNoSkippingValleyLadder
  CollatzAnalytic.SharpEntropyValleyAndCarryModes CollatzAnalytic.TwoBucketPairCarryForcing
  CollatzAnalytic.SubExponentialSqrtValleySparsity CollatzAnalytic.SpitzerBallotCore

/-! ## 1. Exact Integer Spitzer Ballot Convolution -/

private lemma ballotWordCount_eq_sum_weights (r : ℕ) :
    ballotWordCount r = ∑ a ∈ Finset.range (r + 1), ballotPosWeight r a := by
  unfold ballotWordCount ballotPosWeight
  have hpart : ballotPosWords r = (Finset.range (r + 1)).biUnion fun a => (ballotPosWords r).filter (fun w => finOnesPrefix r w = a) := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun hw => ⟨finOnesPrefix r w, Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp)), hw, rfl⟩, fun ⟨_, _, hw, _⟩ => hw⟩
  conv_lhs => rw [hpart]
  exact Finset.card_biUnion fun a₁ _ a₂ _ hne => by
    change Disjoint _ _; rw [Finset.disjoint_left]; intro w h1 h2; rw [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)

private lemma tailWordCount_eq_sum_choose (n : ℕ) :
    tailWordCount n = ∑ a ∈ Finset.range (n + 1), if 2 ^ n < 3 ^ a then Nat.choose n a else 0 := by
  unfold tailWordCount tailWords
  have hpart : Finset.univ.filter (fun w : Fin n → Bool => 2 ^ n < 3 ^ finOnesPrefix n w) =
      ((Finset.range (n + 1)).filter (fun a => 2 ^ n < 3 ^ a)).biUnion fun a => Finset.univ.filter (fun w : Fin n → Bool => finOnesPrefix n w = a) := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, Finset.mem_range, true_and]
    exact ⟨fun hw => ⟨finOnesPrefix n w, ⟨Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp)), hw⟩, rfl⟩, fun ⟨a, ⟨_, ha⟩, hwa⟩ => by rwa [hwa]⟩
  rw [hpart, Finset.card_biUnion (fun a₁ _ a₂ _ hne => by
    change Disjoint _ _; rw [Finset.disjoint_left]; intro w h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2))]
  simp_rw [finOnesPrefix_card_eq_choose]; rw [Finset.sum_filter]

theorem spitzer_irrational_ballot_integer_convolution :
    (∀ K a : ℕ,
      ∑ m ∈ Finset.range (K + 1), ∑ a₁ ∈ Finset.range (a + 1),
        ballotNegWeight m a₁ * ballotPosWeight (K - m) (a - a₁) = Nat.choose K a) ∧
    (∀ K : ℕ, 1 ≤ K →
      K * ballotWordCount K = ∑ n ∈ Finset.Icc 1 K, tailWordCount n * ballotWordCount (K - n)) := by
  refine ⟨wiener_hopf_ballot_weight_identity, ?_⟩
  intro K hK
  rcases K with _ | m
  · omega
  · have hzero_wt : ∀ r a : ℕ, r < a → ballotPosWeight r a = 0 := fun r a hra => by
      unfold ballotPosWeight; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ hmem; have hle := finOnesPrefix_le_K r w; omega
    have hzero_c : ∀ k a : ℕ, k < a → cPos k a = 0 := by
      intro k a hka; rcases k with _ | k'
      · simp [cPos, logDerivCoeff]
      · rw [cPos_eq_ite_choose (k' + 1) a (by omega), Nat.choose_eq_zero_of_lt hka]; simp
    have hZ : (((m + 1) * ballotWordCount (m + 1) : ℕ) : ℤ) =
        ((∑ n ∈ Finset.Icc 1 (m + 1), tailWordCount n * ballotWordCount (m + 1 - n) : ℕ) : ℤ) := by
      calc (((m + 1) * ballotWordCount (m + 1) : ℕ) : ℤ)
          = ∑ a ∈ Finset.range (m + 2), ((m + 1 : ℕ) : ℤ) * (ballotPosWeight (m + 1) a : ℤ) := by
              rw [ballotWordCount_eq_sum_weights (m + 1)]; push_cast; rw [Finset.mul_sum]
        _ = ∑ a ∈ Finset.range (m + 2), ∑ k ∈ Finset.Icc 1 (m + 1), ∑ b ∈ Finset.range (a + 1),
              cPos k b * (ballotPosWeight (m + 1 - k) (a - b) : ℤ) :=
              Finset.sum_congr rfl fun a _ => cPos_succ_eq m a
        _ = ∑ k ∈ Finset.Icc 1 (m + 1), ∑ a ∈ Finset.range (m + 2), ∑ b ∈ Finset.range (a + 1),
              cPos k b * (ballotPosWeight (m + 1 - k) (a - b) : ℤ) := Finset.sum_comm
        _ = ∑ k ∈ Finset.Icc 1 (m + 1), (∑ b ∈ Finset.range (k + 1), cPos k b) *
                (∑ d ∈ Finset.range (m + 1 - k + 1), (ballotPosWeight (m + 1 - k) d : ℤ)) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hk_le : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
              rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
              let T := (Finset.range (m + 2)).sigma fun a => Finset.range (a + 1)
              let U := (Finset.range (m + 2)).sigma fun b => Finset.Ico b (m + 2)
              have hflip : ∑ a ∈ Finset.range (m + 2), ∑ b ∈ Finset.range (a + 1),
                    cPos k b * (ballotPosWeight (m + 1 - k) (a - b) : ℤ) =
                  ∑ b ∈ Finset.range (m + 2), ∑ a ∈ Finset.Ico b (m + 2),
                    cPos k b * (ballotPosWeight (m + 1 - k) (a - b) : ℤ) := by
                have hT : ∑ a ∈ Finset.range (m + 2), ∑ b ∈ Finset.range (a + 1),
                      cPos k b * (ballotPosWeight (m + 1 - k) (a - b) : ℤ) =
                    ∑ p ∈ T, cPos k p.2 * (ballotPosWeight (m + 1 - k) (p.1 - p.2) : ℤ) := by
                  simp [T, Finset.sum_sigma]
                have hU : ∑ b ∈ Finset.range (m + 2), ∑ a ∈ Finset.Ico b (m + 2),
                      cPos k b * (ballotPosWeight (m + 1 - k) (a - b) : ℤ) =
                    ∑ q ∈ U, cPos k q.1 * (ballotPosWeight (m + 1 - k) (q.2 - q.1) : ℤ) := by
                  simp [U, Finset.sum_sigma]
                rw [hT, hU]
                refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
                · intro ⟨a, b⟩ hp; simp only [T, Finset.mem_sigma, Finset.mem_range] at hp
                  simp only [U, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]; omega
                · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
                  have h1 : b₁ = b₂ := congrArg Sigma.fst heq; have h2 : a₁ = a₂ := congrArg Sigma.snd heq
                  subst h1; subst h2; rfl
                · intro ⟨b, a⟩ hq; simp only [U, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq
                  exact ⟨⟨a, b⟩, by simp only [T, Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
                · intro ⟨a, b⟩ _; rfl
              rw [hflip]
              have htrim_b : ∑ b ∈ Finset.range (m + 2), ∑ a ∈ Finset.Ico b (m + 2),
                    cPos k b * (ballotPosWeight (m + 1 - k) (a - b) : ℤ) =
                  ∑ b ∈ Finset.range (k + 1), ∑ a ∈ Finset.Ico b (m + 2),
                    cPos k b * (ballotPosWeight (m + 1 - k) (a - b) : ℤ) := by
                rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ m + 2))]
                intro b _ hnot
                exact Finset.sum_eq_zero fun a _ => by rw [hzero_c k b (by rw [Finset.mem_range] at hnot; omega), zero_mul]
              rw [htrim_b]
              refine Finset.sum_congr rfl fun b hb => ?_
              have hbk : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
              have hshift : ∑ a ∈ Finset.Ico b (m + 2),
                    cPos k b * (ballotPosWeight (m + 1 - k) (a - b) : ℤ) =
                  ∑ d ∈ Finset.range (m + 2 - b), cPos k b * (ballotPosWeight (m + 1 - k) d : ℤ) :=
                Finset.sum_bij (fun a _ => a - b)
                  (fun a ha => by simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢; omega)
                  (fun a₁ ha₁ a₂ ha₂ heq => by simp only [Finset.mem_Ico] at ha₁ ha₂; omega)
                  (fun d hd => by simp only [Finset.mem_range, Finset.mem_Ico] at hd ⊢; exact ⟨b + d, by omega, by omega⟩)
                  (fun _ _ => rfl)
              rw [hshift]
              refine (Finset.sum_subset (Finset.range_mono (by omega : m + 1 - k + 1 ≤ m + 2 - b)) ?_).symm
              intro d _ hnot
              rw [hzero_wt (m + 1 - k) d (by rw [Finset.mem_range] at hnot; omega), Nat.cast_zero, mul_zero]
        _ = ((∑ n ∈ Finset.Icc 1 (m + 1), tailWordCount n * ballotWordCount (m + 1 - n) : ℕ) : ℤ) := by
              push_cast; refine Finset.sum_congr rfl fun k hk => ?_
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              congr 1
              · rw [tailWordCount_eq_sum_choose k]; push_cast
                refine Finset.sum_congr rfl fun a _ => by rw [cPos_eq_ite_choose k a hk1]
              · rw [ballotWordCount_eq_sum_weights (m + 1 - k)]; push_cast; rfl
    exact_mod_cast hZ
where
  finOnesPrefix_le_K (r : ℕ) (w : Fin r → Bool) : finOnesPrefix r w ≤ r := by
    unfold finOnesPrefix; exact le_trans (Finset.card_filter_le _ _) (by simp)

/-! ## 2. Normalised Tail Bound, Truncated-Exponential Majorant, & `O(K^(-3/2))` Bootstrap -/

/-- Normalised strict-ballot count `B(K) / 2^(H₂(log₃ 2) * K)`. -/
noncomputable def normBallot (K : ℕ) : ℝ :=
  (ballotWordCount K : ℝ) / (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ))

/-- Normalised single-horizon tail count `T(n) / 2^(H₂(log₃ 2) * n)`. -/
noncomputable def normTail (n : ℕ) : ℝ :=
  (tailWordCount n : ℝ) / (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (n : ℝ))

private lemma normBallot_nonneg (K : ℕ) : 0 ≤ normBallot K := by unfold normBallot; positivity
private lemma normTail_nonneg (n : ℕ) : 0 ≤ normTail n := by unfold normTail; positivity

private lemma normBallot_zero : normBallot 0 = 1 := by
  have hb0 : ballotWordCount 0 = 1 := by
    unfold ballotWordCount ballotPosWords
    have hs : Finset.univ.filter (fun w : Fin 0 → Bool => ∀ t : ℕ, 1 ≤ t → t ≤ 0 → 2 ^ t < 3 ^ finOnesPrefix t w) = Finset.univ := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; intro t ht1 ht0; omega
    rw [hs, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
  unfold normBallot; rw [hb0]; simp

private lemma normBallot_le_normTail {m : ℕ} (hm : 1 ≤ m) : normBallot m ≤ normTail m :=
  div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card (fun w hw => by
    rw [tailWords, Finset.mem_filter]; exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2 m hm le_rfl⟩)) (by positivity)

private lemma normTail_le_24_div_sqrt (n : ℕ) (hn : 1 ≤ n) : normTail n ≤ 24 / Real.sqrt (n : ℝ) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num); set p : ℝ := Real.log 2 / Real.log 3
  by_cases hn16 : 16 ≤ n
  · have hp_gt : 3 / 5 < p := by
      have h1 := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 3 < (2 : ℝ) ^ 5)
      rw [Real.log_pow, Real.log_pow] at h1; norm_num at h1; dsimp [p]; rw [lt_div_iff₀ hlog3]; linarith
    have hp_lt : p < 12 / 19 := by
      have h1 := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ 19 < (3 : ℝ) ^ 12)
      rw [Real.log_pow, Real.log_pow] at h1; norm_num at h1; dsimp [p]; rw [div_lt_iff₀ hlog3]; linarith
    set r : ℕ := Nat.floor ((1 - p) * (n : ℝ)); have hn_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hr_lo : n ≤ 4 * r := by have hfl := Nat.lt_floor_add_one ((1 - p) * (n : ℝ)); exact_mod_cast (by nlinarith : (n : ℝ) ≤ 4 * (r : ℝ))
    have hr_hi : 5 * r ≤ 2 * n := by
      have hr_le := Nat.floor_le (mul_nonneg (show 0 ≤ 1 - p by linarith) (Nat.cast_nonneg n))
      have hpn : (3 / 5 : ℝ) * (n : ℝ) < p * (n : ℝ) := mul_lt_mul_of_pos_right hp_gt (by exact_mod_cast hn)
      exact_mod_cast (by linarith : (5 : ℝ) * (r : ℝ) < 2 * (n : ℝ)).le
    have htail_le : tailWordCount n ≤ ∑ j ∈ Finset.range (r + 1), Nat.choose n j := by
      rw [tailWordCount_eq_sum_choose, ← Finset.sum_filter]
      let S := (Finset.range (n + 1)).filter (fun a => 2 ^ n < 3 ^ a)
      calc ∑ a ∈ S, Nat.choose n a
          = ∑ a ∈ S, Nat.choose n (n - a) := Finset.sum_congr rfl fun a ha => (Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1))).symm
        _ = ∑ j ∈ S.image (fun a => n - a), Nat.choose n j := by
              symm; refine Finset.sum_image fun a₁ ha₁ a₂ ha₂ heq => ?_
              have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1)
              have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1); omega
        _ ≤ ∑ j ∈ Finset.range (r + 1), Nat.choose n j := Finset.sum_le_sum_of_subset fun j hj => by
              rcases Finset.mem_image.mp hj with ⟨a, ha, rfl⟩
              have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
              have hlog_lt : (n : ℝ) * Real.log 2 < (a : ℝ) * Real.log 3 := by
                have hl := Real.log_lt_log (by positivity) (by exact_mod_cast (Finset.mem_filter.mp ha).2 : (2 : ℝ) ^ n < (3 : ℝ) ^ a)
                rwa [Real.log_pow, Real.log_pow] at hl
              have hp_lt_a : p * (n : ℝ) < (a : ℝ) := by dsimp [p]; rw [div_mul_eq_mul_div, div_lt_iff₀ hlog3]; linarith
              exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by rw [Nat.cast_sub ha_le]; linarith)))
    have hsum_ch : (tailWordCount n : ℝ) ≤ (24 / Real.sqrt (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) * binEntropy ((r : ℝ) / (n : ℝ))) :=
      (le_trans (by exact_mod_cast le_trans htail_le (sum_choose_le_three_mul_last n r (by omega) hr_hi) :
        (tailWordCount n : ℝ) ≤ 3 * (Nat.choose n r : ℝ))
        (mul_le_mul_of_nonneg_left (tilted_binomial_plateau_bound n r hn16 hr_lo hr_hi) (by norm_num))).trans_eq (by ring)
    have hrn_pos : 0 < (r : ℝ) / (n : ℝ) := div_pos (by exact_mod_cast (by omega : 0 < r)) (by exact_mod_cast hn)
    have hrn_le : (r : ℝ) / (n : ℝ) ≤ 1 - p := (div_le_iff₀ (by exact_mod_cast hn)).mpr (Nat.floor_le (mul_nonneg (show 0 ≤ 1 - p by linarith) (Nat.cast_nonneg n)))
    have hent_symm : ∀ x : ℝ, binEntropy (1 - x) = binEntropy x := fun x => by unfold binEntropy; rw [show 1 - (1 - x) = x by ring]; ring
    have hent_mono : binEntropy ((r : ℝ) / (n : ℝ)) ≤ binEntropy p := by
      rw [← hent_symm ((r : ℝ) / (n : ℝ))]
      exact binEntropy_strictAntiOn.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    exact (div_le_iff₀ (by positivity)).mpr (le_trans hsum_ch (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by have := mul_le_mul_of_nonneg_left hent_mono (Nat.cast_nonneg n); linarith)) (by positivity)))
  · have hn15 : n ≤ 15 := by omega
    have hcard_le : tailWordCount n ≤ 2 ^ n := by
      unfold tailWordCount tailWords; exact le_trans (Finset.card_filter_le _ _) (by simp)
    have hα_gt : 18 / 19 < binEntropy p := two_bucket_low_switch_strict_subentropy_bound.1.2
    have hr_le_2 : ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ (binEntropy p * (n : ℝ)) ≤ 2 := by
      have h2n : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by norm_cast
      rw [h2n, ← Real.rpow_sub (by norm_num)]
      have hn_r : (n : ℝ) ≤ 15 := by exact_mod_cast hn15
      have h18n : (18 / 19 : ℝ) * (n : ℝ) ≤ binEntropy p * (n : ℝ) := mul_le_mul_of_nonneg_right hα_gt.le (Nat.cast_nonneg n)
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (show (n : ℝ) - binEntropy p * (n : ℝ) ≤ 1 by linarith)).trans (by norm_num)
    have hsqrt_le4 : Real.sqrt (n : ℝ) ≤ 4 := by
      calc Real.sqrt (n : ℝ) ≤ Real.sqrt 16 := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n ≤ 16))
        _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2_le : (2 : ℝ) ≤ 24 / Real.sqrt (n : ℝ) := by rw [le_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hn))]; linarith
    exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)) (le_trans hr_le_2 h2_le)

/-- Finite truncated-exponential Spitzer recursion approximating `exp (∑ c n / n * u^n)`. -/
noncomputable def spitzExp (c : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, K => if K = 0 then 1 else 0
  | m + 1, K => ∑ j ∈ Finset.range (K / (m + 1) + 1),
      ((c (m + 1) / ((m + 1 : ℕ) : ℝ)) ^ j / (Nat.factorial j : ℝ)) * spitzExp c m (K - j * (m + 1))

private lemma spitzExp_nonneg {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) : ∀ m K, 0 ≤ spitzExp c m K
  | 0, K => by unfold spitzExp; split_ifs <;> norm_num
  | m + 1, K => by
      unfold spitzExp; refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (spitzExp_nonneg hc m _)
      exact div_nonneg (pow_nonneg (div_nonneg (hc _) (Nat.cast_nonneg _)) j) (Nat.cast_nonneg _)

private lemma spitzExp_sum_le_exp {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) :
    ∀ m N, ∑ K ∈ Finset.range (N + 1), spitzExp c m K ≤ Real.exp (∑ n ∈ Finset.Icc 1 m, c n / (n : ℝ))
  | 0, N => by
      have hsum : ∑ K ∈ Finset.range (N + 1), spitzExp c 0 K = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp [spitzExp]
        · intro K _ hne; simp [spitzExp, hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) hnot
      rw [hsum, show Finset.Icc 1 0 = ∅ from by ext; simp, Finset.sum_empty, Real.exp_zero]
  | m + 1, N => by
      let M := m + 1; let r := c M / (M : ℝ); let w : ℕ → ℝ := fun j => r ^ j / (Nat.factorial j : ℝ)
      have hr0 : 0 ≤ r := div_nonneg (hc M) (Nat.cast_nonneg _)
      have hw0 : ∀ j, 0 ≤ w j := fun j => div_nonneg (pow_nonneg hr0 j) (Nat.cast_nonneg _)
      let S := (Finset.range (N + 1)).sigma fun K => Finset.range (K / M + 1)
      have hLHS : ∑ K ∈ Finset.range (N + 1), spitzExp c (m + 1) K = ∑ p ∈ S, w p.2 * spitzExp c m (p.1 - p.2 * M) := by
        simp only [S, Finset.sum_sigma]; exact Finset.sum_congr rfl fun K _ => rfl
      have himg : ∑ p ∈ S, w p.2 * spitzExp c m (p.1 - p.2 * M) =
          ∑ q ∈ S.image (fun p => (p.2, p.1 - p.2 * M)), w q.1 * spitzExp c m q.2 := by
        symm; refine Finset.sum_image fun p₁ hp₁ p₂ hp₂ heq => ?_
        simp only [S, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
        have hj1 : p₁.2 * M ≤ p₁.1 := (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mp (Nat.lt_succ_iff.mp hp₁.2)
        have hj2 : p₂.2 * M ≤ p₂.1 := (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mp (Nat.lt_succ_iff.mp hp₂.2)
        have h2 : p₁.2 = p₂.2 := congrArg Prod.fst heq
        have hm : p₁.2 * M = p₂.2 * M := by rw [h2]
        have hd : p₁.1 - p₁.2 * M = p₂.1 - p₂.2 * M := congrArg Prod.snd heq
        exact Sigma.ext (by omega) (heq_of_eq h2)
      have hsub : S.image (fun p => (p.2, p.1 - p.2 * M)) ⊆ Finset.range (N + 1) ×ˢ Finset.range (N + 1) := by
        intro q hq; rcases Finset.mem_image.mp hq with ⟨⟨K, j⟩, hp, rfl⟩
        simp only [S, Finset.mem_sigma, Finset.mem_range] at hp; dsimp only at hp ⊢
        have hj_le : j ≤ K := le_trans (Nat.lt_succ_iff.mp hp.2) (le_trans (Nat.div_le_self K M) (le_refl K))
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; exact ⟨by omega, by omega⟩
      have hprod_le : ∑ p ∈ S, w p.2 * spitzExp c m (p.1 - p.2 * M) ≤
          (∑ j ∈ Finset.range (N + 1), w j) * (∑ d ∈ Finset.range (N + 1), spitzExp c m d) := by
        rw [himg, Finset.sum_mul]; simp_rw [Finset.mul_sum, ← Finset.sum_product']
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => mul_nonneg (hw0 _) (spitzExp_nonneg hc m _)
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hLHS]
      calc ∑ p ∈ S, w p.2 * spitzExp c m (p.1 - p.2 * M)
          ≤ (∑ j ∈ Finset.range (N + 1), w j) * (∑ d ∈ Finset.range (N + 1), spitzExp c m d) := hprod_le
        _ ≤ Real.exp r * Real.exp (∑ n ∈ Finset.Icc 1 m, c n / (n : ℝ)) :=
            mul_le_mul (by simpa [w] using Real.sum_le_exp_of_nonneg hr0 (N + 1))
              (spitzExp_sum_le_exp hc m N) (Finset.sum_nonneg fun d _ => spitzExp_nonneg hc m d) (Real.exp_pos r).le
        _ = Real.exp (r + ∑ n ∈ Finset.Icc 1 m, c n / (n : ℝ)) := (Real.exp_add _ _).symm
        _ = Real.exp (∑ n ∈ Finset.Icc 1 (m + 1), c n / (n : ℝ)) := by rw [hIcc, Finset.sum_insert (by simp)]

private lemma spitzExp_conv (c : ℕ → ℝ) :
    ∀ m K : ℕ, (K : ℝ) * spitzExp c m K = ∑ n ∈ Finset.Icc 1 (min m K), c n * spitzExp c m (K - n)
  | 0, K => by simp [spitzExp]
  | m + 1, K => by
      let M := m + 1; let r := c M / (M : ℝ); let w : ℕ → ℝ := fun j => r ^ j / (Nat.factorial j : ℝ)
      have hM_pos : 0 < M := Nat.succ_pos m; have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast hM_pos.ne'
      have hsplit : (K : ℝ) * spitzExp c (m + 1) K = (∑ j ∈ Finset.range (K / M + 1), w j * (((K - j * M : ℕ) : ℝ) * spitzExp c m (K - j * M))) +
          (∑ j ∈ Finset.range (K / M + 1), (((j * M : ℕ) : ℝ) * w j) * spitzExp c m (K - j * M)) := by
        conv_lhs => rhs; rw [spitzExp]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjK : j * M ≤ K := (Nat.le_div_iff_mul_le hM_pos).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        have hK_eq : (K : ℝ) = ((K - j * M : ℕ) : ℝ) + ((j * M : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_add_cancel hjK).symm
        dsimp only [M, r, w]; rw [hK_eq]; ring
      have hpart1 : ∑ j ∈ Finset.range (K / M + 1), w j * (((K - j * M : ℕ) : ℝ) * spitzExp c m (K - j * M)) =
          ∑ n ∈ Finset.Icc 1 (min m K), c n * spitzExp c (m + 1) (K - n) := by
        calc ∑ j ∈ Finset.range (K / M + 1), w j * (((K - j * M : ℕ) : ℝ) * spitzExp c m (K - j * M))
            = ∑ j ∈ Finset.range (K / M + 1), w j *
                ∑ n ∈ Finset.Icc 1 (min m (K - j * M)), c n * spitzExp c m (K - j * M - n) :=
                Finset.sum_congr rfl fun j _ => by rw [spitzExp_conv c m (K - j * M)]
          _ = ∑ j ∈ Finset.range (K / M + 1), ∑ n ∈ Finset.Icc 1 (min m K),
                (if n ≤ K - j * M then c n * (w j * spitzExp c m (K - n - j * M)) else 0) := by
                refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.mul_sum]
                have hsub_ic : Finset.Icc 1 (min m (K - j * M)) = (Finset.Icc 1 (min m K)).filter (fun n => n ≤ K - j * M) := by
                  ext n; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
                rw [hsub_ic, Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ => ?_
                split_ifs with hle
                · rw [Nat.sub_right_comm]; ring
                · rfl
          _ = ∑ n ∈ Finset.Icc 1 (min m K), ∑ j ∈ Finset.range (K / M + 1),
                (if j ≤ (K - n) / M then c n * (w j * spitzExp c m (K - n - j * M)) else 0) := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun j hj => ?_
                have hnK : n ≤ K := le_trans (Finset.mem_Icc.mp hn).2 (min_le_right m K)
                have hjK : j * M ≤ K := (Nat.le_div_iff_mul_le hM_pos).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
                have hiff : n ≤ K - j * M ↔ j ≤ (K - n) / M := by
                  rw [Nat.le_div_iff_mul_le hM_pos]; let jm := j * M; change n ≤ K - jm ↔ jm ≤ K - n; omega
                by_cases h1 : n ≤ K - j * M
                · simp [h1, hiff.mp h1]
                · simp [h1, show ¬ j ≤ (K - n) / M from fun h => h1 (hiff.mpr h)]
          _ = ∑ n ∈ Finset.Icc 1 (min m K), c n * spitzExp c (m + 1) (K - n) := by
                refine Finset.sum_congr rfl fun n hn => ?_
                have hdiv_le : (K - n) / M ≤ K / M := Nat.div_le_div_right (Nat.sub_le K n)
                rw [← Finset.sum_filter,
                  show (Finset.range (K / M + 1)).filter (fun j => j ≤ (K - n) / M) = Finset.range ((K - n) / M + 1) from by
                    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega, ← Finset.mul_sum]; rfl
      by_cases hMK : M ≤ K
      · have hpart2 : ∑ j ∈ Finset.range (K / M + 1), (((j * M : ℕ) : ℝ) * w j) * spitzExp c m (K - j * M) =
            c M * spitzExp c (m + 1) (K - M) := by
          have hdiv_eq : K / M = (K - M) / M + 1 := by
            conv_lhs => rw [show K = (K - M) + M by omega, Nat.add_div_right _ hM_pos]
          rw [hdiv_eq, Finset.sum_range_succ']; simp only [zero_mul, Nat.cast_zero, add_zero]
          conv_rhs => rw [spitzExp]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hfac : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          have hw_step : (((j + 1) * M : ℕ) : ℝ) * w (j + 1) = c M * w j := by
            dsimp only [w]; rw [hfac, pow_succ' r j]
            have hr_eq : (M : ℝ) * r = c M := by dsimp [r]; field_simp [hM_ne]
            have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            push_cast
            calc ((j : ℝ) + 1) * (M : ℝ) * (r * r ^ j / (((j : ℝ) + 1) * (Nat.factorial j : ℝ)))
                = ((M : ℝ) * r) * (r ^ j / (Nat.factorial j : ℝ)) := by
                    field_simp [hj1_ne, (Nat.cast_pos.mpr (Nat.factorial_pos j)).ne']
              _ = c M * (r ^ j / (Nat.factorial j : ℝ)) := by rw [hr_eq]
          rw [hw_step, show K - (j + 1) * M = K - M - j * M by rw [Nat.succ_mul]; omega]; dsimp only [M, r, w]; ring
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, hpart1, hpart2, min_eq_left hMK, hIcc, Finset.sum_insert (by simp), min_eq_left (by omega)]; ring
      · have hpart2 : ∑ j ∈ Finset.range (K / M + 1), (((j * M : ℕ) : ℝ) * w j) * spitzExp c m (K - j * M) = 0 := by
          rw [Nat.div_eq_of_lt (by omega)]; simp
        rw [hsplit, hpart1, hpart2, add_zero, show min (m + 1) K = min m K by omega]

private lemma normBallot_eq_spitzExp {K N : ℕ} (hKN : K ≤ N) : normBallot K = spitzExp normTail N K := by
  induction K using Nat.strong_induction_on with
  | ind K ih =>
      rcases K with _ | m
      · rw [normBallot_zero]; have h0 : ∀ M, spitzExp normTail M 0 = 1 := fun M => by
          induction M with | zero => simp [spitzExp] | succ M ihM => simp [spitzExp, ihM]
        exact (h0 N).symm
      · set α := binEntropy (Real.log 2 / Real.log 3)
        have hR : ((m + 1 : ℕ) : ℝ) * (ballotWordCount (m + 1) : ℝ) =
            ∑ n ∈ Finset.Icc 1 (m + 1), (tailWordCount n : ℝ) * (ballotWordCount (m + 1 - n) : ℝ) := by
          exact_mod_cast (spitzer_irrational_ballot_integer_convolution).2 (m + 1) (by omega)
        have hnorm_conv : ((m + 1 : ℕ) : ℝ) * normBallot (m + 1) =
            ∑ n ∈ Finset.Icc 1 (m + 1), normTail n * normBallot (m + 1 - n) := by
          calc ((m + 1 : ℕ) : ℝ) * normBallot (m + 1)
              = (((m + 1 : ℕ) : ℝ) * (ballotWordCount (m + 1) : ℝ)) / (2 : ℝ) ^ (α * ((m + 1 : ℕ) : ℝ)) := by unfold normBallot; ring
            _ = (∑ n ∈ Finset.Icc 1 (m + 1), (tailWordCount n : ℝ) * (ballotWordCount (m + 1 - n) : ℝ)) /
                  (2 : ℝ) ^ (α * ((m + 1 : ℕ) : ℝ)) := by rw [hR]
            _ = ∑ n ∈ Finset.Icc 1 (m + 1), ((tailWordCount n : ℝ) * (ballotWordCount (m + 1 - n) : ℝ)) /
                  (2 : ℝ) ^ (α * ((m + 1 : ℕ) : ℝ)) := Finset.sum_div _ _ _
            _ = ∑ n ∈ Finset.Icc 1 (m + 1), normTail n * normBallot (m + 1 - n) := by
                  refine Finset.sum_congr rfl fun n hn => ?_
                  have hsp : (2 : ℝ) ^ (α * ((m + 1 : ℕ) : ℝ)) =
                      (2 : ℝ) ^ (α * (n : ℝ)) * (2 : ℝ) ^ (α * ((m + 1 - n : ℕ) : ℝ)) := by
                    rw [← Real.rpow_add (by norm_num)]; congr 1; rw [Nat.cast_sub (Finset.mem_Icc.mp hn).2]; ring
                  unfold normTail normBallot; rw [hsp]; ring
        have hsp := spitzExp_conv normTail N (m + 1); rw [min_eq_right hKN] at hsp
        have hsum_eq : ∑ n ∈ Finset.Icc 1 (m + 1), normTail n * normBallot (m + 1 - n) =
            ∑ n ∈ Finset.Icc 1 (m + 1), normTail n * spitzExp normTail N (m + 1 - n) :=
          Finset.sum_congr rfl fun n hn => by
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1; rw [ih (m + 1 - n) (by omega) (by omega)]
        exact mul_left_cancel₀ (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0) (by linarith)

private lemma inv_sqrt_le_two_diff_sqrt {n : ℕ} (hn : 1 ≤ n) :
    1 / Real.sqrt (n : ℝ) ≤ 2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) := by
  have hsq_diff : (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) * (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) = 1 := by
    have := Real.sq_sqrt (Nat.cast_nonneg n); have := Real.sq_sqrt (Nat.cast_nonneg (n - 1))
    have : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub hn]; ring
    nlinarith
  have hle_sum : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ)); linarith
  have hdiff_nn : 0 ≤ Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ) := by
    have := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ)); linarith
  have hmul : 1 ≤ (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) * (2 * Real.sqrt (n : ℝ)) :=
    hsq_diff ▸ mul_le_mul_of_nonneg_left hle_sum hdiff_nn
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hn))]; linarith

private lemma sum_inv_sqrt_le_two_sqrt (H : ℕ) : ∑ n ∈ Finset.Icc 1 H, 1 / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (H : ℝ) := by
  calc ∑ n ∈ Finset.Icc 1 H, 1 / Real.sqrt (n : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 H, 2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) := Finset.sum_le_sum fun n hn => inv_sqrt_le_two_diff_sqrt (Finset.mem_Icc.mp hn).1
    _ = 2 * ∑ n ∈ Finset.range H, (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) := by
        rw [← Finset.mul_sum]; congr 1
        exact Finset.sum_bij (fun n _ => n - 1) (fun n hn => by simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega)
          (fun n₁ h1 n₂ h2 heq => by simp only [Finset.mem_Icc] at h1 h2; omega)
          (fun k hk => by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; exact ⟨k + 1, by omega, by omega⟩)
          (fun n hn => by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1])
    _ = 2 * Real.sqrt (H : ℝ) := by rw [Finset.sum_range_sub (fun k => Real.sqrt (k : ℝ)) H]; simp

private lemma inv_nsqrt_le_two_diff {n : ℕ} (hn : 2 ≤ n) :
    1 / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ 2 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
  have hs_n : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hs_n1 : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n - 1))
  have hle_sqrt : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hstep := (div_le_iff₀ hs_n).mp (inv_sqrt_le_two_diff_sqrt (by omega : 1 ≤ n))
  rw [show 2 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) = (2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ))) / (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) by field_simp [hs_n.ne', hs_n1.ne'],
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right hle_sqrt hs_n.le
  calc 1 * (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ))
      ≤ (2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) * Real.sqrt (n : ℝ)) * (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_right hstep (by positivity)
    _ ≤ (2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hs_n.le)
    _ = 2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        calc (2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))
            = 2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) * ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ)) := by ring
          _ = _ := by rw [hsq]

private lemma normBallot_sum_le_exp72 (N : ℕ) : ∑ K ∈ Finset.range (N + 1), normBallot K ≤ Real.exp 72 := by
  have hsum_eq : ∑ K ∈ Finset.range (N + 1), normBallot K = ∑ K ∈ Finset.range (N + 1), spitzExp normTail N K :=
    Finset.sum_congr rfl fun K hK => normBallot_eq_spitzExp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hK))
  have hIcc_le : ∑ n ∈ Finset.Icc 1 N, normTail n / (n : ℝ) ≤ 72 := by
    rcases N with _ | M
    · simp
    · have hIcc_split : Finset.Icc 1 (M + 1) = insert 1 (Finset.Icc 2 (M + 1)) := by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_split, Finset.sum_insert (by simp)]
      have h1 : normTail 1 / (1 : ℝ) ≤ 24 := by simpa using normTail_le_24_div_sqrt 1 le_rfl
      have htail : ∑ n ∈ Finset.Icc 2 (M + 1), normTail n / (n : ℝ) ≤ 48 := by
        calc ∑ n ∈ Finset.Icc 2 (M + 1), normTail n / (n : ℝ)
            ≤ ∑ n ∈ Finset.Icc 2 (M + 1), 24 / ((n : ℝ) * Real.sqrt (n : ℝ)) := Finset.sum_le_sum fun n hn =>
                (div_le_div_of_nonneg_right (normTail_le_24_div_sqrt n (le_trans (by decide) (Finset.mem_Icc.mp hn).1)) (Nat.cast_nonneg n)).trans_eq (by ring)
          _ ≤ ∑ n ∈ Finset.Icc 2 (M + 1), 48 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := Finset.sum_le_sum fun n hn => by
                have hns := inv_nsqrt_le_two_diff (Finset.mem_Icc.mp hn).1; rw [show 24 / ((n : ℝ) * Real.sqrt (n : ℝ)) = 24 * (1 / ((n : ℝ) * Real.sqrt (n : ℝ))) by ring]; linarith
          _ = 48 * ∑ k ∈ Finset.range M, (1 / Real.sqrt ((k + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((k + 2 : ℕ) : ℝ)) := by
              rw [← Finset.mul_sum]; congr 1
              exact Finset.sum_bij (fun n _ => n - 2) (fun n hn => by simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega)
                (fun n₁ h1 n₂ h2 heq => by simp only [Finset.mem_Icc] at h1 h2; omega)
                (fun k hk => by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; exact ⟨k + 2, by omega, by omega⟩)
                (fun n hn => by have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1; rw [show n - 2 + 1 = n - 1 by omega, show n - 2 + 2 = n by omega])
          _ = 48 * (1 / Real.sqrt ((0 + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((M + 1 : ℕ) : ℝ)) := by
              congr 1; simpa only [zero_add] using Finset.sum_range_sub' (fun k => 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) M
          _ ≤ 48 * 1 := mul_le_mul_of_nonneg_left (by
              have hnn : 0 ≤ 1 / Real.sqrt ((M + 1 : ℕ) : ℝ) := by positivity
              have h1s : 1 / Real.sqrt ((0 + 1 : ℕ) : ℝ) = 1 := by simp
              linarith) (by norm_num)
          _ = 48 := by ring
      linarith
  exact le_trans (le_of_eq hsum_eq) (le_trans (spitzExp_sum_le_exp normTail_nonneg N N) (Real.exp_le_exp.mpr hIcc_le))

private lemma normBallot_dyadic_split (K : ℕ) (hK : 2 ≤ K) (B_lo : ℝ) (hB_lo_nn : 0 ≤ B_lo)
    (hB_lo : ∀ n ∈ Finset.Icc 1 (K / 2), normBallot (K - n) ≤ B_lo) :
    (K : ℝ) * normBallot K ≤ B_lo * (48 * Real.sqrt (K : ℝ)) + (48 * Real.exp 72) / Real.sqrt (K : ℝ) := by
  let H : ℕ := K / 2; have hH1 : 1 ≤ H := by dsimp [H]; omega
  have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < K))
  have hsqrt_le : Real.sqrt (K : ℝ) ≤ 2 * Real.sqrt (H : ℝ) := by
    calc Real.sqrt (K : ℝ) ≤ Real.sqrt (4 * (H : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast (by dsimp [H]; omega : K ≤ 4 * H))
      _ = Real.sqrt (2 ^ 2 * (H : ℝ)) := by norm_num
      _ = 2 * Real.sqrt (H : ℝ) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hpart1 : ∑ n ∈ Finset.Icc 1 H, normTail n * normBallot (K - n) ≤ B_lo * (48 * Real.sqrt (K : ℝ)) := by
    have hsum_H : ∑ n ∈ Finset.Icc 1 H, (24 : ℝ) / Real.sqrt (n : ℝ) ≤ 48 * Real.sqrt (K : ℝ) :=
      calc ∑ n ∈ Finset.Icc 1 H, (24 : ℝ) / Real.sqrt (n : ℝ)
          = 24 * ∑ n ∈ Finset.Icc 1 H, 1 / Real.sqrt (n : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
        _ ≤ 24 * (2 * Real.sqrt (H : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sqrt_le_two_sqrt H) (by norm_num)
        _ ≤ 48 * Real.sqrt (K : ℝ) := by
            have hsqrt_HK : Real.sqrt (H : ℝ) ≤ Real.sqrt (K : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (by dsimp [H]; omega : H ≤ K))
            linarith
    calc ∑ n ∈ Finset.Icc 1 H, normTail n * normBallot (K - n)
        ≤ ∑ n ∈ Finset.Icc 1 H, (24 / Real.sqrt (n : ℝ)) * B_lo := Finset.sum_le_sum fun n hn =>
            mul_le_mul (normTail_le_24_div_sqrt n (Finset.mem_Icc.mp hn).1) (hB_lo n hn) (normBallot_nonneg _) (by positivity)
      _ = B_lo * ∑ n ∈ Finset.Icc 1 H, (24 : ℝ) / Real.sqrt (n : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
      _ ≤ B_lo * (48 * Real.sqrt (K : ℝ)) := mul_le_mul_of_nonneg_left hsum_H hB_lo_nn
  have hpart2 : ∑ n ∈ Finset.Icc (H + 1) K, normTail n * normBallot (K - n) ≤ (48 * Real.exp 72) / Real.sqrt (K : ℝ) := by
    have h48 : ∀ n ∈ Finset.Icc (H + 1) K, normTail n ≤ 48 / Real.sqrt (K : ℝ) := fun n hn => by
      have hHn : H ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (le_trans hH1 hHn))
      have hsK : Real.sqrt (K : ℝ) ≤ 2 * Real.sqrt (n : ℝ) :=
        le_trans hsqrt_le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hHn)) (by norm_num))
      refine le_trans (normTail_le_24_div_sqrt n (le_trans hH1 hHn)) ?_; rw [div_le_div_iff₀ hsn hsqrtK_pos]; nlinarith
    have hsum_b : ∑ n ∈ Finset.Icc (H + 1) K, normBallot (K - n) ≤ Real.exp 72 := by
      have himg : ∑ n ∈ Finset.Icc (H + 1) K, normBallot (K - n) = ∑ m ∈ (Finset.Icc (H + 1) K).image (fun n => K - n), normBallot m := by
        symm; refine Finset.sum_image fun n₁ h1 n₂ h2 heq => ?_; have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).2; omega
      rw [himg]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩; exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).1; omega))
        (fun _ _ _ => normBallot_nonneg _)) (normBallot_sum_le_exp72 K)
    calc ∑ n ∈ Finset.Icc (H + 1) K, normTail n * normBallot (K - n)
        ≤ ∑ n ∈ Finset.Icc (H + 1) K, (48 / Real.sqrt (K : ℝ)) * normBallot (K - n) := Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (h48 n hn) (normBallot_nonneg _)
      _ = (48 / Real.sqrt (K : ℝ)) * ∑ n ∈ Finset.Icc (H + 1) K, normBallot (K - n) := (Finset.mul_sum _ _ _).symm
      _ ≤ (48 / Real.sqrt (K : ℝ)) * Real.exp 72 := mul_le_mul_of_nonneg_left hsum_b (by positivity)
      _ = (48 * Real.exp 72) / Real.sqrt (K : ℝ) := by ring
  have hIcc_split : Finset.Icc 1 K = Finset.Icc 1 H ∪ Finset.Icc (H + 1) K := by ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 H) (Finset.Icc (H + 1) K) := by rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hsp := spitzExp_conv normTail K K
  rw [min_eq_right le_rfl, ← normBallot_eq_spitzExp (K := K) (N := K) le_rfl] at hsp
  have hconv : (K : ℝ) * normBallot K = ∑ n ∈ Finset.Icc 1 K, normTail n * normBallot (K - n) := by
    rw [hsp]; exact Finset.sum_congr rfl fun n hn => by rw [@normBallot_eq_spitzExp (K - n) K (by have := (Finset.mem_Icc.mp hn).2; omega)]
  rw [hconv, hIcc_split, Finset.sum_union hdisj]; linarith

private lemma normBallot_two_step_k_inv_three_halves :
    ∃ C₃₂ : ℝ, 0 < C₃₂ ∧ ∀ K : ℕ, 1 ≤ K → normBallot K ≤ C₃₂ / ((K : ℝ) * Real.sqrt (K : ℝ)) := by
  let E : ℝ := Real.exp 72; let C₁ : ℝ := 2304 + 48 * E; let C₃₂ : ℝ := 96 * C₁ + 48 * E
  have hE_pos : 0 < E := Real.exp_pos 72
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₃₂_pos : 0 < C₃₂ := by positivity
  have hstep1 : ∀ K : ℕ, 1 ≤ K → normBallot K ≤ C₁ / (K : ℝ) := fun K hK => by
    rcases lt_or_ge K 2 with hK1 | hK2
    · have : K = 1 := by omega
      subst this; have hb1 := le_trans (normBallot_le_normTail le_rfl) (normTail_le_24_div_sqrt 1 le_rfl)
      simp only [Nat.cast_one, Real.sqrt_one, div_one] at hb1 ⊢; linarith
    · have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hK)
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hK)
      have hsqrt_le : Real.sqrt (K : ℝ) ≤ 2 * Real.sqrt ((K / 2 : ℕ) : ℝ) := by
        calc Real.sqrt (K : ℝ) ≤ Real.sqrt (4 * ((K / 2 : ℕ) : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : K ≤ 4 * (K / 2)))
          _ = Real.sqrt (2 ^ 2 * ((K / 2 : ℕ) : ℝ)) := by norm_num
          _ = 2 * Real.sqrt ((K / 2 : ℕ) : ℝ) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      have hsplit := normBallot_dyadic_split K hK2 (48 / Real.sqrt (K : ℝ)) (by positivity) fun n hn => by
        have hKmn1 : 1 ≤ K - n := by have := (Finset.mem_Icc.mp hn).2; omega
        have hnb := le_trans (normBallot_le_normTail hKmn1) (normTail_le_24_div_sqrt (K - n) hKmn1)
        have hs := Real.sqrt_pos.mpr (by exact_mod_cast hKmn1 : (0 : ℝ) < (K - n : ℕ))
        have hsK : Real.sqrt (K : ℝ) ≤ 2 * Real.sqrt ((K - n : ℕ) : ℝ) :=
          le_trans hsqrt_le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).2; omega : K / 2 ≤ K - n))) (by norm_num))
        refine le_trans hnb ?_; rw [div_le_div_iff₀ hs hsqrtK_pos]; nlinarith
      have h1 : (48 / Real.sqrt (K : ℝ)) * (48 * Real.sqrt (K : ℝ)) = 2304 := by field_simp [hsqrtK_pos.ne']; norm_num
      have h2 : (48 * E) / Real.sqrt (K : ℝ) ≤ 48 * E := div_le_self (by positivity) hsqrt_ge1
      rw [le_div_iff₀ (by exact_mod_cast hK : (0 : ℝ) < (K : ℝ)), mul_comm (normBallot K) (K : ℝ)]; linarith
  refine ⟨C₃₂, hC₃₂_pos, fun K hK => ?_⟩
  rcases lt_or_ge K 2 with hK1 | hK2
  · have : K = 1 := by omega
    subst this; have hb1 := hstep1 1 le_rfl; simp only [Nat.cast_one, div_one, Real.sqrt_one, mul_one] at hb1 ⊢; dsimp [C₃₂]; linarith
  · have hKr_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKr_pos
    have hsplit := normBallot_dyadic_split K hK2 (2 * C₁ / (K : ℝ)) (by positivity) fun n hn => by
      have hKmn1 : 1 ≤ K - n := by have := (Finset.mem_Icc.mp hn).2; omega
      refine le_trans (hstep1 (K - n) hKmn1) ?_; rw [div_le_div_iff₀ (by exact_mod_cast hKmn1) hKr_pos]
      have : (K : ℝ) ≤ 2 * ((K - n : ℕ) : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).2; omega : K ≤ 2 * (K - n))
      nlinarith
    have hsq_eq : (Real.sqrt (K : ℝ)) ^ 2 = (K : ℝ) := Real.sq_sqrt (Nat.cast_nonneg K)
    have hmul_eq : (2 * C₁ / (K : ℝ)) * (48 * Real.sqrt (K : ℝ)) = (96 * C₁) / Real.sqrt (K : ℝ) := by
      field_simp [hKr_pos.ne', hsqrtK_pos.ne']; linarith [hsq_eq]
    rw [le_div_iff₀ (mul_pos hKr_pos hsqrtK_pos)]
    calc normBallot K * ((K : ℝ) * Real.sqrt (K : ℝ)) = ((K : ℝ) * normBallot K) * Real.sqrt (K : ℝ) := by ring
      _ ≤ ((96 * C₁) / Real.sqrt (K : ℝ) + (48 * E) / Real.sqrt (K : ℝ)) * Real.sqrt (K : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hsqrtK_pos.le
      _ = C₃₂ := by dsimp [C₃₂]; field_simp [hsqrtK_pos.ne']

private lemma finOnesPrefix_eq_onesTotal (K t : ℕ) (ht : t ≤ K) (g : ℕ → Bool) :
    finOnesPrefix t (fun i : Fin K => g i.val) = onesTotal t g := by
  unfold finOnesPrefix onesTotal
  refine Finset.card_bij (fun i _ => i.val)
    (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_range, true_and] at hi ⊢; exact hi)
    (fun _ _ _ _ h => Fin.ext h)
    (fun k hk => by simp only [Finset.mem_filter, Finset.mem_range] at hk
                    exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1, hk.2⟩, rfl⟩)

theorem ballot_normalised_series_summable_and_k_inv_three_halves :
    (∀ N : ℕ, ∑ K ∈ Finset.range (N + 1), normBallot K ≤ Real.exp 72) ∧
    (∃ C₃₂ : ℝ, 0 < C₃₂ ∧ ∀ K : ℕ, 1 ≤ K →
      (ballotWordCount K : ℝ) ≤ (C₃₂ / ((K : ℝ) * Real.sqrt (K : ℝ))) *
          (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ))) ∧
    (∃ K₀ : ℕ, 16 ≤ K₀ ∧ ∃ C_sh : ℝ, 0 < C_sh ∧ ∀ K : ℕ, K₀ ≤ K →
      ((((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card : ℕ) : ℝ) ≤
        (C_sh / ((K : ℝ) * Real.sqrt (K : ℝ))) * (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ))) := by
  refine ⟨normBallot_sum_le_exp72, ?_, ?_⟩
  · rcases normBallot_two_step_k_inv_three_halves with ⟨C₃₂, hC₃₂_pos, hbd⟩
    refine ⟨C₃₂, hC₃₂_pos, fun K hK => ?_⟩
    have hbdK := hbd K hK; unfold normBallot at hbdK
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mp hbdK
  · rcases full_prefix_and_multileg_strict_valley_ballot_lock with ⟨K₀, _, hK₀⟩
    rcases normBallot_two_step_k_inv_three_halves with ⟨C₃₂, hC₃₂_pos, hbd⟩
    refine ⟨max K₀ 16, le_max_right _ _, C₃₂, hC₃₂_pos, fun K hK => ?_⟩
    have hKK₀ : K₀ ≤ K := le_trans (le_max_left _ _) hK
    have hK1 : 1 ≤ K := by have := le_max_right K₀ 16; omega
    let S_shell := (Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)
    have hcard : S_shell.card ≤ ballotWordCount K := by
      unfold ballotWordCount
      refine Finset.card_le_card_of_injOn (fun y => fun i : Fin K => (iterShortcut i.val y % 2 == 1)) ?_ ?_
      · intro y hy; simp only [S_shell, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hy
        rw [Finset.mem_coe, ballotPosWords, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun t ht1 htK => ?_⟩
        dsimp only; rw [finOnesPrefix_eq_onesTotal K t htK (fun k => iterShortcut k y % 2 == 1)]
        exact hK₀ K hKK₀ y hy.1.1 hy.1.2 hy.2 t ht1 (le_trans htK (Nat.le_self_pow (by decide : 2 ≠ 0) K))
      · intro y₁ hy₁ y₂ hy₂ heq; simp only [S_shell, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico] at hy₁ hy₂
        exact bucketA_word_inj_on_shell K y₁ y₂ hy₁.1.1 hy₁.1.2 hy₂.1.1 hy₂.1.2 (fun i hiK => congrFun heq ⟨i, hiK⟩)
    have hcard_r : (S_shell.card : ℝ) ≤ (ballotWordCount K : ℝ) := by exact_mod_cast hcard
    have hbdK := hbd K hK1; unfold normBallot at hbdK
    exact le_trans hcard_r ((div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mp hbdK)

/-! ## 3. Global `[1, X]` `O(X^{H₂(log₃ 2)} / (log₂ X)^{3/2})` Power-Saving Bound -/

theorem global_strict_valley_log_three_halves_power_saving :
    (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ X : ℕ, 2 ≤ X →
      ((((Finset.Icc 1 X).filter (fun y => IsStrictForeverValley y)).card : ℕ) : ℝ) ≤
        C₂ * (X : ℝ) ^ binEntropy (Real.log 2 / Real.log 3) / ((Nat.log 2 X : ℝ) * Real.sqrt (Nat.log 2 X : ℝ))) ∧
    (∃ C_sh : ℝ, 0 < C_sh ∧ ∃ K_wit : ℕ, 2 ^ 27 < 2 ^ K_wit ∧ (C_sh / ((K_wit : ℝ) * Real.sqrt (K_wit : ℝ))) < 1) := by
  rcases global_strict_valley_exact_binEntropy_power_saving.1 with ⟨C₀, hC₀_pos, hC₀_bd⟩
  rcases ballot_normalised_series_summable_and_k_inv_three_halves.2.2 with ⟨K₀, hK₀16, C_sh, hCsh_pos, hK₀_bd⟩
  rcases binEntropy_p0_bounds with ⟨hα_pos, _⟩
  have hα_half : (1 / 2 : ℝ) < binEntropy (Real.log 2 / Real.log 3) :=
    lt_trans (by norm_num) two_bucket_low_switch_strict_subentropy_bound.1.2
  set α : ℝ := binEntropy (Real.log 2 / Real.log 3); set r : ℝ := (2 : ℝ) ^ α
  have hr_gt1 : 1 < r := by dsimp [r]; rw [← Real.rpow_zero (2 : ℝ)]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hα_pos
  set K_half : ℕ := max (2 * K₀) 44
  set C₂ : ℝ := max (C₀ * ((K_half : ℝ) * Real.sqrt (K_half : ℝ))) (C₀ + (4 * Real.sqrt 2 * C_sh) * (r / (r - 1)))
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le (by positivity : 0 < C₀ * ((K_half : ℝ) * Real.sqrt (K_half : ℝ))) (le_max_left _ _)
  refine ⟨⟨C₂, hC₂_pos, fun X hX2 => ?_⟩, C_sh, hCsh_pos, ?_⟩
  · set L : ℕ := Nat.log 2 X
    have hL_ge1 : 1 ≤ L := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : X ≠ 0)).mpr (by omega)
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_ge1
    have hsqrtL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
    have hdenom_pos : 0 < (L : ℝ) * Real.sqrt (L : ℝ) := mul_pos hL_pos hsqrtL_pos
    by_cases hL_small : L ≤ K_half
    · have hC0_le : C₀ * ((L : ℝ) * Real.sqrt (L : ℝ)) ≤ C₂ := le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (by exact_mod_cast hL_small) (Real.sqrt_le_sqrt (by exact_mod_cast hL_small))
          (by positivity) (by positivity)) hC₀_pos.le) (le_max_left _ _)
      rw [le_div_iff₀ hdenom_pos]
      calc ((((Finset.Icc 1 X).filter (fun y => IsStrictForeverValley y)).card : ℕ) : ℝ) * ((L : ℝ) * Real.sqrt (L : ℝ))
          ≤ (C₀ * (X : ℝ) ^ α) * ((L : ℝ) * Real.sqrt (L : ℝ)) := mul_le_mul_of_nonneg_right (hC₀_bd X (by omega)) hdenom_pos.le
        _ = (C₀ * ((L : ℝ) * Real.sqrt (L : ℝ))) * (X : ℝ) ^ α := by ring
        _ ≤ C₂ * (X : ℝ) ^ α := mul_le_mul_of_nonneg_right hC0_le (by positivity)
    · have hL_gt : K_half < L := Nat.lt_of_not_ge hL_small
      set M : ℕ := L / 2
      have hM_ge_K0 : K₀ ≤ M := by dsimp [M, K_half] at hL_gt ⊢; omega
      have hLM_ge22 : 22 ≤ L - M := by dsimp [M, K_half] at hL_gt ⊢; omega
      have hX_split : (Finset.Icc 1 X).filter (fun y => IsStrictForeverValley y) ⊆
          (Finset.Icc 1 (2 ^ M)).filter (fun y => IsStrictForeverValley y) ∪
            (Finset.Ico M (L + 1)).biUnion (fun K => (Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)) := by
        intro y hy; rw [Finset.mem_filter, Finset.mem_Icc] at hy; rcases hy with ⟨⟨hy1, hyX⟩, hy_val⟩
        by_cases hyM : y ≤ 2 ^ M
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy1, hyM⟩, hy_val⟩)
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Nat.log 2 y, ?_, ?_⟩)
          · exact Finset.mem_Ico.mpr ⟨(Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by omega),
              Nat.lt_succ_of_le (Nat.log_mono_right hyX)⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega),
              Nat.lt_pow_succ_log_self (by decide : 1 < 2) y⟩, hy_val⟩
      have hcard_split : (((Finset.Icc 1 X).filter (fun y => IsStrictForeverValley y)).card : ℝ) ≤
          (((Finset.Icc 1 (2 ^ M)).filter (fun y => IsStrictForeverValley y)).card : ℝ) +
            ∑ K ∈ Finset.Ico M (L + 1), (((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hX_split)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
      have hlow_bd : (((Finset.Icc 1 (2 ^ M)).filter (fun y => IsStrictForeverValley y)).card : ℝ) ≤
          C₀ * (X : ℝ) ^ α / ((L : ℝ) * Real.sqrt (L : ℝ)) := by
        have hc := hC₀_bd (2 ^ M) (Nat.one_le_pow M 2 (by decide))
        have hquart_pow : ∀ n : ℕ, 22 ≤ n → (2 * n + 1) ^ 4 ≤ 2 ^ n := by
          intro n hn; induction n with
          | zero => omega
          | succ k ih =>
              by_cases hk : k < 22
              · have : k = 21 := by omega
                subst this; decide
              · have ih' := ih (by omega)
                have hstep4 : (2 * (k + 1) + 1) ^ 4 ≤ 2 * (2 * k + 1) ^ 4 := by
                  have hpow := Nat.pow_le_pow_left (by omega : 9 * (2 * (k + 1) + 1) ≤ 10 * (2 * k + 1)) 4
                  rw [mul_pow, mul_pow] at hpow; omega
                calc (2 * (k + 1) + 1) ^ 4 ≤ 2 * (2 * k + 1) ^ 4 := hstep4
                  _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih'
                  _ = 2 ^ (k + 1) := by rw [pow_succ]; ring
        have hL4_le : L ^ 4 ≤ 2 ^ (L - M) := le_trans (Nat.pow_le_pow_left (by dsimp [M]; omega) 4) (hquart_pow (L - M) hLM_ge22)
        have h1L : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
        have hLsL_le : (L : ℝ) * Real.sqrt (L : ℝ) ≤ ((2 ^ (L - M) : ℕ) : ℝ) ^ α := by
          have h1 : Real.sqrt (L : ℝ) ≤ (L : ℝ) := (Real.sqrt_le_sqrt (by nlinarith : (L : ℝ) ≤ (L : ℝ) ^ 2)).trans (Real.sqrt_sq hL_pos.le).le
          have hL4_real : ((L ^ 4 : ℕ) : ℝ) = ((L : ℝ) ^ 2) ^ 2 := by push_cast; ring
          have h2 : (L : ℝ) * Real.sqrt (L : ℝ) ≤ ((2 ^ (L - M) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow]
            calc (L : ℝ) * Real.sqrt (L : ℝ) ≤ (L : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_left h1 hL_pos.le
              _ = Real.sqrt (((L : ℝ) ^ 2) ^ 2) := by rw [Real.sqrt_sq (by positivity)]; ring
              _ = Real.sqrt ((L ^ 4 : ℕ) : ℝ) := by rw [← hL4_real]
              _ ≤ Real.sqrt ((2 ^ (L - M) : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hL4_le)
          exact h2.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_pow (L - M) 2 (by decide)) hα_half.le)
        have h2L_le_X : ((2 ^ L : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
        have hprod_eq : ((2 ^ (L - M) : ℕ) : ℝ) ^ α * ((2 ^ M : ℕ) : ℝ) ^ α = ((2 ^ L : ℕ) : ℝ) ^ α := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; norm_cast
          rw [← pow_add, Nat.sub_add_cancel (by dsimp [M]; omega : M ≤ L)]
        have hmain : ((L : ℝ) * Real.sqrt (L : ℝ)) * (C₀ * ((2 ^ M : ℕ) : ℝ) ^ α) ≤ C₀ * (X : ℝ) ^ α := by
          calc ((L : ℝ) * Real.sqrt (L : ℝ)) * (C₀ * ((2 ^ M : ℕ) : ℝ) ^ α)
              = C₀ * (((L : ℝ) * Real.sqrt (L : ℝ)) * ((2 ^ M : ℕ) : ℝ) ^ α) := by ring
            _ ≤ C₀ * (((2 ^ (L - M) : ℕ) : ℝ) ^ α * ((2 ^ M : ℕ) : ℝ) ^ α) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLsL_le (by positivity)) hC₀_pos.le
            _ = C₀ * ((2 ^ L : ℕ) : ℝ) ^ α := by rw [hprod_eq]
            _ ≤ C₀ * (X : ℝ) ^ α := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2L_le_X hα_pos.le) hC₀_pos.le
        rw [le_div_iff₀ hdenom_pos]
        calc (((Finset.Icc 1 (2 ^ M)).filter (fun y => IsStrictForeverValley y)).card : ℝ) * ((L : ℝ) * Real.sqrt (L : ℝ))
            ≤ (C₀ * ((2 ^ M : ℕ) : ℝ) ^ α) * ((L : ℝ) * Real.sqrt (L : ℝ)) := mul_le_mul_of_nonneg_right hc hdenom_pos.le
          _ = ((L : ℝ) * Real.sqrt (L : ℝ)) * (C₀ * ((2 ^ M : ℕ) : ℝ) ^ α) := by ring
          _ ≤ C₀ * (X : ℝ) ^ α := hmain
      have hhigh_bd : (∑ K ∈ Finset.Ico M (L + 1), (((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card : ℝ)) ≤
          ((4 * Real.sqrt 2 * C_sh) * (r / (r - 1))) * (X : ℝ) ^ α / ((L : ℝ) * Real.sqrt (L : ℝ)) := by
        have hcoef_le : ∀ K ∈ Finset.Ico M (L + 1), C_sh / ((K : ℝ) * Real.sqrt (K : ℝ)) ≤ (4 * Real.sqrt 2 * C_sh) / ((L : ℝ) * Real.sqrt (L : ℝ)) := fun K hKmem => by
          have hMK : M ≤ K := (Finset.mem_Ico.mp hKmem).1
          have hL4K : (L : ℝ) ≤ 4 * (K : ℝ) := by exact_mod_cast (by dsimp [M] at hM_ge_K0 hMK ⊢; omega : L ≤ 4 * K)
          have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by dsimp [M, K_half] at hL_gt hMK ⊢; omega : 0 < K)
          have hsq_le : Real.sqrt (L : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
            calc Real.sqrt (L : ℝ) ≤ Real.sqrt (4 * (K : ℝ)) := Real.sqrt_le_sqrt hL4K
              _ = Real.sqrt (2 ^ 2 * (K : ℝ)) := by norm_num
              _ = 2 * Real.sqrt (K : ℝ) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
          have hL2K_tight : (L : ℝ) ≤ 2 * Real.sqrt 2 * (K : ℝ) := by
            have h21_sq : (21 / 10 : ℝ) ≤ 2 * Real.sqrt 2 := by
              rw [show (21 / 10 : ℝ) = Real.sqrt ((21 / 10) ^ 2) from (Real.sqrt_sq (by norm_num)).symm,
                show 2 * Real.sqrt 2 = Real.sqrt (2 ^ 2 * 2) from by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]]
              exact Real.sqrt_le_sqrt (by norm_num)
            have h21 : (21 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by dsimp [M, K_half] at hL_gt hMK ⊢; omega : 21 ≤ K)
            have hK2 : (L : ℝ) ≤ 2 * (K : ℝ) + 1 := by exact_mod_cast (by dsimp [M] at hM_ge_K0 hMK ⊢; omega : L ≤ 2 * K + 1)
            nlinarith
          have hL32_le : (L : ℝ) * Real.sqrt (L : ℝ) ≤ (4 * Real.sqrt 2) * ((K : ℝ) * Real.sqrt (K : ℝ)) :=
            (mul_le_mul hL2K_tight hsq_le hsqrtL_pos.le (by positivity)).trans_eq (by ring)
          rw [div_le_div_iff₀ (mul_pos hK_pos (Real.sqrt_pos.mpr hK_pos)) hdenom_pos]
          calc C_sh * ((L : ℝ) * Real.sqrt (L : ℝ)) ≤ C_sh * ((4 * Real.sqrt 2) * ((K : ℝ) * Real.sqrt (K : ℝ))) :=
                mul_le_mul_of_nonneg_left hL32_le hCsh_pos.le
            _ = (4 * Real.sqrt 2 * C_sh) * ((K : ℝ) * Real.sqrt (K : ℝ)) := by ring
        have hterm_le : ∀ K ∈ Finset.Ico M (L + 1),
            (((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card : ℝ) ≤
              ((4 * Real.sqrt 2 * C_sh) / ((L : ℝ) * Real.sqrt (L : ℝ))) * r ^ K := fun K hKmem => by
          have hbd := hK₀_bd K (le_trans hM_ge_K0 (Finset.mem_Ico.mp hKmem).1)
          have hrK_eq : r ^ K = (2 : ℝ) ^ (α * (K : ℝ)) := by
            dsimp [r, α]; rw [← Real.rpow_natCast ((2 : ℝ) ^ binEntropy (Real.log 2 / Real.log 3)) K, ← Real.rpow_mul (by norm_num)]
          rw [← hrK_eq] at hbd; exact le_trans hbd (mul_le_mul_of_nonneg_right (hcoef_le K hKmem) (by positivity))
        have hsum_ico : (∑ K ∈ Finset.Ico M (L + 1),
            (((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card : ℝ)) ≤
            ((4 * Real.sqrt 2 * C_sh) / ((L : ℝ) * Real.sqrt (L : ℝ))) * ∑ K ∈ Finset.range (L + 1), r ^ K := by
          have h1 := Finset.sum_le_sum hterm_le
          have h2 : ∑ K ∈ Finset.Ico M (L + 1), ((4 * Real.sqrt 2 * C_sh) / ((L : ℝ) * Real.sqrt (L : ℝ))) * r ^ K ≤
              ∑ K ∈ Finset.range (L + 1), ((4 * Real.sqrt 2 * C_sh) / ((L : ℝ) * Real.sqrt (L : ℝ))) * r ^ K :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun K hKmem => Finset.mem_range.mpr (Finset.mem_Ico.mp hKmem).2) (fun _ _ _ => by positivity)
          have h3 := Finset.mul_sum (Finset.range (L + 1)) (fun K => r ^ K) ((4 * Real.sqrt 2 * C_sh) / ((L : ℝ) * Real.sqrt (L : ℝ)))
          linarith
        have hgeom : ∑ K ∈ Finset.range (L + 1), r ^ K ≤ (r / (r - 1)) * r ^ L := by
          have hne : r - 1 ≠ 0 := by linarith
          rw [geom_sum_eq hr_gt1.ne', div_le_iff₀ (by linarith : 0 < r - 1)]
          have hrhs : (r / (r - 1)) * r ^ L * (r - 1) = r ^ (L + 1) := by rw [pow_succ']; field_simp [hne]
          linarith
        have hrL_le_X : r ^ L ≤ (X : ℝ) ^ α := by
          have hrL_eq : r ^ L = ((2 ^ L : ℕ) : ℝ) ^ α := by
            dsimp only [r]; rw [← Real.rpow_natCast ((2 : ℝ) ^ α) L, ← Real.rpow_mul (by norm_num),
              mul_comm α (L : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]; norm_cast
          rw [hrL_eq]; exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)) hα_pos.le
        calc (∑ K ∈ Finset.Ico M (L + 1), (((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card : ℝ))
            ≤ ((4 * Real.sqrt 2 * C_sh) / ((L : ℝ) * Real.sqrt (L : ℝ))) * ∑ K ∈ Finset.range (L + 1), r ^ K := hsum_ico
          _ ≤ ((4 * Real.sqrt 2 * C_sh) / ((L : ℝ) * Real.sqrt (L : ℝ))) * ((r / (r - 1)) * r ^ L) := mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ ≤ ((4 * Real.sqrt 2 * C_sh) / ((L : ℝ) * Real.sqrt (L : ℝ))) * ((r / (r - 1)) * (X : ℝ) ^ α) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrL_le_X (div_nonneg (by positivity) (by linarith))) (by positivity)
          _ = ((4 * Real.sqrt 2 * C_sh) * (r / (r - 1))) * (X : ℝ) ^ α / ((L : ℝ) * Real.sqrt (L : ℝ)) := by ring
      have hcomb_final : C₀ * (X : ℝ) ^ α / ((L : ℝ) * Real.sqrt (L : ℝ)) + ((4 * Real.sqrt 2 * C_sh) * (r / (r - 1))) * (X : ℝ) ^ α / ((L : ℝ) * Real.sqrt (L : ℝ)) ≤
          C₂ * (X : ℝ) ^ α / ((L : ℝ) * Real.sqrt (L : ℝ)) := by
        rw [show C₀ * (X : ℝ) ^ α / ((L : ℝ) * Real.sqrt (L : ℝ)) + ((4 * Real.sqrt 2 * C_sh) * (r / (r - 1))) * (X : ℝ) ^ α / ((L : ℝ) * Real.sqrt (L : ℝ)) =
            (C₀ + (4 * Real.sqrt 2 * C_sh) * (r / (r - 1))) * ((X : ℝ) ^ α / ((L : ℝ) * Real.sqrt (L : ℝ))) by ring,
          show C₂ * (X : ℝ) ^ α / ((L : ℝ) * Real.sqrt (L : ℝ)) = C₂ * ((X : ℝ) ^ α / ((L : ℝ) * Real.sqrt (L : ℝ))) by ring]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      linarith [hcard_split, hlow_bd, hhigh_bd, hcomb_final]
  · let K_wit : ℕ := max 28 (Nat.ceil C_sh + 2); have hK28 : 27 < K_wit := by dsimp [K_wit]; omega
    have hKpos : (0 : ℝ) < (K_wit : ℝ) := by exact_mod_cast (by omega : 0 < K_wit)
    have hCsh_lt : C_sh < (K_wit : ℝ) := by
      have h2 : (Nat.ceil C_sh : ℝ) + 2 ≤ (K_wit : ℝ) := by exact_mod_cast le_max_right 28 (Nat.ceil C_sh + 2)
      linarith [Nat.le_ceil C_sh]
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (K_wit : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ K_wit))
    refine ⟨K_wit, Nat.pow_lt_pow_right (by decide : 1 < 2) hK28, ?_⟩
    rw [div_lt_one (mul_pos hKpos (by linarith))]
    exact lt_of_lt_of_le hCsh_lt (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsqrt_ge1 hKpos.le)

end CollatzAnalytic.SpitzerBallotRenewalAndMeanderBound
