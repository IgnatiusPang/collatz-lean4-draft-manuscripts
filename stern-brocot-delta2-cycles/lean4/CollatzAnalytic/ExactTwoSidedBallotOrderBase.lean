/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ExactTwoSidedBallotOrderDefs

/-!
# Exact Two-Sided Order of `|C_L|` (`#610` Base 3 Facade: Theorems 3A & 3B)

Re-exports `CollatzAnalytic.ExactTwoSidedBallotOrderDefs` (Sections 1 & 2: prefix and
segment strict-ballot counts and the 3-segment split upper bound `7680000`) inside the
same namespace, and proves Theorem 3A (`weighted_ballotPrefixCount_le`) and Theorem 3B
(`exact_two_sided_ballot_card_order`).
-/

namespace CollatzAnalytic.ExactTwoSidedBallotOrderBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.BallotSlackConcentrationBase
open CollatzAnalytic.CentralBinomialAndAlphaBase
open CollatzAnalytic.DiscreteMartingaleBallotStoppingBase

/-! ## 3. Theorems 3A & 3B: Prefix Bound, Suffix Bound, & Exact Two-Sided Order of `|C_L|` -/

/-- **Theorem 3A (Prefix Bound, `0` Axioms):**
For every `t ≥ 1`, `2^t < 3^m`, `m ≤ t`:
`α^m (1 - α)^(t - m) * ballotPrefixCount t m ≤ 64000000 * (m - α t + 1) / ((t + 1) √(t + 1))`. -/
theorem weighted_ballotPrefixCount_le {t m : ℕ} (ht : 1 ≤ t) (hballot : 2 ^ t < 3 ^ m) (hm_le : m ≤ t) :
    alphaCollatz ^ m * (1 - alphaCollatz) ^ (t - m) * (ballotPrefixCount t m : ℝ) ≤
      64000000 * (((m : ℝ) - alphaCollatz * (t : ℝ)) + 1) /
        (((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1)) := by
  set p := alphaCollatz
  set q := 1 - p
  have hp_pos : 0 < p := alphaCollatz_pos
  have hq_pos : 0 < q := by linarith [alphaCollatz_lt_two_thirds]
  have hm1 : 1 ≤ m := by
    by_contra h0; push Not at h0
    have : m = 0 := by omega
    subst this; simp at hballot
  have hx1 : 0 < (m : ℝ) - p * (t : ℝ) := by
    have := (two_pow_lt_three_pow_iff_alpha_mul_lt t m).mp hballot; linarith
  have hstep_eq : ballotPrefixCount t m = ballotSegmentCount 1 1 (t - 1) m := by
    cases t with
    | zero => omega
    | succ k =>
        unfold ballotPrefixCount ballotSegmentCount
        rw [Nat.add_sub_cancel]
        refine Finset.card_bij (fun w _ => fun i : Fin k => w i.succ) ?_ ?_ ?_
        · intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwB, hwm⟩
          have hw_bal : ∀ s : Fin (k + 1), 2 ^ (s.val + 1) < 3 ^ onesTotal (s.val + 1) (extWord (k + 1) w) := by
            simpa [ballotFinset, IsShiftedStrictBallot, zero_add] using hwB
          have hw0 : w 0 = true := by
            have h0 := hw_bal ⟨0, by omega⟩
            simp only [Nat.zero_add, onesTotal_succ, show onesTotal 0 (extWord (k + 1) w) = 0 by simp [onesTotal],
              extWord, Nat.zero_lt_succ, ↓reduceDIte] at h0
            cases hb : w 0 <;> simp_all
          have hsplit : w = consWord true (fun i : Fin k => w i.succ) := by
            funext i; cases i using Fin.cases with
            | zero => exact hw0
            | succ j => rfl
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_, ?_⟩
          · have hs := hw_bal ⟨s.val + 1, by omega⟩
            rw [hsplit, onesTotal_extWord_cons_succ true] at hs
            have h1 : 1 + s.val + 1 = s.val + 1 + 1 := by omega
            rw [h1]; exact hs
          · have h1 := onesTotal_extWord_cons_succ true (fun i : Fin k => w i.succ) k
            rw [← hsplit] at h1
            change 1 + onesTotal k (extWord k (fun i : Fin k => w i.succ)) = m
            rw [show (1 : ℕ) = if true then 1 else 0 from rfl, ← h1]; exact hwm
        · intro w₁ hw₁ w₂ hw₂ heq
          have hw0 : ∀ w ∈ (ballotFinset 0 0 (k + 1)).filter (fun w => finOnes (k + 1) w = m), w 0 = true := by
            intro w hw
            have h0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2 ⟨0, by omega⟩
            simp only [zero_add, onesTotal_succ,
              show onesTotal 0 (extWord (k + 1) w) = 0 by simp [onesTotal],
              extWord, Nat.zero_lt_succ, ↓reduceDIte] at h0
            cases hb : w 0 <;> simp_all
          funext i; cases i using Fin.cases with
          | zero => exact (hw0 w₁ hw₁).trans (hw0 w₂ hw₂).symm
          | succ j => exact congrFun heq j
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨_, hu_bal, hum⟩
          refine ⟨consWord true u, Finset.mem_filter.mpr ⟨?_, ?_⟩, by funext i; simp [consWord]⟩
          · rw [ballotFinset, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, (isShiftedStrictBallot_cons_iff true u).mpr ⟨by norm_num, ?_⟩⟩
            intro s
            have hs := hu_bal s
            rw [show (0 + if true = true then 1 else 0) = 1 from rfl,
              show 1 + (s.val + 1) = 1 + s.val + 1 by omega]
            exact hs
          · have h1 := onesTotal_extWord_cons_succ true u k
            unfold finOnes; rw [h1]; exact hum
  have hseg := weighted_ballotSegmentCount_le (t₀ := 1) (m₀ := 1) (N := t - 1) (m₁ := m)
    hm1 (by omega) (by simp; linarith [alphaCollatz_lt_one])
    (by rw [show 1 + (t - 1) = t by omega]; exact hx1)
  rw [← hstep_eq, show 1 + (t - 1) = t by omega,
    show (t - 1) - (m - 1) = t - m by omega,
    show ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) by rw [Nat.cast_sub ht, Nat.cast_one]; ring] at hseg
  have hpow : p ^ m * q ^ (t - m) = p * (p ^ (m - 1) * q ^ (t - m)) := by
    have hpm : p ^ m = p * p ^ (m - 1) := by
      have : p ^ ((m - 1) + 1) = p * p ^ (m - 1) := pow_succ' p (m - 1)
      rwa [show (m - 1) + 1 = m by omega] at this
    rw [hpm]; ring
  have hx0_le : ((1 : ℕ) : ℝ) - p * ((1 : ℕ) : ℝ) + 1 ≤ 2 := by
    simp; linarith [alphaCollatz_pos]
  have hden_cmp : ((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1) ≤
      4 * ((t : ℝ) * Real.sqrt (t : ℝ)) := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have ht_add : (t : ℝ) + 1 ≤ 2 * (t : ℝ) := by linarith
    have hsq : Real.sqrt ((t : ℝ) + 1) ≤ 2 * Real.sqrt (t : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith⟩
    nlinarith only [ht_add, hsq, Real.sqrt_nonneg (t : ℝ), ht1]
  have hleft : p ^ m * q ^ (t - m) * (ballotPrefixCount t m : ℝ) ≤
      p ^ (m - 1) * q ^ (t - m) * (ballotPrefixCount t m : ℝ) := by
    rw [hpow]
    have h1 : p * (p ^ (m - 1) * q ^ (t - m)) * (ballotPrefixCount t m : ℝ) =
        p * (p ^ (m - 1) * q ^ (t - m) * (ballotPrefixCount t m : ℝ)) := by ring
    rw [h1]; nlinarith only [alphaCollatz_lt_one,
      (show 0 ≤ p ^ (m - 1) * q ^ (t - m) * (ballotPrefixCount t m : ℝ) by positivity)]
  refine hleft.trans (hseg.trans ?_)
  have hnum_le : 7680000 * (((1 : ℕ) : ℝ) - p * ((1 : ℕ) : ℝ) + 1) * (((m : ℝ) - p * (t : ℝ)) + 1) ≤
      15360000 * (((m : ℝ) - p * (t : ℝ)) + 1) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx0_le (by norm_num : (0 : ℝ) ≤ 7680000))
      (by linarith : 0 ≤ (m : ℝ) - p * (t : ℝ) + 1)
    linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) * Real.sqrt (t : ℝ) := by positivity
  calc 7680000 * (((1 : ℕ) : ℝ) - p * ((1 : ℕ) : ℝ) + 1) * (((m : ℝ) - p * (t : ℝ)) + 1) /
        ((t : ℝ) * Real.sqrt (t : ℝ))
      ≤ 15360000 * (((m : ℝ) - p * (t : ℝ)) + 1) / ((t : ℝ) * Real.sqrt (t : ℝ)) :=
        div_le_div_of_nonneg_right hnum_le ht_pos.le
    _ ≤ 64000000 * (((m : ℝ) - p * (t : ℝ)) + 1) / (((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1)) := by
        rw [div_le_div_iff₀ ht_pos (by positivity)]
        have h1 := mul_le_mul_of_nonneg_left hden_cmp (by linarith : 0 ≤ 15360000 * ((m : ℝ) - p * (t : ℝ) + 1))
        have h2 : (4 : ℝ) * 15360000 ≤ 64000000 := by norm_num
        have h3 := mul_le_mul_of_nonneg_right h2
          (mul_nonneg (by linarith : 0 ≤ (m : ℝ) - p * (t : ℝ) + 1) ht_pos.le)
        linarith

/-- Elementary telescoping sum `∑_{d=0}^N (d + 2) * (2/3)^d ≤ 27`. -/
lemma sum_lin_two_thirds_le (N : ℕ) :
    ∑ d ∈ Finset.range N, ((d : ℝ) + 2) * ((2 : ℝ) / 3) ^ d ≤ 27 := by
  have htel : ∀ n : ℕ,
      ∑ d ∈ Finset.range n, ((d : ℝ) + 2) * ((2 : ℝ) / 3) ^ d =
        12 - (3 * (n : ℝ) + 12) * ((2 : ℝ) / 3) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring
  rw [htel N]
  have hnn : 0 ≤ (3 * (N : ℝ) + 12) * ((2 : ℝ) / 3) ^ N := by positivity
  linarith

/-- **Theorem 3B (`0` Axioms, Exact Two-Sided Asymptotic Order of `|C_L|`):**
There exists `cBallotHi > 0` such that for all `L ≥ 2`,
`C(L, m_min(L)) / L ≤ |C_L| ≤ cBallotHi * C(L, m_min(L)) / L`. -/
theorem exact_two_sided_ballot_card_order :
    ∃ cBallotHi : ℝ, 0 < cBallotHi ∧ ∀ L : ℕ, 2 ≤ L →
      (Nat.choose L (ballotMinM L) : ℝ) / (L : ℝ) ≤ (ballotCount 0 0 L : ℝ) ∧
      (ballotCount 0 0 L : ℝ) ≤ cBallotHi * (Nat.choose L (ballotMinM L) : ℝ) / (L : ℝ) := by
  refine ⟨24 * 64000000 * 27, by norm_num, fun L hL => ?_⟩
  set p := alphaCollatz
  set q := 1 - p
  set m0 := ballotMinM L
  have hlo : (Nat.choose L m0 : ℝ) / (L : ℝ) ≤ (ballotCount 0 0 L : ℝ) := by
    have hm0_le : m0 ≤ L := ballotMinM_le_self_of_pos (by omega : 1 ≤ L)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (L : ℝ))]
    exact_mod_cast (by simpa only [mul_comm] using
      raney_strict_ballot_choose_lower_bound (by omega : 1 ≤ L) hm0_le (two_pow_lt_three_pow_ballotMinM L))
  have hpart : (ballotCount 0 0 L : ℝ) =
      ∑ d ∈ Finset.range (L - m0 + 1), (ballotPrefixCount L (m0 + d) : ℝ) := by
    have hnat : ballotCount 0 0 L = ∑ d ∈ Finset.range (L - m0 + 1), ballotPrefixCount L (m0 + d) := by
      unfold ballotCount ballotPrefixCount
      have hbi : ballotFinset 0 0 L = (Finset.range (L - m0 + 1)).biUnion
          (fun d => (ballotFinset 0 0 L).filter (fun w => finOnes L w = m0 + d)) := by
        ext w; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro hw
          have hlast := (Finset.mem_filter.mp hw).2 ⟨L - 1, by omega⟩
          have hm_ge : m0 ≤ finOnes L w :=
            ballotMinM_le_of_lt (by simpa [finOnes, show L - 1 + 1 = L by omega] using hlast)
          have hm_le : finOnes L w ≤ L := onesTotal_le_len_seg L _
          exact ⟨finOnes L w - m0, by omega, hw, by omega⟩
        · rintro ⟨_, _, hw, _⟩; exact hw
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun d _ => ?_
        congr 1; ext w
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · rintro ⟨hwB, hwm⟩
          exact ⟨⟨finOnes L w - m0, by
            have hlast := (Finset.mem_filter.mp hwB).2 ⟨L - 1, by omega⟩
            have hm_ge : m0 ≤ finOnes L w :=
              ballotMinM_le_of_lt (by simpa [finOnes, show L - 1 + 1 = L by omega] using hlast)
            have hm_le : finOnes L w ≤ L := onesTotal_le_len_seg L _
            omega, hwB, by omega⟩, hwm⟩
        · rintro ⟨⟨_, _, hwB, _⟩, hwm⟩; exact ⟨hwB, hwm⟩
      · intro a _ b _ hne
        exact Finset.disjoint_left.mpr fun w h1 h2 =>
          hne (by have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
    exact_mod_cast hnat
  have hratio_lt : q / p < (2 : ℝ) / 3 := one_sub_alpha_div_alpha_lt_two_thirds
  have hwt_sum : p ^ m0 * q ^ (L - m0) * (ballotCount 0 0 L : ℝ) ≤
      64000000 * 27 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1)) := by
    rw [hpart, Finset.mul_sum]
    have hterm : ∀ d ∈ Finset.range (L - m0 + 1),
        p ^ m0 * q ^ (L - m0) * (ballotPrefixCount L (m0 + d) : ℝ) ≤
          (64000000 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) * (((d : ℝ) + 2) * ((2 : ℝ) / 3) ^ d) := by
      intro d hd
      have hd_le : m0 + d ≤ L := by
        have hm0_le : m0 ≤ L := ballotMinM_le_self_of_pos (by omega : 1 ≤ L)
        have := Finset.mem_range.mp hd; omega
      have hbal : 2 ^ L < 3 ^ (m0 + d) :=
        lt_of_lt_of_le (two_pow_lt_three_pow_ballotMinM L) (Nat.pow_le_pow_right (by decide) (by omega))
      have hp_bd := weighted_ballotPrefixCount_le (by omega : 1 ≤ L) hbal hd_le
      have hwt_eq : p ^ m0 * q ^ (L - m0) = (q / p) ^ d * (p ^ (m0 + d) * q ^ (L - (m0 + d))) := by
        have hp_ne : p ≠ 0 := alphaCollatz_pos.ne'
        rw [div_pow, pow_add p m0 d, show L - m0 = (L - (m0 + d)) + d by omega, pow_add q _ d]
        field_simp [hp_ne]
      have hslack : ((m0 + d : ℕ) : ℝ) - p * (L : ℝ) + 1 ≤ (d : ℝ) + 2 := by
        have hm0_hi : (m0 : ℝ) ≤ p * (L : ℝ) + 1 := by
          have hpos := ballotMinM_pos L
          have hnlt := (two_pow_lt_three_pow_iff_alpha_mul_lt L (m0 - 1)).not.mp
            (not_lt.mpr (three_pow_pred_ballotMinM_le_two_pow L))
          rw [Nat.cast_sub hpos, Nat.cast_one] at hnlt; linarith
        push_cast; linarith
      have hq_nn : 0 ≤ q := by linarith [alphaCollatz_lt_one]
      have hp_nn : 0 ≤ p := alphaCollatz_pos.le
      have hpow_le : (q / p) ^ d ≤ ((2 : ℝ) / 3) ^ d :=
        pow_le_pow_left₀ (div_nonneg hq_nn hp_nn) hratio_lt.le d
      have hp_bd_nn : 0 ≤ alphaCollatz ^ (m0 + d) * (1 - alphaCollatz) ^ (L - (m0 + d)) *
          (ballotPrefixCount L (m0 + d) : ℝ) :=
        mul_nonneg (mul_nonneg (pow_nonneg hp_nn _) (pow_nonneg hq_nn _)) (Nat.cast_nonneg _)
      calc p ^ m0 * q ^ (L - m0) * (ballotPrefixCount L (m0 + d) : ℝ)
          = (q / p) ^ d * (p ^ (m0 + d) * q ^ (L - (m0 + d)) * (ballotPrefixCount L (m0 + d) : ℝ)) := by
              rw [hwt_eq]; ring
        _ ≤ ((2 : ℝ) / 3) ^ d * (64000000 * (((m0 + d : ℕ) : ℝ) - p * (L : ℝ) + 1) /
              (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) :=
              mul_le_mul hpow_le hp_bd hp_bd_nn (by positivity)
        _ ≤ ((2 : ℝ) / 3) ^ d * (64000000 * ((d : ℝ) + 2) /
              (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (by linarith) (by positivity)) (by positivity)
        _ = (64000000 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) *
              (((d : ℝ) + 2) * ((2 : ℝ) / 3) ^ d) := by ring
    calc _ ≤ ∑ d ∈ Finset.range (L - m0 + 1),
              (64000000 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) *
                (((d : ℝ) + 2) * ((2 : ℝ) / 3) ^ d) := Finset.sum_le_sum hterm
      _ = (64000000 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) *
            ∑ d ∈ Finset.range (L - m0 + 1), ((d : ℝ) + 2) * ((2 : ℝ) / 3) ^ d :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (64000000 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) * 27 :=
            mul_le_mul_of_nonneg_left (sum_lin_two_thirds_le _) (by positivity)
      _ = 64000000 * 27 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1)) := by ring
  have hbin_lb := pBin_ballotMinM_ge_const_div_sqrt hL
  unfold pBin at hbin_lb
  have hwt_pos : 0 < p ^ m0 * q ^ (L - m0) := by
    exact mul_pos (pow_pos alphaCollatz_pos m0) (pow_pos (by linarith [alphaCollatz_lt_one]) _)
  have hhi : (ballotCount 0 0 L : ℝ) ≤ (24 * 64000000 * 27) * (Nat.choose L m0 : ℝ) / (L : ℝ) := by
    have hL_le_L1 : (L : ℝ) ≤ (L : ℝ) + 1 := by linarith
    have h1 : (p ^ m0 * q ^ (L - m0)) * (ballotCount 0 0 L : ℝ) * (L : ℝ) *
        (24 * Real.sqrt ((L : ℝ) + 1)) ≤ 24 * 64000000 * 27 := by
      have hsq : 0 < Real.sqrt ((L : ℝ) + 1) := by positivity
      have hLp : 0 < (L : ℝ) + 1 := by positivity
      rw [le_div_iff₀ (mul_pos hLp hsq)] at hwt_sum
      nlinarith only [hwt_sum, hL_le_L1, hsq, (show 0 ≤ p ^ m0 * q ^ (L - m0) * (ballotCount 0 0 L : ℝ) by positivity)]
    have h2 : (1 : ℝ) ≤ 24 * Real.sqrt ((L : ℝ) + 1) * (p ^ m0 * q ^ (L - m0) * (Nat.choose L m0 : ℝ)) := by
      rw [div_le_iff₀ (by positivity)] at hbin_lb; linarith
    have h3 : (ballotCount 0 0 L : ℝ) * (L : ℝ) * (p ^ m0 * q ^ (L - m0)) ≤
        (24 * 64000000 * 27) * (Nat.choose L m0 : ℝ) * (p ^ m0 * q ^ (L - m0)) := by
      have hpos : 0 < Real.sqrt ((L : ℝ) + 1) := by positivity
      have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 24 * 64000000 * 27)
      nlinarith only [h1, h2, hpos]
    have h4 : (ballotCount 0 0 L : ℝ) * (L : ℝ) ≤ (24 * 64000000 * 27) * (Nat.choose L m0 : ℝ) :=
      le_of_mul_le_mul_right h3 hwt_pos
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (L : ℝ))).mpr h4
  exact ⟨hlo, hhi⟩

end

end CollatzAnalytic.ExactTwoSidedBallotOrderBase

/- APAF Bioinformatics | ExactTwoSidedBallotOrderBase.lean | Approved | 2026-12-26 -/
