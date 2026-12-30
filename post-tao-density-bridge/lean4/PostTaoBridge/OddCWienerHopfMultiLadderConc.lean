/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PostTaoBridge.OddCWienerHopfMultiLadderP3GF
import PostTaoBridge.OddCWienerHopfMultiLadderPge5GF

/-!
# Unconditional Finite-Shell Dual Exponential Record Concentration (`PT #321`)

Builds on `OddCWienerHopfMultiLadderP3GF` and `OddCWienerHopfMultiLadderPge5GF`:

1. **Shared moment-telescoping helper** `shell_moment_eq_sum_tail` and record-count bounds
   `descRecFrom_le_horizon` and `ascRecFrom_le_horizon`.
2. **`p = 3` descending-record exponential lower tail & linear mean** directly on
   `dyadicOddShell M` (upgrading `PT #319`'s abstract DP lower bound):
   - `P_shell(numDescRec 3 c x K < r) ≤ C_3(s)^r * s^(-K) + 2^K * (3 / 4)^(M - 1)`;
   - `P_shell(numDescRec 3 c x K < r) ≤ 2 * (49 / 50)^K` for `3 * K ≤ M - 1`, `1 ≤ r ≤ K / 16`;
   - `K / 32 - 35 / 32 ≤ E_shell[numDescRec 3 c x K]`.
3. **`p = 3` all-order uniform-in-`K` ascending-record moment hierarchy**:
   `E_shell[(numAscRec 3 c x K)^k] ≤ k! / (1 - 107 / 146)^k` (`107 / 39`, `27071 / 1521`,
   `6224272 / 19773` at `k = 1, 2, 3`).
4. **All odd `p ≥ 5` dual opposite phase**:
   - exponential ascending-record lower tail and positive linear density `deltaPlusP p > 0`;
   - `α`-slack all-order descending-record moment hierarchy `k! / (1 - uDownP p)^k` and
     unconditional union bound.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCWienerHopfMultiLadderConc

open scoped BigOperators Classical
open Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCWienerHopfBase
open PostTaoBridge.OddCWienerHopfDownwardSharpening
open PostTaoBridge.OddCWienerHopfP3Renewal
open PostTaoBridge.OddCWienerHopfPge5Renewal
open PostTaoBridge.OddCWienerHopfSpitzerBase
open PostTaoBridge.OddCWienerHopfSpitzerMoments
open PostTaoBridge.OddCWienerHopfMultiLadderBase
open PostTaoBridge.OddCWienerHopfMultiLadderP3GF
open PostTaoBridge.OddCWienerHopfMultiLadderPge5GF

/-! ## 1. Shared Moment-Telescoping Helper & Horizon Bounds -/

lemma descRecFrom_le_horizon (p c x : ℕ) (lam : ℝ) (K : ℕ) :
    descRecFrom p c x lam K ≤ K := by
  revert x lam
  induction K with
  | zero => intro _ _; simp [descRecFrom]
  | succ K ih =>
      intro x lam; simp only [descRecFrom]
      split_ifs
      · have := ih (syrOddStepP p c x) 1; omega
      · have := ih (syrOddStepP p c x) (lam * (2 : ℝ) ^ padicValNat 2 (p * x + c) / (p : ℝ)); omega

lemma ascRecFrom_le_horizon (p c x : ℕ) (lam : ℝ) (K : ℕ) :
    ascRecFrom p c x lam K ≤ K := by
  revert x lam
  induction K with
  | zero => intro _ _; simp [ascRecFrom]
  | succ K ih =>
      intro x lam; simp only [ascRecFrom]
      split_ifs
      · have := ih (syrOddStepP p c x) 1; omega
      · have := ih (syrOddStepP p c x) (lam * (2 : ℝ) ^ padicValNat 2 (p * x + c) / (p : ℝ)); omega

/-- Exact discrete layer-cake (telescoping) identity for `k`-th moments (`k ≥ 1`). -/
lemma shell_moment_eq_sum_tail {α : Type*} (S : Finset α) (f : α → ℕ) (K k : ℕ)
    (hk : 1 ≤ k) (hbd : ∀ x ∈ S, f x ≤ K) :
    (∑ x ∈ S, (f x : ℝ) ^ k) / (S.card : ℝ) =
      ∑ t ∈ Finset.range K, (((t + 1 : ℕ) : ℝ) ^ k - (t : ℝ) ^ k) *
        (((S.filter (fun x => t < f x)).card : ℝ) / (S.card : ℝ)) := by
  have hi : ∀ x ∈ S, (f x : ℝ) ^ k =
      ∑ t ∈ Finset.range K, if t < f x then ((t + 1 : ℕ) : ℝ) ^ k - (t : ℝ) ^ k else 0 :=
    fun x hx => by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
        show (Finset.range K).filter (fun t => t < f x) = Finset.range (f x) by
          ext t; simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h (hbd x hx), h⟩⟩,
        Finset.sum_range_sub (fun t => (t : ℝ) ^ k)]
      simp [zero_pow (by omega : k ≠ 0)]
  rw [Finset.sum_congr rfl hi, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; ring

/-- Union bound over `S_K ≤ M - 1` and `S_K > M - 1` for descending-record lower tails. -/
lemma oddShell_p3_desc_rec_lower_tail_gen {c M K r : ℕ} {s : ℝ}
    (hc : c % 2 = 1) (hM : 1 ≤ M) (hr : 1 ≤ r) (hs1 : 1 ≤ s) (hs : s ≤ sStarP 3) :
    (((dyadicOddShell M).filter (fun x => numDescRec 3 c x K < r)).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤
      ((2 : ℝ) ^ (1 + theta1P 3 s) - 1) ^ r * s ^ (-(K : ℤ)) +
        (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (M - 1) := by
  have hs_pos : 0 < s := by linarith
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM)
  have hpart_le : (((dyadicOddShell M).filter (fun x => numDescRec 3 c x K < r)).card : ℝ) ≤
      (((dyadicOddShell M).filter (fun x => numDescRec 3 c x K < r ∧ syrValSumP 3 c x K ≤ M - 1)).card : ℝ) +
      (((dyadicOddShell M).filter (fun x => M - 1 < syrValSumP 3 c x K)).card : ℝ) := by
    have hsub : (dyadicOddShell M).filter (fun x => numDescRec 3 c x K < r) ⊆
        (dyadicOddShell M).filter (fun x => numDescRec 3 c x K < r ∧ syrValSumP 3 c x K ≤ M - 1) ∪
        (dyadicOddShell M).filter (fun x => M - 1 < syrValSumP 3 c x K) := fun x hx => by
      obtain ⟨hxS, hlt⟩ := Finset.mem_filter.mp hx
      by_cases hS : syrValSumP 3 c x K ≤ M - 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS, hlt, hS⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxS, by omega⟩)
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hgood_bd : (((dyadicOddShell M).filter
      (fun x => numDescRec 3 c x K < r ∧ syrValSumP 3 c x K ≤ M - 1)).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤
      ((2 : ℝ) ^ (1 + theta1P 3 s) - 1) ^ r * s ^ (-(K : ℤ)) := by
    rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM, Nat.cast_pow, Nat.cast_ofNat]
    have hmarkov : s ^ K * (((Finset.range (2 ^ (M - 1))).filter
        (fun j => numDescRec 3 c (2 ^ M + 1 + 2 * j) K < r ∧
          syrValSumP 3 c (2 ^ M + 1 + 2 * j) K ≤ M - 1)).card : ℝ) ≤
        ∑ j ∈ Finset.range (2 ^ (M - 1)),
          if syrValSumP 3 c (2 ^ M + 1 + 2 * 1 * j) K ≤ M - 1 then
            s ^ rthDescTruncTau 3 c (2 ^ M + 1 + 2 * 1 * j) r 1 K else 0 := by
      have hl : s ^ K * (((Finset.range (2 ^ (M - 1))).filter
          (fun j => numDescRec 3 c (2 ^ M + 1 + 2 * j) K < r ∧
            syrValSumP 3 c (2 ^ M + 1 + 2 * j) K ≤ M - 1)).card : ℝ) =
          ∑ j ∈ Finset.range (2 ^ (M - 1)),
            if numDescRec 3 c (2 ^ M + 1 + 2 * j) K < r ∧
                syrValSumP 3 c (2 ^ M + 1 + 2 * j) K ≤ M - 1 then s ^ K else 0 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hl]; refine Finset.sum_le_sum fun j _ => ?_
      simp only [mul_one]
      split_ifs with h1 h2
      · have h0 : rthDescStep 3 c (2 ^ M + 1 + 2 * j) r 1 K = 0 := by
          by_contra hne
          have hle : r ≤ numDescRec 3 c (2 ^ M + 1 + 2 * j) K :=
            (rthDescStep_pos_iff_le_descRecFrom (p := 3) (by decide) hr).mp (by omega)
          omega
        have ht : rthDescTruncTau 3 c (2 ^ M + 1 + 2 * j) r 1 K = K := by
          unfold rthDescTruncTau; simp [show r ≠ 0 by omega, h0]
        rw [ht]
      · exact absurd h1.2 h2
      · positivity
      · rfl
    have hgf' : ∑ j ∈ Finset.range (2 ^ (M - 1)),
        (if syrValSumP 3 c (2 ^ M + 1 + 2 * 1 * j) K ≤ M - 1 then
          s ^ rthDescTruncTau 3 c (2 ^ M + 1 + 2 * 1 * j) r 1 K else 0) ≤
        ((2 : ℝ) ^ (1 + theta1P 3 s) - 1) ^ r * (2 : ℝ) ^ (M - 1) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (M - 1))).mp
        (p3_cyl_desc_rth_superunit_gf (c := c) (K := K) (R := M - 1) (x0 := 2 ^ M + 1) (a := 1)
          (r := r) (lam := 1) (s := s) hc
          (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) one_pos le_rfl hs1 hs)
      simpa only [cylDescRthTruncGF, Real.one_rpow, mul_one] using this
    have hcomb := le_trans hmarkov hgf'
    have hsK_pos : 0 < s ^ K := pow_pos hs_pos K
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hsK_pos]
    linarith
  have hch_bd : (((dyadicOddShell M).filter (fun x => M - 1 < syrValSumP 3 c x K)).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤ (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (M - 1) := by
    rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM, Nat.cast_pow, Nat.cast_ofNat]
    simpa only [one_mul] using cyl_valsum_gt_R_chernoff (p := 3) (c := c) (K := K) (R := M - 1)
      (x0 := 2 ^ M + 1) (a := 1) (by decide) (by decide) hc
      (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide)
  have hdiv := div_le_div_of_nonneg_right hpart_le hS_pos.le
  rw [add_div] at hdiv; linarith

/-! ## 2. `p = 3` Exponential Descending-Record Concentration & Linear Mean -/

/-- Unconditional finite-shell `p = 3` descending-record lower-tail exponential decay
(`2 * (49 / 50)^K` for `1 ≤ r ≤ K / 16`) and linear mean lower bound (`K / 32 - 35 / 32`). -/
theorem oddShell_p3_desc_rec_exp_lower_tail_and_linear_mean {c M K r : ℕ}
    (hc : c % 2 = 1) (hM : 1 ≤ M) (h3K : 3 * K ≤ M - 1) :
    (1 ≤ r → r ≤ K / 16 →
      (((dyadicOddShell M).filter (fun x => numDescRec 3 c x K < r)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ 2 * (49 / 50 : ℝ) ^ K) ∧
    (K : ℝ) / 32 - 35 / 32 ≤
      (∑ x ∈ dyadicOddShell M, (numDescRec 3 c x K : ℝ)) / ((dyadicOddShell M).card : ℝ) := by
  have hs_le : (19 : ℝ) / 18 ≤ sStarP 3 := p3_rho_star_lt_eighteen_nineteenths.2.1.le
  obtain ⟨_, hC_ge1, hC_lt⟩ := p3_C3_eq_s_mul_three_rpow (by norm_num : (1 : ℝ) ≤ 19 / 18) hs_le
  have hch := shell_valsum_gt_pred_chernoff_of_3K (p := 3) (c := c) (M := M) (K := K)
    (by decide) (by decide) hc hM h3K
  have hexp_term : ∀ r0 : ℕ, r0 ≤ K / 16 →
      ((2 : ℝ) ^ (1 + theta1P 3 (19 / 18)) - 1) ^ r0 * ((19 : ℝ) / 18) ^ (-(K : ℤ)) ≤
        (49 / 50 : ℝ) ^ K := fun r0 hr0 => by
    set q := K / 16
    have h16q : 16 * q ≤ K := Nat.mul_div_le K 16
    have hc_pow : ((2 : ℝ) ^ (1 + theta1P 3 (19 / 18)) - 1) ^ r0 ≤ (12 / 7 : ℝ) ^ q :=
      le_trans (pow_le_pow_left₀ (by linarith) hC_lt.le r0)
        (pow_le_pow_right₀ (by norm_num) hr0)
    have hinv : ((19 : ℝ) / 18) ^ (-(K : ℤ)) = (18 / 19 : ℝ) ^ K := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num
    have hsplit : (18 / 19 : ℝ) ^ K = (18 / 19 : ℝ) ^ (16 * q) * (18 / 19 : ℝ) ^ (K - 16 * q) := by
      rw [← pow_add, Nat.add_sub_of_le h16q]
    have hbase : (12 / 7 : ℝ) * (18 / 19 : ℝ) ^ 16 ≤ (49 / 50 : ℝ) ^ 16 := by norm_num
    have hq_bd : (12 / 7 : ℝ) ^ q * (18 / 19 : ℝ) ^ (16 * q) ≤ (49 / 50 : ℝ) ^ (16 * q) := by
      rw [pow_mul (18 / 19 : ℝ), pow_mul (49 / 50 : ℝ), ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase q
    have hrem : (18 / 19 : ℝ) ^ (K - 16 * q) ≤ (49 / 50 : ℝ) ^ (K - 16 * q) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    rw [hinv, hsplit]
    calc _ ≤ (12 / 7 : ℝ) ^ q * ((18 / 19 : ℝ) ^ (16 * q) * (18 / 19 : ℝ) ^ (K - 16 * q)) :=
          mul_le_mul_of_nonneg_right hc_pow (by positivity)
      _ = ((12 / 7 : ℝ) ^ q * (18 / 19 : ℝ) ^ (16 * q)) * (18 / 19 : ℝ) ^ (K - 16 * q) := by ring
      _ ≤ (49 / 50 : ℝ) ^ (16 * q) * (49 / 50 : ℝ) ^ (K - 16 * q) :=
          mul_le_mul hq_bd hrem (by positivity) (by positivity)
      _ = (49 / 50 : ℝ) ^ K := by rw [← pow_add, Nat.add_sub_of_le h16q]
  have htail_bd : ∀ r0 : ℕ, 1 ≤ r0 → r0 ≤ K / 16 →
      (((dyadicOddShell M).filter (fun x => numDescRec 3 c x K < r0)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ (49 / 50 : ℝ) ^ K + (27 / 32 : ℝ) ^ K := fun r0 hr1 hr0 => by
    have hgen := oddShell_p3_desc_rec_lower_tail_gen (K := K) hc hM hr1 (by norm_num) hs_le
    have hch1 : (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (M - 1) ≤ (27 / 32 : ℝ) ^ K := by
      have h34 : (3 / 4 : ℝ) ^ (M - 1) ≤ (3 / 4 : ℝ) ^ (3 * K) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h3K
      have h27 : (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (3 * K) = (27 / 32 : ℝ) ^ K := by
        rw [pow_mul, ← mul_pow]; norm_num
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ K by positivity]
    linarith [hexp_term r0 hr0]
  refine ⟨fun hr1 hr0 => by linarith [htail_bd r hr1 hr0, hch.2.1, hch.2.2], ?_⟩
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM)
  by_cases hK35 : K < 35
  · have hnn : 0 ≤ (∑ x ∈ dyadicOddShell M, (numDescRec 3 c x K : ℝ)) / ((dyadicOddShell M).card : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hS_pos.le
    have hK_le : (K : ℝ) ≤ 34 := by exact_mod_cast (by omega : K ≤ 34)
    linarith
  · have hK_ge : 35 ≤ K := by omega
    set r0 := K / 16
    have hr0_ge : 1 ≤ r0 := by omega
    have hbad_half : (((dyadicOddShell M).filter (fun x => numDescRec 3 c x K < r0)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ 1 / 2 := by
      have ht := htail_bd r0 hr0_ge le_rfl
      have h1 : (49 / 50 : ℝ) ^ K ≤ (49 / 50 : ℝ) ^ 35 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hK_ge
      have h2 : (27 / 32 : ℝ) ^ K ≤ (27 / 32 : ℝ) ^ 35 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hK_ge
      have hnum : (49 / 50 : ℝ) ^ 35 + (27 / 32 : ℝ) ^ 35 ≤ 1 / 2 := by norm_num
      linarith
    have hgood_half : (1 / 2 : ℝ) ≤
        (((dyadicOddShell M).filter (fun x => r0 ≤ numDescRec 3 c x K)).card : ℝ) /
          ((dyadicOddShell M).card : ℝ) := by
      have hsum_c : (((dyadicOddShell M).filter (fun x => numDescRec 3 c x K < r0)).card : ℝ) +
          (((dyadicOddShell M).filter (fun x => r0 ≤ numDescRec 3 c x K)).card : ℝ) =
          ((dyadicOddShell M).card : ℝ) := by
        have heq : (dyadicOddShell M).filter (fun x => r0 ≤ numDescRec 3 c x K) =
            (dyadicOddShell M).filter (fun x => ¬ numDescRec 3 c x K < r0) := by
          ext x; simp [not_lt]
        rw [heq]; exact_mod_cast (Finset.card_filter_add_card_filter_not (s := dyadicOddShell M)
          (p := fun x => numDescRec 3 c x K < r0))
      have hd := congrArg (fun z : ℝ => z / ((dyadicOddShell M).card : ℝ)) hsum_c
      rw [add_div, div_self hS_pos.ne'] at hd; linarith
    have hmarkov_lb : (r0 : ℝ) * (((dyadicOddShell M).filter (fun x => r0 ≤ numDescRec 3 c x K)).card : ℝ) ≤
        ∑ x ∈ dyadicOddShell M, (numDescRec 3 c x K : ℝ) := by
      calc (r0 : ℝ) * (((dyadicOddShell M).filter (fun x => r0 ≤ numDescRec 3 c x K)).card : ℝ)
          = ∑ _x ∈ (dyadicOddShell M).filter (fun x => r0 ≤ numDescRec 3 c x K), (r0 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ (dyadicOddShell M).filter (fun x => r0 ≤ numDescRec 3 c x K), (numDescRec 3 c x K : ℝ) :=
              Finset.sum_le_sum fun x hx => Nat.cast_le.mpr (Finset.mem_filter.mp hx).2
        _ ≤ ∑ x ∈ dyadicOddShell M, (numDescRec 3 c x K : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have hr0_lb : (K : ℝ) - 15 ≤ 16 * (r0 : ℝ) := by
      have hnat : K ≤ 16 * r0 + 15 := by
        have := Nat.div_add_mod K 16; have := Nat.mod_lt K (by decide : 0 < 16); omega
      have hR : (K : ℝ) ≤ 16 * (r0 : ℝ) + 15 := by exact_mod_cast hnat
      linarith
    have hmean_ge : (r0 : ℝ) / 2 ≤
        (∑ x ∈ dyadicOddShell M, (numDescRec 3 c x K : ℝ)) / ((dyadicOddShell M).card : ℝ) := by
      have hm := div_le_div_of_nonneg_right hmarkov_lb hS_pos.le
      rw [mul_div_assoc] at hm
      nlinarith [Nat.cast_nonneg (α := ℝ) r0]
    linarith

/-! ## 3. `p = 3` All-Order Uniform-in-`K` Ascending-Record Moment Hierarchy -/

/-- All-order uniform-in-`K` ascending-record moment hierarchy on `dyadicOddShell M` (`p = 3`),
with exact sharp corollaries `107 / 39` (`k = 1`), `27071 / 1521` (`k = 2`), and
`6224272 / 19773` (`k = 3`). -/
theorem oddShell_p3_asc_rec_all_order_moment_hierarchy {c M K k : ℕ}
    (hc : c % 2 = 1) (hM : 1 ≤ M) (hk : 1 ≤ k) (hcond : (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1)) :
    (∑ x ∈ dyadicOddShell M, (numAscRec 3 c x K : ℝ) ^ k) / ((dyadicOddShell M).card : ℝ) ≤
      (k.factorial : ℝ) / (1 - 107 / 146 : ℝ) ^ k ∧
    (k = 1 → (∑ x ∈ dyadicOddShell M, (numAscRec 3 c x K : ℝ)) /
      ((dyadicOddShell M).card : ℝ) ≤ 107 / 39) ∧
    (k = 2 → (∑ x ∈ dyadicOddShell M, (numAscRec 3 c x K : ℝ) ^ 2) /
      ((dyadicOddShell M).card : ℝ) ≤ 27071 / 1521) ∧
    (k = 3 → (∑ x ∈ dyadicOddShell M, (numAscRec 3 c x K : ℝ) ^ 3) /
      ((dyadicOddShell M).card : ℝ) ≤ 6224272 / 19773) := by
  have hgeom := (p3_asc_record_geom_tail_and_mean hc).2 M K hM hcond
  have htail : ∀ t : ℕ,
      (((dyadicOddShell M).filter (fun x => t < numAscRec 3 c x K)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ ((107 : ℝ) / 146) ^ (t + 1) := fun t => by
    have heq : (dyadicOddShell M).filter (fun x => t < numAscRec 3 c x K) =
        (dyadicOddShell M).filter (fun x => t + 1 ≤ numAscRec 3 c x K) := by
      ext x; simp
    rw [heq]; exact hgeom.1 (t + 1) (by omega)
  have htel : ∀ d : ℕ, 1 ≤ d →
      (∑ x ∈ dyadicOddShell M, (numAscRec 3 c x K : ℝ) ^ d) / ((dyadicOddShell M).card : ℝ) =
      ∑ t ∈ Finset.range K, (((t + 1 : ℕ) : ℝ) ^ d - (t : ℝ) ^ d) *
        (((dyadicOddShell M).filter (fun x => t < numAscRec 3 c x K)).card : ℝ) /
          ((dyadicOddShell M).card : ℝ) := fun d hd => by
    rw [shell_moment_eq_sum_tail (dyadicOddShell M) (fun x => numAscRec 3 c x K) K d hd
      (fun x _ => ascRecFrom_le_horizon 3 c x 1 K)]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hmain : (∑ x ∈ dyadicOddShell M, (numAscRec 3 c x K : ℝ) ^ k) /
      ((dyadicOddShell M).card : ℝ) ≤ (k.factorial : ℝ) / (1 - 107 / 146 : ℝ) ^ k := by
    rw [shell_moment_eq_sum_tail (dyadicOddShell M) (fun x => numAscRec 3 c x K) K k hk
      (fun x _ => ascRecFrom_le_horizon 3 c x 1 K)]
    calc ∑ t ∈ Finset.range K, (((t + 1 : ℕ) : ℝ) ^ k - (t : ℝ) ^ k) * _
        ≤ ∑ t ∈ Finset.range K, ((k.factorial : ℝ) * (Nat.choose (t + k - 1) (k - 1) : ℝ)) *
            ((107 : ℝ) / 146) ^ t :=
          Finset.sum_le_sum fun t _ => mul_le_mul (pow_succ_sub_le_fact_choose t k hk)
            (le_trans (htail t) (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ t)))
            (by positivity) (by positivity)
      _ = (k.factorial : ℝ) * ∑ t ∈ Finset.range K,
            (Nat.choose (t + (k - 1)) (k - 1) : ℝ) * ((107 : ℝ) / 146) ^ t := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
          rw [show t + k - 1 = t + (k - 1) by omega]; ring
      _ ≤ (k.factorial : ℝ) * (1 / (1 - 107 / 146 : ℝ) ^ ((k - 1) + 1)) :=
          mul_le_mul_of_nonneg_left (sum_choose_mul_pow_le (by norm_num) (by norm_num) (k - 1) K)
            (Nat.cast_nonneg _)
      _ = (k.factorial : ℝ) / (1 - 107 / 146 : ℝ) ^ k := by rw [Nat.sub_add_cancel hk]; ring
  have h2_sharp : (∑ x ∈ dyadicOddShell M, (numAscRec 3 c x K : ℝ) ^ 2) /
      ((dyadicOddShell M).card : ℝ) ≤ 27071 / 1521 := by
    rw [shell_moment_eq_sum_tail (dyadicOddShell M) (fun x => numAscRec 3 c x K) K 2 (by decide)
      (fun x _ => ascRecFrom_le_horizon 3 c x 1 K)]
    have hs := Finset.sum_le_sum fun t (_ : t ∈ Finset.range K) =>
      mul_le_mul_of_nonneg_left (htail t)
        (by rw [show ((t + 1 : ℕ) : ℝ) ^ 2 - (t : ℝ) ^ 2 = 2 * (t : ℝ) + 1 by push_cast; ring]; positivity :
          (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) ^ 2 - (t : ℝ) ^ 2)
    have hsplit : ∑ t ∈ Finset.range K, (((t + 1 : ℕ) : ℝ) ^ 2 - (t : ℝ) ^ 2) *
        ((107 : ℝ) / 146) ^ (t + 1) =
        ((107 : ℝ) / 146) * (∑ t ∈ Finset.range K, ((107 : ℝ) / 146) ^ t) +
        2 * ((107 : ℝ) / 146) * ∑ t ∈ Finset.range K, (t : ℝ) * ((107 : ℝ) / 146) ^ t := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by rw [pow_succ']; push_cast; ring
    have hsum0 := sum_choose_mul_pow_le (ρ := (107 : ℝ) / 146) (by norm_num) (by norm_num) 0 K
    simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one] at hsum0
    have hsum1 : ∑ t ∈ Finset.range K, (t : ℝ) * ((107 : ℝ) / 146) ^ t ≤
        ((107 : ℝ) / 146) / (1 - 107 / 146 : ℝ) ^ 2 := by
      cases K with
      | zero => norm_num
      | succ K' =>
          rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
          have heq : ∑ u ∈ Finset.range K', ((u + 1 : ℕ) : ℝ) * ((107 : ℝ) / 146) ^ (u + 1) =
              ((107 : ℝ) / 146) * ∑ u ∈ Finset.range K',
                (Nat.choose (u + 1) 1 : ℝ) * ((107 : ℝ) / 146) ^ u := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
            rw [Nat.choose_one_right, pow_succ']; ring
          rw [heq]; have := sum_choose_mul_pow_le (ρ := (107 : ℝ) / 146) (by norm_num) (by norm_num) 1 K'
          norm_num at this ⊢; linarith
    rw [hsplit] at hs; norm_num at hsum0 hsum1; linarith
  exact ⟨hmain, fun _ => hgeom.2, fun _ => h2_sharp,
    fun h => by subst h; norm_num at hmain; exact hmain⟩

/-! ## 4. All Odd `p ≥ 5` Dual Opposite Phase -/

/-- Explicit positive linear ascending-record density `δ_+(p)` for all odd `p ≥ 5`. -/
noncomputable def deltaPlusP (p : ℕ) : ℝ :=
  Real.log (sStarP p) / (2 * Real.log (((p : ℝ) / 2) ^ (-(thetaStarP p))))

lemma deltaPlusP_pos_and_exp_decay {p : ℕ} (hp : p % 2 = 1) (hp5 : 5 ≤ p) :
    0 < deltaPlusP p ∧
    ∀ (K r : ℕ), (r : ℝ) ≤ deltaPlusP p * (K : ℝ) →
      ((p : ℝ) / 2) ^ (-(r : ℝ) * thetaStarP p) * (sStarP p) ^ (-(K : ℤ)) ≤
        (sStarP p) ^ (-(K : ℝ) / 2) := by
  have hs_gt1 : 1 < sStarP p :=
    (wiener_hopf_branching_singularity_and_root_continuation hp (by omega)).1
  have hθ_neg : thetaStarP p < 0 := (thetaStarP_sign_dichotomy (by omega)).2 hp5
  have hCp_gt1 : 1 < ((p : ℝ) / 2) ^ (-(thetaStarP p)) := by
    have hp2 : (1 : ℝ) < (p : ℝ) / 2 := by
      have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
      linarith
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt hp2 (show (0 : ℝ) < -thetaStarP p by linarith)
  have hlog_s : 0 < Real.log (sStarP p) := Real.log_pos hs_gt1
  have hlog_C : 0 < Real.log (((p : ℝ) / 2) ^ (-(thetaStarP p))) := Real.log_pos hCp_gt1
  have hd_pos : 0 < deltaPlusP p := by unfold deltaPlusP; positivity
  refine ⟨hd_pos, fun K r hr => ?_⟩
  have hCp_r : ((p : ℝ) / 2) ^ (-(r : ℝ) * thetaStarP p) =
      (((p : ℝ) / 2) ^ (-(thetaStarP p))) ^ (r : ℝ) := by
    rw [← Real.rpow_mul (by positivity)]; congr 1; ring
  have hpow_le : (((p : ℝ) / 2) ^ (-(thetaStarP p))) ^ (r : ℝ) ≤ (sStarP p) ^ ((K : ℝ) / 2) := by
    have hl : (r : ℝ) * Real.log (((p : ℝ) / 2) ^ (-(thetaStarP p))) ≤
        ((K : ℝ) / 2) * Real.log (sStarP p) := by
      unfold deltaPlusP at hr
      have hm := mul_le_mul_of_nonneg_right hr hlog_C.le
      have hsimp : Real.log (sStarP p) / (2 * Real.log (((p : ℝ) / 2) ^ (-(thetaStarP p)))) *
          (K : ℝ) * Real.log (((p : ℝ) / 2) ^ (-(thetaStarP p))) =
          ((K : ℝ) / 2) * Real.log (sStarP p) := by field_simp [hlog_C.ne']
      linarith
    rw [Real.rpow_def_of_pos (by linarith : 0 < ((p : ℝ) / 2) ^ (-(thetaStarP p))),
      Real.rpow_def_of_pos (by linarith : 0 < sStarP p)]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [hCp_r, show (sStarP p) ^ (-(K : ℤ)) = (sStarP p) ^ (-(K : ℝ)) by
    rw [← Real.rpow_intCast]; push_cast; rfl]
  calc _ ≤ (sStarP p) ^ ((K : ℝ) / 2) * (sStarP p) ^ (-(K : ℝ)) :=
        mul_le_mul_of_nonneg_right hpow_le (by positivity)
    _ = (sStarP p) ^ (-(K : ℝ) / 2) := by
        rw [← Real.rpow_add (by linarith)]; congr 1; ring

/-- All odd `p ≥ 5` unconditional finite-shell ascending-record lower-tail bound. -/
theorem oddShell_p_ge5_asc_rec_exp_lower_tail_and_delta {p c M K r : ℕ} {s : ℝ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1) (hM : 1 ≤ M) (hr : 1 ≤ r)
    (hs1 : 1 ≤ s) (hs : s ≤ sStarP p) :
    (((dyadicOddShell M).filter (fun x => numAscRec p c x K < r)).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤
      ((p : ℝ) / 2) ^ (-(r : ℝ) * theta1P p s) * s ^ (-(K : ℤ)) +
        (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (M - 1) := by
  have hs_pos : 0 < s := by linarith
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM)
  have hpart_le : (((dyadicOddShell M).filter (fun x => numAscRec p c x K < r)).card : ℝ) ≤
      (((dyadicOddShell M).filter (fun x => numAscRec p c x K < r ∧ syrValSumP p c x K ≤ M - 1)).card : ℝ) +
      (((dyadicOddShell M).filter (fun x => M - 1 < syrValSumP p c x K)).card : ℝ) := by
    have hsub : (dyadicOddShell M).filter (fun x => numAscRec p c x K < r) ⊆
        (dyadicOddShell M).filter (fun x => numAscRec p c x K < r ∧ syrValSumP p c x K ≤ M - 1) ∪
        (dyadicOddShell M).filter (fun x => M - 1 < syrValSumP p c x K) := fun x hx => by
      obtain ⟨hxS, hlt⟩ := Finset.mem_filter.mp hx
      by_cases hS : syrValSumP p c x K ≤ M - 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS, hlt, hS⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxS, by omega⟩)
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hgood_bd : (((dyadicOddShell M).filter
      (fun x => numAscRec p c x K < r ∧ syrValSumP p c x K ≤ M - 1)).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤
      ((p : ℝ) / 2) ^ (-(r : ℝ) * theta1P p s) * s ^ (-(K : ℤ)) := by
    rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM, Nat.cast_pow, Nat.cast_ofNat]
    have hmarkov : s ^ K * (((Finset.range (2 ^ (M - 1))).filter
        (fun j => numAscRec p c (2 ^ M + 1 + 2 * j) K < r ∧
          syrValSumP p c (2 ^ M + 1 + 2 * j) K ≤ M - 1)).card : ℝ) ≤
        ∑ j ∈ Finset.range (2 ^ (M - 1)),
          if syrValSumP p c (2 ^ M + 1 + 2 * 1 * j) K ≤ M - 1 then
            s ^ rthAscTruncTau p c (2 ^ M + 1 + 2 * 1 * j) r 1 K else 0 := by
      have hl : s ^ K * (((Finset.range (2 ^ (M - 1))).filter
          (fun j => numAscRec p c (2 ^ M + 1 + 2 * j) K < r ∧
            syrValSumP p c (2 ^ M + 1 + 2 * j) K ≤ M - 1)).card : ℝ) =
          ∑ j ∈ Finset.range (2 ^ (M - 1)),
            if numAscRec p c (2 ^ M + 1 + 2 * j) K < r ∧
                syrValSumP p c (2 ^ M + 1 + 2 * j) K ≤ M - 1 then s ^ K else 0 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hl]; refine Finset.sum_le_sum fun j _ => ?_
      simp only [mul_one]
      split_ifs with h1 h2
      · have h0 : rthAscStep p c (2 ^ M + 1 + 2 * j) r 1 K = 0 := by
          by_contra hne
          have hle : r ≤ numAscRec p c (2 ^ M + 1 + 2 * j) K :=
            (rthAscStep_pos_iff_le_ascRecFrom (by omega) hr).mp (by omega)
          omega
        have ht : rthAscTruncTau p c (2 ^ M + 1 + 2 * j) r 1 K = K := by
          unfold rthAscTruncTau; simp [show r ≠ 0 by omega, h0]
        rw [ht]
      · exact absurd h1.2 h2
      · positivity
      · rfl
    have hgf : ∑ j ∈ Finset.range (2 ^ (M - 1)),
        (if syrValSumP p c (2 ^ M + 1 + 2 * 1 * j) K ≤ M - 1 then
          s ^ rthAscTruncTau p c (2 ^ M + 1 + 2 * 1 * j) r 1 K else 0) ≤
        ((p : ℝ) / 2) ^ (-(r : ℝ) * theta1P p s) * (2 : ℝ) ^ (M - 1) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (M - 1))).mp
        (p_ge5_cyl_asc_rth_trunc_superunit_gf (p := p) (c := c) (K := K) (R := M - 1)
          (x0 := 2 ^ M + 1) (a := 1) (r := r) (lam := 1) (s := s) hp hp5 hc
          (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) le_rfl hs1 hs)
      simpa only [cylAscRthTruncGF, Real.one_rpow, mul_one] using this
    have hcomb := le_trans hmarkov hgf
    have hsK_pos : 0 < s ^ K := pow_pos hs_pos K
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hsK_pos]
    linarith
  have hch_bd : (((dyadicOddShell M).filter (fun x => M - 1 < syrValSumP p c x K)).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤ (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (M - 1) := by
    rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM, Nat.cast_pow, Nat.cast_ofNat]
    simpa only [one_mul] using cyl_valsum_gt_R_chernoff (p := p) (c := c) (K := K) (R := M - 1)
      (x0 := 2 ^ M + 1) (a := 1) hp (by omega) hc
      (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide)
  have hdiv := div_le_div_of_nonneg_right hpart_le hS_pos.le
  rw [add_div] at hdiv; linarith

/-- `α`-slack conditioned `k`-th descending-record moment on `dyadicOddShell M`. -/
noncomputable def shellDescRecMomentCond (p c M K k : ℕ) (α : ℝ) : ℝ :=
  (∑ x ∈ dyadicOddShell M,
    if ∀ t ≤ K, α * (2 : ℝ) ^ syrValSumP p c x t ≤ (p : ℝ) ^ t then
      (numDescRec p c x K : ℝ) ^ k
    else 0) / ((dyadicOddShell M).card : ℝ)

/-- Unconditional `k`-th descending-record moment on `dyadicOddShell M`. -/
noncomputable def shellDescRecMoment (p c M K k : ℕ) : ℝ :=
  (∑ x ∈ dyadicOddShell M, (numDescRec p c x K : ℝ) ^ k) / ((dyadicOddShell M).card : ℝ)

/-- All odd `p ≥ 5` `α`-slack descending-record moment hierarchy (`k! / (1 - uDownP p)^k`)
and unconditional union bound. -/
theorem oddShell_p_ge5_desc_rec_alpha_slack_moment_hierarchy {p c M K k : ℕ} {α : ℝ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1) (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hα0 : 0 < α) (hα1 : α < 1) (hcond : (p : ℝ) ^ K ≤ α * (2 : ℝ) ^ (M - 1)) :
    shellDescRecMomentCond p c M K k α ≤ (k.factorial : ℝ) / (1 - uDownP p) ^ k ∧
    shellDescRecMoment p c M K k ≤
      (k.factorial : ℝ) / (1 - uDownP p) ^ k +
        (K : ℝ) ^ k * (((p : ℝ) / 2) ^ (-(thetaMinusP p)) * α ^ (thetaMinusP p)) := by
  have hu_b := uDownP_sum_id_and_strict_bounds hp hp5
  have hu_pos : 0 < uDownP p := lt_trans (by positivity) hu_b.2.1
  have hu_lt1 : uDownP p < 1 := lt_trans hu_b.2.2.1 hu_b.2.2.2
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM)
  let G := (dyadicOddShell M).filter (fun x => ∀ t ≤ K, α * (2 : ℝ) ^ syrValSumP p c x t ≤ (p : ℝ) ^ t)
  have hcond_bd : shellDescRecMomentCond p c M K k α ≤ (k.factorial : ℝ) / (1 - uDownP p) ^ k := by
    have hnum : ∑ x ∈ dyadicOddShell M,
        (if ∀ t ≤ K, α * (2 : ℝ) ^ syrValSumP p c x t ≤ (p : ℝ) ^ t then
          (numDescRec p c x K : ℝ) ^ k else 0) =
        ∑ x ∈ G, (numDescRec p c x K : ℝ) ^ k := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have htel : ∑ x ∈ G, (numDescRec p c x K : ℝ) ^ k =
        ∑ t ∈ Finset.range K, (((t + 1 : ℕ) : ℝ) ^ k - (t : ℝ) ^ k) *
          ((G.filter (fun x => t < numDescRec p c x K)).card : ℝ) := by
      have hi : ∀ x ∈ G, (numDescRec p c x K : ℝ) ^ k =
          ∑ t ∈ Finset.range K, if t < numDescRec p c x K then
            ((t + 1 : ℕ) : ℝ) ^ k - (t : ℝ) ^ k else 0 := fun x _ => by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
          show (Finset.range K).filter (fun t => t < numDescRec p c x K) =
            Finset.range (numDescRec p c x K) by
              ext t; simp only [Finset.mem_filter, Finset.mem_range]
              have := descRecFrom_le_horizon p c x 1 K; unfold numDescRec at *; omega,
          Finset.sum_range_sub (fun t => (t : ℝ) ^ k)]
        simp [zero_pow (by omega : k ≠ 0)]
      rw [Finset.sum_congr rfl hi, Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; ring
    unfold shellDescRecMomentCond; rw [hnum, htel, Finset.sum_div]
    calc ∑ t ∈ Finset.range K, (((t + 1 : ℕ) : ℝ) ^ k - (t : ℝ) ^ k) *
            ((G.filter (fun x => t < numDescRec p c x K)).card : ℝ) / ((dyadicOddShell M).card : ℝ)
        = ∑ t ∈ Finset.range K, (((t + 1 : ℕ) : ℝ) ^ k - (t : ℝ) ^ k) *
            (((G.filter (fun x => t < numDescRec p c x K)).card : ℝ) / ((dyadicOddShell M).card : ℝ)) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ t ∈ Finset.range K, ((k.factorial : ℝ) * (Nat.choose (t + k - 1) (k - 1) : ℝ)) *
            uDownP p ^ t := Finset.sum_le_sum fun t _ => by
          have heq : G.filter (fun x => t < numDescRec p c x K) =
              (dyadicOddShell M).filter (fun x => t + 1 ≤ numDescRec p c x K ∧
                ∀ j ≤ K, α * (2 : ℝ) ^ syrValSumP p c x j ≤ (p : ℝ) ^ j) := by
            ext x; simp only [G, Finset.mem_filter]; constructor
            · rintro ⟨⟨hxS, hall⟩, hlt⟩; exact ⟨hxS, hlt, hall⟩
            · rintro ⟨hxS, hle, hall⟩; exact ⟨⟨hxS, hall⟩, hle⟩
          rw [heq]
          have htb := ((p_ge5_desc_record_geom_tail_and_shell_bound hp hp5 hc).2.1
            M K (t + 1) α hM (by omega) hα0 hα1 hcond).1
          have ht_le : uDownP p ^ (t + 1) ≤ uDownP p ^ t :=
            pow_le_pow_of_le_one hu_pos.le hu_lt1.le (Nat.le_succ t)
          exact mul_le_mul (pow_succ_sub_le_fact_choose t k hk) (le_trans htb ht_le)
            (by positivity) (by positivity)
      _ = (k.factorial : ℝ) * ∑ t ∈ Finset.range K,
            (Nat.choose (t + (k - 1)) (k - 1) : ℝ) * uDownP p ^ t := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
          rw [show t + k - 1 = t + (k - 1) by omega]; ring
      _ ≤ (k.factorial : ℝ) * (1 / (1 - uDownP p) ^ ((k - 1) + 1)) :=
          mul_le_mul_of_nonneg_left (sum_choose_mul_pow_le hu_pos.le hu_lt1 (k - 1) K) (Nat.cast_nonneg _)
      _ = (k.factorial : ℝ) / (1 - uDownP p) ^ k := by rw [Nat.sub_add_cancel hk]; ring
  refine ⟨hcond_bd, ?_⟩
  let B := (dyadicOddShell M).filter (fun x => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
    (p : ℝ) ^ t ≤ α * (2 : ℝ) ^ syrValSumP p c x t)
  have hbad_prob : (B.card : ℝ) / ((dyadicOddShell M).card : ℝ) ≤
      ((p : ℝ) / 2) ^ (-(thetaMinusP p)) * α ^ (thetaMinusP p) := by
    rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_le_iff₀ (by positivity)]
    have hbd := p_ge5_downward_cramer_cylinder hp hp5 hc K (M - 1) (2 ^ M + 1) 1 α
      (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) hα0 hα1 hcond
    unfold GDownP at hbd; simp only [not_le.mpr hα1, ↓reduceIte] at hbd; linarith
  have hsplit : ∑ x ∈ dyadicOddShell M, (numDescRec p c x K : ℝ) ^ k ≤
      (∑ x ∈ dyadicOddShell M,
        if ∀ t ≤ K, α * (2 : ℝ) ^ syrValSumP p c x t ≤ (p : ℝ) ^ t then
          (numDescRec p c x K : ℝ) ^ k else 0) +
      (K : ℝ) ^ k * (B.card : ℝ) := by
    have hbad_sum : ∑ x ∈ dyadicOddShell M,
        (if ¬ (∀ t ≤ K, α * (2 : ℝ) ^ syrValSumP p c x t ≤ (p : ℝ) ^ t) then
          (numDescRec p c x K : ℝ) ^ k else 0) ≤ (K : ℝ) ^ k * (B.card : ℝ) := by
      have hsub : (dyadicOddShell M).filter (fun x => ¬ (∀ t ≤ K, α * (2 : ℝ) ^ syrValSumP p c x t ≤ (p : ℝ) ^ t)) ⊆ B := by
        intro x hx; obtain ⟨hxS, hnot⟩ := Finset.mem_filter.mp hx
        push Not at hnot; obtain ⟨t, htK, hlt⟩ := hnot
        have ht1 : 1 ≤ t := by
          by_contra h0; have : t = 0 := by omega
          subst this; simp [syrValSumP] at hlt; linarith
        exact Finset.mem_filter.mpr ⟨hxS, t, ht1, htK, hlt.le⟩
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      calc _ ≤ ∑ _x ∈ (dyadicOddShell M).filter
              (fun x => ¬ (∀ t ≤ K, α * (2 : ℝ) ^ syrValSumP p c x t ≤ (p : ℝ) ^ t)), (K : ℝ) ^ k :=
            Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (Nat.cast_nonneg _)
              (Nat.cast_le.mpr (descRecFrom_le_horizon p c x 1 K)) k
        _ = (K : ℝ) ^ k * (((dyadicOddShell M).filter
              (fun x => ¬ (∀ t ≤ K, α * (2 : ℝ) ^ syrValSumP p c x t ≤ (p : ℝ) ^ t))).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ (K : ℝ) ^ k * (B.card : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)
    have hadd_eq : (∑ x ∈ dyadicOddShell M,
          if ∀ t ≤ K, α * (2 : ℝ) ^ syrValSumP p c x t ≤ (p : ℝ) ^ t then
            (numDescRec p c x K : ℝ) ^ k else 0) +
        (∑ x ∈ dyadicOddShell M,
          if ¬ (∀ t ≤ K, α * (2 : ℝ) ^ syrValSumP p c x t ≤ (p : ℝ) ^ t) then
            (numDescRec p c x K : ℝ) ^ k else 0) =
        ∑ x ∈ dyadicOddShell M, (numDescRec p c x K : ℝ) ^ k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp_all
    linarith
  unfold shellDescRecMoment
  have hdiv := div_le_div_of_nonneg_right hsplit hS_pos.le
  rw [add_div, mul_div_assoc] at hdiv
  have hmul_b := mul_le_mul_of_nonneg_left hbad_prob (by positivity : (0 : ℝ) ≤ (K : ℝ) ^ k)
  unfold shellDescRecMomentCond at hcond_bd; linarith

end PostTaoBridge.OddCWienerHopfMultiLadderConc

/- APAF Bioinformatics | OddCWienerHopfMultiLadderConc.lean | Approved | 2026-12-28 -/
