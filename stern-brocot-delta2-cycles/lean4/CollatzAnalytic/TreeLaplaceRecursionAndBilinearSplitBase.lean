/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.PrunedBoundaryParityWaveBase
import CollatzAnalytic.AdelicTwoThreeBallotDualityBase
import CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase

/-!
# One-Sided Tree Laplace Recursion & `t = B` Bilinear Tree Split (`#615` Base 2)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) directly on the actual unweighted Collatz strict-ballot tree `C_L`:

1. **Shared 1-step `zPreimage` lift helper (`extB`, `prefOf`, `zPreimage_extB_val`):**
   Reused cleanly by `AllShellMalliavinCompletionDerivativeBase` with zero helper duplication.
2. **Exact Tree Laplace recursion (`treeLaplace_free_depth_factorisation`,
   `treeLaplace_pruned_depth_recursion`):**
   For `L ≥ 2`, `lam : ℝ`, `treeLaplace L lam = ∑_{w ∈ C_L} exp(-lam * (zPreimage L w).val)`
   factors identically as `(1 + exp(-lam * 2^(L-1))) * treeLaplace (L-1) lam` at every free depth,
   and satisfies the exact boundary-subtraction identity at every pruned depth.
3. **`Foil 1a` asymmetry & window lower bound (`treeLaplace_window_lower_bound_and_foil1a_asymmetry`):**
   `exp(-1) * posWindowCount L W ≤ treeLaplace L (1/W)` and `exp(-lam) ≤ treeLaplaceNeg L lam`.
4. **Exact `t = B` bilinear tree-split congruence & unwrapping (`bilinear_tree_split_exact_congruence_and_unwrap`):**
   Splitting `w ∈ C_L` into prefix `u : Fin B → Bool` (`m = finOnes B u`) and suffix
   `v : Fin (L - B) → Bool` gives `(zPreimage L w).val < 2^B ↔ (z3Output B u : ZMod (2^(L-B))) = zPreimage (L-B) v`
   (and exact integer equality `z3Output B u = (zPreimage (L-B) v).val` whenever `3^m < 2^(L-B)`).

Honest scope: `Side A` exact structural algebra; does **not** prove `N_L(2^B) = 0` or close
`3 z_L^{+1}(w) > C_9 (L + 1)^{10}`.
-/

namespace CollatzAnalytic.TreeLaplaceRecursionAndBilinearSplitBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase

/-! ## 1. Shared 1-Step Prefix Extension & `ZMod.val` Lift Lemmas -/

/-- Drop the last bit of a word of length `n + 1`. -/
def prefOf (n : ℕ) (w : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => w ⟨i.val, by omega⟩

/-- Append bit `b` at the end of a word of length `n`. -/
def extB (n : ℕ) (w' : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  fun i => if h : i.val < n then w' ⟨i.val, h⟩ else b

lemma prefOf_extB (n : ℕ) (w' : Fin n → Bool) (b : Bool) : prefOf n (extB n w' b) = w' := by
  funext i; dsimp only [prefOf, extB]; simp [i.isLt]

lemma last_extB (n : ℕ) (w' : Fin n → Bool) (b : Bool) : extB n w' b ⟨n, by omega⟩ = b := by
  dsimp only [extB]; simp

lemma onesTotal_extB_le (n : ℕ) (w' : Fin n → Bool) (b : Bool) {k : ℕ} (hk : k ≤ n) :
    onesTotal k (extWord (n + 1) (extB n w' b)) = onesTotal k (extWord n w') := by
  induction k with
  | zero => rfl
  | succ j ih =>
      rw [onesTotal_succ, onesTotal_succ, ih (by omega)]
      simp [extWord, extB, show j < n by omega, show j < n + 1 by omega]

lemma wordC_extB_le (n : ℕ) (w' : Fin n → Bool) (b : Bool) {k : ℕ} (hk : k ≤ n) :
    wordC k (extWord (n + 1) (extB n w' b)) = wordC k (extWord n w') := by
  induction k with
  | zero => rfl
  | succ j ih =>
      rw [wordC_succ, wordC_succ, ih (by omega)]
      simp [extWord, extB, show j < n by omega, show j < n + 1 by omega]

lemma finOnes_extB (n : ℕ) (w' : Fin n → Bool) (b : Bool) :
    finOnes (n + 1) (extB n w' b) = finOnes n w' + if b = true then 1 else 0 := by
  unfold finOnes; rw [onesTotal_succ, onesTotal_extB_le n w' b le_rfl]
  have hb : extWord (n + 1) (extB n w' b) n = b := by simp [extWord, extB]
  rw [hb]

lemma finWordC_extB (n : ℕ) (w' : Fin n → Bool) (b : Bool) :
    finWordC (n + 1) (extB n w' b) =
      if b = true then 3 * finWordC n w' + 2 ^ n else finWordC n w' := by
  unfold finWordC; rw [wordC_succ, wordC_extB_le n w' b le_rfl]
  have hb : extWord (n + 1) (extB n w' b) n = b := by simp [extWord, extB]
  rw [hb]

lemma prefOf_mem_ballotFinset (n : ℕ) {w : Fin (n + 1) → Bool}
    (hw : w ∈ ballotFinset 0 0 (n + 1)) : prefOf n w ∈ ballotFinset 0 0 n := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_⟩
  have heq : onesTotal (s.val + 1) (extWord n (prefOf n w)) =
      onesTotal (s.val + 1) (extWord (n + 1) w) := by
    have : ∀ k : ℕ, k ≤ n → onesTotal k (extWord n (prefOf n w)) = onesTotal k (extWord (n + 1) w) :=
      fun k hk => by
        induction k with
        | zero => rfl
        | succ j ih =>
            rw [onesTotal_succ, onesTotal_succ, ih (by omega)]
            simp [extWord, prefOf, show j < n by omega, show j < n + 1 by omega]
    exact this (s.val + 1) (by omega)
  rw [heq]; exact (Finset.mem_filter.mp hw).2 ⟨s.val, by omega⟩

lemma extB_mem_ballotFinset_iff (n : ℕ) {w' : Fin n → Bool}
    (hw' : w' ∈ ballotFinset 0 0 n) (b : Bool) :
    extB n w' b ∈ ballotFinset 0 0 (n + 1) ↔
      2 ^ (n + 1) < 3 ^ (finOnes n w' + if b = true then 1 else 0) := by
  constructor
  · intro h
    have hn := (Finset.mem_filter.mp h).2 ⟨n, by omega⟩
    simp only [zero_add] at hn
    change 2 ^ (n + 1) < 3 ^ finOnes (n + 1) (extB n w' b) at hn
    rwa [finOnes_extB] at hn
  · intro hlt
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_⟩
    by_cases hsn : s.val + 1 ≤ n
    · rw [onesTotal_extB_le n w' b hsn]
      exact (Finset.mem_filter.mp hw').2 ⟨s.val, by omega⟩
    · have heq : s.val + 1 = n + 1 := by omega
      rw [heq, zero_add]
      have hfin : onesTotal (n + 1) (extWord (n + 1) (extB n w' b)) = finOnes (n + 1) (extB n w' b) := rfl
      rw [hfin, finOnes_extB]
      rw [zero_add] at *
      exact hlt

/-- Shared 1-step `ZMod.val` lift lemma: extending `w' ∈ C_n` by `b ∈ {false, true}` lifts
`(zPreimage n w').val` by `0` or `2 ^ n` determined solely by `Odd (z3Output n w')`. -/
theorem zPreimage_extB_val {n : ℕ} (hn : 1 ≤ n) {w' : Fin n → Bool}
    (hw' : w' ∈ ballotFinset 0 0 n) (b : Bool) :
    (zPreimage (n + 1) (extB n w' b)).val =
      (zPreimage n w').val +
        (if (b = true) = Odd (z3Output n w') then 0 else 2 ^ n) := by
  have : NeZero (2 ^ (n + 1)) := ⟨by positivity⟩
  have hcons := (z3Output_exact_and_no_wrap hn hw').1
  set bit : ℕ := if (b = true) = Odd (z3Output n w') then 0 else 1
  have h2L : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
  have hmod_ok : (3 : ZMod (2 ^ (n + 1))) ^ finOnes (n + 1) (extB n w' b) *
      (((zPreimage n w').val + bit * 2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) +
      (finWordC (n + 1) (extB n w' b) : ZMod (2 ^ (n + 1))) = 0 := by
    rw [finOnes_extB, finWordC_extB]
    have h3o : Odd (3 ^ (finOnes n w' + if b = true then 1 else 0)) := Odd.pow (by decide)
    have h2_dvd : 2 ^ (n + 1) ∣
        (3 ^ (finOnes n w' + if b = true then 1 else 0) * ((zPreimage n w').val + bit * 2 ^ n) +
          (if b = true then 3 * finWordC n w' + 2 ^ n else finWordC n w')) := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have hnat : 3 ^ finOnes n w' * ((zPreimage n w').val + bit * 2 ^ n) + finWordC n w' =
            2 ^ n * (z3Output n w' + 3 ^ finOnes n w' * bit) := by
          calc 3 ^ finOnes n w' * ((zPreimage n w').val + bit * 2 ^ n) + finWordC n w'
              = (3 ^ finOnes n w' * (zPreimage n w').val + finWordC n w') + 2 ^ n * (3 ^ finOnes n w' * bit) := by ring
            _ = 2 ^ n * z3Output n w' + 2 ^ n * (3 ^ finOnes n w' * bit) := by rw [← hcons]
            _ = 2 ^ n * (z3Output n w' + 3 ^ finOnes n w' * bit) := by ring
        rw [hnat, h2L, mul_comm 2 (2 ^ n)]
        refine mul_dvd_mul_left (2 ^ n) ?_
        have h3o' : Odd (3 ^ finOnes n w') := Odd.pow (by decide)
        by_cases ho : Odd (z3Output n w')
        · have hb1 : bit = 1 := by simp [bit, ho]
          rw [hb1]; rcases ho with ⟨k, hk⟩; rcases h3o' with ⟨j, hj⟩
          exact ⟨k + j + 1, by rw [hk, hj]; ring⟩
        · have hb0 : bit = 0 := by simp [bit, ho]
          rw [hb0]; rw [Nat.not_odd_iff_even] at ho; rcases ho with ⟨k, hk⟩
          exact ⟨k, by rw [hk]; ring⟩
      · simp only [↓reduceIte]
        have hnat : 3 ^ (finOnes n w' + 1) * ((zPreimage n w').val + bit * 2 ^ n) +
            (3 * finWordC n w' + 2 ^ n) =
            2 ^ n * (3 * z3Output n w' + 3 ^ (finOnes n w' + 1) * bit + 1) := by
          rw [pow_succ]; nlinarith [hcons]
        rw [hnat, h2L, mul_comm 2 (2 ^ n)]
        refine mul_dvd_mul_left (2 ^ n) ?_
        by_cases ho : Odd (z3Output n w')
        · have hb0 : bit = 0 := by simp [bit, ho]
          rw [hb0]; rcases ho with ⟨k, hk⟩; exact ⟨3 * k + 2, by rw [hk]; ring⟩
        · have hb1 : bit = 1 := by simp [bit, ho]
          rw [hb1]; rw [Nat.not_odd_iff_even] at ho
          rcases ho with ⟨k, hk⟩; rcases h3o with ⟨j, hj⟩
          simp only [↓reduceIte] at hj
          exact ⟨3 * k + j + 1, by rw [hk, hj]; ring⟩
    have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr h2_dvd
    push_cast at h0 ⊢; exact h0
  have hz := three_pow_mul_zPreimage (n + 1) (extB n w' b)
  have hdiff : (3 : ZMod (2 ^ (n + 1))) ^ finOnes (n + 1) (extB n w' b) *
      (zPreimage (n + 1) (extB n w' b) - (((zPreimage n w').val + bit * 2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))) = 0 := by
    linear_combination hz - hmod_ok
  have h3i : (3 : ZMod (2 ^ (n + 1)))⁻¹ * (3 : ZMod (2 ^ (n + 1))) = 1 := by
    rw [mul_comm]; exact three_mul_inv_zmod (n + 1)
  have hmul := congrArg ((3 : ZMod (2 ^ (n + 1)))⁻¹ ^ finOnes (n + 1) (extB n w' b) * ·) hdiff
  simp only [mul_zero, ← mul_assoc, ← mul_pow, h3i, one_pow, one_mul] at hmul
  have heq_zm := sub_eq_zero.mp hmul
  have hlt : (zPreimage n w').val + bit * 2 ^ n < 2 ^ (n + 1) := by
    have hz_lt := ZMod.val_lt (zPreimage n w')
    have hb_le : bit ≤ 1 := by dsimp only [bit]; split_ifs <;> omega
    rw [h2L]; nlinarith
  have hval : (zPreimage (n + 1) (extB n w' b)).val = (zPreimage n w').val + bit * 2 ^ n := by
    rw [heq_zm, ZMod.val_natCast_of_lt hlt]
  rw [hval]; dsimp only [bit]
  by_cases hcond : (b = true) = Odd (z3Output n w') <;> simp [hcond]

lemma ballotSum_extB {α : Type*} [AddCommMonoid α] (n : ℕ) (f : (Fin (n + 1) → Bool) → α) :
    ∑ w ∈ ballotFinset 0 0 (n + 1), f w =
      ∑ w' ∈ ballotFinset 0 0 n,
        ((if 2 ^ (n + 1) < 3 ^ finOnes n w' then f (extB n w' false) else 0) +
          (if 2 ^ (n + 1) < 3 ^ (finOnes n w' + 1) then f (extB n w' true) else 0)) := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun _ hw => prefOf_mem_ballotFinset n hw)]
  refine Finset.sum_congr rfl fun w' hw' => ?_
  have hfib : (ballotFinset 0 0 (n + 1)).filter (fun w => prefOf n w = w') =
      (if 2 ^ (n + 1) < 3 ^ finOnes n w' then {extB n w' false} else ∅) ∪
      (if 2 ^ (n + 1) < 3 ^ (finOnes n w' + 1) then {extB n w' true} else ∅) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_union]
    have hsplit : w = extB n w' (w ⟨n, by omega⟩) → prefOf n w = w' := fun h => by rw [h, prefOf_extB]
    have hmk : prefOf n w = w' → w = extB n w' (w ⟨n, by omega⟩) := fun hp => by
      funext i; dsimp only [extB]; split_ifs with hi
      · exact congrFun hp ⟨i.val, hi⟩
      · have : i = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega); rw [this]
    constructor
    · rintro ⟨hwL, hp⟩
      have hw_eq := hmk hp
      cases hb : w ⟨n, by omega⟩
      · left; rw [hb] at hw_eq; rw [hw_eq] at hwL ⊢
        have hlt := (extB_mem_ballotFinset_iff n hw' false).mp hwL
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hlt
        simp [hlt]
      · right; rw [hb] at hw_eq; rw [hw_eq] at hwL ⊢
        have hlt := (extB_mem_ballotFinset_iff n hw' true).mp hwL
        simp only [↓reduceIte] at hlt
        simp [hlt]
    · intro hu
      rcases hu with hf | ht
      · split_ifs at hf with hlt
        · rw [Finset.mem_singleton] at hf; subst hf
          exact ⟨(extB_mem_ballotFinset_iff n hw' false).mpr (by simp [hlt]), prefOf_extB n w' false⟩
        · simp at hf
      · split_ifs at ht with hlt
        · rw [Finset.mem_singleton] at ht; subst ht
          exact ⟨(extB_mem_ballotFinset_iff n hw' true).mpr (by simp [hlt]), prefOf_extB n w' true⟩
        · simp at ht
  rw [hfib]
  have hdisj : Disjoint
      (if 2 ^ (n + 1) < 3 ^ finOnes n w' then ({extB n w' false} : Finset (Fin (n + 1) → Bool)) else ∅)
      (if 2 ^ (n + 1) < 3 ^ (finOnes n w' + 1) then {extB n w' true} else ∅) := by
    split_ifs <;> simp only [Finset.disjoint_empty_left, Finset.disjoint_empty_right,
      Finset.disjoint_singleton]
    intro heq
    have := congrFun heq ⟨n, by omega⟩
    dsimp only [extB] at this
    rw [dif_neg (by omega), dif_neg (by omega)] at this
    cases this
  rw [Finset.sum_union hdisj]
  congr 1 <;> split_ifs <;> simp

/-! ## 2. Exact One-Sided Tree Laplace Recursion & `Foil 1a` Asymmetry -/

/-- One-sided real Tree Laplace transform on `C_L`. -/
def treeLaplace (L : ℕ) (lam : ℝ) : ℝ :=
  ∑ w ∈ ballotFinset 0 0 L, Real.exp (-lam * ((zPreimage L w).val : ℝ))

/-- Reflected `0^-` one-sided real Tree Laplace transform on `C_L`. -/
def treeLaplaceNeg (L : ℕ) (lam : ℝ) : ℝ :=
  ∑ w ∈ ballotFinset 0 0 L, Real.exp (-lam * ((-zPreimage L w).val : ℝ))

/-- Count of `C_L` leaves inside `[0, W)`. -/
def posWindowCount (L W : ℕ) : ℕ :=
  ((ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val < W)).card

private lemma exp_lift_pair_sum {n : ℕ} (hn : 1 ≤ n) (lam : ℝ) {w' : Fin n → Bool}
    (hw' : w' ∈ ballotFinset 0 0 n) :
    Real.exp (-lam * ((zPreimage (n + 1) (extB n w' false)).val : ℝ)) +
      Real.exp (-lam * ((zPreimage (n + 1) (extB n w' true)).val : ℝ)) =
    (1 + Real.exp (-lam * (2 : ℝ) ^ n)) * Real.exp (-lam * ((zPreimage n w').val : ℝ)) := by
  rw [zPreimage_extB_val hn hw' false, zPreimage_extB_val hn hw' true]
  by_cases ho : Odd (z3Output n w')
  · have hcf : ¬ ((false = true) = Odd (z3Output n w')) := by simp [ho]
    have hct : (true = true) = Odd (z3Output n w') := by simp [ho]
    rw [if_neg hcf, if_pos hct, add_zero]
    push_cast
    rw [show -lam * (((zPreimage n w').val : ℝ) + (2 : ℝ) ^ n) =
        -lam * (2 : ℝ) ^ n + (-lam * ((zPreimage n w').val : ℝ)) by ring, Real.exp_add]
    ring
  · have hcf : (false = true) = Odd (z3Output n w') := by simp [ho]
    have hct : ¬ ((true = true) = Odd (z3Output n w')) := by simp [ho]
    rw [if_pos hcf, if_neg hct, add_zero]
    push_cast
    rw [show -lam * (((zPreimage n w').val : ℝ) + (2 : ℝ) ^ n) =
        -lam * (2 : ℝ) ^ n + (-lam * ((zPreimage n w').val : ℝ)) by ring, Real.exp_add]
    ring

/-- **Theorem 2A (`0` Axioms, `Side A`):** Exact free-depth factorisation of `treeLaplace`. -/
theorem treeLaplace_free_depth_factorisation {L : ℕ} (hL : 2 ≤ L)
    (hfree : isFreeDepth (L - 1) = true) (lam : ℝ) :
    treeLaplace L lam = (1 + Real.exp (-lam * (2 : ℝ) ^ (L - 1))) * treeLaplace (L - 1) lam := by
  set n := L - 1
  have hn : 1 ≤ n := by omega
  have hL_eq : L = n + 1 := by omega
  rw [hL_eq]; unfold treeLaplace
  rw [ballotSum_extB n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w' hw' => ?_
  have hm_ge : ballotMinM n ≤ finOnes n w' := by
    have h := (Finset.mem_filter.mp hw').2 ⟨n - 1, by omega⟩
    simp only [zero_add, show n - 1 + 1 = n by omega] at h
    exact ballotMinM_le_of_lt h
  have h0_lt : 2 ^ (n + 1) < 3 ^ finOnes n w' :=
    lt_of_lt_of_le ((isFreeDepth_iff n).mp hfree) (Nat.pow_le_pow_right (by decide) hm_ge)
  have h1_lt : 2 ^ (n + 1) < 3 ^ (finOnes n w' + 1) :=
    lt_of_lt_of_le h0_lt (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [h0_lt, h1_lt, ↓reduceIte]
  exact exp_lift_pair_sum hn lam hw'

/-- **Theorem 2B (`0` Axioms, `Side A`):** Exact pruned-depth boundary-subtraction recursion. -/
theorem treeLaplace_pruned_depth_recursion {L : ℕ} (hL : 2 ≤ L)
    (hpruned : isFreeDepth (L - 1) = false) (lam : ℝ) :
    treeLaplace L lam =
      (1 + Real.exp (-lam * (2 : ℝ) ^ (L - 1))) * treeLaplace (L - 1) lam -
        ∑ w ∈ (ballotFinset 0 0 (L - 1)).filter (fun w => finOnes (L - 1) w = ballotMinM (L - 1)),
          Real.exp (-lam * ((zPreimage (L - 1) w).val : ℝ)) *
            (if Odd (z3Output (L - 1) w) then Real.exp (-lam * (2 : ℝ) ^ (L - 1)) else 1) := by
  set n := L - 1
  have hn : 1 ≤ n := by omega
  have hL_eq : L = n + 1 := by omega
  have hm_step : ballotMinM (n + 1) = ballotMinM n + 1 := by
    have h := ballotMinM_succ_eq n; rw [hpruned] at h; exact h
  have h3_gt : 2 ^ (n + 1) < 3 ^ (ballotMinM n + 1) := by
    rw [← hm_step]; exact two_pow_lt_three_pow_ballotMinM (n + 1)
  have h3_le : 3 ^ ballotMinM n ≤ 2 ^ (n + 1) := by
    by_contra hgt; push Not at hgt
    have := ballotMinM_le_of_lt hgt; omega
  rw [hL_eq]; unfold treeLaplace
  rw [ballotSum_extB n, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w' hw' => ?_
  have hm_ge : ballotMinM n ≤ finOnes n w' := by
    have h := (Finset.mem_filter.mp hw').2 ⟨n - 1, by omega⟩
    simp only [zero_add, show n - 1 + 1 = n by omega] at h
    exact ballotMinM_le_of_lt h
  have h1_lt : 2 ^ (n + 1) < 3 ^ (finOnes n w' + 1) :=
    lt_of_lt_of_le h3_gt (Nat.pow_le_pow_right (by decide) (by omega))
  by_cases hbd : finOnes n w' = ballotMinM n
  · have h0_not : ¬ (2 ^ (n + 1) < 3 ^ finOnes n w') := by rw [hbd]; omega
    rw [if_neg h0_not, if_pos h1_lt, if_pos hbd, zero_add]
    have hpair := exp_lift_pair_sum hn lam hw'
    have hfalse_eq : Real.exp (-lam * ((zPreimage (n + 1) (extB n w' false)).val : ℝ)) =
        Real.exp (-lam * ((zPreimage n w').val : ℝ)) *
          (if Odd (z3Output n w') then Real.exp (-lam * (2 : ℝ) ^ n) else 1) := by
      rw [zPreimage_extB_val hn hw' false]
      by_cases ho : Odd (z3Output n w')
      · have hcf : ¬ ((false = true) = Odd (z3Output n w')) := by simp [ho]
        rw [if_neg hcf, if_pos ho]
        push_cast
        rw [show -lam * (((zPreimage n w').val : ℝ) + (2 : ℝ) ^ n) =
          -lam * ((zPreimage n w').val : ℝ) + (-lam * (2 : ℝ) ^ n) by ring, Real.exp_add]
      · have hcf : (false = true) = Odd (z3Output n w') := by simp [ho]
        rw [if_pos hcf, if_neg ho]; simp
    have hfalse_sub := congrArg (fun x => x - Real.exp (-lam * ((zPreimage (n + 1) (extB n w' false)).val : ℝ))) hpair
    simp only [add_sub_cancel_left] at hfalse_sub
    rw [hfalse_sub, hfalse_eq]
  · have h0_lt : 2 ^ (n + 1) < 3 ^ finOnes n w' :=
      lt_of_lt_of_le h3_gt (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [h0_lt, h1_lt, hbd, ↓reduceIte, sub_zero]
    exact exp_lift_pair_sum hn lam hw'

/-- **Theorem 2C (`0` Axioms, `Side A`):** Window sandwich & `Foil 1a` asymmetry. -/
theorem treeLaplace_window_lower_bound_and_foil1a_asymmetry
    {L W : ℕ} (hW : 1 ≤ W) {lam : ℝ} (hlam : 0 < lam) :
    Real.exp (-1) * (posWindowCount L W : ℝ) ≤ treeLaplace L (1 / (W : ℝ)) ∧
    Real.exp (-lam) ≤ treeLaplaceNeg L lam := by
  constructor
  · unfold posWindowCount treeLaplace
    have hsum_le :
        ∑ _w ∈ (ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val < W), Real.exp (-1) ≤
        ∑ w ∈ (ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val < W),
          Real.exp (-(1 / (W : ℝ)) * ((zPreimage L w).val : ℝ)) := by
      refine Finset.sum_le_sum fun w hw => Real.exp_le_exp.mpr ?_
      have hz : ((zPreimage L w).val : ℝ) ≤ (W : ℝ) := by
        exact_mod_cast le_of_lt (Finset.mem_filter.mp hw).2
      have hWp : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
      have hd : ((zPreimage L w).val : ℝ) / (W : ℝ) ≤ 1 := div_le_one_of_le₀ hz hWp.le
      rw [show -(1 / (W : ℝ)) * ((zPreimage L w).val : ℝ) = -(((zPreimage L w).val : ℝ) / (W : ℝ)) by ring]
      linarith
    have hsub :
        ∑ w ∈ (ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val < W),
          Real.exp (-(1 / (W : ℝ)) * ((zPreimage L w).val : ℝ)) ≤
        ∑ w ∈ ballotFinset 0 0 L,
          Real.exp (-(1 / (W : ℝ)) * ((zPreimage L w).val : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        (Real.exp_pos _).le
    have hconst :
        ∑ _w ∈ (ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val < W), Real.exp (-1) =
        Real.exp (-1) * (((ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val < W)).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    linarith
  · have : NeZero (2 ^ L) := ⟨by positivity⟩
    have h1L_mem : (fun _ : Fin L => true) ∈ ballotFinset 0 0 L := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_⟩
      simp only [zero_add]
      have hones : onesTotal (s.val + 1) (extWord L (fun _ => true)) = s.val + 1 := by
        have : ∀ k ≤ L, onesTotal k (extWord L (fun _ => true)) = k := fun k hk => by
          induction k with
          | zero => rfl
          | succ j ih =>
              rw [onesTotal_succ, ih (by omega),
                show extWord L (fun _ => true) j = true by simp [extWord, show j < L by omega]]; simp
        exact this (s.val + 1) (by omega)
      rw [hones]
      exact Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)
    have hval1 : (-zPreimage L (fun _ => true)).val ≤ 1 := by
      have hz : zPreimage L (fun _ => true) = -1 := by
        have hones : finOnes L (fun _ => true) = L := by
          unfold finOnes
          have : ∀ k ≤ L, onesTotal k (extWord L (fun _ => true)) = k := fun k hk => by
            induction k with
            | zero => rfl
            | succ j ih =>
                rw [onesTotal_succ, ih (by omega), show extWord L (fun _ => true) j = true by simp [extWord, show j < L by omega]]; simp
          exact this L le_rfl
        have hwc : finWordC L (fun _ => true) = 3 ^ L - 2 ^ L := by
          unfold finWordC
          have : ∀ k ≤ L, wordC k (extWord L (fun _ => true)) = 3 ^ k - 2 ^ k := fun k hk => by
            induction k with
            | zero => simp [wordC]
            | succ j ih =>
                rw [wordC_succ, ih (by omega), show extWord L (fun _ => true) j = true by simp [extWord, show j < L by omega]]
                simp only [↓reduceIte]
                have hle : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by decide) j
                rw [pow_succ, pow_succ]; omega
          exact this L le_rfl
        have heq : (3 : ZMod (2 ^ L)) ^ finOnes L (fun _ => true) * (-1 : ZMod (2 ^ L)) +
            (finWordC L (fun _ => true) : ZMod (2 ^ L)) = 0 := by
          rw [hones, hwc, Nat.cast_sub (Nat.pow_le_pow_left (by decide) L)]
          push_cast
          rw [show ((2 : ZMod (2 ^ L)) ^ L) = ((2 ^ L : ℕ) : ZMod (2 ^ L)) by push_cast; rfl,
            ZMod.natCast_self]; ring
        have hdiff : (3 : ZMod (2 ^ L)) ^ finOnes L (fun _ => true) *
            (zPreimage L (fun _ => true) - (-1 : ZMod (2 ^ L))) = 0 := by
          linear_combination three_pow_mul_zPreimage L (fun _ => true) - heq
        have h3i : (3 : ZMod (2 ^ L))⁻¹ * (3 : ZMod (2 ^ L)) = 1 := by
          rw [mul_comm]; exact three_mul_inv_zmod L
        have hmul := congrArg ((3 : ZMod (2 ^ L))⁻¹ ^ finOnes L (fun _ => true) * ·) hdiff
        simp only [mul_zero, ← mul_assoc, ← mul_pow, h3i, one_pow, one_mul] at hmul
        exact sub_eq_zero.mp hmul
      rw [hz, neg_neg]
      by_cases hL0 : L = 0
      · subst hL0; exact le_of_lt (ZMod.val_lt _)
      · have h2L : 1 < 2 ^ L := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ L); omega
        have : Fact (1 < 2 ^ L) := ⟨h2L⟩
        simp [ZMod.val_one]
    have hterm : Real.exp (-lam) ≤
        Real.exp (-lam * ((-zPreimage L (fun _ => true)).val : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hr : ((-zPreimage L (fun _ => true)).val : ℝ) ≤ 1 := by exact_mod_cast hval1
      nlinarith
    exact hterm.trans (Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le) h1L_mem)

/-! ## 3. Exact `t = B` Bilinear Tree-Split Congruence & Integer Unwrapping -/

private lemma finOnes_and_wordC_split {B L : ℕ} (hBL : B ≤ L) (w : Fin L → Bool) :
    let u : Fin B → Bool := fun i => w ⟨i.val, by omega⟩
    let v : Fin (L - B) → Bool := fun i => w ⟨B + i.val, by omega⟩
    finOnes L w = finOnes B u + finOnes (L - B) v ∧
    finWordC L w = 3 ^ finOnes (L - B) v * finWordC B u + 2 ^ B * finWordC (L - B) v := by
  intro u v
  have hstep : ∀ k : ℕ, k ≤ L - B →
      onesTotal (B + k) (extWord L w) = finOnes B u + onesTotal k (extWord (L - B) v) ∧
      wordC (B + k) (extWord L w) =
        3 ^ onesTotal k (extWord (L - B) v) * finWordC B u + 2 ^ B * wordC k (extWord (L - B) v) := by
    intro k hk
    induction k with
    | zero =>
        simp only [add_zero]
        have hm : ∀ j ≤ B, onesTotal j (extWord L w) = onesTotal j (extWord B u) := fun j hj => by
          induction j with
          | zero => rfl
          | succ r ihr =>
              rw [onesTotal_succ, onesTotal_succ, ihr (by omega)]
              simp [extWord, u, show r < B by omega, show r < L by omega]
        have hc : ∀ j ≤ B, wordC j (extWord L w) = wordC j (extWord B u) := fun j hj => by
          induction j with
          | zero => rfl
          | succ r ihr =>
              rw [wordC_succ, wordC_succ, ihr (by omega)]
              simp [extWord, u, show r < B by omega, show r < L by omega]
        refine ⟨hm B le_rfl, ?_⟩
        have h0 : wordC 0 (extWord (L - B) v) = 0 := rfl
        have ho : onesTotal 0 (extWord (L - B) v) = 0 := rfl
        rw [ho, h0, pow_zero, one_mul, mul_zero, add_zero]
        exact hc B le_rfl
    | succ k ih =>
        obtain ⟨ihm, ihc⟩ := ih (by omega)
        have hbit : extWord L w (B + k) = extWord (L - B) v k := by
          simp [extWord, v, show B + k < L by omega, show k < L - B by omega]
        rw [show B + (k + 1) = (B + k) + 1 by omega,
          onesTotal_succ, wordC_succ, onesTotal_succ, wordC_succ, hbit, ihm, ihc]
        cases extWord (L - B) v k
        · simp
        · simp only [↓reduceIte, pow_succ, pow_add]; exact ⟨by omega, by ring⟩
  have hfin := hstep (L - B) le_rfl
  rw [Nat.add_sub_of_le hBL] at hfin
  exact hfin

/-- **Theorem 2D (`0` Axioms, `Side A`):** Exact `t = B` bilinear tree-split congruence and
integer unwrapping inside the strict-ballot tree `C_L`. -/
theorem bilinear_tree_split_exact_congruence_and_unwrap
    {B L : ℕ} (hB : 1 ≤ B) (hBL : B < L) {w : Fin L → Bool} (hw : w ∈ ballotFinset 0 0 L) :
    let u : Fin B → Bool := fun i => w ⟨i.val, by omega⟩
    let v : Fin (L - B) → Bool := fun i => w ⟨B + i.val, by omega⟩
    ((zPreimage L w).val < 2 ^ B ↔
      (z3Output B u : ZMod (2 ^ (L - B))) = zPreimage (L - B) v) ∧
    ((zPreimage L w).val < 2 ^ B → 3 ^ finOnes B u < 2 ^ (L - B) →
      z3Output B u = (zPreimage (L - B) v).val) := by
  intro u v
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have : NeZero (2 ^ B) := ⟨by positivity⟩
  have : NeZero (2 ^ (L - B)) := ⟨by positivity⟩
  have hu_mem : u ∈ ballotFinset 0 0 B := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_⟩
    have hm : ∀ j ≤ B, onesTotal j (extWord B u) = onesTotal j (extWord L w) := fun j hj => by
      induction j with
      | zero => rfl
      | succ r ihr =>
          rw [onesTotal_succ, onesTotal_succ, ihr (by omega)]
          simp [extWord, u, show r < B by omega, show r < L by omega]
    rw [hm (s.val + 1) (by omega)]
    exact (Finset.mem_filter.mp hw).2 ⟨s.val, by omega⟩
  obtain ⟨hcons, _, hz3_lt⟩ := z3Output_exact_and_no_wrap hB hu_mem
  obtain ⟨hm_eq, hC_eq⟩ := finOnes_and_wordC_split hBL.le w
  have hzL_val_mod : (zPreimage L w).val % 2 ^ B = (zPreimage B u).val := by
    have h0 : ((3 ^ finOnes L w * (zPreimage L w).val + finWordC L w : ℕ) : ZMod (2 ^ L)) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact add_eq_zero_iff_eq_neg.mpr (three_pow_mul_zPreimage L w)
    have h2L : 2 ^ L ∣ (3 ^ finOnes L w * (zPreimage L w).val + finWordC L w) :=
      (ZMod.natCast_eq_zero_iff _ _).mp h0
    have h2B : 2 ^ B ∣ (3 ^ finOnes L w * (zPreimage L w).val + finWordC L w) :=
      (pow_dvd_pow 2 hBL.le).trans h2L
    rw [hm_eq, hC_eq] at h2B
    have h3v : 2 ^ B ∣ 3 ^ finOnes (L - B) v * (3 ^ finOnes B u * (zPreimage L w).val + finWordC B u) := by
      have heq : 3 ^ finOnes (L - B) v * (3 ^ finOnes B u * (zPreimage L w).val + finWordC B u) +
          2 ^ B * finWordC (L - B) v =
          3 ^ (finOnes B u + finOnes (L - B) v) * (zPreimage L w).val +
            (3 ^ finOnes (L - B) v * finWordC B u + 2 ^ B * finWordC (L - B) v) := by
        rw [pow_add]; ring
      exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp (by rwa [heq])
    have hB_in : 2 ^ B ∣ (3 ^ finOnes B u * (zPreimage L w).val + finWordC B u) :=
      (Nat.Coprime.pow B (finOnes (L - B) v) (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left h3v
    have hz_eq : (3 : ZMod (2 ^ B)) ^ finOnes B u * ((zPreimage L w).val : ZMod (2 ^ B)) +
        (finWordC B u : ZMod (2 ^ B)) = 0 := by
      have := (ZMod.natCast_eq_zero_iff _ _).mpr hB_in; push_cast at this; exact this
    have hdiff : (3 : ZMod (2 ^ B)) ^ finOnes B u *
        (((zPreimage L w).val : ZMod (2 ^ B)) - zPreimage B u) = 0 := by
      linear_combination hz_eq - three_pow_mul_zPreimage B u
    have h3i : (3 : ZMod (2 ^ B))⁻¹ * (3 : ZMod (2 ^ B)) = 1 := by
      rw [mul_comm]; exact three_mul_inv_zmod B
    have hmul := congrArg ((3 : ZMod (2 ^ B))⁻¹ ^ finOnes B u * ·) hdiff
    simp only [mul_zero, ← mul_assoc, ← mul_pow, h3i, one_pow, one_mul] at hmul
    have heq_zm := sub_eq_zero.mp hmul
    have hv := congrArg ZMod.val heq_zm
    rwa [ZMod.val_natCast] at hv
  have hiff : (zPreimage L w).val < 2 ^ B ↔ (z3Output B u : ZMod (2 ^ (L - B))) = zPreimage (L - B) v := by
    have hpow : 2 ^ L = 2 ^ B * 2 ^ (L - B) := by rw [← pow_add, Nat.add_sub_of_le hBL.le]
    have h3i : (3 : ZMod (2 ^ (L - B)))⁻¹ * (3 : ZMod (2 ^ (L - B))) = 1 := by
      rw [mul_comm]; exact three_mul_inv_zmod (L - B)
    constructor
    · intro hlt
      have hz_eq_u : (zPreimage L w).val = (zPreimage B u).val := by
        rw [← hzL_val_mod, Nat.mod_eq_of_lt hlt]
      have h0 : ((3 ^ finOnes L w * (zPreimage L w).val + finWordC L w : ℕ) : ZMod (2 ^ L)) = 0 := by
        push_cast; rw [ZMod.natCast_zmod_val]; exact add_eq_zero_iff_eq_neg.mpr (three_pow_mul_zPreimage L w)
      have h2L : 2 ^ L ∣ (3 ^ finOnes L w * (zPreimage L w).val + finWordC L w) :=
        (ZMod.natCast_eq_zero_iff _ _).mp h0
      rw [hm_eq, hC_eq, hz_eq_u, hpow] at h2L
      have hnat : 3 ^ (finOnes B u + finOnes (L - B) v) * (zPreimage B u).val +
          (3 ^ finOnes (L - B) v * finWordC B u + 2 ^ B * finWordC (L - B) v) =
          2 ^ B * (3 ^ finOnes (L - B) v * z3Output B u + finWordC (L - B) v) := by
        rw [pow_add]
        have hstep : 3 ^ finOnes B u * 3 ^ finOnes (L - B) v * (zPreimage B u).val +
            3 ^ finOnes (L - B) v * finWordC B u =
            3 ^ finOnes (L - B) v * (3 ^ finOnes B u * (zPreimage B u).val + finWordC B u) := by ring
        have := congrArg (3 ^ finOnes (L - B) v * ·) hcons
        calc 3 ^ finOnes B u * 3 ^ finOnes (L - B) v * (zPreimage B u).val +
              (3 ^ finOnes (L - B) v * finWordC B u + 2 ^ B * finWordC (L - B) v)
            = 3 ^ finOnes (L - B) v * (3 ^ finOnes B u * (zPreimage B u).val + finWordC B u) +
              2 ^ B * finWordC (L - B) v := by ring
          _ = 3 ^ finOnes (L - B) v * (2 ^ B * z3Output B u) + 2 ^ B * finWordC (L - B) v := by
              rw [hcons]
          _ = 2 ^ B * (3 ^ finOnes (L - B) v * z3Output B u + finWordC (L - B) v) := by ring
      rw [hnat] at h2L
      have hLB : 2 ^ (L - B) ∣ (3 ^ finOnes (L - B) v * z3Output B u + finWordC (L - B) v) :=
        (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ B)).mp h2L
      have hz0 : (3 : ZMod (2 ^ (L - B))) ^ finOnes (L - B) v * (z3Output B u : ZMod (2 ^ (L - B))) +
          (finWordC (L - B) v : ZMod (2 ^ (L - B))) = 0 := by
        have := (ZMod.natCast_eq_zero_iff _ _).mpr hLB; push_cast at this; exact this
      have hdiff : (3 : ZMod (2 ^ (L - B))) ^ finOnes (L - B) v *
          ((z3Output B u : ZMod (2 ^ (L - B))) - zPreimage (L - B) v) = 0 := by
        linear_combination hz0 - three_pow_mul_zPreimage (L - B) v
      have hmul := congrArg ((3 : ZMod (2 ^ (L - B)))⁻¹ ^ finOnes (L - B) v * ·) hdiff
      simp only [mul_zero, ← mul_assoc, ← mul_pow, h3i, one_pow, one_mul] at hmul
      exact sub_eq_zero.mp hmul
    · intro hcong
      have hz0 : ((3 ^ finOnes (L - B) v * z3Output B u + finWordC (L - B) v : ℕ) :
          ZMod (2 ^ (L - B))) = 0 := by
        push_cast; rw [hcong]
        exact add_eq_zero_iff_eq_neg.mpr (three_pow_mul_zPreimage (L - B) v)
      have hLB : 2 ^ (L - B) ∣ (3 ^ finOnes (L - B) v * z3Output B u + finWordC (L - B) v) :=
        (ZMod.natCast_eq_zero_iff _ _).mp hz0
      have h2L : 2 ^ L ∣ (3 ^ finOnes L w * (zPreimage B u).val + finWordC L w) := by
        rw [hm_eq, hC_eq, hpow]
        have hnat : 3 ^ (finOnes B u + finOnes (L - B) v) * (zPreimage B u).val +
            (3 ^ finOnes (L - B) v * finWordC B u + 2 ^ B * finWordC (L - B) v) =
            2 ^ B * (3 ^ finOnes (L - B) v * z3Output B u + finWordC (L - B) v) := by
          rw [pow_add]
          calc 3 ^ finOnes B u * 3 ^ finOnes (L - B) v * (zPreimage B u).val +
                (3 ^ finOnes (L - B) v * finWordC B u + 2 ^ B * finWordC (L - B) v)
              = 3 ^ finOnes (L - B) v * (3 ^ finOnes B u * (zPreimage B u).val + finWordC B u) +
                2 ^ B * finWordC (L - B) v := by ring
            _ = 3 ^ finOnes (L - B) v * (2 ^ B * z3Output B u) + 2 ^ B * finWordC (L - B) v := by
                rw [hcons]
            _ = 2 ^ B * (3 ^ finOnes (L - B) v * z3Output B u + finWordC (L - B) v) := by ring
        rw [hnat]; exact mul_dvd_mul_left (2 ^ B) hLB
      have hz_u_eq : (3 : ZMod (2 ^ L)) ^ finOnes L w * ((zPreimage B u).val : ZMod (2 ^ L)) +
          (finWordC L w : ZMod (2 ^ L)) = 0 := by
        have := (ZMod.natCast_eq_zero_iff _ _).mpr h2L; push_cast at this; exact this
      have hdiff : (3 : ZMod (2 ^ L)) ^ finOnes L w *
          (zPreimage L w - ((zPreimage B u).val : ZMod (2 ^ L))) = 0 := by
        linear_combination three_pow_mul_zPreimage L w - hz_u_eq
      have h3iL : (3 : ZMod (2 ^ L))⁻¹ * (3 : ZMod (2 ^ L)) = 1 := by
        rw [mul_comm]; exact three_mul_inv_zmod L
      have hmul := congrArg ((3 : ZMod (2 ^ L))⁻¹ ^ finOnes L w * ·) hdiff
      simp only [mul_zero, ← mul_assoc, ← mul_pow, h3iL, one_pow, one_mul] at hmul
      have heq_zm := sub_eq_zero.mp hmul
      have hu_lt_B : (zPreimage B u).val < 2 ^ B := ZMod.val_lt _
      have hu_lt_L : (zPreimage B u).val < 2 ^ L := lt_of_lt_of_le hu_lt_B (Nat.pow_le_pow_right (by decide) hBL.le)
      rw [heq_zm, ZMod.val_natCast_of_lt hu_lt_L]
      exact hu_lt_B
  refine ⟨hiff, fun hlt h3lt => ?_⟩
  have hv := congrArg ZMod.val (hiff.mp hlt)
  rw [ZMod.val_natCast_of_lt (lt_trans hz3_lt.1 h3lt)] at hv
  exact hv

end

end CollatzAnalytic.TreeLaplaceRecursionAndBilinearSplitBase

/- APAF Bioinformatics | TreeLaplaceRecursionAndBilinearSplitBase.lean | Approved | 2026-12-20 -/
