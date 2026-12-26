/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCSection7TriangleGeometryBase
import PostTaoBridge.OddCSection7PairExpectationBase
import PostTaoBridge.OddCStationaryMomentsAndCheckpointCore

/-!
# Odd-`c` Section 7 White-Step Contraction & Renewal Supermartingale (`PT #286`)

Ports `CollatzAnalytic.Section7WhiteContraction` into `PostTaoBridge` for arbitrary `c : ℤ` with
`c % 3 ≠ 0`, building on `OddCSection7TriangleGeometryBase` (`PT #284`),
`OddCSection7PairExpectationBase` (`PT #285`), and reusing `stdChar_mul_three_pow_proj` from
`TwistedComplexZModFourier` and `AllLevelTwistedFourierDecayC` from
`OddCModularTwistedTransferCore` with zero duplicated helpers:

1. **`geomPairFactorC` & `geomPairFactorC_white_three_le`:**
   Pair-average contraction factor at level `k ≤ n` for pair sum `d = a₁ + a₂ ≥ 2` and odd-`c`
   frequency `ξ * c`, proving `geomPairFactorC c n k L 3 ξ ≤ whiteRho` whenever `isWhiteC c`.
2. **`whiteCountC` & `norm_syracIterCharC_shift_le_pair_expect`:**
   Renewal supermartingale reduction proving
   `‖syracIterShiftCharC c n t L (2 * m + rem) ξ‖ ≤ whiteBeta ^ R + ℙ(whiteCountC c n t L ξ cs < R)`
   for every `c : ℤ`, `t + 2 * m ≤ n`, `L, rem, R : ℕ`, and `ξ : ZMod (3 ^ n)`.
3. **`AllLevelFourierDecayC` & `allLevelTwistedFourierDecayC_imp_fourierDecayC`:**
   Odd-`c` untwisted superpolynomial decay predicate, `mulOddCEquiv` equivalence with `c = 1`
   whenever `c % 3 ≠ 0`, and direct `θ = 0` specialisation from `AllLevelTwistedFourierDecayC`.
4. **`white_contraction_five_trap_and_c3_witness`:**
   Non-vacuity witness demonstrating a genuine white point at `n = k = 13, L = 0` for `c = 5` and
   `c = -1` (where `geomPairFactorC c 13 13 0 3 1 ≤ whiteRho < 1`), contrasting `c = 3` degeneracy
   (`symRep = 0`), confirming `3x + 5` trap-cycle compatibility (`19 ↦ 31 ↦ 49 ↦ 19`), and
   recording `collatz_conjecture_closed = false`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCSection7WhiteContractionCore

open scoped BigOperators
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCSyracuseValuationCylindersCore
open PostTaoBridge.OddCSection7TriangleGeometryBase
open PostTaoBridge.OddCSection7PairExpectationBase
open PostTaoBridge.OddCStationaryMomentsAndCheckpointCore

noncomputable section

/-! ## 1. Odd-`c` Pair-Average Contraction Factor -/

/-- Pair-average contraction factor at level `k` (`k ≤ n`) for pair sum `d = a₁ + a₂ ≥ 2`. -/
def geomPairFactorC (c : ℤ) (n k L d : ℕ) (ξ : ZMod (3 ^ n)) : ℝ :=
  if d < 2 then 1 else
    if hk : k ≤ n then
      ((d - 1 : ℝ)⁻¹) *
        ‖∑ i ∈ Finset.range (d - 1),
          stdChar (3 ^ k)
            (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ (L + i + 1)))‖
    else 1

theorem geomPairFactorC_eq_mul_one (c : ℤ) (n k L d : ℕ) (ξ : ZMod (3 ^ n)) :
    geomPairFactorC c n k L d ξ = geomPairFactorC 1 n k L d (ξ * (c : ZMod (3 ^ n))) := by
  simp [geomPairFactorC]

theorem geomPairFactorC_nonneg (c : ℤ) (n k L d : ℕ) (ξ : ZMod (3 ^ n)) :
    0 ≤ geomPairFactorC c n k L d ξ := by
  unfold geomPairFactorC
  split_ifs with hd hk
  · norm_num
  · have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_of_not_lt hd
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) (norm_nonneg _)
  · norm_num

theorem geomPairFactorC_le_one (c : ℤ) (n k L d : ℕ) (ξ : ZMod (3 ^ n)) :
    geomPairFactorC c n k L d ξ ≤ 1 := by
  unfold geomPairFactorC
  split_ifs with hd hk
  · exact le_rfl
  · have hd2 : 2 ≤ d := Nat.le_of_not_lt hd
    have hpos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      linarith
    have hsum : ‖∑ i ∈ Finset.range (d - 1),
        stdChar (3 ^ k)
          (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ (L + i + 1)))‖ ≤
        (d : ℝ) - 1 := by
      refine le_trans (norm_sum_le _ _) ?_
      simp [norm_stdChar, Nat.cast_sub (by omega : 1 ≤ d)]
    rw [inv_mul_le_one₀ hpos]
    exact hsum
  · exact le_rfl

/-- White-step `d = 3` contraction: whenever `13 ≤ k ≤ n` and `(c, n, k, L + 2, ξ)` is white,
`geomPairFactorC c n k L 3 ξ ≤ whiteRho`. -/
theorem geomPairFactorC_white_three_le (c : ℤ) {n k L : ℕ} (_hk13 : 13 ≤ k) (hk : k ≤ n)
    (ξ : ZMod (3 ^ n))
    (hwhite : (3 : ℤ) ^ (k - 12) ≤
      |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ (L + 2)))|) :
    geomPairFactorC c n k L 3 ξ ≤ whiteRho := by
  set ζ : ZMod (3 ^ n) := ξ * (c : ZMod (3 ^ n))
  unfold geomPairFactorC
  rw [ite_eq_right (by omega), dite_eq_left hk]
  have hsum2 : (∑ i ∈ Finset.range (3 - 1),
      stdChar (3 ^ k) (projMod3Pow n k hk (ζ * (halfMod3Pow n) ^ (L + i + 1)))) =
      stdChar (3 ^ k) (projMod3Pow n k hk (ζ * (halfMod3Pow n) ^ (L + 0 + 1))) +
        stdChar (3 ^ k) (projMod3Pow n k hk (ζ * (halfMod3Pow n) ^ (L + 1 + 1))) := by
    rw [show (3 : ℕ) - 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
  rw [hsum2, show ((3 : ℕ) : ℝ) - 1 = (2 : ℝ) by norm_num]
  have hdiff_sub : projMod3Pow n k hk (ζ * (halfMod3Pow n) ^ (L + 0 + 1)) -
      projMod3Pow n k hk (ζ * (halfMod3Pow n) ^ (L + 1 + 1)) =
      projMod3Pow n k hk (ζ * (halfMod3Pow n) ^ (L + 2)) := by
    rw [← map_sub]
    congr 1
    rw [add_zero, show L + 1 + 1 = L + 2 by omega]
    calc ζ * (halfMod3Pow n) ^ (L + 1) - ζ * (halfMod3Pow n) ^ (L + 2)
        = ζ * (halfMod3Pow n) ^ L * (halfMod3Pow n - (halfMod3Pow n) ^ 2) := by
            rw [pow_add, pow_add, pow_one]; ring
      _ = ζ * (halfMod3Pow n) ^ L * (halfMod3Pow n) ^ 2 := by rw [halfMod3Pow_sub_sq]
      _ = ζ * (halfMod3Pow n) ^ (L + 2) := by rw [pow_add, mul_assoc]
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  have hpow3 : ((3 ^ k : ℕ) : ℝ) ≤
      (3 ^ 12 : ℝ) *
        ((|symRep (3 ^ k) (projMod3Pow n k hk (ζ * (halfMod3Pow n) ^ (L + 2)))| : ℤ) : ℝ) := by
    have h1 : ((3 ^ k : ℕ) : ℝ) = (3 ^ 12 : ℝ) * (3 : ℝ) ^ (k - 12) := by
      push_cast; rw [← pow_add, show 12 + (k - 12) = k by omega]
    have h2 : (3 : ℝ) ^ (k - 12) ≤
        ((|symRep (3 ^ k) (projMod3Pow n k hk (ζ * (halfMod3Pow n) ^ (L + 2)))| : ℤ) : ℝ) := by
      exact_mod_cast hwhite
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) 12]
  rw [← hdiff_sub] at hpow3
  have hnorm_add := stdChar_mod_sub_eq_norm_add_le
    (projMod3Pow n k hk (ζ * (halfMod3Pow n) ^ (L + 0 + 1)))
    (projMod3Pow n k hk (ζ * (halfMod3Pow n) ^ (L + 1 + 1)))
    hpow3
  calc (2 : ℝ)⁻¹ *
          ‖stdChar (3 ^ k) (projMod3Pow n k hk (ζ * (halfMod3Pow n) ^ (L + 0 + 1))) +
            stdChar (3 ^ k) (projMod3Pow n k hk (ζ * (halfMod3Pow n) ^ (L + 1 + 1)))‖
      ≤ (2 : ℝ)⁻¹ * (2 * whiteRho) := mul_le_mul_of_nonneg_left hnorm_add (by norm_num)
    _ = whiteRho := by ring

/-! ## 2. Odd-`c` White Count & Renewal Supermartingale Reduction -/

/-- Number of genuine odd-`c` white points `isWhiteC c n (n - (t + 2 * j)) (L + D_j + 2) ξ`
along a pair-sum list `ds`. -/
def whiteCountC (c : ℤ) (n t L : ℕ) (ξ : ZMod (3 ^ n)) : List ℕ → ℕ
  | [] => 0
  | d :: ds =>
    (if isWhiteC c n (n - t) (L + 2) ξ then 1 else 0) + whiteCountC c n (t + 2) (L + d) ξ ds

theorem whiteCountC_cons (c : ℤ) (n t L : ℕ) (ξ : ZMod (3 ^ n)) (d : ℕ) (ds : List ℕ) :
    whiteCountC c n t L ξ (d :: ds) =
      (if isWhiteC c n (n - t) (L + 2) ξ then 1 else 0) + whiteCountC c n (t + 2) (L + d) ξ ds :=
  rfl

theorem norm_syracIterShiftCharC_le_one (c : ℤ) (n t L len : ℕ) (ξ : ZMod (3 ^ n)) :
    ‖syracIterShiftCharC c n t L len ξ‖ ≤ 1 :=
  geomTupleExpect_norm_le_one len _ fun _ _ _ => le_of_eq (norm_stdChar _ _)

theorem stdChar_mul_three_pow_proj_eq {n t : ℕ} (ht : t ≤ n) (z : ZMod (3 ^ n)) :
    stdChar (3 ^ n) ((3 : ZMod (3 ^ n)) ^ t * z) =
      stdChar (3 ^ (n - t)) (projMod3Pow n (n - t) (Nat.sub_le n t) z) := by
  by_cases hn0 : n = 0
  · subst hn0
    have ht0 : t = 0 := by omega
    subst ht0
    simp [projMod3Pow]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    subst hj
    by_cases hnt : j + 1 - t = 0
    · have hteq : t = j + 1 := by omega
      subst hteq
      have h0 : ((3 : ZMod (3 ^ (j + 1))) ^ (j + 1)) = 0 := by
        rw [show (3 : ZMod (3 ^ (j + 1))) ^ (j + 1) = ((3 ^ (j + 1) : ℕ) : ZMod (3 ^ (j + 1)))
          by push_cast; rfl, ZMod.natCast_self]
      rw [h0, zero_mul, stdChar_zero]
      have hz0 : projMod3Pow (j + 1) (j + 1 - (j + 1)) (Nat.sub_le _ _) z = 0 := by
        have hsub : Subsingleton (ZMod (3 ^ (j + 1 - (j + 1)))) := by
          rw [Nat.sub_self]; change Subsingleton (ZMod 1); infer_instance
        exact @Subsingleton.elim _ hsub _ _
      rw [hz0, stdChar_zero]
    · have h := stdChar_mul_three_pow_proj (j := j) (j₀ := t) (j₁ := j + 1 - t)
        (by omega) (by omega) 1 z
      simpa [mul_comm, map_one] using h

theorem syracIterShiftCharC_pair_le_expect (c : ℤ) (n t L m rem : ℕ) (ht : t ≤ n)
    (ξ : ZMod (3 ^ n)) :
    ‖syracIterShiftCharC c n t L (2 * (m + 1) + rem) ξ‖ ≤
      geomPairExpect (fun d => geomPairFactorC c n (n - t) L d ξ *
        ‖syracIterShiftCharC c n (t + 2) (L + d) (2 * m + rem) ξ‖) := by
  let cZ : ZMod (3 ^ n) := (c : ZMod (3 ^ n))
  let F : ℕ → ℕ → ℂ := fun a₁ a₂ =>
    stdChar (3 ^ n) (ξ * cZ * (3 : ZMod (3 ^ n)) ^ t * (halfMod3Pow n) ^ (L + a₁)) *
      stdChar (3 ^ n) (ξ * cZ * (3 : ZMod (3 ^ n)) ^ (t + 1) * (halfMod3Pow n) ^ (L + a₁ + a₂)) *
        syracIterShiftCharC c n (t + 2) (L + a₁ + a₂) (2 * m + rem) ξ
  have hdecomp :
      syracIterShiftCharC c n t L (2 * (m + 1) + rem) ξ =
        geomExpect (fun a₁ => geomExpect (fun a₂ => F a₁ a₂)) := by
    unfold syracIterShiftCharC
    rw [show 2 * (m + 1) + rem = ((2 * m + rem) + 1) + 1 by omega]
    simp only [geomTupleExpect]
    congr 1; funext a₁; congr 1; funext a₂
    have hcongr :
        geomTupleExpect (2 * m + rem) (fun l =>
          stdChar (3 ^ n) (ξ * 3 ^ t * (halfMod3Pow n) ^ L *
            syracIterOffsetC cZ (halfMod3Pow n) (a₁ :: a₂ :: l))) =
        geomTupleExpect (2 * m + rem) (fun l =>
          (stdChar (3 ^ n) (ξ * cZ * 3 ^ t * (halfMod3Pow n) ^ (L + a₁)) *
            stdChar (3 ^ n) (ξ * cZ * 3 ^ (t + 1) * (halfMod3Pow n) ^ (L + a₁ + a₂))) *
            stdChar (3 ^ n) (ξ * 3 ^ (t + 2) * (halfMod3Pow n) ^ (L + a₁ + a₂) *
              syracIterOffsetC cZ (halfMod3Pow n) l)) := by
      refine geomTupleExpect_congr_len (2 * m + rem) _ _ fun l _ _ => ?_
      have : NeZero (3 ^ n) := ⟨pow_ne_zero n (by norm_num)⟩
      rw [← stdChar_add, ← stdChar_add]
      congr 1
      simp only [syracIterOffsetC, pow_add, pow_succ]
      ring
    rw [hcongr, geomTupleExpect_mul_left, mul_assoc]
    dsimp only [F, syracIterShiftCharC]
    ring
  have hF_bd : ∀ a₁ a₂, ‖F a₁ a₂‖ ≤ 1 := fun a₁ a₂ => by
    dsimp [F]
    rw [norm_mul, norm_mul, norm_stdChar, norm_stdChar, one_mul, one_mul]
    exact norm_syracIterShiftCharC_le_one c n (t + 2) (L + a₁ + a₂) (2 * m + rem) ξ
  have hpair_bd := norm_geomExpect_pair_le_diag F hF_bd
  rw [← hdecomp] at hpair_bd
  have hterm_s : ∀ s : ℕ,
      (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖ =
        ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
          (geomPairFactorC c n (n - t) L (s + 2) ξ *
            ‖syracIterShiftCharC c n (t + 2) (L + (s + 2)) (2 * m + rem) ξ‖) := by
    intro s
    have hsum_eq : ∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i) =
        (stdChar (3 ^ n) (ξ * cZ * (3 : ZMod (3 ^ n)) ^ (t + 1) * (halfMod3Pow n) ^ (L + (s + 2))) *
          syracIterShiftCharC c n (t + 2) (L + (s + 2)) (2 * m + rem) ξ) *
          ∑ i ∈ Finset.range (s + 1),
            stdChar (3 ^ (n - t))
              (projMod3Pow n (n - t) (Nat.sub_le n t) (ξ * cZ * (halfMod3Pow n) ^ (L + i + 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < s + 1 := Finset.mem_range.mp hi
      have hsum_i : L + (i + 1) + (s + 1 - i) = L + (s + 2) := by omega
      have hst :
          stdChar (3 ^ n) (ξ * cZ * (3 : ZMod (3 ^ n)) ^ t * (halfMod3Pow n) ^ (L + (i + 1))) =
            stdChar (3 ^ (n - t))
              (projMod3Pow n (n - t) (Nat.sub_le n t) (ξ * cZ * (halfMod3Pow n) ^ (L + i + 1))) := by
        rw [show ξ * cZ * (3 : ZMod (3 ^ n)) ^ t * (halfMod3Pow n) ^ (L + (i + 1)) =
          (3 : ZMod (3 ^ n)) ^ t * (ξ * cZ * (halfMod3Pow n) ^ (L + i + 1)) by
            rw [add_assoc]; ring]
        exact stdChar_mul_three_pow_proj_eq ht _
      dsimp [F]
      rw [hsum_i, hst]; ring
    rw [hsum_eq, norm_mul, norm_mul, norm_stdChar, one_mul]
    have hk_le : n - t ≤ n := Nat.sub_le n t
    have hgf : geomPairFactorC c n (n - t) L (s + 2) ξ =
        ((s + 1 : ℝ)⁻¹) * ‖∑ i ∈ Finset.range (s + 1),
          stdChar (3 ^ (n - t))
            (projMod3Pow n (n - t) hk_le (ξ * cZ * (halfMod3Pow n) ^ (L + i + 1)))‖ := by
      unfold geomPairFactorC
      rw [ite_eq_right (by omega), dite_eq_left hk_le,
        show ((s + 2 : ℕ) : ℝ) - 1 = (s : ℝ) + 1 by push_cast; ring,
        show s + 2 - 1 = s + 1 by omega]
    rw [hgf]
    have hs1_ne : (s + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hs1_ne]
  refine hpair_bd.trans_eq ?_
  unfold geomPairExpect
  congr 1; funext s; exact hterm_s s

/-- Opaque-parameter white-step expectation inequality used by the renewal supermartingale. -/
theorem geomPairExpect_white_step_c (c : ℤ) {n k L R' : ℕ} (hk_le : k ≤ n) (hk13 : 13 ≤ k)
    (ξ : ZMod (3 ^ n))
    (hwhite : (3 : ℤ) ^ (k - 12) ≤
      |symRep (3 ^ k) (projMod3Pow n k hk_le (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ (L + 2)))|)
    (rest ind : ℕ → ℝ)
    (hrest_bd : ∀ d, 2 ≤ d → 0 ≤ rest d ∧ rest d ≤ 1)
    (hind_bd : ∀ d, 2 ≤ d → 0 ≤ ind d ∧ ind d ≤ 1)
    (hrec : ∀ s : ℕ, rest (s + 2) ≤ whiteBeta ^ R' + ind (s + 2)) :
    geomPairExpect (fun d => geomPairFactorC c n k L d ξ * rest d) ≤
      whiteBeta ^ (R' + 1) + geomPairExpect ind := by
  have hrho_le1 : whiteRho ≤ 1 := whiteRho_pos_lt_one.2.le
  have hrho_nn : 0 ≤ whiteRho := whiteRho_pos_lt_one.1.le
  let wFactor : ℕ → ℝ := fun d => if d = 3 then whiteRho else 1
  have hsum_geom : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
      (geomPairFactorC c n k L (s + 2) ξ * rest (s + 2))) := by
    refine Summable.of_norm_bounded_eventually_nat (summable_diag_pair_weights 1)
      (Filter.Eventually.of_forall fun s => ?_)
    have hgf0 := geomPairFactorC_nonneg c n k L (s + 2) ξ
    have hgf1 := geomPairFactorC_le_one c n k L (s + 2) ξ
    have hr := hrest_bd (s + 2) (by omega)
    have h1 : geomPairFactorC c n k L (s + 2) ξ * rest (s + 2) ≤ 1 :=
      le_trans (mul_le_of_le_one_left hr.1 hgf1) hr.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (mul_nonneg hgf0 hr.1)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hstep_le : ∀ s : ℕ,
      geomPairFactorC c n k L (s + 2) ξ * rest (s + 2) ≤
        wFactor (s + 2) * whiteBeta ^ R' + ind (s + 2) := by
    intro s
    have hwf : geomPairFactorC c n k L (s + 2) ξ ≤ wFactor (s + 2) := by
      dsimp [wFactor]; split_ifs with h3
      · have hs1 : s = 1 := by omega
        subst hs1; exact geomPairFactorC_white_three_le c hk13 hk_le ξ hwhite
      · exact geomPairFactorC_le_one _ _ _ _ _ _
    have hwf1 : wFactor (s + 2) ≤ 1 := by
      dsimp [wFactor]; split_ifs <;> [exact hrho_le1; exact le_rfl]
    have hwf0 : 0 ≤ wFactor (s + 2) := by
      dsimp [wFactor]; split_ifs <;> [exact hrho_nn; norm_num]
    have hind0 := (hind_bd (s + 2) (by omega)).1
    have hrest0 := (hrest_bd (s + 2) (by omega)).1
    calc geomPairFactorC c n k L (s + 2) ξ * rest (s + 2)
        ≤ wFactor (s + 2) * rest (s + 2) := mul_le_mul_of_nonneg_right hwf hrest0
      _ ≤ wFactor (s + 2) * (whiteBeta ^ R' + ind (s + 2)) :=
          mul_le_mul_of_nonneg_left (hrec s) hwf0
      _ = wFactor (s + 2) * whiteBeta ^ R' + wFactor (s + 2) * ind (s + 2) := by ring
      _ ≤ wFactor (s + 2) * whiteBeta ^ R' + ind (s + 2) :=
          add_le_add le_rfl (mul_le_of_le_one_left hind0 hwf1)
  have ha_sum : Summable (fun s : ℕ =>
      ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R')) :=
    Summable.of_norm_bounded_eventually_nat (summable_diag_pair_weights (whiteBeta ^ R'))
      (Filter.Eventually.of_forall fun s => by
        have hwf0 : 0 ≤ wFactor (s + 2) := by
          dsimp [wFactor]; split_ifs <;> [exact hrho_nn; norm_num]
        have hwf1 : wFactor (s + 2) ≤ 1 := by
          dsimp [wFactor]; split_ifs <;> [exact hrho_le1; exact le_rfl]
        have hbp : 0 ≤ whiteBeta ^ R' := pow_nonneg whiteBeta_pos_lt_one.1.le R'
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (mul_nonneg hwf0 hbp)]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hbp hwf1) (by positivity))
  have hb_sum : Summable (fun s : ℕ =>
      ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ind (s + 2)) :=
    Summable.of_norm_bounded_eventually_nat (summable_diag_pair_weights 1)
      (Filter.Eventually.of_forall fun s => by
        have hi := hind_bd (s + 2) (by omega)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hi.1]
        exact mul_le_mul_of_nonneg_left hi.2 (by positivity))
  have hadd_fn :
      (fun s : ℕ =>
        ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R' + ind (s + 2))) =
      fun s : ℕ =>
        ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R') +
          ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ind (s + 2) := by
    funext s; ring
  have hts := hsum_geom.tsum_le_tsum
    (fun s => mul_le_mul_of_nonneg_left (hstep_le s) (by positivity))
    (hadd_fn ▸ ha_sum.add hb_sum)
  have hfirst : (∑' s : ℕ,
      ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R')) =
      whiteBeta ^ (R' + 1) := by
    have hs_1 := summable_diag_pair_weights (whiteBeta ^ R')
    have hsub_eq :
        (fun s : ℕ =>
          ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R')) =
        fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * whiteBeta ^ R' -
          if s = 1 then (1 / 4 : ℝ) * ((1 - whiteRho) * whiteBeta ^ R') else 0 := by
      funext s
      by_cases hs1 : s = 1
      · subst hs1; simp [wFactor]; ring
      · have hs3 : s + 2 ≠ 3 := by omega
        simp [wFactor, hs1, hs3]
    rw [hsub_eq]
    have hs_ite : Summable (fun s : ℕ =>
        if s = 1 then (1 / 4 : ℝ) * ((1 - whiteRho) * whiteBeta ^ R') else 0) :=
      summable_of_ne_finset_zero (s := {1}) fun b hb => by
        rw [ite_eq_right fun h => hb (Finset.mem_singleton.mpr h)]
    rw [hs_1.tsum_sub hs_ite, tsum_diag_pair_const (whiteBeta ^ R'), tsum_ite_eq 1 _,
      pow_succ' whiteBeta R']
    unfold whiteBeta; ring
  have hmul_rhs :
      (∑' s : ℕ,
        ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R' + ind (s + 2))) =
      (∑' s : ℕ,
        ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R')) +
        geomPairExpect ind := by
    rw [hadd_fn, ha_sum.tsum_add hb_sum]; rfl
  exact hts.trans_eq (hmul_rhs.trans (by rw [hfirst]))

/-- Opaque-parameter non-white-step expectation inequality. -/
theorem geomPairExpect_nonwhite_step_c (c : ℤ) {n k L R' : ℕ} (ξ : ZMod (3 ^ n))
    (rest ind : ℕ → ℝ)
    (hrest_bd : ∀ d, 2 ≤ d → 0 ≤ rest d ∧ rest d ≤ 1)
    (hind_bd : ∀ d, 2 ≤ d → 0 ≤ ind d ∧ ind d ≤ 1)
    (hrec : ∀ s : ℕ, rest (s + 2) ≤ whiteBeta ^ (R' + 1) + ind (s + 2)) :
    geomPairExpect (fun d => geomPairFactorC c n k L d ξ * rest d) ≤
      whiteBeta ^ (R' + 1) + geomPairExpect ind := by
  have hsum_geom : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
      (geomPairFactorC c n k L (s + 2) ξ * rest (s + 2))) := by
    refine Summable.of_norm_bounded_eventually_nat (summable_diag_pair_weights 1)
      (Filter.Eventually.of_forall fun s => ?_)
    have hgf0 := geomPairFactorC_nonneg c n k L (s + 2) ξ
    have hgf1 := geomPairFactorC_le_one c n k L (s + 2) ξ
    have hr := hrest_bd (s + 2) (by omega)
    have h1 : geomPairFactorC c n k L (s + 2) ξ * rest (s + 2) ≤ 1 :=
      le_trans (mul_le_of_le_one_left hr.1 hgf1) hr.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (mul_nonneg hgf0 hr.1)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hstep_le : ∀ s : ℕ,
      geomPairFactorC c n k L (s + 2) ξ * rest (s + 2) ≤ whiteBeta ^ (R' + 1) + ind (s + 2) :=
    fun s => le_trans
      (mul_le_of_le_one_left (hrest_bd (s + 2) (by omega)).1 (geomPairFactorC_le_one _ _ _ _ _ _))
      (hrec s)
  have ha := summable_diag_pair_weights (whiteBeta ^ (R' + 1))
  have hb : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ind (s + 2)) :=
    Summable.of_norm_bounded_eventually_nat (summable_diag_pair_weights 1)
      (Filter.Eventually.of_forall fun s => by
        have hi := hind_bd (s + 2) (by omega)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hi.1]
        exact mul_le_mul_of_nonneg_left hi.2 (by positivity))
  have hadd_fn :
      (fun s : ℕ =>
        ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (whiteBeta ^ (R' + 1) + ind (s + 2))) =
      fun s : ℕ =>
        ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * whiteBeta ^ (R' + 1) +
          ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ind (s + 2) := by
    funext s; ring
  have hts := hsum_geom.tsum_le_tsum
    (fun s => mul_le_mul_of_nonneg_left (hstep_le s) (by positivity))
    (hadd_fn ▸ ha.add hb)
  have hsplit_rhs :
      (∑' s : ℕ,
        ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (whiteBeta ^ (R' + 1) + ind (s + 2))) =
      whiteBeta ^ (R' + 1) + geomPairExpect ind := by
    rw [hadd_fn, ha.tsum_add hb, tsum_diag_pair_const (whiteBeta ^ (R' + 1))]; rfl
  exact hts.trans_eq hsplit_rhs

/-- Odd-`c` renewal supermartingale reduction: bounds `‖syracIterShiftCharC c n t L (2*m + rem) ξ‖`
by `whiteBeta ^ R + ℙ(whiteCountC c n t L ξ ds < R)`. -/
theorem norm_syracIterCharC_shift_le_pair_expect (c : ℤ) (n t L m rem R : ℕ) (htm : t + 2 * m ≤ n)
    (ξ : ZMod (3 ^ n)) :
    ‖syracIterShiftCharC c n t L (2 * m + rem) ξ‖ ≤
      whiteBeta ^ R +
        geomPairTupleExpect m (fun ds => if whiteCountC c n t L ξ ds < R then 1 else 0) := by
  induction m generalizing t L R with
  | zero =>
    have hbd1 := norm_syracIterShiftCharC_le_one c n t L (2 * 0 + rem) ξ
    cases R with
    | zero =>
      simp only [pow_zero]
      have h0 : 0 ≤ geomPairTupleExpect 0 (fun ds => if whiteCountC c n t L ξ ds < 0 then 1 else 0) :=
        geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num
      linarith
    | succ R' =>
      simp only [geomPairTupleExpect, whiteCountC, Nat.zero_lt_succ, ↓reduceIte]
      have h0 : 0 ≤ whiteBeta ^ (R' + 1) := pow_nonneg whiteBeta_pos_lt_one.1.le _
      linarith
  | succ m ih =>
    cases R with
    | zero =>
      simp only [pow_zero]
      have hbd1 := norm_syracIterShiftCharC_le_one c n t L (2 * (m + 1) + rem) ξ
      have h0 : 0 ≤ geomPairTupleExpect (m + 1)
          (fun ds => if whiteCountC c n t L ξ ds < 0 then 1 else 0) :=
        geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num
      linarith
    | succ R' =>
      have hpair := syracIterShiftCharC_pair_le_expect c n t L m rem (by omega) ξ
      let rest : ℕ → ℝ := fun d => ‖syracIterShiftCharC c n (t + 2) (L + d) (2 * m + rem) ξ‖
      let ind : ℕ → ℝ := fun d =>
        geomPairTupleExpect m (fun ds => if whiteCountC c n t L ξ (d :: ds) < R' + 1 then 1 else 0)
      have hrest_bd : ∀ d, 2 ≤ d → 0 ≤ rest d ∧ rest d ≤ 1 := fun d _ =>
        ⟨norm_nonneg _, norm_syracIterShiftCharC_le_one c n (t + 2) (L + d) (2 * m + rem) ξ⟩
      have hind_bd : ∀ d, 2 ≤ d → 0 ≤ ind d ∧ ind d ≤ 1 := fun d _ =>
        ⟨geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num,
         geomPairTupleExpect_le_const m 1 (by norm_num) _ fun _ _ _ => by
           split_ifs <;> constructor <;> norm_num⟩
      change ‖syracIterShiftCharC c n t L (2 * (m + 1) + rem) ξ‖ ≤
        geomPairExpect (fun d => geomPairFactorC c n (n - t) L d ξ * rest d) at hpair
      change ‖syracIterShiftCharC c n t L (2 * (m + 1) + rem) ξ‖ ≤
        whiteBeta ^ (R' + 1) + geomPairExpect ind
      by_cases hw : isWhiteC c n (n - t) (L + 2) ξ
      · rcases hw with ⟨hk_le, hk13, hwhite⟩
        refine le_trans hpair
          (geomPairExpect_white_step_c c hk_le hk13 ξ hwhite rest ind hrest_bd hind_bd fun s => ?_)
        have hrec := ih (t + 2) (L + (s + 2)) R' (by omega)
        have hwc : ∀ ds : List ℕ,
            (if whiteCountC c n (t + 2) (L + (s + 2)) ξ ds < R' then (1 : ℝ) else 0) =
              (if whiteCountC c n t L ξ ((s + 2) :: ds) < R' + 1 then (1 : ℝ) else 0) := by
          intro ds
          have hwt : isWhiteC c n (n - t) (L + 2) ξ := ⟨hk_le, hk13, hwhite⟩
          have hwc_eq : whiteCountC c n t L ξ ((s + 2) :: ds) =
              1 + whiteCountC c n (t + 2) (L + (s + 2)) ξ ds := by
            rw [whiteCountC_cons, ite_eq_left hwt]
          rw [hwc_eq]
          by_cases hd : whiteCountC c n (t + 2) (L + (s + 2)) ξ ds < R'
          · rw [ite_eq_left hd, ite_eq_left (by omega)]
          · rw [ite_eq_right hd, ite_eq_right (by omega)]
        have hcongr : geomPairTupleExpect m
            (fun ds => if whiteCountC c n (t + 2) (L + (s + 2)) ξ ds < R' then 1 else 0) =
            ind (s + 2) := by dsimp [ind]; simp_rw [hwc]
        rwa [hcongr] at hrec
      · refine le_trans hpair
          (geomPairExpect_nonwhite_step_c c ξ rest ind hrest_bd hind_bd fun s => ?_)
        have hrec := ih (t + 2) (L + (s + 2)) (R' + 1) (by omega)
        have hwc : ∀ ds : List ℕ,
            (if whiteCountC c n (t + 2) (L + (s + 2)) ξ ds < R' + 1 then (1 : ℝ) else 0) =
              (if whiteCountC c n t L ξ ((s + 2) :: ds) < R' + 1 then (1 : ℝ) else 0) := by
          intro ds
          rw [whiteCountC_cons, ite_eq_right hw, zero_add]
        have hcongr : geomPairTupleExpect m
            (fun ds => if whiteCountC c n (t + 2) (L + (s + 2)) ξ ds < R' + 1 then 1 else 0) =
            ind (s + 2) := by dsimp [ind]; simp_rw [hwc]
        rwa [hcongr] at hrec

/-! ## 3. Odd-`c` Superpolynomial Decay Predicate & `θ = 0` Bridge -/

/-- Untwisted odd-`c` superpolynomial Fourier decay predicate across all levels `1 ≤ N ≤ m`. -/
def AllLevelFourierDecayC (c : ℤ) : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ N m : ℕ, 1 ≤ N → N ≤ m →
    ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val →
      ‖syracIterCharAtC c N m ξ‖ ≤ C * (N : ℝ) ^ (-(A : ℝ))

/-- For `c % 3 ≠ 0`, `AllLevelFourierDecayC c` is equivalent to `AllLevelFourierDecayC 1`. -/
theorem allLevelFourierDecayC_iff (c : ℤ) (hc : c % 3 ≠ 0) :
    AllLevelFourierDecayC c ↔ AllLevelFourierDecayC 1 := by
  have heq : ∀ (N m : ℕ) (ξ : ZMod (3 ^ N)),
      syracIterCharAtC c N m ξ = syracIterCharAtC 1 N m (ξ * (c : ZMod (3 ^ N))) := by
    intro N m ξ
    unfold syracIterCharAtC
    refine geomTupleExpect_congr_len m _ _ fun l _ _ => ?_
    rw [syracIterOffsetC_eq_mul, syracIterOffsetC_eq_mul]
    congr 1; push_cast; ring
  constructor
  · intro hA A
    obtain ⟨C, hC, hbd⟩ := hA A
    refine ⟨C, hC, fun N m hN1 hNm ξ hξ => ?_⟩
    let ξ' := (mulOddCEquiv c N hc).symm ξ
    have hξ' : ¬ 3 ∣ ξ'.val := not_three_dvd_mulOddCEquiv_symm hN1 hc hξ
    have hmul : ξ' * (c : ZMod (3 ^ N)) = ξ := by
      rw [mul_comm]; exact (mulOddCEquiv c N hc).apply_symm_apply ξ
    rw [← hmul, ← heq N m ξ']
    exact hbd N m hN1 hNm ξ' hξ'
  · intro h1 A
    obtain ⟨C, hC, hbd⟩ := h1 A
    refine ⟨C, hC, fun N m hN1 hNm ξ hξ => ?_⟩
    rw [heq N m ξ]
    exact hbd N m hN1 hNm (ξ * (c : ZMod (3 ^ N))) (not_three_dvd_mul_odd_c hN1 hc hξ)

/-- Specialising `AllLevelTwistedFourierDecayC c` at twist `θ = 0` yields `AllLevelFourierDecayC c`. -/
theorem allLevelTwistedFourierDecayC_imp_fourierDecayC (c : ℤ)
    (htw : AllLevelTwistedFourierDecayC c) :
    AllLevelFourierDecayC c := by
  intro A
  obtain ⟨C, hC, hbd⟩ := htw A
  refine ⟨C, hC, fun N m hN1 hNm ξ hξ => ?_⟩
  have h0 : syracTwistedCharAtC c 0 N m ξ = syracIterCharAtC c N m ξ := by
    unfold syracTwistedCharAtC syracIterCharAtC
    refine geomTupleExpect_congr_len m _ _ fun l _ _ => ?_
    simp
  rw [← h0]
  exact hbd N m hN1 hNm ξ hξ 0

/-! ## 4. Non-Vacuity Witness (`c = 5`, `c = -1`, & `c = 3` Degeneracy) -/

/-- Non-vacuity witness confirming a concrete white point at `n = k = 13, L = 0` with strict
contraction `geomPairFactorC c 13 13 0 3 1 ≤ whiteRho < 1` for `c = 5` and `c = -1`, contrasting
`c = 3` degeneracy (`symRep = 0` at `ξ = 3^12`), and preserving the `3x + 5` trap cycle. -/
theorem white_contraction_five_trap_and_c3_witness :
    (geomPairFactorC 5 13 13 0 3 ((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) ≤ whiteRho ∧
      geomPairFactorC (-1) 13 13 0 3 ((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) ≤ whiteRho) ∧
    (whiteRho < 1 ∧ whiteBeta < 1) ∧
    (symRep (3 ^ 13) (projMod3Pow 13 13 le_rfl
      (((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) * (3 : ZMod (3 ^ 13)))) = 0) ∧
    (syrOddStepC 5 19 = 31 ∧ syrOddStepC 5 31 = 49 ∧ syrOddStepC 5 49 = 19) := by
  have hwhite_gen : ∀ c : ℤ, c % 3 ≠ 0 →
      (3 : ℤ) ^ (13 - 12) ≤
        |symRep (3 ^ 13)
          (projMod3Pow 13 13 le_rfl
            (((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) * (c : ZMod (3 ^ 13)) *
              (halfMod3Pow 13) ^ (0 + 2)))| := by
    intro c hc
    have : NeZero (3 ^ 13) := ⟨pow_ne_zero 13 (by decide)⟩
    have hval_ne :
        symRep (3 ^ 13)
          (projMod3Pow 13 13 le_rfl
            (((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) * (c : ZMod (3 ^ 13)) *
              (halfMod3Pow 13) ^ (0 + 2))) ≠ 0 := by
      intro h0
      have hcast := symRep_zmod (3 ^ 13)
        (projMod3Pow 13 13 le_rfl
          (((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) * (c : ZMod (3 ^ 13)) * (halfMod3Pow 13) ^ 2))
      rw [h0, Int.cast_zero] at hcast
      have hprod0 : ((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) * (c : ZMod (3 ^ 13)) * (halfMod3Pow 13) ^ 2 = 0 := by
        simpa [projMod3Pow] using hcast.symm
      have h4 : (4 : ZMod (3 ^ 13)) * (halfMod3Pow 13) ^ 2 = 1 := by
        calc (4 : ZMod (3 ^ 13)) * (halfMod3Pow 13) ^ 2
            = ((2 : ZMod (3 ^ 13)) * halfMod3Pow 13) ^ 2 := by ring
          _ = 1 := by rw [two_mul_halfMod3Pow, one_pow]
      have hmul : ((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) * (c : ZMod (3 ^ 13)) = 0 := by
        calc ((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) * (c : ZMod (3 ^ 13))
            = (((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) * (c : ZMod (3 ^ 13)) * (halfMod3Pow 13) ^ 2) * 4 := by
                rw [mul_assoc, mul_comm ((halfMod3Pow 13) ^ 2) 4, h4, mul_one]
          _ = 0 := by rw [hprod0, zero_mul]
      have hdvd : ((3 ^ 13 : ℕ) : ℤ) ∣ (3 ^ 12 : ℤ) * c := by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((3 ^ 12 : ℤ) * c) (3 ^ 13)).mp
          (by simpa [Int.cast_mul, Int.cast_pow] using hmul)
        exact this
      obtain ⟨q, hq⟩ := hdvd
      have h3c : (3 : ℤ) ∣ c := ⟨q, by
        have : (3 ^ 12 : ℤ) * c = (3 ^ 12 : ℤ) * (3 * q) := by
          calc (3 ^ 12 : ℤ) * c = ((3 ^ 13 : ℕ) : ℤ) * q := hq
            _ = (3 ^ 12 : ℤ) * (3 * q) := by push_cast; ring
        linarith⟩
      exact hc (Int.emod_eq_zero_of_dvd h3c)
    have hdiv3 : (3 ^ 12 : ℤ) ∣
        symRep (3 ^ 13)
          (projMod3Pow 13 13 le_rfl
            (((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) * (c : ZMod (3 ^ 13)) * (halfMod3Pow 13) ^ 2)) := by
      let z := ((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) * (c : ZMod (3 ^ 13)) * (halfMod3Pow 13) ^ 2
      have h1 : (3 ^ 12 : ℕ) ∣ z.val := by
        have hproj : projMod3Pow 13 12 (by decide) z = 0 := by
          have h0 : projMod3Pow 13 12 (by decide) ((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) = 0 := by
            rw [map_natCast, ZMod.natCast_self]
          calc projMod3Pow 13 12 (by decide) z
              = projMod3Pow 13 12 (by decide) ((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) *
                  projMod3Pow 13 12 (by decide) (c : ZMod (3 ^ 13)) *
                  projMod3Pow 13 12 (by decide) ((halfMod3Pow 13) ^ 2) := by
                  dsimp [z]; rw [map_mul, map_mul]
            _ = 0 := by rw [h0, zero_mul, zero_mul]
        have hval_p : projMod3Pow 13 12 (by decide) z = (z.val : ZMod (3 ^ 12)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val z]
          exact map_natCast _ _
        rw [hval_p] at hproj
        exact (ZMod.natCast_eq_zero_iff z.val (3 ^ 12)).mp hproj
      have h1i : (3 ^ 12 : ℤ) ∣ (z.val : ℤ) := by exact_mod_cast h1
      change (3 ^ 12 : ℤ) ∣ symRep (3 ^ 13) (projMod3Pow 13 13 le_rfl z)
      rw [show projMod3Pow 13 13 le_rfl z = z by simp [projMod3Pow]]
      unfold symRep; split_ifs
      · exact h1i
      · exact dvd_sub h1i ⟨3, by norm_num⟩
    have hge12 : (3 ^ 12 : ℤ) ≤
        |symRep (3 ^ 13)
          (projMod3Pow 13 13 le_rfl
            (((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) * (c : ZMod (3 ^ 13)) * (halfMod3Pow 13) ^ 2))| :=
      Int.le_of_dvd (abs_pos.mpr hval_ne) (by rwa [dvd_abs])
    norm_num at hge12 ⊢
    linarith
  exact ⟨⟨geomPairFactorC_white_three_le 5 (by decide) le_rfl _ (hwhite_gen 5 (by decide)),
      geomPairFactorC_white_three_le (-1) (by decide) le_rfl _ (hwhite_gen (-1) (by decide))⟩,
    ⟨whiteRho_pos_lt_one.2, whiteBeta_pos_lt_one.2⟩,
    triangle_geometry_five_trap_and_c3_witness.2.2.1,
    syracuse_cylinders_five_trap_and_c3_witness.2.1⟩

/-- **PT `#286` (`odd_c_section7_white_contraction_core`):**
Bundles the odd-`c` (`c % 3 ≠ 0`) white-step `d = 3` contraction, renewal supermartingale
reduction to `whiteBeta ^ R + ℙ(whiteCountC < R)`, `AllLevelTwistedFourierDecayC →
AllLevelFourierDecayC` specialisation, `c = 1` equivalence, and `c = 5 / -1 / 3` witnesses. -/
theorem odd_c_section7_white_contraction_core :
    (∀ (c : ℤ) {n k L : ℕ}, 13 ≤ k → ∀ (hk : k ≤ n) (ξ : ZMod (3 ^ n)),
      (3 : ℤ) ^ (k - 12) ≤
        |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ (L + 2)))| →
      geomPairFactorC c n k L 3 ξ ≤ whiteRho) ∧
    (∀ (c : ℤ) (n t L m rem R : ℕ), t + 2 * m ≤ n → ∀ ξ : ZMod (3 ^ n),
      ‖syracIterShiftCharC c n t L (2 * m + rem) ξ‖ ≤
        whiteBeta ^ R +
          geomPairTupleExpect m (fun ds => if whiteCountC c n t L ξ ds < R then 1 else 0)) ∧
    (∀ (c : ℤ), c % 3 ≠ 0 → (AllLevelFourierDecayC c ↔ AllLevelFourierDecayC 1)) ∧
    (∀ (c : ℤ), AllLevelTwistedFourierDecayC c → AllLevelFourierDecayC c) ∧
    (geomPairFactorC 5 13 13 0 3 ((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) ≤ whiteRho ∧
      geomPairFactorC (-1) 13 13 0 3 ((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) ≤ whiteRho) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun c _ _ _ hk13 hk ξ hw => geomPairFactorC_white_three_le c hk13 hk ξ hw,
   norm_syracIterCharC_shift_le_pair_expect,
   allLevelFourierDecayC_iff,
   allLevelTwistedFourierDecayC_imp_fourierDecayC,
   white_contraction_five_trap_and_c3_witness.1,
   ⟨false, rfl⟩⟩

end

end PostTaoBridge.OddCSection7WhiteContractionCore

/- APAF Bioinformatics | OddCSection7WhiteContractionCore.lean | Approved | 2026-12-26 -/
