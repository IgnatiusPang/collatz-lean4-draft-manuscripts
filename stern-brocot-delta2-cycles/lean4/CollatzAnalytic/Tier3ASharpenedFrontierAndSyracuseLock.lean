/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.Tier3AFrontierProblem
import CollatzAnalytic.TwoLogPadeBeukersSharp
import CollatzAnalytic.LocalizedChristoffelDefectFiniteness
import CollatzAnalytic.DiscrepancyRepetitionPinchAndMultiDefectCycles
import CollatzAnalytic.StripEntropySpreadThreshold

/-!
# Campaign 15 Pillar AB (Part 1): Sharpened Tier-3A Cycle Witness & Forward Syracuse `(R_m, A_m)` Lock

Merges `CollatzAnalytic.Tier3AFrontierProblem` with the Campaign 15 Pillar A cycle-pruning stack
(`TwoLogPadeBeukersSharp`, `LocalizedChristoffelDefectFiniteness`,
`DiscrepancyRepetitionPinchAndMultiDefectCycles`, and `StripEntropySpreadThreshold`) and the
canonical forward Syracuse `ZMod (3 ^ m)` operator `forwardSyrZMod`:

1. **`forward_syracuse_foil_separation_f1_f2`:**
   Proves `m`-step memory erasure `forwardSyrZMod N ks u = forwardSyrZMod N ks 0` (`N ≤ ks.length`),
   certifies Foil `F1` (`3x - 1` at `x₀ = 17`, `ks = [1, 1, 1, 2, 1, 1, 4]`) locking onto the top
   residue `2170 = 3^7 - 17`, and proves that any primitive Foil `F2` (`3x + 5`) solution with
   `¬ (5 ∣ x₀)` and `5 * x₀ < 3^m` satisfies `3^m ≤ 5 * (forwardSyrZMod m ks 0).val`.
2. **`nontrivial_cycle_reduces_to_sharpened_frontier_witness`:**
   Reduces every non-trivial positive periodic shortcut cycle `(S, x₀)` unconditionally to a
   `SharpenedFrontierCycleWitness` carrying `κ = 13` (`O(S^14)`), `17/27` slope, maximal subword
   complexity, `k = o(√S)` multi-defect finiteness, and the `S ≥ 350` / `S ≥ 520` forward Syracuse
   small-residue locks (`x_min < 3^m` and `x_max < 3^m`), paired with universal global `3^(15/14)`
   and non-convergent `3√3` spread thresholds.
3. **`sharpened_syracuse_small_residue_exclusion_iff_tier3a`:**
   Establishes `(¬ Nonempty SharpenedFrontierCycleWitness) ↔ Tier3A_NoNontrivialPositiveCycles` and
   proves that `OpenFrontier_EffectiveSyracuseSmallResidueThreshold` yields an explicit finite global
   ceiling `X_max` on all positive Collatz cycles.
-/

namespace CollatzAnalytic.Tier3ASharpenedFrontierAndSyracuseLock

open scoped BigOperators
open Real
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.DiophantineCycleBounds
open CollatzAnalytic.AdjacentSwapEffectiveFiniteness
open CollatzAnalytic.Tier3AFrontierProblem
open CollatzAnalytic.DiscrepancyRepetitionPinch
open CollatzAnalytic.StripEntropySpreadThreshold

/-! ## 1. Computable Odd Syracuse Step, Halving Tuples, & Forward `ZMod (3^N)` Operator -/

/-- Computable `2`-adic valuation `v₂(n)` (`0` at `n = 0` or odd `n`). -/
def syrLockV2 (n : ℕ) : ℕ :=
  if h : n = 0 ∨ n % 2 = 1 then 0 else 1 + syrLockV2 (n / 2)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero (fun h0 => h (Or.inl h0))) (by decide)

private lemma syrLock_v2_odd {n : ℕ} (h : n % 2 = 1) : syrLockV2 n = 0 := by
  rw [syrLockV2]; simp [h]

private lemma syrLock_v2_two_mul {n : ℕ} (hn : 0 < n) :
    syrLockV2 (2 * n) = 1 + syrLockV2 n := by
  rw [syrLockV2]
  have hne : ¬ (2 * n = 0 ∨ (2 * n) % 2 = 1) := by omega
  simp only [hne, ↓reduceDIte, Nat.mul_div_right _ (by decide : 0 < 2)]

private lemma syrLock_two_pow_v2_dvd {n : ℕ} (hn : 0 < n) : 2 ^ syrLockV2 n ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hodd : n % 2 = 1
    · rw [syrLock_v2_odd hodd]; simp
    · have h2 : 2 ∣ n := by omega
      rcases h2 with ⟨m, rfl⟩
      have hm_pos : 0 < m := by omega
      rw [syrLock_v2_two_mul hm_pos, pow_add, pow_one]
      exact Nat.mul_dvd_mul_left 2 (ih m (by omega) hm_pos)

private lemma syrLock_div_two_pow_v2_odd {n : ℕ} (hn : 0 < n) :
    (n / 2 ^ syrLockV2 n) % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hodd : n % 2 = 1
    · rw [syrLock_v2_odd hodd]; simpa using hodd
    · have h2 : 2 ∣ n := by omega
      rcases h2 with ⟨m, rfl⟩
      have hm_pos : 0 < m := by omega
      rw [syrLock_v2_two_mul hm_pos, pow_add, pow_one, Nat.mul_div_mul_left _ _ (by decide)]
      exact ih m (by omega) hm_pos

private lemma syrLock_v2_three_mul_add_one_pos {x : ℕ} (hodd : x % 2 = 1) :
    1 ≤ syrLockV2 (3 * x + 1) := by
  have h2 : 2 ∣ 3 * x + 1 := by omega
  rcases h2 with ⟨m, hm⟩
  rw [hm, syrLock_v2_two_mul (by omega)]
  omega

/-- Computable odd Syracuse map `x ↦ (3 * x + 1) / 2 ^ v₂(3 * x + 1)`. -/
def syrLockOddStep (x : ℕ) : ℕ :=
  if x = 0 then 0 else (3 * x + 1) / 2 ^ syrLockV2 (3 * x + 1)

private lemma syrLock_oddStep_pos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ syrLockOddStep x := by
  unfold syrLockOddStep
  simp only [show x ≠ 0 by omega, ↓reduceIte]
  have hd : 2 ^ syrLockV2 (3 * x + 1) ∣ 3 * x + 1 := syrLock_two_pow_v2_dvd (by omega)
  exact Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by positivity)

private lemma syrLock_oddStep_odd {x : ℕ} (hx : 1 ≤ x) : syrLockOddStep x % 2 = 1 := by
  unfold syrLockOddStep
  simp only [show x ≠ 0 by omega, ↓reduceIte]
  exact syrLock_div_two_pow_v2_odd (by omega)

private lemma syrLock_two_pow_v2_mul_oddStep {x : ℕ} (hx : 1 ≤ x) :
    2 ^ syrLockV2 (3 * x + 1) * syrLockOddStep x = 3 * x + 1 := by
  unfold syrLockOddStep
  simp only [show x ≠ 0 by omega, ↓reduceIte]
  exact Nat.mul_div_cancel' (syrLock_two_pow_v2_dvd (by omega))

/-- Computable `r`-step Syracuse halving tuple `[b₀, ..., b_{r-1}]`. -/
def syrLockHalvingTuple : ℕ → ℕ → List ℕ
  | 0, _ => []
  | r + 1, x => syrLockV2 (3 * x + 1) :: syrLockHalvingTuple r (syrLockOddStep x)

@[simp] lemma syrLockHalvingTuple_length (r x : ℕ) :
    (syrLockHalvingTuple r x).length = r := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih => simp [syrLockHalvingTuple, ih]

/-- Canonical forward Syracuse operator `R_{s+1} = 2^(-b) * (3 * R_s + 1)` on `ZMod (3 ^ N)`. -/
def forwardSyrZMod (N : ℕ) : List ℕ → ZMod (3 ^ N) → ZMod (3 ^ N)
  | [], r => r
  | b :: rest, r => forwardSyrZMod N rest (((2 : ZMod (3 ^ N)) ^ b)⁻¹ * (3 * r + 1))

private lemma syrLock_two_pow_isUnit (K N : ℕ) : IsUnit ((2 : ZMod (3 ^ N)) ^ K) := by
  have hcop : Nat.Coprime (2 ^ K) (3 ^ N) := Nat.Coprime.pow K N (by decide)
  have heq : ((2 : ZMod (3 ^ N)) ^ K) = ((2 ^ K : ℕ) : ZMod (3 ^ N)) := by push_cast; rfl
  rw [heq]
  exact (ZMod.isUnit_iff_coprime (2 ^ K) (3 ^ N)).mpr hcop

private lemma syrLock_three_pow_eq_zero (N k : ℕ) (hNk : N ≤ k) :
    (3 : ZMod (3 ^ N)) ^ k = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNk
  have h0 : (3 : ZMod (3 ^ N)) ^ N = 0 := by
    have hc : ((3 : ZMod (3 ^ N)) ^ N) = ((3 ^ N : ℕ) : ZMod (3 ^ N)) := by push_cast; rfl
    rw [hc, ZMod.natCast_self]
  rw [pow_add, h0, zero_mul]

private lemma syrLock_forwardSyrZMod_diff (N : ℕ) (ks : List ℕ) (u v : ZMod (3 ^ N)) :
    (2 : ZMod (3 ^ N)) ^ ks.sum * (forwardSyrZMod N ks u - forwardSyrZMod N ks v) =
      (3 : ZMod (3 ^ N)) ^ ks.length * (u - v) := by
  induction ks generalizing u v with
  | nil => simp [forwardSyrZMod]
  | cons b rest ih =>
    simp only [forwardSyrZMod, List.sum_cons, List.length_cons]
    set u' : ZMod (3 ^ N) := ((2 : ZMod (3 ^ N)) ^ b)⁻¹ * (3 * u + 1)
    set v' : ZMod (3 ^ N) := ((2 : ZMod (3 ^ N)) ^ b)⁻¹ * (3 * v + 1)
    have hu : IsUnit ((2 : ZMod (3 ^ N)) ^ b) := syrLock_two_pow_isUnit b N
    have h2diff : (2 : ZMod (3 ^ N)) ^ b * (u' - v') = 3 * (u - v) := by
      dsimp only [u', v']
      rw [mul_sub, ← mul_assoc, ← mul_assoc, ZMod.mul_inv_of_unit _ hu]
      ring
    calc (2 : ZMod (3 ^ N)) ^ (b + rest.sum) * (forwardSyrZMod N rest u' - forwardSyrZMod N rest v')
        = (2 : ZMod (3 ^ N)) ^ b *
            ((2 : ZMod (3 ^ N)) ^ rest.sum * (forwardSyrZMod N rest u' - forwardSyrZMod N rest v')) := by
          rw [pow_add, mul_assoc]
      _ = (2 : ZMod (3 ^ N)) ^ b * ((3 : ZMod (3 ^ N)) ^ rest.length * (u' - v')) := by
          rw [ih u' v']
      _ = (3 : ZMod (3 ^ N)) ^ rest.length * ((2 : ZMod (3 ^ N)) ^ b * (u' - v')) := by ring
      _ = (3 : ZMod (3 ^ N)) ^ rest.length * (3 * (u - v)) := by rw [h2diff]
      _ = (3 : ZMod (3 ^ N)) ^ (rest.length + 1) * (u - v) := by rw [pow_succ]; ring

private lemma syrLock_forwardSyrZMod_memory_erasure (N : ℕ) (ks : List ℕ)
    (hlen : N ≤ ks.length) (u : ZMod (3 ^ N)) :
    forwardSyrZMod N ks u = forwardSyrZMod N ks 0 := by
  have hdiff := syrLock_forwardSyrZMod_diff N ks u 0
  rw [syrLock_three_pow_eq_zero N ks.length hlen, zero_mul] at hdiff
  have hu : IsUnit ((2 : ZMod (3 ^ N)) ^ ks.sum) := syrLock_two_pow_isUnit ks.sum N
  have h0 : forwardSyrZMod N ks u - forwardSyrZMod N ks 0 = 0 := by
    have hinv := congrArg (fun z => ((2 : ZMod (3 ^ N)) ^ ks.sum)⁻¹ * z) hdiff
    rwa [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul, mul_zero] at hinv
  exact sub_eq_zero.mp h0

private lemma syrLock_forwardSyrZMod_orbit (N r x₀ : ℕ) (hx₀ : 1 ≤ x₀) :
    forwardSyrZMod N (syrLockHalvingTuple r x₀) (x₀ : ZMod (3 ^ N)) =
      ((Nat.iterate syrLockOddStep r x₀ : ℕ) : ZMod (3 ^ N)) := by
  induction r generalizing x₀ with
  | zero => rfl
  | succ r ih =>
    rw [syrLockHalvingTuple, forwardSyrZMod, Function.iterate_succ_apply]
    set b := syrLockV2 (3 * x₀ + 1)
    have hstep := syrLock_two_pow_v2_mul_oddStep hx₀
    have hcast : ((2 ^ b * syrLockOddStep x₀ : ℕ) : ZMod (3 ^ N)) =
        ((3 * x₀ + 1 : ℕ) : ZMod (3 ^ N)) := congrArg Nat.cast hstep
    push_cast at hcast
    have hu : IsUnit ((2 : ZMod (3 ^ N)) ^ b) := syrLock_two_pow_isUnit b N
    have hinv : ((2 : ZMod (3 ^ N)) ^ b)⁻¹ * (3 * (x₀ : ZMod (3 ^ N)) + 1) =
        (syrLockOddStep x₀ : ZMod (3 ^ N)) := by
      have hm := congrArg (fun z => ((2 : ZMod (3 ^ N)) ^ b)⁻¹ * z) hcast.symm
      rwa [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul] at hm
    rw [hinv]
    exact ih (syrLockOddStep x₀) (syrLock_oddStep_pos hx₀)

private lemma syrLock_f1_neg_step (N b x y : ℕ) (h : 2 ^ b * y + 1 = 3 * x) :
    ((2 : ZMod (3 ^ N)) ^ b)⁻¹ * (3 * (-(x : ZMod (3 ^ N))) + 1) = -(y : ZMod (3 ^ N)) := by
  have hc : ((2 ^ b * y + 1 : ℕ) : ZMod (3 ^ N)) = ((3 * x : ℕ) : ZMod (3 ^ N)) :=
    congrArg Nat.cast h
  push_cast at hc
  have hlin : (2 : ZMod (3 ^ N)) ^ b * (-(y : ZMod (3 ^ N))) = 3 * (-(x : ZMod (3 ^ N))) + 1 := by
    linear_combination -hc
  have hu := syrLock_two_pow_isUnit b N
  have hm := congrArg (fun z => ((2 : ZMod (3 ^ N)) ^ b)⁻¹ * z) hlin.symm
  rwa [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul] at hm

/-- **Principal Declaration 1 (`forward_syracuse_foil_separation_f1_f2`):**
1. **Memory Erasure (`N ≤ ks.length`):** `forwardSyrZMod N ks u = forwardSyrZMod N ks 0` for all `u`.
2. **Foil `F1` (`3x - 1` cycle at `x₀ = 17`):** Along `ks = [1, 1, 1, 2, 1, 1, 4]` (`m = 7`),
   `(forwardSyrZMod 7 ks 0).val = 2170 = 3^7 - 17` (accumulating at `1⁻` instead of `0⁺`).
3. **Foil `F2` (`3x + 5` primitive cycles):** Whenever `5 * forwardSyrZMod m ks 0 = (x₀ : ZMod (3^m))`
   with `¬ (5 ∣ x₀)` and `5 * x₀ < 3^m`, `3^m ≤ 5 * (forwardSyrZMod m ks 0).val`. -/
theorem forward_syracuse_foil_separation_f1_f2 :
    (∀ (N : ℕ) (ks : List ℕ), N ≤ ks.length →
      ∀ u : ZMod (3 ^ N), forwardSyrZMod N ks u = forwardSyrZMod N ks 0) ∧
    ((forwardSyrZMod 7 [1, 1, 1, 2, 1, 1, 4] 0).val = 2170 ∧ 2170 = 3 ^ 7 - 17) ∧
    (∀ (m x₀ : ℕ) (ks : List ℕ), 1 ≤ m →
      5 * forwardSyrZMod m ks 0 = (x₀ : ZMod (3 ^ m)) →
      ¬ (5 ∣ x₀) → 5 * x₀ < 3 ^ m →
      3 ^ m ≤ 5 * (forwardSyrZMod m ks 0).val) := by
  refine ⟨syrLock_forwardSyrZMod_memory_erasure, ⟨?_, by decide⟩, ?_⟩
  · have her := syrLock_forwardSyrZMod_memory_erasure 7 [1, 1, 1, 2, 1, 1, 4]
      (by decide) (-((17 : ℕ) : ZMod (3 ^ 7)))
    have hcyc17 : forwardSyrZMod 7 [1, 1, 1, 2, 1, 1, 4] (-((17 : ℕ) : ZMod (3 ^ 7))) =
        -((17 : ℕ) : ZMod (3 ^ 7)) := by
      simp only [forwardSyrZMod]
      rw [syrLock_f1_neg_step 7 1 17 25 (by decide), syrLock_f1_neg_step 7 1 25 37 (by decide),
        syrLock_f1_neg_step 7 1 37 55 (by decide), syrLock_f1_neg_step 7 2 55 41 (by decide),
        syrLock_f1_neg_step 7 1 41 61 (by decide), syrLock_f1_neg_step 7 1 61 91 (by decide),
        syrLock_f1_neg_step 7 4 91 17 (by decide)]
    have h2170 : (-((17 : ℕ) : ZMod (3 ^ 7))) = ((2170 : ℕ) : ZMod (3 ^ 7)) := by
      have hc : ((2170 + 17 : ℕ) : ZMod (3 ^ 7)) = ((3 ^ 7 : ℕ) : ZMod (3 ^ 7)) :=
        congrArg Nat.cast (by decide : 2170 + 17 = 3 ^ 7)
      rw [ZMod.natCast_self] at hc; push_cast at hc; linear_combination hc
    have : NeZero (3 ^ 7) := ⟨by decide⟩
    rw [← her, hcyc17, h2170, ZMod.val_natCast, Nat.mod_eq_of_lt (by decide)]
  · intro m x₀ ks _ h5eq hndvd hx_lt
    set R := forwardSyrZMod m ks 0
    by_contra hlt
    have h5R_lt : 5 * R.val < 3 ^ m := Nat.lt_of_not_ge hlt
    have : NeZero (3 ^ m) := ⟨by positivity⟩
    have hval_eq := congrArg ZMod.val h5eq
    have hlhs : (5 * R).val = 5 * R.val := by
      have hcast : ((5 * R.val : ℕ) : ZMod (3 ^ m)) = 5 * R := by push_cast; simp
      rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt h5R_lt]
    have hrhs : (x₀ : ZMod (3 ^ m)).val = x₀ := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hlhs, hrhs] at hval_eq
    exact hndvd ⟨R.val, hval_eq.symm⟩

/-! ## 2. Shortcut-to-Syracuse Cycle Bijection & Small-Residue Ceilings (`S ≥ 350` & `S ≥ 520`) -/

private lemma syrLock_even_pow_shortcut :
    ∀ (k y : ℕ), iterShortcut k (2 ^ k * y) = y ∧ shortcutOnes (parityVec k (2 ^ k * y)) = 0
  | 0, _ => by simp [iterShortcut, parityVec, shortcutOnes]
  | k + 1, y => by
    have h2 : 2 ^ (k + 1) * y = 2 * (2 ^ k * y) := by rw [pow_succ']; ring
    have hev : (2 ^ (k + 1) * y) % 2 = 0 := by rw [h2]; omega
    have hst : shortcutStep (2 ^ (k + 1) * y) = 2 ^ k * y := by
      unfold shortcutStep; simp only [hev, ↓reduceIte]; rw [h2]; omega
    have hb : ((2 ^ (k + 1) * y) % 2 == 1) = false := by simp [hev]
    rcases syrLock_even_pow_shortcut k y with ⟨hi, ho⟩
    refine ⟨?_, ?_⟩
    · rw [iterShortcut, hst, hi]
    · rw [parityVec, hb, hst, shortcutOnes, ho]; simp

private lemma syrLock_one_step_shortcut {x : ℕ} (hx : 1 ≤ x) (hodd : x % 2 = 1) :
    iterShortcut (syrLockV2 (3 * x + 1)) x = syrLockOddStep x ∧
      shortcutOnes (parityVec (syrLockV2 (3 * x + 1)) x) = 1 := by
  set b := syrLockV2 (3 * x + 1)
  have hb1 : 1 ≤ b := syrLock_v2_three_mul_add_one_pos hodd
  have hb_eq : b = (b - 1) + 1 := by omega
  have hmul := syrLock_two_pow_v2_mul_oddStep hx
  have h2mul : 3 * x + 1 = 2 * (2 ^ (b - 1) * syrLockOddStep x) := by
    calc 3 * x + 1 = 2 ^ b * syrLockOddStep x := hmul.symm
      _ = 2 ^ ((b - 1) + 1) * syrLockOddStep x := by rw [← hb_eq]
      _ = 2 * (2 ^ (b - 1) * syrLockOddStep x) := by rw [pow_succ']; ring
  have hst : shortcutStep x = 2 ^ (b - 1) * syrLockOddStep x := by
    unfold shortcutStep
    have hne0 : x % 2 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]; omega
  have hb_true : (x % 2 == 1) = true := by simp [hodd]
  rcases syrLock_even_pow_shortcut (b - 1) (syrLockOddStep x) with ⟨hi, ho⟩
  rw [hb_eq]
  refine ⟨?_, ?_⟩
  · rw [iterShortcut, hst, hi]
  · rw [parityVec, hb_true, hst, shortcutOnes, ho]; simp

private lemma syrLock_multi_step_shortcut :
    ∀ (r x₀ : ℕ), 1 ≤ x₀ → x₀ % 2 = 1 →
      iterShortcut (syrLockHalvingTuple r x₀).sum x₀ = Nat.iterate syrLockOddStep r x₀ ∧
        (Nat.iterate syrLockOddStep r x₀) % 2 = 1 ∧
        1 ≤ Nat.iterate syrLockOddStep r x₀ ∧
        shortcutOnes (parityVec (syrLockHalvingTuple r x₀).sum x₀) = r
  | 0, x₀, hx₀, hodd => by
    simp [syrLockHalvingTuple, iterShortcut, parityVec, shortcutOnes, hx₀, hodd]
  | r + 1, x₀, hx₀, hodd => by
    simp only [syrLockHalvingTuple, List.sum_cons, Function.iterate_succ_apply]
    rcases syrLock_one_step_shortcut hx₀ hodd with ⟨hi1, ho1⟩
    have hx1_pos : 1 ≤ syrLockOddStep x₀ := syrLock_oddStep_pos hx₀
    have hx1_odd : syrLockOddStep x₀ % 2 = 1 := syrLock_oddStep_odd hx₀
    rcases syrLock_multi_step_shortcut r (syrLockOddStep x₀) hx1_pos hx1_odd with
      ⟨hir, hoddr, hposr, hor⟩
    refine ⟨?_, hoddr, hposr, ?_⟩
    · rw [iterShortcut_add, hi1, hir]
    · rw [parityVec_add, shortcutOnes_append, hi1, ho1, hor, add_comm]

private lemma syrLock_ones_pos_of_odd_start {L z : ℕ} (hL : 1 ≤ L) (hodd : z % 2 = 1) :
    1 ≤ shortcutOnes (parityVec L z) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [add_comm 1 d, parityVec, shortcutOnes]
  have hb : (z % 2 == 1) = true := by simp [hodd]
  rw [hb]; simp

private lemma syrLock_periodic_odd_tuple_lock {S x₀ : ℕ}
    (hx : 1 ≤ x₀) (hodd : x₀ % 2 = 1) (hcyc : iterShortcut S x₀ = x₀) :
    let m := shortcutOnes (parityVec S x₀)
    (syrLockHalvingTuple m x₀).sum = S ∧ Nat.iterate syrLockOddStep m x₀ = x₀ := by
  dsimp only
  set m := shortcutOnes (parityVec S x₀)
  rcases syrLock_multi_step_shortcut m x₀ hx hodd with ⟨hiK, hoddK, _, hoK⟩
  set K := (syrLockHalvingTuple m x₀).sum
  have hKS : K = S := by
    rcases lt_trichotomy K S with hlt | heq | hgt
    · exfalso
      have hsplit : S = K + (S - K) := by omega
      have hones : m = shortcutOnes (parityVec K x₀) +
          shortcutOnes (parityVec (S - K) (iterShortcut K x₀)) := by
        conv_lhs => dsimp [m]; rw [hsplit, parityVec_add, shortcutOnes_append]
      have hodd_iK : iterShortcut K x₀ % 2 = 1 := by rwa [hiK]
      have hpos := syrLock_ones_pos_of_odd_start (by omega : 1 ≤ S - K) hodd_iK
      omega
    · exact heq
    · exfalso
      have hsplit : K = S + (K - S) := by omega
      have hones : shortcutOnes (parityVec K x₀) =
          m + shortcutOnes (parityVec (K - S) (iterShortcut S x₀)) := by
        conv_lhs => rw [hsplit, parityVec_add, shortcutOnes_append]
      rw [hoK, hcyc] at hones
      have hpos := syrLock_ones_pos_of_odd_start (by omega : 1 ≤ K - S) hodd
      omega
  exact ⟨hKS, by rw [← hiK, hKS, hcyc]⟩

private lemma syrLock_shortcutOnes_le_length : ∀ w : List Bool, shortcutOnes w ≤ w.length
  | [] => by simp [shortcutOnes]
  | b :: bs => by
    simp only [shortcutOnes, List.length_cons]
    have ih := syrLock_shortcutOnes_le_length bs
    cases b <;> simp <;> omega

private lemma syrLock_drift_add_two_pow_le :
    ∀ w : List Bool,
      shortcutWordDrift w + 2 ^ w.length ≤ 2 ^ (w.length - shortcutOnes w) * 3 ^ shortcutOnes w
  | [] => by simp [shortcutWordDrift, shortcutOnes]
  | false :: bs => by
    have hle := syrLock_shortcutOnes_le_length bs
    have ih := syrLock_drift_add_two_pow_le bs
    simp only [shortcutWordDrift, List.length_cons, shortcutOnes, Bool.false_eq_true, ↓reduceIte,
      zero_add]
    have hsub : bs.length + 1 - shortcutOnes bs = (bs.length - shortcutOnes bs) + 1 := by omega
    rw [hsub, pow_succ', pow_succ']
    linarith
  | true :: bs => by
    have hle := syrLock_shortcutOnes_le_length bs
    have ih := syrLock_drift_add_two_pow_le bs
    simp only [shortcutWordDrift, List.length_cons, shortcutOnes, ↓reduceIte]
    have hsub : bs.length + 1 - (1 + shortcutOnes bs) = bs.length - shortcutOnes bs := by omega
    have h1_le : 1 ≤ 2 ^ (bs.length - shortcutOnes bs) := Nat.one_le_pow _ _ (by decide)
    have h3_le : 3 ^ shortcutOnes bs ≤ 2 ^ (bs.length - shortcutOnes bs) * 3 ^ shortcutOnes bs :=
      Nat.le_mul_of_pos_left _ h1_le
    rw [hsub, pow_succ' 2 bs.length, add_comm 1 (shortcutOnes bs), pow_succ 3 (shortcutOnes bs)]
    nlinarith

private lemma syrLock_lin_le_exp_nine :
    ∀ d : ℕ, 54 * (206 + 15 * (9 + d)) ≤ 51 * 2 ^ (9 + d)
  | 0 => by decide
  | d + 1 => by
    have ih := syrLock_lin_le_exp_nine d
    have hstep : 54 * 15 ≤ 51 * 2 ^ (9 + d) := by
      have h0 : 54 * 15 ≤ 51 * 2 ^ 9 := by decide
      exact le_trans h0 (Nat.mul_le_mul_left 51 (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : 51 * 2 ^ (9 + (d + 1)) = 51 * 2 ^ (9 + d) + 51 * 2 ^ (9 + d) := by
      rw [show 9 + (d + 1) = (9 + d) + 1 by omega, pow_succ']; ring
    linarith

private lemma syrLock_xmin_lt_three_pow_of_ge_350 {S m x_min : ℕ}
    (hS : 350 ≤ S) (hslope : 17 * S < 27 * m) (hpoly : x_min ≤ 5 * 10 ^ 55 * S ^ 15) :
    x_min < 3 ^ m := by
  have h5e55 : 5 * 10 ^ 55 < 2 ^ 187 := by
    have h10 : 10 ^ 54 ≤ 2 ^ 180 :=
      (by norm_num : 10 ^ 54 = (10 ^ 3) ^ 18) ▸
        (Nat.pow_le_pow_left (by decide : 10 ^ 3 ≤ 2 ^ 10) 18).trans_eq (by norm_num)
    calc 5 * 10 ^ 55 = 50 * 10 ^ 54 := by ring
      _ ≤ 50 * 2 ^ 180 := Nat.mul_le_mul_left _ h10
      _ < 2 ^ 7 * 2 ^ 180 :=
          Nat.mul_lt_mul_of_pos_right (by decide : 50 < 2 ^ 7) (Nat.pow_pos (by decide))
      _ = 2 ^ 187 := by norm_num
  by_cases h512 : S < 512
  · have hS15 : S ^ 15 < 2 ^ 135 :=
      (Nat.pow_lt_pow_left h512 (by decide)).trans_eq (by norm_num)
    have hm221 : 221 ≤ m := by omega
    have h2_330 : 2 ^ 330 ≤ 3 ^ m := by
      calc 2 ^ 330 = (2 ^ 3) ^ 110 := by rw [← pow_mul]
        _ ≤ (3 ^ 2) ^ 110 := Nat.pow_le_pow_left (by decide) 110
        _ = 3 ^ 220 := by rw [← pow_mul]
        _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) (le_trans (by decide : 220 ≤ 221) hm221)
    calc x_min ≤ 5 * 10 ^ 55 * S ^ 15 := hpoly
      _ < 2 ^ 187 * 2 ^ 135 :=
          lt_trans (Nat.mul_lt_mul_of_pos_right h5e55 (Nat.pow_pos (by omega)))
            (Nat.mul_lt_mul_of_pos_left hS15 (Nat.pow_pos (by decide)))
      _ ≤ 2 ^ 187 * 2 ^ 143 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by decide))
      _ = 2 ^ 330 := by rw [← pow_add]
      _ ≤ 3 ^ m := h2_330
  · set L := Nat.log 2 S
    have hL9 : 9 ≤ L := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 9 ≤ S)
    have h2L_le : 2 ^ L ≤ S := Nat.pow_log_le_self 2 (by omega)
    have hS_lt : S < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) S
    have hS15 : S ^ 15 < 2 ^ (15 * L + 15) := by
      calc S ^ 15 < (2 ^ (L + 1)) ^ 15 := Nat.pow_lt_pow_left hS_lt (by decide)
        _ = 2 ^ (15 * L + 15) := by rw [← pow_mul]; congr 1; ring
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hL9
    have hlin := syrLock_lin_le_exp_nine d
    rw [← hd] at hlin
    have hlinS : 54 * (206 + 15 * L) ≤ 51 * S :=
      le_trans hlin (Nat.mul_le_mul_left 51 h2L_le)
    have hm_lb : 202 + 15 * L ≤ 3 * (m / 2) ∧ 2 * (m / 2) ≤ m := by omega
    have hpow_le : 2 ^ (3 * (m / 2)) ≤ 3 ^ m := by
      calc 2 ^ (3 * (m / 2)) = (2 ^ 3) ^ (m / 2) := by rw [pow_mul]
        _ ≤ (3 ^ 2) ^ (m / 2) := Nat.pow_le_pow_left (by decide) _
        _ = 3 ^ (2 * (m / 2)) := by rw [← pow_mul]
        _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm_lb.2
    calc x_min ≤ 5 * 10 ^ 55 * S ^ 15 := hpoly
      _ < 2 ^ 187 * 2 ^ (15 * L + 15) :=
          lt_trans (Nat.mul_lt_mul_of_pos_right h5e55 (Nat.pow_pos (by omega)))
            (Nat.mul_lt_mul_of_pos_left hS15 (Nat.pow_pos (by decide)))
      _ = 2 ^ (202 + 15 * L) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (3 * (m / 2)) := Nat.pow_le_pow_right (by decide) hm_lb.1
      _ ≤ 3 ^ m := hpow_le

private lemma syrLock_lin_le_exp_ten :
    ∀ d : ℕ, 27 * (203 + 14 * (10 + d)) ≤ 17 * 2 ^ (10 + d)
  | 0 => by decide
  | d + 1 => by
    have ih := syrLock_lin_le_exp_ten d
    have hstep : 27 * 14 ≤ 17 * 2 ^ (10 + d) := by
      have h0 : 27 * 14 ≤ 17 * 2 ^ 10 := by decide
      exact le_trans h0 (Nat.mul_le_mul_left 17 (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : 17 * 2 ^ (10 + (d + 1)) = 17 * 2 ^ (10 + d) + 17 * 2 ^ (10 + d) := by
      rw [show 10 + (d + 1) = (10 + d) + 1 by omega, pow_succ']; ring
    linarith

private lemma syrLock_c30_pow14_lt_two_pow_of_ge_520 {S m : ℕ}
    (hS : 520 ≤ S) (hslope : 17 * S < 27 * m) :
    30 * 10 ^ 55 * S ^ 14 < 2 ^ m := by
  have h30 : 30 * 10 ^ 55 < 2 ^ 189 := by
    have h10 : 10 ^ 54 ≤ 2 ^ 180 :=
      (by norm_num : 10 ^ 54 = (10 ^ 3) ^ 18) ▸
        (Nat.pow_le_pow_left (by decide : 10 ^ 3 ≤ 2 ^ 10) 18).trans_eq (by norm_num)
    calc 30 * 10 ^ 55 = 300 * 10 ^ 54 := by ring
      _ ≤ 300 * 2 ^ 180 := Nat.mul_le_mul_left _ h10
      _ < 2 ^ 9 * 2 ^ 180 :=
          Nat.mul_lt_mul_of_pos_right (by decide : 300 < 2 ^ 9) (Nat.pow_pos (by decide))
      _ = 2 ^ 189 := by norm_num
  by_cases h724 : S ≤ 724
  · have hsq : S ^ 2 < 2 ^ 19 := (Nat.pow_le_pow_left h724 2).trans_lt (by decide)
    have hS14 : S ^ 14 < 2 ^ 133 := by
      calc S ^ 14 = (S ^ 2) ^ 7 := by ring
        _ < (2 ^ 19) ^ 7 := Nat.pow_lt_pow_left hsq (by decide)
        _ = 2 ^ 133 := by norm_num
    have hm328 : 328 ≤ m := by omega
    calc 30 * 10 ^ 55 * S ^ 14 < 2 ^ 189 * 2 ^ 133 :=
          lt_trans (Nat.mul_lt_mul_of_pos_right h30 (Nat.pow_pos (by omega)))
            (Nat.mul_lt_mul_of_pos_left hS14 (Nat.pow_pos (by decide)))
      _ = 2 ^ (189 + 133) := by rw [← pow_add]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (le_trans (by decide : 189 + 133 ≤ 328) hm328)
  · by_cases h1024 : S < 1024
    · have hS14 : S ^ 14 < 2 ^ 140 :=
        (Nat.pow_lt_pow_left h1024 (by decide)).trans_eq (by norm_num)
      have hm457 : 457 ≤ m := by omega
      calc 30 * 10 ^ 55 * S ^ 14 < 2 ^ 189 * 2 ^ 140 :=
            lt_trans (Nat.mul_lt_mul_of_pos_right h30 (Nat.pow_pos (by omega)))
              (Nat.mul_lt_mul_of_pos_left hS14 (Nat.pow_pos (by decide)))
        _ = 2 ^ (189 + 140) := by rw [← pow_add]
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (le_trans (by decide : 189 + 140 ≤ 457) hm457)
    · set L := Nat.log 2 S
      have hL10 : 10 ≤ L := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 10 ≤ S)
      have h2L_le : 2 ^ L ≤ S := Nat.pow_log_le_self 2 (by omega)
      have hS_lt : S < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) S
      have hS14 : S ^ 14 < 2 ^ (14 * L + 14) := by
        calc S ^ 14 < (2 ^ (L + 1)) ^ 14 := Nat.pow_lt_pow_left hS_lt (by decide)
          _ = 2 ^ (14 * L + 14) := by rw [← pow_mul]; congr 1; ring
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hL10
      have hlin := syrLock_lin_le_exp_ten d
      rw [← hd] at hlin
      have hlinS : 27 * (203 + 14 * L) ≤ 17 * S :=
        le_trans hlin (Nat.mul_le_mul_left 17 h2L_le)
      have hm_lb : 203 + 14 * L ≤ m := by omega
      calc 30 * 10 ^ 55 * S ^ 14 < 2 ^ 189 * 2 ^ (14 * L + 14) :=
            lt_trans (Nat.mul_lt_mul_of_pos_right h30 (Nat.pow_pos (by omega)))
              (Nat.mul_lt_mul_of_pos_left hS14 (Nat.pow_pos (by decide)))
        _ = 2 ^ (203 + 14 * L) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm_lb

private lemma syrLock_ones_parityVec_shift_eq {S x : ℕ} (hS : 1 ≤ S)
    (hcyc : iterShortcut S x = x) (t : ℕ) :
    shortcutOnes (parityVec S (iterShortcut t x)) = shortcutOnes (parityVec S x) := by
  have h1 : ∀ y : ℕ, onesTotal S (fun k => (iterShortcut k y % 2 == 1)) =
      shortcutOnes (parityVec S y) := fun y => by
    have hc : onesTotal S (fun k => (iterShortcut k y % 2 == 1)) =
        onesTotal (parityVec S y).length (wordAt (parityVec S y)) := by
      rw [parityVec_length]; exact onesTotal_congr fun k hk => (wordAt_parityVec S y k hk).symm
    rw [hc, onesTotal_eq_shortcutOnes]
  rw [← h1, ← h1]; unfold onesTotal
  refine Finset.card_bij (fun k _ => (k + t) % S) ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
    refine ⟨Nat.mod_lt _ hS, ?_⟩; dsimp only
    rw [← iterShortcut_periodic_mod hcyc (k + t), add_comm k t, iterShortcut_add]; exact hk.2
  · intro a ha b hb heq; rw [Finset.mem_filter, Finset.mem_range] at ha hb
    have hc : a % S = b % S := Nat.ModEq.add_right_cancel' t heq
    rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at hc
  · intro y hy; rw [Finset.mem_filter, Finset.mem_range] at hy
    have hts : t % S < S := Nat.mod_lt t hS
    have hadd_mod : ((y + S - t % S) % S + t) % S = y := by
      have hc : ((y + S - t % S) % S + t) % S = ((y + S - t % S) + t % S) % S :=
        Nat.ModEq.add (Nat.mod_modEq _ _) (Nat.mod_modEq t S).symm
      rw [hc, show y + S - t % S + t % S = y + S by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy.1]
    refine ⟨(y + S - t % S) % S, ?_, hadd_mod⟩; rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hS, ?_⟩; dsimp only
    rw [← iterShortcut_add, add_comm t _, iterShortcut_periodic_mod hcyc _, hadd_mod]; exact hy.2

private lemma syrLock_all_shifts_lt_three_pow_of_ge_520 {S x_min : ℕ}
    (hS : 520 ≤ S) (hcyc : iterShortcut S x_min = x_min)
    (h3m_lt : 3 ^ shortcutOnes (parityVec S x_min) < 2 ^ S)
    (hslope : 17 * S < 27 * shortcutOnes (parityVec S x_min)) (t : ℕ) :
    iterShortcut t x_min < 3 ^ shortcutOnes (parityVec S x_min) := by
  set m := shortcutOnes (parityVec S x_min); set x_t := iterShortcut t x_min
  have hcyc_t : iterShortcut S x_t = x_t := by
    dsimp [x_t]; rw [← iterShortcut_add, add_comm, iterShortcut_add, hcyc]
  have hm_t : shortcutOnes (parityVec S x_t) = m := syrLock_ones_parityVec_shift_eq (by omega) hcyc t
  have hm_le_S : m ≤ S := parityVec_length S x_min ▸ syrLock_shortcutOnes_le_length (parityVec S x_min)
  have hm_lt_S : m < S := by
    by_contra hge; have heq : m = S := by omega
    have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) S; rw [heq] at h3m_lt; omega
  have hdioph := parityVec_shortcut_diophantine S x_t; rw [hcyc_t, hm_t] at hdioph
  have hD_mul : (2 ^ S - 3 ^ m) * x_t = shortcutWordDrift (parityVec S x_t) := by
    rw [Nat.sub_mul]; omega
  have hdr_lt : shortcutWordDrift (parityVec S x_t) < 2 ^ (S - m) * 3 ^ m := by
    have hle := syrLock_drift_add_two_pow_le (parityVec S x_t)
    rw [parityVec_length, hm_t] at hle; have := Nat.one_le_pow S 2 (by decide); omega
  have hmul_lt : 2 ^ m * ((2 ^ S - 3 ^ m) * x_t) < 2 ^ S * 3 ^ m := by
    rw [hD_mul]
    calc 2 ^ m * shortcutWordDrift (parityVec S x_t)
        < 2 ^ m * (2 ^ (S - m) * 3 ^ m) := Nat.mul_lt_mul_of_pos_left hdr_lt (Nat.pow_pos (by decide))
      _ = 2 ^ (m + (S - m)) * 3 ^ m := by rw [pow_add, mul_assoc]
      _ = 2 ^ S * 3 ^ m := by rw [show m + (S - m) = S by omega]
  have hpade_R : (2 : ℝ) ^ S ≤ 30 * 10 ^ 55 * ((2 ^ S - 3 ^ m : ℕ) : ℝ) * (S : ℝ) ^ 14 :=
    pow2_le_pade_scale m S S ((2 ^ S - 3 ^ m : ℕ) : ℝ) (Nat.cast_nonneg _) (by omega) hm_lt_S h3m_lt
      (by rw [mul_comm])
  have hpade_N : 2 ^ S ≤ (30 * 10 ^ 55 * S ^ 14) * (2 ^ S - 3 ^ m) := by
    have hR : (2 : ℝ) ^ S ≤ (((30 * 10 ^ 55 * S ^ 14) * (2 ^ S - 3 ^ m) : ℕ) : ℝ) := by
      push_cast; linarith [hpade_R]
    exact_mod_cast hR
  have hchain : (2 ^ S - 3 ^ m) * (2 ^ m * x_t) <
      (2 ^ S - 3 ^ m) * ((30 * 10 ^ 55 * S ^ 14) * 3 ^ m) := by
    calc (2 ^ S - 3 ^ m) * (2 ^ m * x_t) = 2 ^ m * ((2 ^ S - 3 ^ m) * x_t) := by ring
      _ < 2 ^ S * 3 ^ m := hmul_lt
      _ ≤ ((30 * 10 ^ 55 * S ^ 14) * (2 ^ S - 3 ^ m)) * 3 ^ m := Nat.mul_le_mul_right _ hpade_N
      _ = (2 ^ S - 3 ^ m) * ((30 * 10 ^ 55 * S ^ 14) * 3 ^ m) := by ring
  have h2m_xt : 2 ^ m * x_t < (30 * 10 ^ 55 * S ^ 14) * 3 ^ m := Nat.lt_of_mul_lt_mul_left hchain
  have hc30_lt := syrLock_c30_pow14_lt_two_pow_of_ge_520 hS hslope
  exact Nat.lt_of_mul_lt_mul_left
    (lt_trans h2m_xt (Nat.mul_lt_mul_of_pos_right hc30_lt (Nat.pow_pos (by decide))))

/-! ## 3. `SharpenedFrontierCycleWitness` & Machine-Checked Tier-3A Reductions -/

/-- Campaign 15 sharpened cycle witness extending `FrontierCycleWitness` with `κ = 13` (`O(S^14)`),
`17/27` slope, maximal cyclic subword complexity, `k = o(√S)` multi-defect finiteness, and the
canonical forward Syracuse `(R_m, A_m)` small-residue locks for `S ≥ 350` and `S ≥ 520`. -/
structure SharpenedFrontierCycleWitness extends FrontierCycleWitness where
  C₁₃ : ℝ
  hC13_pos : 0 < C₁₃
  hkappa13_min : (x_min : ℝ) ≤ (C₁₃ / 3) * (S : ℝ) ^ (14 : ℝ)
  hslope_17_27 : 17 * S < 27 * shortcutOnes (parityVec S x_min)
  hcomplexity_full : ∀ Δ : ℕ, prefixWordDiscrepancy (parityVec S x_min) Δ →
    cyclicFactorComplexity (parityVec S x_min) (7 * Δ + 16 * Nat.log 2 S + 202) = S
  hmulti_defect_bound : ∀ b k : ℕ, 1 ≤ k → b < S →
    ((Finset.range S).filter (fun i =>
      wordAt (parityVec S x_min) i ≠ mechModBit (shortcutOnes (parityVec S x_min)) S b i)).card ≤ k →
    S < 14 * k ^ 2 + 32 * k * Nat.log 2 S + 420 * k
  hsyr_min_lock_350 : 350 ≤ S →
    let m := shortcutOnes (parityVec S x_min)
    x_min < 3 ^ m ∧
      (syrLockHalvingTuple m x_min).sum = S ∧
      (forwardSyrZMod m (syrLockHalvingTuple m x_min) 0).val = x_min
  hsyr_all_odd_lock_520 : 520 ≤ S →
    let m := shortcutOnes (parityVec S x_min)
    x_max < 3 ^ m ∧
      ∀ t < S, Odd (iterShortcut t x_min) →
        (syrLockHalvingTuple m (iterShortcut t x_min)).sum = S ∧
        (forwardSyrZMod m (syrLockHalvingTuple m (iterShortcut t x_min)) 0).val =
          iterShortcut t x_min

/-- Effective period threshold for the forward Syracuse `(R_m, A_m)` small-residue cycle lock:
beyond some `S₀ ≥ 520`, no periodic shortcut orbit can lock every odd cycle state `x_t` to the
canonical small residue `(forwardSyrZMod m (syrLockHalvingTuple m x_t) 0).val = x_t ≤ x_max < 3^m`. -/
def OpenFrontier_EffectiveSyracuseSmallResidueThreshold : Prop :=
  ∃ S₀ : ℕ, 520 ≤ S₀ ∧
    ∀ (m S x_min x_max : ℕ),
      S₀ ≤ S → 1 ≤ m → 3 ≤ x_min → Odd x_min →
      17 * S < 27 * m → 3 ^ m < 2 ^ S → x_max < 3 ^ m →
      3 * x_min < x_max → x_min ≤ 5 * 10 ^ 55 * S ^ 15 →
      iterShortcut S x_min = x_min →
      (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
      (∀ t < S, iterShortcut t x_min ≤ x_max) →
      shortcutOnes (parityVec S x_min) = m →
      (∀ t < S, Odd (iterShortcut t x_min) →
        (syrLockHalvingTuple m (iterShortcut t x_min)).sum = S ∧
        (forwardSyrZMod m (syrLockHalvingTuple m (iterShortcut t x_min)) 0).val =
          iterShortcut t x_min) →
      False

/-- **Principal Declaration 2 (`nontrivial_cycle_reduces_to_sharpened_frontier_witness`):**
1. Every non-trivial positive periodic shortcut cycle `(S, x₀)` reduces unconditionally to a
   `SharpenedFrontierCycleWitness` `W` (`W.S ≤ S`) containing `x₀`.
2. Every `SharpenedFrontierCycleWitness` obeys the universal asymptotic global spread floor
   `ρ * W.x_min < W.x_max` for all `ρ < 3 ^ (15 / 14)` and non-convergent spread floor
   `ρ * W.x_min < W.x_max` for all `ρ < 3 * √3` (`5 * W.x_min < 2 * W.S ^ 2`). -/
theorem nontrivial_cycle_reduces_to_sharpened_frontier_witness :
    (∀ (S x₀ : ℕ), 1 ≤ S → 1 ≤ x₀ → iterShortcut S x₀ = x₀ → ¬(x₀ = 1 ∨ x₀ = 2) →
      ∃ W : SharpenedFrontierCycleWitness, W.S ≤ S ∧ ∃ t < W.S, iterShortcut t W.x_min = x₀) ∧
    (∀ ρ : ℝ, ρ < (3 : ℝ) ^ (15 / 14 : ℝ) →
      ∃ S₀ : ℕ, ∀ W : SharpenedFrontierCycleWitness,
        S₀ ≤ W.S → ρ * (W.x_min : ℝ) < (W.x_max : ℝ)) ∧
    (∀ ρ : ℝ, ρ < 3 * Real.sqrt 3 →
      ∃ S₀ : ℕ, ∀ W : SharpenedFrontierCycleWitness,
        S₀ ≤ W.S → 5 * W.x_min < 2 * W.S ^ 2 → ρ * (W.x_min : ℝ) < (W.x_max : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S x₀ hS hx hcyc hnontriv
    obtain ⟨W₀, hWS_le, hreach⟩ :=
      nontrivial_cycle_reduces_to_frontier_witness S x₀ hS hx hcyc hnontriv
    have hx_ge1 : 1 ≤ W₀.x_min := le_trans (by decide : 1 ≤ 3) W₀.hx_ge3
    obtain ⟨C₁₃, hC13_pos, hk13⟩ := CollatzAnalytic.shortcut_cycle_kappa13_and_parametric_min_cap.2
    have hkappa13 := hk13 W₀.S W₀.x_min W₀.hS hx_ge1 W₀.hcyc W₀.hmin
    set w := parityVec W₀.S W₀.x_min
    have hw_len : w.length = W₀.S := parityVec_length W₀.S W₀.x_min
    have hones_eq : onesTotal W₀.S (fun k => (iterShortcut k W₀.x_min % 2 == 1)) = shortcutOnes w := by
      have hc : onesTotal W₀.S (fun k => (iterShortcut k W₀.x_min % 2 == 1)) =
          onesTotal w.length (wordAt w) := by
        rw [hw_len]
        exact onesTotal_congr fun k hk => (wordAt_parityVec W₀.S W₀.x_min k hk).symm
      rw [hc, onesTotal_eq_shortcutOnes]
    have h3m_lt : 3 ^ shortcutOnes w < 2 ^ W₀.S := by rw [← hones_eq]; exact W₀.h3m_lt_2S
    have hslope : 17 * W₀.S < 27 * shortcutOnes w := by
      by_contra hle
      have hle' : 27 * shortcutOnes w ≤ 17 * w.length := by rw [hw_len]; omega
      have hcol := (no_nontrivial_cycle_of_slope_le_17_27 w (by rw [hw_len]; exact W₀.hS) hle').1
        (fun k => iterShortcut k W₀.x_min)
        (fun k => iterShortcut_pos hx_ge1 k)
        (fun k => by rw [hw_len]; exact iterShortcut_periodic_add W₀.hcyc k)
        (fun k => by
          rw [hw_len, wordAt_parityVec W₀.S W₀.x_min (k % W₀.S) (Nat.mod_lt k W₀.hS),
            ← iterShortcut_periodic_mod W₀.hcyc k, iterShortcut_succ_right]
          exact isCollatzStep_shortcutStep _) 0
      simp only [iterShortcut] at hcol
      have := W₀.hx_ge3
      omega
    have hcomp : ∀ Δ : ℕ, prefixWordDiscrepancy w Δ →
        cyclicFactorComplexity w (7 * Δ + 16 * Nat.log 2 W₀.S + 202) = W₀.S := fun Δ hdisc =>
      (sublinear_complexity_bounded_discrepancy_cycle_exclusion W₀.S W₀.x_min Δ
        W₀.hS W₀.hx_ge3 W₀.hcyc W₀.hprim W₀.hmin hdisc).1 _ (by omega)
    have hmdef : ∀ b k : ℕ, 1 ≤ k → b < W₀.S →
        ((Finset.range W₀.S).filter (fun i => wordAt w i ≠ mechModBit (shortcutOnes w) W₀.S b i)).card ≤ k →
        W₀.S < 14 * k ^ 2 + 32 * k * Nat.log 2 W₀.S + 420 * k :=
      fun b k hk1 hb hcard =>
        multi_defect_christoffel_sturmian_repeat_finiteness.2 W₀.S W₀.x_min b k
          W₀.hS W₀.hx_ge3 hk1 hb W₀.hcyc W₀.hprim W₀.hmin hcard
    have hsyr350 : 350 ≤ W₀.S →
        let m := shortcutOnes w
        W₀.x_min < 3 ^ m ∧ (syrLockHalvingTuple m W₀.x_min).sum = W₀.S ∧
          (forwardSyrZMod m (syrLockHalvingTuple m W₀.x_min) 0).val = W₀.x_min := by
      intro h350 m
      have hlt_min : W₀.x_min < 3 ^ m :=
        syrLock_xmin_lt_three_pow_of_ge_350 h350 hslope W₀.hpoly_min
      have hx_mod1 : W₀.x_min % 2 = 1 := Nat.odd_iff.mp W₀.hx_odd
      obtain ⟨hsum, hiter⟩ := syrLock_periodic_odd_tuple_lock hx_ge1 hx_mod1 W₀.hcyc
      have herase := syrLock_forwardSyrZMod_memory_erasure m (syrLockHalvingTuple m W₀.x_min)
        (by rw [syrLockHalvingTuple_length]) (W₀.x_min : ZMod (3 ^ m))
      have horb := syrLock_forwardSyrZMod_orbit m m W₀.x_min hx_ge1
      rw [hiter] at horb
      have : NeZero (3 ^ m) := ⟨by positivity⟩
      exact ⟨hlt_min, hsum, by rw [← herase, horb, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_min]⟩
    have hsyr520 : 520 ≤ W₀.S →
        let m := shortcutOnes w
        W₀.x_max < 3 ^ m ∧
          ∀ t < W₀.S, Odd (iterShortcut t W₀.x_min) →
            (syrLockHalvingTuple m (iterShortcut t W₀.x_min)).sum = W₀.S ∧
            (forwardSyrZMod m (syrLockHalvingTuple m (iterShortcut t W₀.x_min)) 0).val =
              iterShortcut t W₀.x_min := by
      intro h520 m
      obtain ⟨u₀, _, hu0_eq⟩ := W₀.hmax_att
      have hxmax_lt : W₀.x_max < 3 ^ m := by
        rw [← hu0_eq]
        exact syrLock_all_shifts_lt_three_pow_of_ge_520 h520 W₀.hcyc h3m_lt hslope u₀
      refine ⟨hxmax_lt, fun t _ hodd_t => ?_⟩
      set x_t := iterShortcut t W₀.x_min
      have hx_t_pos : 1 ≤ x_t := iterShortcut_pos hx_ge1 t
      have hx_t_mod1 : x_t % 2 = 1 := Nat.odd_iff.mp hodd_t
      have hcyc_t : iterShortcut W₀.S x_t = x_t := by
        dsimp [x_t]; rw [← iterShortcut_add, add_comm, iterShortcut_add, W₀.hcyc]
      have hm_t : shortcutOnes (parityVec W₀.S x_t) = m :=
        syrLock_ones_parityVec_shift_eq W₀.hS W₀.hcyc t
      obtain ⟨hsum_t, hiter_t⟩ := syrLock_periodic_odd_tuple_lock hx_t_pos hx_t_mod1 hcyc_t
      rw [hm_t] at hsum_t hiter_t
      have herase := syrLock_forwardSyrZMod_memory_erasure m (syrLockHalvingTuple m x_t)
        (by rw [syrLockHalvingTuple_length]) (x_t : ZMod (3 ^ m))
      have horb := syrLock_forwardSyrZMod_orbit m m x_t hx_t_pos
      rw [hiter_t] at horb
      have hxt_lt : x_t < 3 ^ m := lt_of_le_of_lt (W₀.hmax_le t) hxmax_lt
      have : NeZero (3 ^ m) := ⟨by positivity⟩
      exact ⟨hsum_t, by rw [← herase, horb, ZMod.val_natCast, Nat.mod_eq_of_lt hxt_lt]⟩
    exact ⟨{
      toFrontierCycleWitness := W₀, C₁₃ := C₁₃, hC13_pos := hC13_pos, hkappa13_min := hkappa13,
      hslope_17_27 := hslope, hcomplexity_full := hcomp, hmulti_defect_bound := hmdef,
      hsyr_min_lock_350 := hsyr350, hsyr_all_odd_lock_520 := hsyr520
    }, hWS_le, hreach⟩
  · intro ρ hρ; obtain ⟨S₀, hS0⟩ := global_spread_beyond_three_effective_threshold.2.1 ρ hρ
    exact ⟨S₀, fun W hge => by
      by_contra hle; exact hS0 W.S W.x_min W.x_max hge W.hS W.hx_ge3 W.hcyc W.hprim W.hmin
        (fun t _ => W.hmax_le t) (le_of_not_gt hle)⟩
  · intro ρ hρ; obtain ⟨S₀, hS0⟩ := global_spread_beyond_three_effective_threshold.2.2 ρ hρ
    exact ⟨S₀, fun W hge hsubq => by
      by_contra hle; exact hS0 W.S W.x_min W.x_max hge W.hS W.hx_ge3 W.hcyc W.hprim W.hmin
        (fun t _ => W.hmax_le t) hsubq (le_of_not_gt hle)⟩

private lemma syrLock_iterShortcut_le_two_pow_mul (t x : ℕ) : iterShortcut t x ≤ 2 ^ t * x := by
  induction t generalizing x with
  | zero => simp [iterShortcut]
  | succ t ih =>
    rw [iterShortcut]
    have hst : shortcutStep x ≤ 2 * x := by unfold shortcutStep; split_ifs <;> omega
    exact (ih (shortcutStep x)).trans ((Nat.mul_le_mul_left _ hst).trans_eq (by rw [pow_succ']; ring))

/-- **Principal Declaration 3 (`sharpened_syracuse_small_residue_exclusion_iff_tier3a`):**
1. Non-existence of a `SharpenedFrontierCycleWitness` is logically equivalent (`↔`) to
   `Tier3A_NoNontrivialPositiveCycles`.
2. Any effective period threshold `OpenFrontier_EffectiveSyracuseSmallResidueThreshold` yields an
   explicit global ceiling `X_max = max 2 (2 ^ S₀ * (5 * 10 ^ 55 * S₀ ^ 15))` on all positive
   periodic Collatz shortcut cycles. -/
theorem sharpened_syracuse_small_residue_exclusion_iff_tier3a :
    ((¬ Nonempty SharpenedFrontierCycleWitness) ↔ Tier3A_NoNontrivialPositiveCycles) ∧
    (OpenFrontier_EffectiveSyracuseSmallResidueThreshold →
      ∃ X_max : ℕ, ∀ (S x₀ : ℕ), 1 ≤ S → 1 ≤ x₀ → iterShortcut S x₀ = x₀ → x₀ ≤ X_max) := by
  refine ⟨⟨fun hempty S x₀ hS hx hcyc => ?_, ?_⟩, ?_⟩
  · by_contra hnontriv
    obtain ⟨W, _, _⟩ := nontrivial_cycle_reduces_to_sharpened_frontier_witness.1 S x₀ hS hx hcyc hnontriv
    exact hempty ⟨W⟩
  · rintro hT3A ⟨W⟩; have hx3 := W.hx_ge3; have := hT3A W.S W.x_min W.hS (by omega) W.hcyc; omega
  · rintro ⟨S₀, hS0_520, hthresh⟩
    refine ⟨max 2 (2 ^ S₀ * (5 * 10 ^ 55 * S₀ ^ 15)), fun S x₀ hS hx hcyc => ?_⟩
    by_cases htriv : x₀ = 1 ∨ x₀ = 2
    · rcases htriv with rfl | rfl <;> omega
    · obtain ⟨W, _, t, ht_lt, ht_eq⟩ :=
        nontrivial_cycle_reduces_to_sharpened_frontier_witness.1 S x₀ hS hx hcyc htriv
      have hWS_lt : W.S < S₀ := by
        by_contra hge; have hS0_le : S₀ ≤ W.S := Nat.le_of_not_lt hge
        set m := shortcutOnes (parityVec W.S W.x_min)
        have hones_eq : onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1)) = m := by
          have hc : onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1)) =
              onesTotal (parityVec W.S W.x_min).length (wordAt (parityVec W.S W.x_min)) := by
            rw [parityVec_length]; exact onesTotal_congr fun k hk => (wordAt_parityVec W.S W.x_min k hk).symm
          rw [hc, onesTotal_eq_shortcutOnes]
        obtain ⟨hxmax_lt, hall_lock⟩ := W.hsyr_all_odd_lock_520 (le_trans hS0_520 hS0_le)
        exact hthresh m W.S W.x_min W.x_max hS0_le (by rw [← hones_eq]; exact W.hm_pos)
          W.hx_ge3 W.hx_odd W.hslope_17_27 (by rw [← hones_eq]; exact W.h3m_lt_2S)
          hxmax_lt W.hspread_gt3 W.hpoly_min W.hcyc W.hmin (fun u _ => W.hmax_le u) rfl hall_lock
      have hpow2 : 2 ^ t ≤ 2 ^ S₀ := Nat.pow_le_pow_right (by decide) (by omega)
      have hpoly_S0 : W.x_min ≤ 5 * 10 ^ 55 * S₀ ^ 15 :=
        le_trans W.hpoly_min (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWS_lt.le 15))
      exact le_trans (ht_eq.symm ▸ (syrLock_iterShortcut_le_two_pow_mul t W.x_min).trans
        (Nat.mul_le_mul hpow2 hpoly_S0)) (le_max_right _ _)

end CollatzAnalytic.Tier3ASharpenedFrontierAndSyracuseLock

/- APAF Bioinformatics | Tier3ASharpenedFrontierAndSyracuseLock.lean | Approved | 2026-12-07 -/
