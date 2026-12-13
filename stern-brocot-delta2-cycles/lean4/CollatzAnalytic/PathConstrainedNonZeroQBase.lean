/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LadderLockSupermartingaleAndZ3DualityCore

/-!
# Path-Constrained `q = 0` Prefix Cap & `q ≠ 0` Telescoping Base (`Track 40A` Part 1)

Modular foundation for Track 40A (`DE-0108`-safe path-constrained Bridge 1 closure):

1. **`isZeroQStubborn`, `q0_stubborn_invariant_along_ladder`, & `q0_stubborn_prefix_unconditional_log3_cap`:**
   Proves `q = 0` invariance along stubborn ladders and caps every path's `q = 0` interior gain
   unconditionally by `Nat.log 3 (circDist L ξ)` (retiring `r_burn` and `DE-0104(1)`).
2. **`pathDeepLadderGainNZ`, `totalDeepLadderWidthNZ`, & `pathA_nonzero_q_path_telescoping`:**
   Separates `q = 0` burn-in segments from `q ≠ 0` stubborn ladders and bounds path-constrained
   deep-ladder gains inside `totalDeepLadderWidthNZ`.
-/

namespace CollatzAnalytic.PathConstrainedNonZeroQBase

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.CycleWordFoundations CollatzAnalytic.ValuationShellCore CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.UniversalNonStubbornAndLyapunovBlockCore CollatzAnalytic.EffectiveCorridorBridge1ClosureCore
open CollatzAnalytic.AsymmetricCorridorDisjointnessAndBurnInCore
open CollatzAnalytic.CorridorEnvelopeDecayAndPureDiophantineCore
open CollatzAnalytic.TopologicalMoatAndThreeAdicEscapeCore
open CollatzAnalytic.LadderLockPathAndZ3DualityBase
open CollatzAnalytic.LadderLockSupermartingaleAndZ3DualityCore

/-! ## 1. Unconditional `q = 0` Ladder Invariance & Prefix Extinction -/

/-- Stubborn `(r, a)` state lying on the `q = 0` pure-`3`-power burn-in line `(3 : ℤ)^(a+1) * s = srem L ξ`. -/
def isZeroQStubborn (L : ℕ) (ξ : ZMod (2 ^ L)) (r a : ℕ) : Prop :=
  IsStubbornState L ξ r a ∧ (3 : ℤ) ^ (a + 1) * srem (L - 3 * r) (proj3Residue L ξ r a) = srem L ξ

/-- **Exact `q = 0` Ladder Invariance (`Track 40A`):**
Along any valid stubborn ladder transition `(r, a) → (r + 1, a + b)` (`b ≤ 3`, `s₀ ≠ 0`),
`isZeroQStubborn` is an exact bidirectional invariant (`q = 0` iff `q' = 0`). -/
theorem q0_stubborn_invariant_along_ladder {L r a b : ℕ} (hrL1 : 3 * (r + 1) ≤ L) (hb : b ≤ 3)
    (ξ : ZMod (2 ^ L)) (hst0 : IsStubbornState L ξ r a)
    (hne : srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0)
    (hst1 : IsStubbornState L ξ (r + 1) (a + b)) :
    isZeroQStubborn L ξ (r + 1) (a + b) ↔ isZeroQStubborn L ξ r a := by
  have hlock := stubborn_next_slice_exact_ladder_lock hrL1 hb ξ hst0 hne
  have hmul : (3 : ℤ) ^ (a + b + 1) * srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + b)) =
      (3 : ℤ) ^ (a + 1) * srem (L - 3 * r) (proj3Residue L ξ r a) := by
    calc (3 : ℤ) ^ (a + b + 1) * srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + b))
        = (3 : ℤ) ^ (a + 1) * ((3 : ℤ) ^ b * srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + b))) := by
            rw [show a + b + 1 = (a + 1) + b by omega, pow_add]; ring
      _ = (3 : ℤ) ^ (a + 1) * srem (L - 3 * r) (proj3Residue L ξ r a) := by rw [hlock.1]
  exact ⟨fun h => ⟨hst0, hmul.symm.trans h.2⟩, fun h => ⟨hst1, hmul.trans h.2⟩⟩

private lemma pnzq_range_sum_diff_eq (a : ℕ → ℕ) :
    ∀ k : ℕ, (∀ j < k, a j ≤ a (j + 1)) →
      ∑ j ∈ Finset.range k, (a (j + 1) - a j) = a k - a 0
  | 0, _ => by simp
  | k + 1, hmono => by
      have ih := pnzq_range_sum_diff_eq a k (fun j hj => hmono j (Nat.lt_succ_of_lt hj))
      have h0 : a 0 ≤ a k := by
        clear ih
        induction k with
        | zero => exact le_rfl
        | succ m hm => exact (hm (fun j hj => hmono j (Nat.lt_succ_of_lt hj))).trans (hmono m (Nat.lt_succ_of_lt (Nat.lt_succ_self m)))
      have hk := hmono k (Nat.lt_succ_self k)
      rw [Finset.sum_range_succ, ih]; omega

/-- **Unconditional `q = 0` Prefix Cap (`Track 40A`, Eliminates `r_burn` & `DE-0104(1)`):**
Along any path `ω : Fin R → Fin 4` (`ξ ≠ 0`, `circDist L ξ < 2^(L / 2)`, `R ≤ L / 6`),
the sum of `a_{j+1} - a_j` over all interior `q = 0` stubborn transitions is bounded
unconditionally by `Nat.log 3 (circDist L ξ)`. -/
theorem q0_stubborn_prefix_unconditional_log3_cap {L R : ℕ} (ξ : ZMod (2 ^ L))
    (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2)) (hR : R ≤ L / 6) (ω : Fin R → Fin 4) :
    let S_q0 := (Finset.range R).filter (fun j =>
      j < R ∧ IsStubbornState L ξ j (pathA 0 ω j) ∧
      j + 1 < R ∧ IsStubbornState L ξ (j + 1) (pathA 0 ω (j + 1)) ∧
      isZeroQStubborn L ξ j (pathA 0 ω j))
    ∑ j ∈ S_q0, (pathA 0 ω (j + 1) - pathA 0 ω j) ≤ Nat.log 3 (circDist L ξ) := by
  intro S_q0
  by_cases hne : S_q0.Nonempty
  · set j₂ := S_q0.max' hne
    have hm := Finset.mem_filter.mp (S_q0.max'_mem hne)
    have hj₂_good := hm.2
    have ha0 : pathA 0 ω 0 = 0 := by cases R <;> rfl
    have hsub : S_q0 ⊆ Finset.range (j₂ + 1) := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (S_q0.le_max' j hj))
    have hsum_le : ∑ j ∈ S_q0, (pathA 0 ω (j + 1) - pathA 0 ω j) ≤ pathA 0 ω (j₂ + 1) := by
      have hdiff := pnzq_range_sum_diff_eq (pathA 0 ω) (j₂ + 1)
        (fun j hj => (pathA_mono_step 0 ω j (by omega)).1)
      have h1 := Finset.sum_le_sum_of_subset (f := fun j => pathA 0 ω (j + 1) - pathA 0 ω j) hsub
      omega
    have hM_ge : L / 2 ≤ L - 3 * j₂ := by omega
    have hs_ne : srem (L - 3 * j₂) (proj3Residue L ξ j₂ (pathA 0 ω j₂)) ≠ 0 :=
      srem_proj3Residue_ne_zero_of_circDist_lt (by omega) ξ hξ
        (lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) hM_ge))
    have hstep := pathA_mono_step 0 ω j₂ hj₂_good.1
    have hlock := stubborn_next_slice_exact_ladder_lock (by omega : 3 * (j₂ + 1) ≤ L)
      (by omega : pathA 0 ω (j₂ + 1) - pathA 0 ω j₂ ≤ 3) ξ hj₂_good.2.1 hs_ne
    have hv_le : pathA 0 ω (j₂ + 1) ≤ pathA 0 ω j₂ +
        padicValNat 3 (srem (L - 3 * j₂) (proj3Residue L ξ j₂ (pathA 0 ω j₂))).natAbs := by
      have hlock_v := hlock.2.2.1
      change pathA 0 ω (j₂ + 1) - pathA 0 ω j₂ ≤
        padicValNat 3 (srem (L - 3 * j₂) (proj3Residue L ξ j₂ (pathA 0 ω j₂))).natAbs at hlock_v
      omega
    obtain ⟨q₀, ⟨hq₀_eq, hq₀_0, _⟩, _⟩ :=
      stubborn_q_duality_and_q0_burnin_cap (by omega : 3 * j₂ ≤ L) ξ hs_ne hj₂_good.2.1.2.1
    have htf := (threeFreePart_spec hs_ne).1
    have hzero_witness : (3 : ℤ) ^ (pathA 0 ω j₂ + 1 +
        padicValNat 3 (srem (L - 3 * j₂) (proj3Residue L ξ j₂ (pathA 0 ω j₂))).natAbs) *
          threeFreePart (srem (L - 3 * j₂) (proj3Residue L ξ j₂ (pathA 0 ω j₂))) = srem L ξ := by
      rw [pow_add, mul_assoc, htf]
      exact hj₂_good.2.2.2.2.2
    have hq₀_eq0 : q₀ = 0 := by
      have h2M_ne : (2 : ℤ) ^ (L - 3 * j₂) ≠ 0 := by positivity
      exact mul_left_cancel₀ h2M_ne (by linarith [hq₀_eq, hzero_witness])
    have h3_le_abs : (3 : ℤ) ^ (pathA 0 ω j₂ + 1 +
        padicValNat 3 (srem (L - 3 * j₂) (proj3Residue L ξ j₂ (pathA 0 ω j₂))).natAbs) ≤ |srem L ξ| :=
      hq₀_0 hq₀_eq0
    have h3_nat : 3 ^ (pathA 0 ω (j₂ + 1) + 1) ≤ circDist L ξ := by
      have hpow : 3 ^ (pathA 0 ω (j₂ + 1) + 1) ≤ 3 ^ (pathA 0 ω j₂ + 1 +
          padicValNat 3 (srem (L - 3 * j₂) (proj3Residue L ξ j₂ (pathA 0 ω j₂))).natAbs) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hcd : |srem L ξ| = (circDist L ξ : ℤ) := by
        rw [Int.abs_eq_natAbs, acorr_srem_natAbs_eq_circDist]
      rw [hcd] at h3_le_abs
      exact hpow.trans (by exact_mod_cast h3_le_abs)
    have hlog := Nat.le_log_of_pow_le (by decide : 1 < 3)
      (le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ (pathA 0 ω (j₂ + 1)))) h3_nat)
    exact hsum_le.trans hlog
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact Nat.zero_le _

/-! ## 2. `DE-0108`-Safe Path-Constrained `q ≠ 0` Telescoping -/

/-- Set of distinct deep `(a_R, u)` ladder keys for `q ≠ 0` stubborn states (`v₃ > W₀`). -/
noncomputable def deepLadderKeysNZ (L : ℕ) (ξ : ZMod (2 ^ L)) (W₀ R : ℕ) : Finset (ℕ × ℤ) :=
  (((Finset.range R).sigma (fun r => Finset.range (3 * r + 1))).filter (fun p =>
      IsStubbornState L ξ p.1 p.2 ∧ ¬ isZeroQStubborn L ξ p.1 p.2 ∧
      W₀ < padicValNat 3 (srem (L - 3 * p.1) (proj3Residue L ξ p.1 p.2)).natAbs)).image
    (fun p => ladderKey L ξ p.1 p.2)

/-- Maximum `v₃` width along a fixed `q ≠ 0` ladder `k = (a_R, u)` over `[0, R)`. -/
noncomputable def ladderMaxWidthNZ (L : ℕ) (ξ : ZMod (2 ^ L)) (R : ℕ) (k : ℕ × ℤ) : ℕ :=
  (((Finset.range R).sigma (fun r => Finset.range (3 * r + 1))).filter (fun p =>
      IsStubbornState L ξ p.1 p.2 ∧ ¬ isZeroQStubborn L ξ p.1 p.2 ∧
      ladderKey L ξ p.1 p.2 = k)).sup
    (fun p => padicValNat 3 (srem (L - 3 * p.1) (proj3Residue L ξ p.1 p.2)).natAbs)

/-- Whole-triangle sum of `q ≠ 0` deep ladders (`v₃ > W₀`) over `[0, R)`. -/
noncomputable def totalDeepLadderWidthNZ (L : ℕ) (ξ : ZMod (2 ^ L)) (W₀ R : ℕ) : ℕ :=
  ∑ k ∈ deepLadderKeysNZ L ξ W₀ R, ladderMaxWidthNZ L ξ R k

/-- Path-constrained `q ≠ 0` deep-ladder gain accumulated along a single path `ω : Fin R → Fin 4`. -/
noncomputable def pathDeepLadderGainNZ (L : ℕ) (ξ : ZMod (2 ^ L)) (W₀ R : ℕ) (ω : Fin R → Fin 4) : ℕ :=
  ∑ j ∈ (Finset.range R).filter (fun j =>
      j < R ∧ IsStubbornState L ξ j (pathA 0 ω j) ∧
      j + 1 < R ∧ IsStubbornState L ξ (j + 1) (pathA 0 ω (j + 1)) ∧
      ¬ isZeroQStubborn L ξ j (pathA 0 ω j) ∧
      ladderKey L ξ j (pathA 0 ω j) ∈ deepLadderKeysNZ L ξ W₀ R),
    (pathA 0 ω (j + 1) - pathA 0 ω j)

private lemma pnzq_fiber_diff_bound (L W₀ R : ℕ) (ξ : ZMod (2 ^ L)) (a : ℕ → ℕ)
    (hmono : ∀ j < R, a j ≤ a (j + 1)) (ha_le : ∀ j < R, a j ≤ 3 * j)
    (hlock : ∀ j < R, IsStubbornState L ξ j (a j) → j + 1 < R → IsStubbornState L ξ (j + 1) (a (j + 1)) →
      ladderKey L ξ (j + 1) (a (j + 1)) = ladderKey L ξ j (a j))
    (S_nz : Finset ℕ) (hS_sub : ∀ j ∈ S_nz, j < R ∧ IsStubbornState L ξ j (a j) ∧
      j + 1 < R ∧ IsStubbornState L ξ (j + 1) (a (j + 1)) ∧ ¬ isZeroQStubborn L ξ j (a j))
    (k : ℕ × ℤ) (hk : k ∈ S_nz.image (fun j => ladderKey L ξ j (a j))) :
    ∑ j ∈ S_nz.filter (fun j => ladderKey L ξ j (a j) = k), (a (j + 1) - a j) ≤
      if k ∈ deepLadderKeysNZ L ξ W₀ R then ladderMaxWidthNZ L ξ R k else W₀ := by
  let Ak := S_nz.filter (fun j => ladderKey L ξ j (a j) = k)
  have hAk_ne : Ak.Nonempty := by
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
  let j₁ := Ak.min' hAk_ne
  let j₂ := Ak.max' hAk_ne
  have hj1_mem := Finset.mem_filter.mp (Ak.min'_mem hAk_ne)
  have hj2_mem := Finset.mem_filter.mp (Ak.max'_mem hAk_ne)
  have hj12 : j₁ ≤ j₂ := Ak.min'_le j₂ (Ak.max'_mem hAk_ne)
  have hgood1 := hS_sub j₁ hj1_mem.1
  have hgood2 := hS_sub j₂ hj2_mem.1
  have hkey21 : ladderKey L ξ (j₂ + 1) (a (j₂ + 1)) = k :=
    (hlock j₂ hgood2.1 hgood2.2.1 hgood2.2.2.1 hgood2.2.2.2.1).trans hj2_mem.2
  have ha21_le_k1 : a (j₂ + 1) ≤ k.1 := by
    have hk1 := congrArg Prod.fst hkey21
    dsimp [ladderKey] at hk1; omega
  have hk1_eq : k.1 = a j₁ + padicValNat 3 (srem (L - 3 * j₁) (proj3Residue L ξ j₁ (a j₁))).natAbs := by
    have hk1 := congrArg Prod.fst hj1_mem.2
    dsimp [ladderKey] at hk1; exact hk1.symm
  have hdiff_le_v1 : a (j₂ + 1) - a j₁ ≤
      padicValNat 3 (srem (L - 3 * j₁) (proj3Residue L ξ j₁ (a j₁))).natAbs := by omega
  have hsub1 : Ak ⊆ Finset.Ico j₁ (j₂ + 1) := fun j hj =>
    Finset.mem_Ico.mpr ⟨Ak.min'_le j hj, Nat.lt_succ_of_le (Ak.le_max' j hj)⟩
  have hsum_range : ∑ j ∈ Finset.Ico j₁ (j₂ + 1), (a (j + 1) - a j) = a (j₂ + 1) - a j₁ := by
    have hr1 : ∑ j ∈ Finset.range j₁, (a (j + 1) - a j) + ∑ j ∈ Finset.Ico j₁ (j₂ + 1), (a (j + 1) - a j) =
        ∑ j ∈ Finset.range (j₂ + 1), (a (j + 1) - a j) := by
      rw [Finset.sum_range_add_sum_Ico _ (by omega : j₁ ≤ j₂ + 1)]
    have h01 := pnzq_range_sum_diff_eq a j₁ (fun j hj => hmono j (by omega))
    have h02 := pnzq_range_sum_diff_eq a (j₂ + 1) (fun j hj => hmono j (by omega))
    have h0j1 : a 0 ≤ a j₁ := by
      have : ∀ t ≤ R, a 0 ≤ a t := fun t ht => by
        induction t with
        | zero => exact le_rfl
        | succ m hm => exact (hm (by omega)).trans (hmono m (by omega))
      exact this j₁ (by omega)
    have h1j2 : a j₁ ≤ a (j₂ + 1) := by
      have : ∀ t ≤ R, j₁ ≤ t → a j₁ ≤ a t := fun t ht hlt => by
        induction t with
        | zero => rw [show j₁ = 0 by omega]
        | succ m hm =>
            rcases eq_or_lt_of_le hlt with h_eq | h_lt
            · rw [← h_eq]
            · exact (hm (by omega) (by omega)).trans (hmono m (by omega))
      exact this (j₂ + 1) (by omega) (by omega)
    omega
  have hico_le : ∑ j ∈ Ak, (a (j + 1) - a j) ≤
      padicValNat 3 (srem (L - 3 * j₁) (proj3Residue L ξ j₁ (a j₁))).natAbs :=
    (Finset.sum_le_sum_of_subset hsub1).trans (hsum_range.symm ▸ hdiff_le_v1)
  have hj1_pair : ⟨j₁, a j₁⟩ ∈ (Finset.range R).sigma (fun r => Finset.range (3 * r + 1)) :=
    Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hgood1.1,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (ha_le j₁ hgood1.1))⟩
  split_ifs with hdeep
  · exact (hico_le.trans (@Finset.le_sup ℕ (Σ _ : ℕ, ℕ) _ _
      (((Finset.range R).sigma (fun r => Finset.range (3 * r + 1))).filter
        (fun p => IsStubbornState L ξ p.1 p.2 ∧ ¬ isZeroQStubborn L ξ p.1 p.2 ∧ ladderKey L ξ p.1 p.2 = k))
      (fun p => padicValNat 3 (srem (L - 3 * p.1) (proj3Residue L ξ p.1 p.2)).natAbs)
      ⟨j₁, a j₁⟩ (Finset.mem_filter.mpr ⟨hj1_pair, hgood1.2.1, hgood1.2.2.2.2, hj1_mem.2⟩)))
  · refine hico_le.trans ?_
    by_contra hgt
    apply hdeep; unfold deepLadderKeysNZ
    exact Finset.mem_image.mpr ⟨⟨j₁, a j₁⟩,
      Finset.mem_filter.mpr ⟨hj1_pair, hgood1.2.1, hgood1.2.2.2.2, by simpa using hgt⟩, hj1_mem.2⟩

/-- **Path-Constrained `q ≠ 0` Telescoping (`Track 40A`, `DE-0108`-Safe):**
Every path `ω : Fin R → Fin 4` (`ξ ≠ 0`, `circDist L ξ < 2^(L/2)`, `R ≤ L / 6`) satisfies both
`pathA 0 ω R ≤ (W₀ + 6) * nsSlices L ξ R 0 0 ω + W₀ + 3 + Nat.log 3 (circDist L ξ) + pathDeepLadderGainNZ L ξ W₀ R ω`
and `pathDeepLadderGainNZ L ξ W₀ R ω ≤ totalDeepLadderWidthNZ L ξ W₀ R`. -/
theorem pathA_nonzero_q_path_telescoping {L W₀ R : ℕ} (ξ : ZMod (2 ^ L))
    (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2)) (hR : R ≤ L / 6) (ω : Fin R → Fin 4) :
    pathA 0 ω R ≤
      (W₀ + 6) * nsSlices L ξ R 0 0 ω + W₀ + 3 + Nat.log 3 (circDist L ξ) +
        pathDeepLadderGainNZ L ξ W₀ R ω ∧
    pathDeepLadderGainNZ L ξ W₀ R ω ≤ totalDeepLadderWidthNZ L ξ W₀ R := by
  let a : ℕ → ℕ := pathA 0 ω
  let key : ℕ → ℕ × ℤ := fun j => ladderKey L ξ j (a j)
  let good : ℕ → Prop := fun j =>
    j < R ∧ IsStubbornState L ξ j (a j) ∧ j + 1 < R ∧ IsStubbornState L ξ (j + 1) (a (j + 1))
  have ha_step : ∀ j < R, a j ≤ a (j + 1) ∧ a (j + 1) ≤ a j + 3 := fun j hj => pathA_mono_step 0 ω j hj
  have hs_ne : ∀ j < R, srem (L - 3 * j) (proj3Residue L ξ j (a j)) ≠ 0 := fun j hj =>
    srem_proj3Residue_ne_zero_of_circDist_lt (by omega : 3 * j ≤ L) ξ hξ
      (lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) (by omega : L / 2 ≤ L - 3 * j)))
  have hlock_step : ∀ j < R, IsStubbornState L ξ j (a j) → j + 1 < R →
      IsStubbornState L ξ (j + 1) (a (j + 1)) → key (j + 1) = key j := fun j hj hst _ _ => by
    have h1 := (ha_step j hj).1; have h2 := (ha_step j hj).2
    have hinc : a (j + 1) - a j ≤ 3 := by omega
    dsimp [key]; rw [show a (j + 1) = a j + (a (j + 1) - a j) by omega]
    exact (stubborn_next_slice_exact_ladder_lock (by omega : 3 * (j + 1) ≤ L) hinc ξ hst
      (hs_ne j hj)).2.2.2.2.2
  have hq0_inv : ∀ j < R, IsStubbornState L ξ j (a j) → j + 1 < R →
      IsStubbornState L ξ (j + 1) (a (j + 1)) →
      (isZeroQStubborn L ξ (j + 1) (a (j + 1)) ↔ isZeroQStubborn L ξ j (a j)) := fun j hj hst _ hst1 => by
    have h1 := (ha_step j hj).1; have h2 := (ha_step j hj).2
    have hinc : a (j + 1) - a j ≤ 3 := by omega
    rw [show a (j + 1) = a j + (a (j + 1) - a j) by omega] at hst1 ⊢
    exact q0_stubborn_invariant_along_ladder (by omega : 3 * (j + 1) ≤ L) hinc ξ hst (hs_ne j hj) hst1
  have hsum_all : a R = ∑ j ∈ Finset.range R, (a (j + 1) - a j) := by
    have ha0 : a 0 = 0 := by dsimp [a]; cases R <;> rfl
    have := pnzq_range_sum_diff_eq a R (fun j hj => (ha_step j hj).1); omega
  let S_int := (Finset.range R).filter good
  let S_exit := (Finset.range R).filter (fun j => ¬ good j)
  have hsplit_all : a R = (∑ j ∈ S_int, (a (j + 1) - a j)) + ∑ j ∈ S_exit, (a (j + 1) - a j) := by
    rw [hsum_all, ← Finset.sum_filter_add_sum_filter_not (Finset.range R) good]
  let E_set := (Finset.range R).filter (fun j => j + 1 = R ∨ ¬ IsStubbornState L ξ (j + 1) (a (j + 1)))
  have hE_card : E_set.card ≤ nsSlices L ξ R 0 0 ω + 1 := by
    let E₀ := E_set.filter (fun j => j + 1 < R)
    have hsub_u : E_set ⊆ E₀ ∪ (if 0 < R then {R - 1} else ∅) := fun j hj => by
      have hjR := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      by_cases hlt : j + 1 < R
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, hlt⟩)
      · exact Finset.mem_union_right _ (by simp [show 0 < R by omega, show j = R - 1 by omega])
    have hE0 : E₀.card ≤ nsSlices L ξ R 0 0 ω := by
      let f : ℕ ↪ ℕ := ⟨(· + 1), fun _ _ h => Nat.add_right_cancel h⟩
      refine Finset.card_le_card_of_injOn f (fun j hj => ?_) (fun _ _ _ _ h => f.injective h)
      have hj1 := Finset.mem_filter.mp hj
      have hjE := (Finset.mem_filter.mp hj1.1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1.2, ?_⟩
      rw [Nat.zero_add]
      rcases hjE with heq | hn <;> [exact absurd heq (by omega); exact hn]
    have hsing : (if 0 < R then ({R - 1} : Finset ℕ) else ∅).card ≤ 1 := by split_ifs <;> simp
    exact (Finset.card_le_card hsub_u).trans ((Finset.card_union_le _ _).trans (by omega))
  have hS_exit_sum : ∑ j ∈ S_exit, (a (j + 1) - a j) ≤ 6 * nsSlices L ξ R 0 0 ω + 3 := by
    have hsub : S_exit ⊆ (Finset.range R).filter (fun j => ¬ IsStubbornState L ξ j (a j)) ∪ E_set := fun j hj => by
      have hjf := Finset.mem_filter.mp hj
      have hjR := Finset.mem_range.mp hjf.1
      by_cases hst : IsStubbornState L ξ j (a j)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjf.1, ?_⟩)
        by_contra hcon; push Not at hcon; exact hjf.2 ⟨hjR, hst, by omega, hcon.2⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjf.1, hst⟩)
    have hcard_ns : ((Finset.range R).filter (fun j => ¬ IsStubbornState L ξ j (a j))).card = nsSlices L ξ R 0 0 ω := by
      simp [nsSlices, a]
    have hcard_exit : S_exit.card ≤ 2 * nsSlices L ξ R 0 0 ω + 1 :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    calc ∑ j ∈ S_exit, (a (j + 1) - a j) ≤ ∑ _j ∈ S_exit, 3 :=
          Finset.sum_le_sum fun j hj => by have := ha_step j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1); omega
      _ = 3 * S_exit.card := by simp [Finset.sum_const, mul_comm]
      _ ≤ 6 * nsSlices L ξ R 0 0 ω + 3 := by omega
  let S_q0 := S_int.filter (fun j => isZeroQStubborn L ξ j (a j))
  let S_nz := S_int.filter (fun j => ¬ isZeroQStubborn L ξ j (a j))
  have hsplit_int : ∑ j ∈ S_int, (a (j + 1) - a j) =
      (∑ j ∈ S_q0, (a (j + 1) - a j)) + ∑ j ∈ S_nz, (a (j + 1) - a j) := by
    rw [← Finset.sum_filter_add_sum_filter_not S_int (fun j => isZeroQStubborn L ξ j (a j))]
  have hq0_cap : ∑ j ∈ S_q0, (a (j + 1) - a j) ≤ Nat.log 3 (circDist L ξ) := by
    have hsq_eq : S_q0 = (Finset.range R).filter (fun j =>
        j < R ∧ IsStubbornState L ξ j (pathA 0 ω j) ∧
        j + 1 < R ∧ IsStubbornState L ξ (j + 1) (pathA 0 ω (j + 1)) ∧
        isZeroQStubborn L ξ j (pathA 0 ω j)) := by
      ext j
      simp only [S_q0, S_int, good, a, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨⟨hjR, _, hst0, hj1, hst1⟩, h5⟩ => ⟨hjR, hjR, hst0, hj1, hst1, h5⟩,
        fun ⟨hjR, _, hst0, hj1, hst1, h5⟩ => ⟨⟨hjR, hjR, hst0, hj1, hst1⟩, h5⟩⟩
    rw [hsq_eq]
    exact q0_stubborn_prefix_unconditional_log3_cap ξ hξ hdist hR ω
  let S_nz_deep := S_nz.filter (fun j => key j ∈ deepLadderKeysNZ L ξ W₀ R)
  let S_nz_shal := S_nz.filter (fun j => key j ∉ deepLadderKeysNZ L ξ W₀ R)
  have hgain_eq : pathDeepLadderGainNZ L ξ W₀ R ω = ∑ j ∈ S_nz_deep, (a (j + 1) - a j) := by
    unfold pathDeepLadderGainNZ
    congr 1; ext j
    simp only [S_nz_deep, S_nz, S_int, good, key, a, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨hjR, _, hst0, hj1, hst1, hnz, hmem⟩ => ⟨⟨⟨hjR, ⟨hjR, hst0, hj1, hst1⟩⟩, hnz⟩, hmem⟩,
      fun ⟨⟨⟨hjR, _, hst0, hj1, hst1⟩, hnz⟩, hmem⟩ => ⟨hjR, hjR, hst0, hj1, hst1, hnz, hmem⟩⟩
  have hsplit_nz : ∑ j ∈ S_nz, (a (j + 1) - a j) =
      pathDeepLadderGainNZ L ξ W₀ R ω + ∑ j ∈ S_nz_shal, (a (j + 1) - a j) := by
    rw [hgain_eq, ← Finset.sum_filter_add_sum_filter_not S_nz (fun j => key j ∈ deepLadderKeysNZ L ξ W₀ R)]
  have hK_card : (S_nz.image key).card ≤ nsSlices L ξ R 0 0 ω + 1 := by
    let allForK : ℕ × ℤ → Finset ℕ := fun k =>
      (Finset.range R).filter (fun j => IsStubbornState L ξ j (a j) ∧ ¬ isZeroQStubborn L ξ j (a j) ∧ key j = k)
    have hne_all : ∀ k ∈ S_nz.image key, (allForK k).Nonempty := fun k hk => by
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      have hgood := Finset.mem_filter.mp (Finset.mem_filter.mp hj).1
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hgood.2.1, hgood.2.2.1, (Finset.mem_filter.mp hj).2, rfl⟩⟩
    let jLast : ℕ × ℤ → ℕ := fun k => if hk : k ∈ S_nz.image key then (allForK k).max' (hne_all k hk) else 0
    have hjLast_eq : ∀ k (hk : k ∈ S_nz.image key), jLast k = (allForK k).max' (hne_all k hk) := fun k hk => by
      dsimp [jLast]; split_ifs; rfl
    have hjLast_mem_E : ∀ k ∈ S_nz.image key, jLast k ∈ E_set := fun k hk => by
      rw [hjLast_eq k hk]
      have hmax := Finset.mem_filter.mp (Finset.max'_mem (allForK k) (hne_all k hk))
      have hjR := Finset.mem_range.mp hmax.1
      refine Finset.mem_filter.mpr ⟨hmax.1, ?_⟩
      by_cases h1 : (allForK k).max' (hne_all k hk) + 1 = R
      · exact Or.inl h1
      · right; intro hst1
        have hjm1 : (allForK k).max' (hne_all k hk) + 1 < R := by omega
        have hkey1 := (hlock_step _ hjR hmax.2.1 hjm1 hst1).trans hmax.2.2.2
        have hnz1 : ¬ isZeroQStubborn L ξ ((allForK k).max' (hne_all k hk) + 1)
            (a ((allForK k).max' (hne_all k hk) + 1)) := by
          rw [hq0_inv _ hjR hmax.2.1 hjm1 hst1]; exact hmax.2.2.1
        have hmem_succ : (allForK k).max' (hne_all k hk) + 1 ∈ allForK k :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm1, hst1, hnz1, hkey1⟩
        have hle := Finset.le_max' (allForK k) _ hmem_succ; omega
    have hjLast_inj : Set.InjOn jLast (S_nz.image key) := fun k₁ hk1 k₂ hk2 heq => by
      have hm1 := Finset.mem_filter.mp (Finset.max'_mem (allForK k₁) (hne_all k₁ hk1))
      have hm2 := Finset.mem_filter.mp (Finset.max'_mem (allForK k₂) (hne_all k₂ hk2))
      have h1 : key (jLast k₁) = k₁ := by rw [hjLast_eq k₁ hk1]; exact hm1.2.2.2
      have h2 : key (jLast k₂) = k₂ := by rw [hjLast_eq k₂ hk2]; exact hm2.2.2.2
      rw [← h1, ← h2, heq]
    exact (Finset.card_le_card_of_injOn jLast hjLast_mem_E hjLast_inj).trans hE_card
  have hS_nz_sub : ∀ j ∈ S_nz, j < R ∧ IsStubbornState L ξ j (a j) ∧
      j + 1 < R ∧ IsStubbornState L ξ (j + 1) (a (j + 1)) ∧ ¬ isZeroQStubborn L ξ j (a j) := fun j hj => by
    have h1 := Finset.mem_filter.mp hj
    have h2 := (Finset.mem_filter.mp h1.1).2
    exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, h1.2⟩
  have hdeep_le : pathDeepLadderGainNZ L ξ W₀ R ω ≤ totalDeepLadderWidthNZ L ξ W₀ R := by
    rw [hgain_eq]
    have hfib : ∑ j ∈ S_nz_deep, (a (j + 1) - a j) =
        ∑ k ∈ S_nz_deep.image key, ∑ j ∈ S_nz_deep.filter (fun j => key j = k), (a (j + 1) - a j) := by
      symm; exact Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem key hj) _
    have hS_deep_sub : ∀ j ∈ S_nz_deep, j < R ∧ IsStubbornState L ξ j (a j) ∧
        j + 1 < R ∧ IsStubbornState L ξ (j + 1) (a (j + 1)) ∧ ¬ isZeroQStubborn L ξ j (a j) :=
      fun j hj => hS_nz_sub j (Finset.mem_filter.mp hj).1
    have himg_sub : S_nz_deep.image key ⊆ deepLadderKeysNZ L ξ W₀ R :=
      Finset.image_subset_iff.mpr fun j hj => (Finset.mem_filter.mp hj).2
    rw [hfib]
    calc ∑ k ∈ S_nz_deep.image key, ∑ j ∈ S_nz_deep.filter (fun j => key j = k), (a (j + 1) - a j)
        ≤ ∑ k ∈ S_nz_deep.image key, ladderMaxWidthNZ L ξ R k := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hbd := pnzq_fiber_diff_bound L W₀ R ξ a (fun j hj => (ha_step j hj).1)
            (fun j hj => by simpa [a] using pathA_le_add_three_mul 0 ω j hj.le)
            hlock_step S_nz_deep hS_deep_sub k hk
          simpa only [himg_sub hk, ↓reduceIte] using hbd
      _ ≤ totalDeepLadderWidthNZ L ξ W₀ R := Finset.sum_le_sum_of_subset himg_sub
  have hshal_le : ∑ j ∈ S_nz_shal, (a (j + 1) - a j) ≤ W₀ * (nsSlices L ξ R 0 0 ω + 1) := by
    have hfib : ∑ j ∈ S_nz_shal, (a (j + 1) - a j) =
        ∑ k ∈ S_nz_shal.image key, ∑ j ∈ S_nz_shal.filter (fun j => key j = k), (a (j + 1) - a j) := by
      symm; exact Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem key hj) _
    have hS_shal_sub : ∀ j ∈ S_nz_shal, j < R ∧ IsStubbornState L ξ j (a j) ∧
        j + 1 < R ∧ IsStubbornState L ξ (j + 1) (a (j + 1)) ∧ ¬ isZeroQStubborn L ξ j (a j) :=
      fun j hj => hS_nz_sub j (Finset.mem_filter.mp hj).1
    have hcard_shal : (S_nz_shal.image key).card ≤ nsSlices L ξ R 0 0 ω + 1 :=
      (Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ S_nz))).trans hK_card
    rw [hfib]
    calc ∑ k ∈ S_nz_shal.image key, ∑ j ∈ S_nz_shal.filter (fun j => key j = k), (a (j + 1) - a j)
        ≤ ∑ _k ∈ S_nz_shal.image key, W₀ := by
          refine Finset.sum_le_sum fun k hk => ?_
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
          have hnot : key j ∉ deepLadderKeysNZ L ξ W₀ R := (Finset.mem_filter.mp hj).2
          have hbd := pnzq_fiber_diff_bound L W₀ R ξ a (fun j hj => (ha_step j hj).1)
            (fun j hj => by simpa [a] using pathA_le_add_three_mul 0 ω j hj.le)
            hlock_step S_nz_shal hS_shal_sub (key j) hk
          simpa only [hnot, ↓reduceIte] using hbd
      _ = W₀ * (S_nz_shal.image key).card := by simp [Finset.sum_const, mul_comm]
      _ ≤ W₀ * (nsSlices L ξ R 0 0 ω + 1) := Nat.mul_le_mul_left W₀ hcard_shal
  exact ⟨by linarith [hsplit_all, hsplit_int, hq0_cap, hsplit_nz, hshal_le, hS_exit_sum], hdeep_le⟩

end CollatzAnalytic.PathConstrainedNonZeroQBase

-- APAF Bioinformatics | PathConstrainedNonZeroQBase.lean | Approved | 2026-12-13
