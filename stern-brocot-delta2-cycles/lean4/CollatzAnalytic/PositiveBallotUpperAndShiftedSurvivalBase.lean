/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.NegativeRaneyAndPosBallotUpperBase
import CollatzAnalytic.QuarterSplitMeanderAndSublinearBridge1Core

/-!
# Unconditional `O(1 / √L)` Transfer DP & Shifted Ballot Harmonic Survival (`Track 48A` Part 1b)

Builds on `NegativeRaneyAndPosBallotUpperBase` and `QuarterSplitMeanderAndSublinearBridge1Core`:

1. **`shiftedPosWords`, `shiftedBallotMass`, & `ballotColDP_le_shifted_fiber`:**
   Domination of `tiltedNSliceMat`, `tiltedDPBlock`, and `tiltedDPTail` by `ballotColDP` and
   `shiftedBallotMass`, yielding unconditional `tiltedSliceMass L ξ r ≤ 16 / √(3 r)` and
   `tiltedTransferDP L ξ ≤ 16 / √L` for every frequency `ξ`.
2. **`shifted_ballot_harmonic_survival_le`:**
   Via high-endpoint Raney prefix concatenation (`M₀ = 1024 * h_int^2`), proves for every clock
   `(t₀, a₀)` and every horizon `N ≥ 1`:
   `shiftedBallotMass t₀ a₀ N ≤ 16384 * (max 0 ((a₀ : ℝ) - cramerP0 * (t₀ : ℝ)) + 2) / √N`.
-/

namespace CollatzAnalytic.PositiveBallotUpperAndShiftedSurvivalBase

open scoped BigOperators Classical
open Real
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore
open CollatzAnalytic.SpitzerBallotRenewalAndMeanderBound
open CollatzAnalytic.Swap3DualValuationTrigBound CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.IrrationalRaneyAndTimeReversedMeanderBase
open CollatzAnalytic.NegativeBallotWienerHopfBase
open CollatzAnalytic.QuarterSplitMeanderAndSublinearBridge1Core
open CollatzAnalytic.NegativeRaneyAndPosBallotUpperBase

/-! ## 1. Shifted Ballot Survival Words & Unconditional `O(1 / √L)` Bounds -/

/-- Shifted strict-ballot survival words starting from clock `(t₀, a₀)` over `N` steps. -/
def shiftedPosWords (t₀ a₀ N : ℕ) : Finset (Fin N → Bool) :=
  Finset.univ.filter fun w : Fin N → Bool =>
    ∀ k : ℕ, 1 ≤ k → k ≤ N → 2 ^ (t₀ + k) < 3 ^ (a₀ + finOnesPrefix k w)

/-- Total Cramér weight of shifted positive ballot words from `(t₀, a₀)` over `N` steps. -/
noncomputable def shiftedBallotMass (t₀ a₀ N : ℕ) : ℝ :=
  ∑ w ∈ shiftedPosWords t₀ a₀ N, cramerWordWeight w

lemma shiftedBallotMass_nonneg (t₀ a₀ N : ℕ) : 0 ≤ shiftedBallotMass t₀ a₀ N :=
  Finset.sum_nonneg fun _ _ => cramerWordWeight_nonneg _

lemma shiftedBallotMass_le_one (t₀ a₀ N : ℕ) : shiftedBallotMass t₀ a₀ N ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
    cramerWordWeight_nonneg _).trans_eq (cramerWordWeight_sum_eq_one N)

lemma shiftedPosWords_zero_eq_ballotPosWords (K : ℕ) :
    shiftedPosWords 0 0 K = ballotPosWords K := by
  ext w; simp [shiftedPosWords, ballotPosWords]

lemma shiftedBallotMass_zero_eq_posBallotMass (K : ℕ) :
    shiftedBallotMass 0 0 K = posBallotMass K := by
  unfold shiftedBallotMass posBallotMass; rw [shiftedPosWords_zero_eq_ballotPosWords]

private lemma pbu_mem_shifted_snoc (t₀ a₀ N : ℕ) (v : Fin N → Bool) (b : Bool) :
    (Fin.snoc v b : Fin (N + 1) → Bool) ∈ shiftedPosWords t₀ a₀ (N + 1) ↔
      v ∈ shiftedPosWords t₀ a₀ N ∧ 2 ^ (t₀ + N + 1) < 3 ^ (a₀ + finOnesPrefix N v + (if b then 1 else 0)) := by
  unfold shiftedPosWords; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hw; refine ⟨fun k hk1 hkN => ?_, ?_⟩
    · have hk := hw k hk1 (Nat.le_succ_of_le hkN); rwa [pbu_finOnes_castSucc_snoc hkN v b] at hk
    · have hN1 := hw (N + 1) (by omega) le_rfl
      rwa [finOnesPrefix_snoc, show a₀ + (finOnesPrefix N v + if b then 1 else 0) =
        a₀ + finOnesPrefix N v + (if b then 1 else 0) by omega,
        show t₀ + (N + 1) = t₀ + N + 1 by omega] at hN1
  · rintro ⟨hv, hlast⟩ k hk1 hkN1
    rcases Nat.lt_or_eq_of_le hkN1 with hlt | rfl
    · have hkN : k ≤ N := Nat.lt_succ_iff.mp hlt
      rw [pbu_finOnes_castSucc_snoc hkN v b]; exact hv k hk1 hkN
    · rw [finOnesPrefix_snoc, show a₀ + (finOnesPrefix N v + if b then 1 else 0) =
        a₀ + finOnesPrefix N v + (if b then 1 else 0) by omega,
        show t₀ + (N + 1) = t₀ + N + 1 by omega]; exact hlast

/-- `ballotColDP` bounded by the Cramér weight of shifted ballot survival words ending at `a`. -/
lemma ballotColDP_le_shifted_fiber (t₀ a₀ : ℕ) :
    ∀ N a : ℕ,
      ballotColDP t₀ a₀ N a ≤
        ∑ w ∈ (shiftedPosWords t₀ a₀ N).filter (fun w => a₀ + finOnesPrefix N w = a), cramerWordWeight w
  | 0, a => by
      have hsub : Finset.univ.filter (fun w : Fin 0 → Bool => a₀ + finOnesPrefix 0 w = a) =
          (shiftedPosWords t₀ a₀ 0).filter (fun w => a₀ + finOnesPrefix 0 w = a) := by
        ext w; simp only [shiftedPosWords, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hw => ⟨fun k hk1 hk0 => by omega, hw⟩, fun hw => hw.2⟩
      rw [← hsub]; unfold ballotColDP
      by_cases ha : a = a₀
      · subst ha; let e0 : Fin 0 → Bool := Fin.elim0
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single e0]
        · simp [cramerWordWeight]
        · intro u _ hne; exact False.elim (hne (Subsingleton.elim u e0))
        · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [finOnesPrefix]⟩)
      · simp only [ha, ↓reduceIte]; exact Finset.sum_nonneg fun _ _ => cramerWordWeight_nonneg _
  | N + 1, a' => by
      have ih := ballotColDP_le_shifted_fiber t₀ a₀ N
      change ∑ a ∈ Finset.range (t₀ + N + 1), ballotColDP t₀ a₀ N a * tiltedTailMat (t₀ + N) a a' ≤ _
      let G : ℕ → (Fin N → Bool) → ℝ := fun a v =>
        if v ∈ shiftedPosWords t₀ a₀ N ∧ a₀ + finOnesPrefix N v = a then cramerWordWeight v else 0
      have h1 : ∑ a ∈ Finset.range (t₀ + N + 1), ballotColDP t₀ a₀ N a * tiltedTailMat (t₀ + N) a a' ≤
          ∑ a ∈ Finset.range (t₀ + N + 1), (∑ v : Fin N → Bool, G a v) * tiltedTailMat (t₀ + N) a a' := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ?_ (tiltedTailMat_nonneg _ _ _)
        refine (ih a).trans_eq ?_
        rw [← Finset.sum_filter (p := fun v => v ∈ shiftedPosWords t₀ a₀ N ∧ a₀ + finOnesPrefix N v = a) (s := Finset.univ)]
        congr 1; ext v; simp
      have hswap : ∑ a ∈ Finset.range (t₀ + N + 1), (∑ v : Fin N → Bool, G a v) * tiltedTailMat (t₀ + N) a a' =
          ∑ v : Fin N → Bool, ∑ a ∈ Finset.range (t₀ + N + 1), G a v * tiltedTailMat (t₀ + N) a a' := by
        simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      have hv_bd : ∀ v : Fin N → Bool,
          ∑ a ∈ Finset.range (t₀ + N + 1), G a v * tiltedTailMat (t₀ + N) a a' ≤
            ∑ b : Bool, if Fin.snoc v b ∈ (shiftedPosWords t₀ a₀ (N + 1)).filter (fun w => a₀ + finOnesPrefix (N + 1) w = a')
              then cramerWordWeight (Fin.snoc v b) else 0 := fun v => by
        by_cases hv : v ∈ shiftedPosWords t₀ a₀ N
        · let av := a₀ + finOnesPrefix N v
          have h_single : ∑ a ∈ Finset.range (t₀ + N + 1), G a v * tiltedTailMat (t₀ + N) a a' ≤
              cramerWordWeight v * tiltedTailMat (t₀ + N) av a' := by
            by_cases hav : av ∈ Finset.range (t₀ + N + 1)
            · rw [Finset.sum_eq_single av]
              · dsimp [G, av]; simp [hv]
              · intro a _ hne
                have hne' : a₀ + finOnesPrefix N v ≠ a := hne.symm
                dsimp [G]; simp [hne']
              · intro h; exact absurd hav h
            · rw [Finset.sum_eq_zero fun a ha => by
                have hne' : a₀ + finOnesPrefix N v ≠ a := fun h => hav (by dsimp [av]; rwa [h])
                dsimp [G]; simp [hne']]
              exact mul_nonneg (cramerWordWeight_nonneg v) (tiltedTailMat_nonneg _ _ _)
          refine h_single.trans_eq ?_
          unfold tiltedTailMat; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
          simp only [Finset.mem_filter, pbu_mem_shifted_snoc, finOnesPrefix_snoc, cramerWordWeight_snocWord, hv, true_and]
          cases b <;> dsimp [av]
          · by_cases hcond : 2 ^ (t₀ + N + 1) < 3 ^ (a₀ + finOnesPrefix N v) ∧ a₀ + finOnesPrefix N v = a' <;>
              simp [hcond, mul_comm]
          · by_cases hcond : 2 ^ (t₀ + N + 1) < 3 ^ (a₀ + finOnesPrefix N v + 1) ∧ a₀ + finOnesPrefix N v + 1 = a'
            · simp [hcond, mul_comm, show a₀ + (finOnesPrefix N v + 1) = a' by omega]
            · simp [hcond, show ¬ (2 ^ (t₀ + N + 1) < 3 ^ (a₀ + finOnesPrefix N v + 1) ∧
                a₀ + (finOnesPrefix N v + 1) = a') from fun h => hcond ⟨h.1, by omega⟩]
        · have hzero : ∑ a ∈ Finset.range (t₀ + N + 1), G a v * tiltedTailMat (t₀ + N) a a' = 0 :=
            Finset.sum_eq_zero fun a _ => by dsimp [G]; simp [hv]
          rw [hzero]; exact Finset.sum_nonneg fun b _ => by split_ifs <;> [exact cramerWordWeight_nonneg _; exact le_rfl]
      refine h1.trans (hswap ▸ (Finset.sum_le_sum fun v _ => hv_bd v).trans_eq ?_)
      have hcomp := (Equiv.sum_comp (snocWordEquiv N)
        (fun w => if w ∈ (shiftedPosWords t₀ a₀ (N + 1)).filter (fun w => a₀ + finOnesPrefix (N + 1) w = a')
          then cramerWordWeight w else 0))
      rw [Fintype.sum_prod_type] at hcomp
      change (∑ v : Fin N → Bool, ∑ b : Bool,
        if Fin.snoc v b ∈ (shiftedPosWords t₀ a₀ (N + 1)).filter (fun w => a₀ + finOnesPrefix (N + 1) w = a')
        then cramerWordWeight (Fin.snoc v b) else 0) = _ at hcomp
      refine hcomp.trans ?_
      rw [← Finset.sum_filter (p := fun w => w ∈ (shiftedPosWords t₀ a₀ (N + 1)).filter
        (fun w => a₀ + finOnesPrefix (N + 1) w = a')) (s := Finset.univ)]
      congr 1; ext w; simp

lemma ballotColDP_row_sum_le_shifted (t₀ a₀ N S : ℕ) :
    ∑ a' ∈ Finset.range S, ballotColDP t₀ a₀ N a' ≤ shiftedBallotMass t₀ a₀ N := by
  calc ∑ a' ∈ Finset.range S, ballotColDP t₀ a₀ N a'
      ≤ ∑ a' ∈ Finset.range S,
          ∑ w ∈ (shiftedPosWords t₀ a₀ N).filter (fun w => a₀ + finOnesPrefix N w = a'), cramerWordWeight w :=
        Finset.sum_le_sum fun a' _ => ballotColDP_le_shifted_fiber t₀ a₀ N a'
    _ = ∑ w ∈ (Finset.range S).biUnion (fun a' => (shiftedPosWords t₀ a₀ N).filter (fun w => a₀ + finOnesPrefix N w = a')),
          cramerWordWeight w := by
        symm; refine Finset.sum_biUnion fun x _ y _ hxy => ?_
        change Disjoint _ _; rw [Finset.disjoint_left]; intro w hx hy
        rw [Finset.mem_filter] at hx hy; exact hxy (hx.2.symm.trans hy.2)
    _ ≤ shiftedBallotMass t₀ a₀ N :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun w hw => by rcases Finset.mem_biUnion.mp hw with ⟨_, _, h2⟩; exact (Finset.mem_filter.mp h2).1)
          (fun _ _ _ => cramerWordWeight_nonneg _)

/-- Public `3`-step `tiltedStepMat` domination by `tiltedTailMat` (`Track 48A`). -/
lemma tiltedStepMat_le_ballotStep3 (L : ℕ) (ξ : ZMod (2 ^ L)) {r a a' : ℕ} (ha : a ≤ 3 * r) :
    tiltedStepMat L ξ r a a' ≤
      ∑ a₁ ∈ Finset.range (3 * r + 2), ∑ a₂ ∈ Finset.range (3 * r + 3),
        tiltedTailMat (3 * r) a a₁ * tiltedTailMat (3 * r + 1) a₁ a₂ * tiltedTailMat (3 * r + 2) a₂ a' := by
  have ht_eq : ∀ t a₁ a₂, tiltedTailMat t a₁ a₂ = ∑ b : Bool,
      if 2 ^ (t + 1) < 3 ^ (a₁ + if b then 1 else 0) ∧ a₁ + (if b then 1 else 0) = a₂
        then (if b then cramerP0 else cramerQ0) else 0 := fun t a₁ a₂ => by
    unfold tiltedTailMat; refine Finset.sum_congr rfl fun b _ => ?_; cases b <;> simp
  have hsum3 : ∀ f₀ f₁ f₂ : Bool → ℝ,
      (∑ b₀ : Bool, f₀ b₀) * (∑ b₁ : Bool, f₁ b₁) * (∑ b₂ : Bool, f₂ b₂) =
        ∑ t : Bool × Bool × Bool, (f₀ t.1 * f₁ t.2.1) * f₂ t.2.2 := fun f₀ f₁ f₂ => by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]; ring
  have hrhs_eq :
      (∑ a₁ ∈ Finset.range (3 * r + 2), ∑ a₂ ∈ Finset.range (3 * r + 3),
        tiltedTailMat (3 * r) a a₁ * tiltedTailMat (3 * r + 1) a₁ a₂ * tiltedTailMat (3 * r + 2) a₂ a') =
      ∑ t : Bool × Bool × Bool, ∑ a₁ ∈ Finset.range (3 * r + 2), ∑ a₂ ∈ Finset.range (3 * r + 3),
          ((if 2 ^ (3 * r + 1) < 3 ^ (a + if t.1 then 1 else 0) ∧ a + (if t.1 then 1 else 0) = a₁
              then (if t.1 then cramerP0 else cramerQ0) else 0) *
            (if 2 ^ (3 * r + 2) < 3 ^ (a₁ + if t.2.1 then 1 else 0) ∧ a₁ + (if t.2.1 then 1 else 0) = a₂
              then (if t.2.1 then cramerP0 else cramerQ0) else 0)) *
          (if 2 ^ (3 * r + 3) < 3 ^ (a₂ + if t.2.2 then 1 else 0) ∧ a₂ + (if t.2.2 then 1 else 0) = a'
              then (if t.2.2 then cramerP0 else cramerQ0) else 0) := by
    simp_rw [ht_eq, hsum3, show ∀ k, 3 * r + k + 1 = 3 * r + (k + 1) by intro k; omega]
    simp_rw [Finset.sum_comm (s := Finset.range (3 * r + 3)) (t := (Finset.univ : Finset (Bool × Bool × Bool)))]
    exact Finset.sum_comm
  rw [hrhs_eq]; unfold tiltedStepMat
  refine Finset.sum_le_sum fun t _ => ?_
  let v₀ : ℕ := if t.1 then 1 else 0; let v₁ : ℕ := if t.2.1 then 1 else 0; let v₂ : ℕ := if t.2.2 then 1 else 0
  have hterm_nn : ∀ a₁ a₂, 0 ≤
      (if 2 ^ (3 * r + 1) < 3 ^ (a + v₀) ∧ a + v₀ = a₁ then (if t.1 then cramerP0 else cramerQ0) else 0) *
      (if 2 ^ (3 * r + 2) < 3 ^ (a₁ + v₁) ∧ a₁ + v₁ = a₂ then (if t.2.1 then cramerP0 else cramerQ0) else 0) *
      (if 2 ^ (3 * r + 3) < 3 ^ (a₂ + v₂) ∧ a₂ + v₂ = a' then (if t.2.2 then cramerP0 else cramerQ0) else 0) :=
    fun _ _ => by have hp := cramerP0_pos.le; have hq := cramerQ0_pos.le; split_ifs <;> positivity
  by_cases hc : blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a'
  · rcases hc with ⟨hv, ha'⟩
    simp only [hv, ha', and_self]
    unfold blockValid3 at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    have hv0_le : v₀ ≤ 1 := by dsimp [v₀]; cases t.1 <;> decide
    have hv1_le : v₁ ≤ 1 := by dsimp [v₁]; cases t.2.1 <;> decide
    have ha₁_mem : a + v₀ ∈ Finset.range (3 * r + 2) := Finset.mem_range.mpr (by omega)
    have ha₂_mem : a + v₀ + v₁ ∈ Finset.range (3 * r + 3) := Finset.mem_range.mpr (by omega)
    have hsingle := (Finset.single_le_sum (fun a₂ _ => hterm_nn (a + v₀) a₂) ha₂_mem).trans
      (Finset.single_le_sum (fun a₁ _ => Finset.sum_nonneg fun a₂ _ => hterm_nn a₁ a₂) ha₁_mem)
    have ha'' : (a + v₀ + v₁) + v₂ = a' := by simpa [bitWeight3, v₀, v₁, v₂, Nat.add_assoc] using ha'
    have hbw_split : cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) =
        (if t.1 then cramerP0 else cramerQ0) * (if t.2.1 then cramerP0 else cramerQ0) * (if t.2.2 then cramerP0 else cramerQ0) := by
      rcases t with ⟨_ | _, _ | _, _ | _⟩ <;> simp only [bitWeight3, ↓reduceIte, Bool.false_eq_true,
        Nat.reduceAdd, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul] <;> ring
    have hv3 : 2 ^ (3 * r + 3) < 3 ^ a' := by rw [← ha'']; simpa [bitWeight3, v₀, v₁, v₂, Nat.add_assoc] using hv.2
    have hbw_le : tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 ≤
        (if t.1 then cramerP0 else cramerQ0) * (if t.2.1 then cramerP0 else cramerQ0) * (if t.2.2 then cramerP0 else cramerQ0) := by
      unfold tiltedBlockWeight
      have hbw1 : blockWeight L ξ r a t.1 t.2.1 t.2.2 ≤ 1 := by
        unfold blockWeight; dsimp only
        by_cases h1 : (if t.1 = true then 1 else 0) + (if t.2.1 = true then 1 else 0) +
            (if t.2.2 = true then 1 else 0) = 1 ∧ 2 ^ (3 * r + 2) < 3 ^ a
        · simp only [h1, and_self, ↓reduceIte]; exact threeStep_norm_stateFactor1_le_one L ξ r a
        · by_cases h2 : (if t.1 = true then 1 else 0) + (if t.2.1 = true then 1 else 0) +
              (if t.2.2 = true then 1 else 0) = 2 ∧ 2 ^ (3 * r + 1) < 3 ^ a
          · simp only [h2, and_self, ↓reduceIte]; exact norm_stateFactor2_le_one L ξ r a
          · simp [h1, h2]
      calc cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) * blockWeight L ξ r a t.1 t.2.1 t.2.2
          ≤ cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) * 1 :=
            mul_le_mul_of_nonneg_left hbw1 (by have hp := cramerP0_pos.le; have hq := cramerQ0_pos.le; positivity)
        _ = _ := by rw [mul_one, hbw_split]
    dsimp only [v₀, v₁, v₂] at hv hv3 ha''
    conv_lhs at hsingle => dsimp only [v₀, v₁, v₂]; simp only [ha'', hv.1.1, hv.1.2, hv3, and_self, ↓reduceIte]
    exact hbw_le.trans hsingle
  · simp only [hc, ↓reduceIte]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hterm_nn _ _

private lemma pbu_ballotColDP_add3 (t₀ a₃ k a' : ℕ) :
    ballotColDP t₀ a₃ (k + 3) a' =
      ∑ a ∈ Finset.range (t₀ + k + 1), ballotColDP t₀ a₃ k a *
        ∑ a₁ ∈ Finset.range (t₀ + k + 2), ∑ a₂ ∈ Finset.range (t₀ + k + 3),
          tiltedTailMat (t₀ + k) a a₁ * tiltedTailMat (t₀ + k + 1) a₁ a₂ * tiltedTailMat (t₀ + k + 2) a₂ a' := by
  have h1 : ballotColDP t₀ a₃ (k + 3) a' = ∑ a₂ ∈ Finset.range (t₀ + k + 3),
      (∑ a₁ ∈ Finset.range (t₀ + k + 2),
        (∑ a ∈ Finset.range (t₀ + k + 1), ballotColDP t₀ a₃ k a * tiltedTailMat (t₀ + k) a a₁) *
          tiltedTailMat (t₀ + k + 1) a₁ a₂) *
        tiltedTailMat (t₀ + k + 2) a₂ a' := rfl
  rw [h1]; simp only [Finset.sum_mul, Finset.mul_sum]
  calc ∑ a₂ ∈ Finset.range (t₀ + k + 3), ∑ a₁ ∈ Finset.range (t₀ + k + 2),
        ∑ a ∈ Finset.range (t₀ + k + 1), _
      = ∑ a₂ ∈ Finset.range (t₀ + k + 3), ∑ a ∈ Finset.range (t₀ + k + 1),
          ∑ a₁ ∈ Finset.range (t₀ + k + 2), _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a ∈ Finset.range (t₀ + k + 1), ∑ a₂ ∈ Finset.range (t₀ + k + 3),
          ∑ a₁ ∈ Finset.range (t₀ + k + 2), _ := Finset.sum_comm
    _ = ∑ a ∈ Finset.range (t₀ + k + 1), ∑ a₁ ∈ Finset.range (t₀ + k + 2),
          ∑ a₂ ∈ Finset.range (t₀ + k + 3), _ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring

lemma tiltedNSliceMat_le_ballotColDP (L : ℕ) (ξ : ZMod (2 ^ L)) (r₀ a₀ : ℕ) :
    ∀ n a', tiltedNSliceMat L ξ r₀ n a₀ a' ≤ ballotColDP (3 * r₀) a₀ (3 * n) a'
  | 0, a' => by unfold tiltedNSliceMat ballotColDP; exact le_rfl
  | n + 1, a' => by
      have ih := tiltedNSliceMat_le_ballotColDP L ξ r₀ a₀ n
      change ∑ a ∈ Finset.range (3 * (r₀ + n) + 1),
          tiltedNSliceMat L ξ r₀ n a₀ a * tiltedStepMat L ξ (r₀ + n) a a' ≤ _
      rw [show 3 * (n + 1) = 3 * n + 3 by omega, pbu_ballotColDP_add3,
        show 3 * r₀ + 3 * n = 3 * (r₀ + n) by omega]
      exact Finset.sum_le_sum fun a ha => mul_le_mul (ih a)
        (tiltedStepMat_le_ballotStep3 L ξ (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)))
        (tiltedStepMat_nonneg _ _ _ _ _) (ballotColDP_nonneg _ _ _ _)

lemma tiltedDPBlock_le_ballotColDP (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ r a, tiltedDPBlock L ξ r a ≤ ballotColDP 0 0 (3 * r) a
  | 0, a => by unfold tiltedDPBlock ballotColDP; exact le_rfl
  | r + 1, a' => by
      have ih := tiltedDPBlock_le_ballotColDP L ξ r
      change ∑ a ∈ Finset.range (3 * r + 1), tiltedDPBlock L ξ r a * tiltedStepMat L ξ r a a' ≤ _
      rw [show 3 * (r + 1) = 3 * r + 3 by omega, pbu_ballotColDP_add3, Nat.zero_add]
      exact Finset.sum_le_sum fun a ha => mul_le_mul (ih a)
        (tiltedStepMat_le_ballotStep3 L ξ (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)))
        (tiltedStepMat_nonneg _ _ _ _ _) (ballotColDP_nonneg _ _ _ _)

lemma tiltedDPTail_le_ballotColDP (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ m a, tiltedDPTail L ξ m a ≤ ballotColDP 0 0 (3 * (L / 3) + m) a
  | 0, a => tiltedDPBlock_le_ballotColDP L ξ (L / 3) a
  | m + 1, a' => by
      have ih := tiltedDPTail_le_ballotColDP L ξ m
      change ∑ a ∈ Finset.range (3 * (L / 3) + m + 1),
        tiltedDPTail L ξ m a * tiltedTailMat (3 * (L / 3) + m) a a' ≤ _
      rw [show 3 * (L / 3) + (m + 1) = (3 * (L / 3) + m) + 1 by omega]
      change _ ≤ ∑ a ∈ Finset.range (0 + (3 * (L / 3) + m) + 1),
        ballotColDP 0 0 (3 * (L / 3) + m) a * tiltedTailMat (0 + (3 * (L / 3) + m)) a a'
      rw [Nat.zero_add]
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (ih a) (tiltedTailMat_nonneg _ _ _)

/-- Unconditional `O(1 / √r)` bound on `tiltedSliceMass L ξ r` for every frequency `ξ`. -/
theorem tiltedSliceMass_le_inv_sqrt {L r : ℕ} (hr1 : 1 ≤ r) (ξ : ZMod (2 ^ L)) :
    tiltedSliceMass L ξ r ≤ 16 / Real.sqrt ((3 * r : ℕ) : ℝ) := by
  have h1 : tiltedSliceMass L ξ r ≤ ∑ a ∈ Finset.range (3 * r + 1), ballotColDP 0 0 (3 * r) a := by
    unfold tiltedSliceMass; exact Finset.sum_le_sum fun a _ => tiltedDPBlock_le_ballotColDP L ξ r a
  have h2 := ballotColDP_row_sum_le_shifted 0 0 (3 * r) (3 * r + 1)
  rw [shiftedBallotMass_zero_eq_posBallotMass] at h2
  exact h1.trans (h2.trans (posBallotMass_le_inv_sqrt (by omega)))

/-- Unconditional `O(1 / √L)` bound on `tiltedTransferDP L ξ` for every `L ≥ 1` and `ξ`. -/
theorem tiltedTransferDP_le_inv_sqrt {L : ℕ} (hL : 1 ≤ L) (ξ : ZMod (2 ^ L)) :
    tiltedTransferDP L ξ ≤ 16 / Real.sqrt (L : ℝ) := by
  have h1 : tiltedTransferDP L ξ ≤ ∑ a ∈ Finset.range (L + 1), ballotColDP 0 0 L a := by
    unfold tiltedTransferDP
    refine Finset.sum_le_sum fun a _ => ?_
    have hd := tiltedDPTail_le_ballotColDP L ξ (L - 3 * (L / 3)) a
    rwa [show 3 * (L / 3) + (L - 3 * (L / 3)) = L by omega] at hd
  have h2 := ballotColDP_row_sum_le_shifted 0 0 L (L + 1)
  rw [shiftedBallotMass_zero_eq_posBallotMass] at h2
  exact h1.trans (h2.trans (posBallotMass_le_inv_sqrt hL))

/-! ## 2. Shifted Ballot Harmonic Survival via High-Endpoint Raney Concatenation -/

private def pbu_appendWord (M N : ℕ) (u : Fin M → Bool) (w : Fin N → Bool) : Fin (M + N) → Bool :=
  fun i => if hi : i.1 < M then u ⟨i.1, hi⟩ else w ⟨i.1 - M, by omega⟩

private lemma pbu_appendWord_inj {M N : ℕ} :
    Function.Injective (fun p : (Fin M → Bool) × (Fin N → Bool) => pbu_appendWord M N p.1 p.2) := by
  rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ h
  ext i
  · have := congrFun h ⟨i.1, Nat.lt_add_right N i.isLt⟩
    simpa [pbu_appendWord, i.isLt] using this
  · have := congrFun h ⟨M + i.1, by omega⟩
    have hn : ¬ M + i.1 < M := by omega
    simpa [pbu_appendWord, hn, Nat.add_sub_cancel_left] using this

private lemma pbu_finOnes_append_le {M N j : ℕ} (hj : j ≤ M) (u : Fin M → Bool) (w : Fin N → Bool) :
    finOnesPrefix j (pbu_appendWord M N u w) = finOnesPrefix j u := by
  simp only [finOnesPrefix]
  refine Finset.card_bij
    (fun (i : Fin (M + N)) hi => (⟨i.1, by
      have hm := (Finset.mem_filter.mp hi).2.1
      exact lt_of_lt_of_le hm hj⟩ : Fin M))
    ?_ ?_ ?_
  · intro i hi
    have hmem := (Finset.mem_filter.mp hi).2
    have hiM : i.1 < M := lt_of_lt_of_le hmem.1 hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1, ?_⟩
    simpa [pbu_appendWord, hiM] using hmem.2
  · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i hi
    have hmem := (Finset.mem_filter.mp hi).2
    refine ⟨⟨i.1, Nat.lt_add_right N i.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1, ?_⟩, Fin.ext rfl⟩
    simpa [pbu_appendWord, i.isLt] using hmem.2

private lemma pbu_finOnes_append_add {M N k : ℕ} (hk : k ≤ N) (u : Fin M → Bool) (w : Fin N → Bool) :
    finOnesPrefix (M + k) (pbu_appendWord M N u w) = finOnesPrefix M u + finOnesPrefix k w := by
  simp only [finOnesPrefix]
  let fL : Fin M → Fin (M + N) := fun i => ⟨i.1, Nat.lt_add_right N i.isLt⟩
  let fR : Fin N → Fin (M + N) := fun j => ⟨M + j.1, by omega⟩
  have hsplit : Finset.univ.filter (fun i : Fin (M + N) => i.1 < M + k ∧ pbu_appendWord M N u w i = true) =
      (Finset.univ.filter (fun i : Fin M => i.1 < M ∧ u i = true)).image fL ∪
      (Finset.univ.filter (fun j : Fin N => j.1 < k ∧ w j = true)).image fR := by
    ext i; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hik, hw⟩
      by_cases hiM : i.1 < M
      · refine Or.inl ⟨⟨i.1, hiM⟩, ⟨hiM, ?_⟩, Fin.ext rfl⟩
        simpa [pbu_appendWord, hiM] using hw
      · have hik' : i.1 - M < k := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hiM) (Nat.add_comm M k ▸ hik)
        refine Or.inr ⟨⟨i.1 - M, Nat.lt_of_lt_of_le hik' hk⟩, ⟨hik', ?_⟩, Fin.ext ?_⟩
        · simpa [pbu_appendWord, hiM] using hw
        · dsimp [fR]; omega
    · rintro (⟨i', hi', rfl⟩ | ⟨j', hj', rfl⟩)
      · exact ⟨lt_of_lt_of_le i'.isLt (Nat.le_add_right M k), by simpa [pbu_appendWord, fL, i'.isLt] using hi'.2⟩
      · have hn : ¬ M + j'.1 < M := by omega
        refine ⟨by dsimp [fR]; exact Nat.add_lt_add_left hj'.1 M, ?_⟩
        simpa [pbu_appendWord, fR, hn, Nat.add_sub_cancel_left] using hj'.2
  have hdisj : Disjoint
      ((Finset.univ.filter (fun i : Fin M => i.1 < M ∧ u i = true)).image fL)
      ((Finset.univ.filter (fun j : Fin N => j.1 < k ∧ w j = true)).image fR) := by
    rw [Finset.disjoint_left]; intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨i', _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j', _, heq⟩
    have := congrArg Fin.val heq; dsimp [fL, fR] at this; omega
  have hfL_inj : Function.Injective fL := fun _ _ h => Fin.ext (by simpa [fL] using congrArg Fin.val h)
  have hfR_inj : Function.Injective fR := fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fR] at this; omega)
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hfL_inj, Finset.card_image_of_injective _ hfR_inj]

private lemma pbu_weight_append {M N : ℕ} (u : Fin M → Bool) (w : Fin N → Bool) :
    cramerWordWeight (pbu_appendWord M N u w) = cramerWordWeight u * cramerWordWeight w := by
  rw [cramerWordWeight_eq_pow_finOnes, cramerWordWeight_eq_pow_finOnes, cramerWordWeight_eq_pow_finOnes,
    pbu_finOnes_append_add le_rfl u w]
  have hu : finOnesPrefix M u ≤ M := finOnesPrefix_le u
  have hw : finOnesPrefix N w ≤ N := finOnesPrefix_le w
  rw [pow_add, show M + N - (finOnesPrefix M u + finOnesPrefix N w) =
    (M - finOnesPrefix M u) + (N - finOnesPrefix N w) by omega, pow_add]; ring

private lemma shifted_ballot_harmonic_survival_aux (t₀ a₀ N h_int M₀ : ℕ)
    (hN : 1 ≤ N) (hh2 : 2 ≤ h_int) (hM₀ : M₀ = 1024 * h_int ^ 2)
    (h_lt : (a₀ : ℝ) - cramerP0 * (t₀ : ℝ) < (h_int : ℝ)) :
    shiftedBallotMass t₀ a₀ N ≤ 16384 * (h_int : ℝ) / Real.sqrt (N : ℝ) := by
  have hM0_pos : 0 < M₀ := by rw [hM₀]; positivity
  have hsqrtM0 : Real.sqrt (M₀ : ℝ) = 32 * (h_int : ℝ) := by
    rw [hM₀]; push_cast
    rw [show (1024 : ℝ) * (h_int : ℝ) ^ 2 = (32 * (h_int : ℝ)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  let highPosWords : Finset (Fin M₀ → Bool) :=
    (ballotPosWords M₀).filter fun u =>
      cramerP0 * (M₀ : ℝ) + (h_int : ℝ) ≤ (finOnesPrefix M₀ u : ℝ)
  have hhigh_lb : 1 / (1024 * (h_int : ℝ)) ≤ ∑ u ∈ highPosWords, cramerWordWeight u := by
    let X : (Fin M₀ → Bool) → ℝ := fun u => (finOnesPrefix M₀ u : ℝ) - cramerP0 * (M₀ : ℝ)
    have hpos := (cramer_centered_abs_expectation_ge_inv_eight hM0_pos).2.1
    change Real.sqrt (M₀ : ℝ) / 16 ≤ ∑ w : Fin M₀ → Bool, cramerWordWeight w * max 0 (X w) at hpos
    have htail : (h_int : ℝ) ≤ ∑ w : Fin M₀ → Bool, cramerWordWeight w * (if (h_int : ℝ) ≤ X w then X w else 0) := by
      have hpt : ∀ w : Fin M₀ → Bool,
          cramerWordWeight w * (max 0 (X w) - (h_int : ℝ)) ≤
            cramerWordWeight w * (if (h_int : ℝ) ≤ X w then X w else 0) := fun w => by
        refine mul_le_mul_of_nonneg_left ?_ (cramerWordWeight_nonneg w)
        split_ifs with hx
        · rw [max_eq_right (by linarith : 0 ≤ X w)]; linarith
        · rcases le_total 0 (X w) with h0 | h0
          · rw [max_eq_right h0]; linarith
          · rw [max_eq_left h0]; linarith
      calc (h_int : ℝ) = Real.sqrt (M₀ : ℝ) / 16 - (h_int : ℝ) := by rw [hsqrtM0]; ring
        _ ≤ (∑ w, cramerWordWeight w * max 0 (X w)) - (h_int : ℝ) := by linarith only [hpos]
        _ = ∑ w, cramerWordWeight w * (max 0 (X w) - (h_int : ℝ)) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, cramerWordWeight_sum_eq_one, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun w _ => hpt w
    have hgood_hi : ∀ w : Fin M₀ → Bool,
        (if (h_int : ℝ) ≤ X w then X w else 0) ≤
          ((Finset.univ.filter (IsGoodRaneyShift hM0_pos w)).card : ℝ) := fun w => by
      split_ifs with hx
      · let k := Nat.floor (X w)
        have hk_le : (k : ℝ) ≤ X w := Nat.floor_le (by linarith)
        have hk_lt : X w < (k : ℝ) + 1 := Nat.lt_floor_add_one (X w)
        have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
        have hpow_rk : 2 ^ (M₀ + k) < 3 ^ finOnesPrefix M₀ w := by
          have h_rk_lt : ((M₀ + k : ℕ) : ℝ) * cramerP0 < (finOnesPrefix M₀ w : ℝ) := by
            dsimp [X] at hx hk_le; push_cast
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_trans (by omega : 1 ≤ h_int) (Nat.le_floor hx)
            have : (k : ℝ) * cramerP0 < (k : ℝ) := by nlinarith [cramerP0_bounds.2]
            linarith
          have hc_eq : cramerP0 * Real.log 3 = Real.log 2 := by unfold cramerP0; field_simp [hlog3.ne']
          have hlog : Real.log ((2 : ℝ) ^ (M₀ + k)) < Real.log ((3 : ℝ) ^ finOnesPrefix M₀ w) := by
            rw [Real.log_pow, Real.log_pow]
            calc ((M₀ + k : ℕ) : ℝ) * Real.log 2 = (((M₀ + k : ℕ) : ℝ) * cramerP0) * Real.log 3 := by rw [← hc_eq]; ring
              _ < (finOnesPrefix M₀ w : ℝ) * Real.log 3 := mul_lt_mul_of_pos_right h_rk_lt hlog3
          exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog
        rw [finOnesPrefix_self] at hpow_rk
        have hran : (k : ℝ) + 1 ≤ ((Finset.univ.filter (IsGoodRaneyShift hM0_pos w)).card : ℝ) := by
          exact_mod_cast irrational_raney_shift_card_lower_bound hM0_pos w k hpow_rk
        linarith
      · exact Nat.cast_nonneg _
    let shiftE : Fin M₀ → ((Fin M₀ → Bool) ≃ (Fin M₀ → Bool)) := fun s =>
      { toFun := fun w => w ∘ raneyShiftFin hM0_pos s
        invFun := fun v => v ∘ (raneyShiftFin hM0_pos s).symm
        left_inv := fun w => by ext i; simp
        right_inv := fun v => by ext i; simp }
    have h_double : (h_int : ℝ) ≤ (M₀ : ℝ) * ∑ u ∈ highPosWords, cramerWordWeight u := by
      calc (h_int : ℝ)
          ≤ ∑ w : Fin M₀ → Bool, cramerWordWeight w * (if (h_int : ℝ) ≤ X w then X w else 0) := htail
        _ ≤ ∑ w : Fin M₀ → Bool, cramerWordWeight w *
              (if (h_int : ℝ) ≤ X w then ((Finset.univ.filter (IsGoodRaneyShift hM0_pos w)).card : ℝ) else 0) :=
            Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
              (by split_ifs with hx <;> [exact (by simpa [hx] using hgood_hi w); exact le_rfl])
              (cramerWordWeight_nonneg w)
        _ = ∑ w : Fin M₀ → Bool, ∑ s : Fin M₀,
              if (h_int : ℝ) ≤ X w ∧ IsGoodRaneyShift hM0_pos w s then cramerWordWeight w else 0 := by
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hx : (h_int : ℝ) ≤ X w
            · simp only [hx, true_and, ↓reduceIte, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
              exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
            · simp [hx]
        _ = ∑ s : Fin M₀, ∑ w : Fin M₀ → Bool,
              if (h_int : ℝ) ≤ X w ∧ IsGoodRaneyShift hM0_pos w s then cramerWordWeight w else 0 := Finset.sum_comm
        _ ≤ ∑ _s : Fin M₀, ∑ u ∈ highPosWords, cramerWordWeight u := by
            refine Finset.sum_le_sum fun s _ => ?_
            rw [← Finset.sum_filter (p := fun w => (h_int : ℝ) ≤ X w ∧ IsGoodRaneyShift hM0_pos w s) (s := Finset.univ)]
            calc ∑ w ∈ Finset.univ.filter (fun w => (h_int : ℝ) ≤ X w ∧ IsGoodRaneyShift hM0_pos w s), cramerWordWeight w
                = ∑ w ∈ Finset.univ.filter (fun w => (h_int : ℝ) ≤ X w ∧ IsGoodRaneyShift hM0_pos w s),
                    cramerWordWeight (shiftE s w) := Finset.sum_congr rfl fun w _ => (cramerWordWeight_raneyShift hM0_pos s w).symm
              _ = ∑ v ∈ (Finset.univ.filter (fun w => (h_int : ℝ) ≤ X w ∧ IsGoodRaneyShift hM0_pos w s)).image (shiftE s),
                    cramerWordWeight v := (Finset.sum_image (fun _ _ _ _ h => (shiftE s).injective h)).symm
              _ ≤ ∑ u ∈ highPosWords, cramerWordWeight u := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => cramerWordWeight_nonneg _
                  intro v hv; rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
                  rw [Finset.mem_filter] at hw
                  dsimp [highPosWords]; rw [Finset.mem_filter, ballotPosWords, Finset.mem_filter]
                  refine ⟨⟨Finset.mem_univ _, fun t ht1 htr => ?_⟩, ?_⟩
                  · change 2 ^ t < 3 ^ finOnesPrefix t (w ∘ raneyShiftFin hM0_pos s)
                    rw [finOnesPrefix_raneyShift_sub hM0_pos w s htr]; exact hw.2.2 t ht1 htr
                  · have hfin_eq : finOnesPrefix M₀ (w ∘ raneyShiftFin hM0_pos s) = finOnesPrefix M₀ w := by
                      rw [finOnesPrefix_self, finOnesPrefix_self]
                      exact Finset.card_bij (fun i _ => raneyShiftFin hM0_pos s i)
                        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
                        (fun _ _ _ _ h => (raneyShiftFin hM0_pos s).injective h)
                        (fun j hj => ⟨(raneyShiftFin hM0_pos s).symm j,
                          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩,
                          (raneyShiftFin hM0_pos s).apply_symm_apply j⟩)
                    change cramerP0 * (M₀ : ℝ) + (h_int : ℝ) ≤ (finOnesPrefix M₀ (w ∘ raneyShiftFin hM0_pos s) : ℝ)
                    rw [hfin_eq]; dsimp [X] at hw; linarith [hw.2.1]
        _ = (M₀ : ℝ) * ∑ u ∈ highPosWords, cramerWordWeight u := by simp [Fintype.card_fin]
    have hM0r_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM0_pos
    have hdiv : (1 : ℝ) / (1024 * (h_int : ℝ)) = (h_int : ℝ) / (M₀ : ℝ) := by
      rw [hM₀]; push_cast; field_simp [(by positivity : (h_int : ℝ) ≠ 0)]
    rw [hdiv]; exact div_le_of_le_mul₀ hM0r_pos.le (Finset.sum_nonneg fun _ _ => cramerWordWeight_nonneg _) (by linarith)
  have hconc : (∑ u ∈ highPosWords, cramerWordWeight u) * shiftedBallotMass t₀ a₀ N ≤ posBallotMass (M₀ + N) := by
    unfold shiftedBallotMass posBallotMass; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    calc ∑ p ∈ highPosWords ×ˢ shiftedPosWords t₀ a₀ N, cramerWordWeight p.1 * cramerWordWeight p.2
        = ∑ p ∈ highPosWords ×ˢ shiftedPosWords t₀ a₀ N, cramerWordWeight (pbu_appendWord M₀ N p.1 p.2) :=
          Finset.sum_congr rfl fun p _ => (pbu_weight_append p.1 p.2).symm
      _ = ∑ z ∈ (highPosWords ×ˢ shiftedPosWords t₀ a₀ N).image (fun p => pbu_appendWord M₀ N p.1 p.2),
            cramerWordWeight z := (Finset.sum_image (fun _ _ _ _ h => pbu_appendWord_inj h)).symm
      _ ≤ ∑ z ∈ ballotPosWords (M₀ + N), cramerWordWeight z := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => cramerWordWeight_nonneg _
          intro z hz; rcases Finset.mem_image.mp hz with ⟨⟨u, w⟩, huw, rfl⟩
          rcases Finset.mem_product.mp huw with ⟨hu, hw⟩
          have hu' := Finset.mem_filter.mp hu
          have hu_pos := (Finset.mem_filter.mp hu'.1).2
          have hw_pos := (Finset.mem_filter.mp hw).2
          rw [ballotPosWords, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun j hj1 hjMN => ?_⟩
          by_cases hjM : j ≤ M₀
          · rw [pbu_finOnes_append_le hjM u w]; exact hu_pos j hj1 hjM
          · let k := j - M₀
            have hk1 : 1 ≤ k := by omega
            have hkN : k ≤ N := by omega
            have hj_eq : j = M₀ + k := by omega
            rw [hj_eq, pbu_finOnes_append_add hkN u w]
            have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
            have hc_eq : cramerP0 * Real.log 3 = Real.log 2 := by unfold cramerP0; field_simp [hlog3.ne']
            have hw_log : ((t₀ + k : ℕ) : ℝ) * cramerP0 < ((a₀ + finOnesPrefix k w : ℕ) : ℝ) := by
              have hl := Real.log_lt_log (by positivity) (by exact_mod_cast hw_pos k hk1 hkN :
                (2 : ℝ) ^ (t₀ + k) < (3 : ℝ) ^ (a₀ + finOnesPrefix k w))
              rw [Real.log_pow, Real.log_pow] at hl
              have h1 : (((t₀ + k : ℕ) : ℝ) * cramerP0) * Real.log 3 < ((a₀ + finOnesPrefix k w : ℕ) : ℝ) * Real.log 3 := by
                calc (((t₀ + k : ℕ) : ℝ) * cramerP0) * Real.log 3 = ((t₀ + k : ℕ) : ℝ) * Real.log 2 := by rw [← hc_eq]; ring
                  _ < ((a₀ + finOnesPrefix k w : ℕ) : ℝ) * Real.log 3 := hl
              exact (mul_lt_mul_iff_left₀ hlog3).mp h1
            have h_sum_lt : cramerP0 * ((M₀ + k : ℕ) : ℝ) < ((finOnesPrefix M₀ u + finOnesPrefix k w : ℕ) : ℝ) := by
              push_cast at hw_log ⊢; linarith only [hu'.2, hw_log, h_lt]
            have hlog_pow : Real.log ((2 : ℝ) ^ (M₀ + k)) < Real.log ((3 : ℝ) ^ (finOnesPrefix M₀ u + finOnesPrefix k w)) := by
              rw [Real.log_pow, Real.log_pow]
              calc ((M₀ + k : ℕ) : ℝ) * Real.log 2 = (cramerP0 * ((M₀ + k : ℕ) : ℝ)) * Real.log 3 := by rw [← hc_eq]; ring
                _ < ((finOnesPrefix M₀ u + finOnesPrefix k w : ℕ) : ℝ) * Real.log 3 :=
                    mul_lt_mul_of_pos_right h_sum_lt hlog3
            exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_pow
  have hpos_bd : posBallotMass (M₀ + N) ≤ 16 / Real.sqrt (N : ℝ) := by
    have hsqrt_le : Real.sqrt (N : ℝ) ≤ Real.sqrt ((M₀ + N : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_add_left N M₀)
    have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
    exact (posBallotMass_le_inv_sqrt (by omega)).trans
      (div_le_div_of_nonneg_left (by norm_num) hsqrtN_pos hsqrt_le)
  have hmul_le : (1 / (1024 * (h_int : ℝ))) * shiftedBallotMass t₀ a₀ N ≤ 16 / Real.sqrt (N : ℝ) :=
    (mul_le_mul_of_nonneg_right hhigh_lb (shiftedBallotMass_nonneg t₀ a₀ N)).trans (hconc.trans hpos_bd)
  have hh_pos : (0 : ℝ) < (h_int : ℝ) := by exact_mod_cast (by omega : 0 < h_int)
  have hmul' := mul_le_mul_of_nonneg_left hmul_le (by positivity : 0 ≤ 1024 * (h_int : ℝ))
  calc shiftedBallotMass t₀ a₀ N
      = (1024 * (h_int : ℝ)) * ((1 / (1024 * (h_int : ℝ))) * shiftedBallotMass t₀ a₀ N) := by
        field_simp [hh_pos.ne']
    _ ≤ (1024 * (h_int : ℝ)) * (16 / Real.sqrt (N : ℝ)) := hmul'
    _ = 16384 * (h_int : ℝ) / Real.sqrt (N : ℝ) := by ring

/-- **Shifted Ballot Harmonic Survival Bound (`Track 48A`):**
For every starting clock `(t₀, a₀)` and every horizon `N ≥ 1`,
`shiftedBallotMass t₀ a₀ N ≤ 16384 * (max 0 ((a₀ : ℝ) - cramerP0 * (t₀ : ℝ)) + 2) / Real.sqrt (N : ℝ)`. -/
theorem shifted_ballot_harmonic_survival_le (t₀ a₀ N : ℕ) (hN : 1 ≤ N) :
    shiftedBallotMass t₀ a₀ N ≤
      16384 * (max 0 ((a₀ : ℝ) - cramerP0 * (t₀ : ℝ)) + 2) / Real.sqrt (N : ℝ) := by
  let V₀ : ℝ := max 0 ((a₀ : ℝ) - cramerP0 * (t₀ : ℝ))
  let h_int : ℕ := Nat.floor V₀ + 2
  have hh2 : 2 ≤ h_int := by dsimp [h_int]; omega
  have h_lt : (a₀ : ℝ) - cramerP0 * (t₀ : ℝ) < (h_int : ℝ) := by
    have hV : V₀ < (h_int : ℝ) := by have := Nat.lt_floor_add_one V₀; dsimp [h_int]; push_cast; linarith
    exact lt_of_le_of_lt (le_max_right _ _) hV
  have haux := shifted_ballot_harmonic_survival_aux t₀ a₀ N h_int (1024 * h_int ^ 2) hN hh2 rfl h_lt
  have hh_le_V : (h_int : ℝ) ≤ V₀ + 2 := by
    have := Nat.floor_le (le_max_left 0 ((a₀ : ℝ) - cramerP0 * (t₀ : ℝ)))
    dsimp [h_int]; push_cast; linarith
  exact haux.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh_le_V (by norm_num)) (Real.sqrt_nonneg _))

end CollatzAnalytic.PositiveBallotUpperAndShiftedSurvivalBase

-- APAF Bioinformatics | PositiveBallotUpperAndShiftedSurvivalBase.lean | Approved | 2026-12-13
