/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ThreeBlockSwapFourierCore
import CollatzAnalytic.GeneralKConstantZBulkUniquenessCore
import CollatzAnalytic.SpitzerBallotRenewalAndMeanderBound
import CollatzAnalytic.Swap3DualValuationTrigBound

/-!
# Meander-Cushioned 1D `swap3Avg` Transfer Operator & Bulk Constant-`Z` Coupling (`Track 30A`)

Formalises the exact 1D Markov reduction of `swap3Avg L ξ` and its Brownian-meander
boundary-interior decomposition:
1. `tripleFactorC_active_eq_stateFactor` & `swap3Avg_eq_transfer_dp`: exact factorisation of
   `swap3Avg L ξ` into an `(L + 1)`-state non-negative 1D transfer-matrix DP (`dpBlock` / `dpTail`).
2. `IsMeanderBoundaryStrip` & `meanderBoundaryStrip_card_le_two`: isolates the width-`2` boundary
   strip `2^(3r) < 3^a ≤ 2^(3r+2)` (containing at most two exponents `a` per block `r`, directly
   controlled by `SpitzerBallotRenewalAndMeanderBound`) from `IsMeanderCushionedInterior` (`2^(3r+2) < 3^a`).
3. `dual_valuation_row_sum_le_43_div_50`: proves every cushioned interior row outside
   `3 ∣ srem (L - 3*r) (proj3Residue L ξ r a)` contracts below `43 / 50`.
4. `noncontracting_bulk_row_constant_z_coupling`: embeds 3-block bulk bad states `(L, k, r, a)`
   into `GeneralKConstantZBulkUniquenessCore` via `(L + r + 2, 2*r + 1, a + 1)`.
-/

namespace CollatzAnalytic.Swap3MeanderTransferOperatorCore

open scoped BigOperators
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.FejerCellLowPassCore
open CollatzAnalytic.ThreeBlockSwapHypercubeCore
open CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.GeneralKConstantZBulkUniquenessCore
open CollatzAnalytic.SpitzerBallotRenewalAndMeanderBound
open CollatzAnalytic.Swap3DualValuationTrigBound

private instance instNeZeroTwoPowSMTO (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Pure-State Factor Reduction & Exact 1D Transfer Operator `swap3TransferDP` -/

lemma tripleFactorC_active_eq_stateFactor {L : ℕ} {w : Fin L → Bool} (ξ : ZMod (2 ^ L))
    {r : Fin (L / 3)} (_hact : isActiveTripleB L w r.1 = true) :
    (tripleBlockSum L w r.1 = 1 →
      tripleFactorC L w ξ r = stateFactor1C L ξ r.1 (tripleOnesBefore L w r.1)) ∧
    (tripleBlockSum L w r.1 = 2 →
      tripleFactorC L w ξ r = stateFactor2C L ξ r.1 (tripleOnesBefore L w r.1)) := by
  constructor
  · intro hs
    unfold tripleFactorC tripleShiftZMod stateFactor1C
    rw [Fin.sum_univ_three]
    simp only [hs, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, eZMod_zero]
    have h1 : ξ * -((2 : ZMod (2 ^ L)) ^ (3 * r.1) * inv3ZMod L ^ (tripleOnesBefore L w r.1 + 1)) =
        -(ξ * ((2 : ZMod (2 ^ L)) ^ (3 * r.1) * inv3ZMod L ^ (tripleOnesBefore L w r.1 + 1))) := by ring
    have h3 : ξ * (-3 * ((2 : ZMod (2 ^ L)) ^ (3 * r.1) * inv3ZMod L ^ (tripleOnesBefore L w r.1 + 1))) =
        -(3 * (ξ * ((2 : ZMod (2 ^ L)) ^ (3 * r.1) * inv3ZMod L ^ (tripleOnesBefore L w r.1 + 1)))) := by ring
    rw [h1, h3]
  · intro hs
    unfold tripleFactorC tripleShiftZMod stateFactor2C
    rw [Fin.sum_univ_three]
    simp only [hs, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
      mul_zero, eZMod_zero]
    have h2 : ξ * (-2 * ((2 : ZMod (2 ^ L)) ^ (3 * r.1) * inv3ZMod L ^ (tripleOnesBefore L w r.1 + 2))) =
        -(2 * (ξ * ((2 : ZMod (2 ^ L)) ^ (3 * r.1) * inv3ZMod L ^ (tripleOnesBefore L w r.1 + 2)))) := by ring
    have h5 : ξ * (-5 * ((2 : ZMod (2 ^ L)) ^ (3 * r.1) * inv3ZMod L ^ (tripleOnesBefore L w r.1 + 2))) =
        -(5 * (ξ * ((2 : ZMod (2 ^ L)) ^ (3 * r.1) * inv3ZMod L ^ (tripleOnesBefore L w r.1 + 2)))) := by ring
    rw [h2, h5]

/-- Local 3-bit strict-ballot transition validity from `(3*r, a)`. -/
def blockValid3 (r a : ℕ) (b₀ b₁ b₂ : Bool) : Bool :=
  let v₀ := if b₀ then 1 else 0
  let v₁ := if b₁ then 1 else 0
  let v₂ := if b₂ then 1 else 0
  decide (2 ^ (3 * r + 1) < 3 ^ (a + v₀)) &&
  decide (2 ^ (3 * r + 2) < 3 ^ (a + v₀ + v₁)) &&
  decide (2 ^ (3 * r + 3) < 3 ^ (a + v₀ + v₁ + v₂))

/-- State-only triple character norm weight depending strictly on `(L, ξ, r, a)` and block bits. -/
noncomputable def blockWeight (L : ℕ) (ξ : ZMod (2 ^ L)) (r a : ℕ) (b₀ b₁ b₂ : Bool) : ℝ :=
  let s := (if b₀ then 1 else 0) + (if b₁ then 1 else 0) + (if b₂ then 1 else 0)
  if s = 1 ∧ 2 ^ (3 * r + 2) < 3 ^ a then ‖stateFactor1C L ξ r a‖
  else if s = 2 ∧ 2 ^ (3 * r + 1) < 3 ^ a then ‖stateFactor2C L ξ r a‖
  else 1

/-- Non-negative `(L + 1)`-state 1D block transfer matrix `M_r(a, a')`. -/
noncomputable def swap3StepMat (L : ℕ) (ξ : ZMod (2 ^ L)) (r a a' : ℕ) : ℝ :=
  ∑ t : Bool × Bool × Bool,
    if blockValid3 r a t.1 t.2.1 t.2.2 = true ∧
        a + (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0) = a'
    then blockWeight L ξ r a t.1 t.2.1 t.2.2 else 0

/-- 1-bit tail transition matrix for remainder positions `3 * (L / 3) ≤ t < L`. -/
def swap3TailMat (t a a' : ℕ) : ℝ :=
  ∑ b : Bool, if 2 ^ (t + 1) < 3 ^ (a + if b then 1 else 0) ∧ a + (if b then 1 else 0) = a'
    then (1 : ℝ) else 0

/-- Forward 1D Markov DP state vector after `k` 3-bit blocks. -/
noncomputable def dpBlock (L : ℕ) (ξ : ZMod (2 ^ L)) : ℕ → ℕ → ℝ
  | 0, a => if a = 0 then 1 else 0
  | k + 1, a' => ∑ a ∈ Finset.range (3 * k + 1), dpBlock L ξ k a * swap3StepMat L ξ k a a'

/-- Forward 1D tail DP state vector for `m` remaining single-bit steps after `3 * (L / 3)`. -/
noncomputable def dpTail (L : ℕ) (ξ : ZMod (2 ^ L)) : ℕ → ℕ → ℝ
  | 0, a => dpBlock L ξ (L / 3) a
  | m + 1, a' => ∑ a ∈ Finset.range (3 * (L / 3) + m + 1),
      dpTail L ξ m a * swap3TailMat (3 * (L / 3) + m) a a'

/-- Exact total 1D DP mass `swap3TransferDP L ξ` equal to `|ballotWords L| * swap3Avg L ξ`. -/
noncomputable def swap3TransferDP (L : ℕ) (ξ : ZMod (2 ^ L)) : ℝ :=
  ∑ a ∈ Finset.range (L + 1), dpTail L ξ (L - 3 * (L / 3)) a

private lemma prod_activeTripleSet_eq_prod_blockWeight {L : ℕ} (ξ : ZMod (2 ^ L))
    (w : Fin L → Bool) :
    (∏ r ∈ activeTripleSet L w, ‖tripleFactorC L w ξ r‖) =
      ∏ r : Fin (L / 3), blockWeight L ξ r.1 (tripleOnesBefore L w r.1)
        (w ⟨3 * r.1, by omega⟩) (w ⟨3 * r.1 + 1, by omega⟩) (w ⟨3 * r.1 + 2, by omega⟩) := by
  unfold activeTripleSet
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun r _ => ?_
  have h3 : 3 * r.1 + 2 < L := by omega
  by_cases hact : isActiveTripleB L w r.1 = true
  · simp only [hact, ↓reduceIte]
    have ha := tripleFactorC_active_eq_stateFactor ξ hact
    have hact' := hact
    unfold isActiveTripleB at hact'
    simp only [h3, ↓reduceDIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hact'
    unfold blockWeight
    have hs_eq : (if w ⟨3 * r.1, by omega⟩ then 1 else 0) +
        (if w ⟨3 * r.1 + 1, by omega⟩ then 1 else 0) +
        (if w ⟨3 * r.1 + 2, h3⟩ then 1 else 0) = tripleBlockSum L w r.1 := by
      unfold tripleBlockSum; simp [h3]
    rw [hs_eq]
    rcases hact' with ⟨hs1, hgt2⟩ | ⟨hs2, hgt1⟩
    · have hs_t1 : tripleBlockSum L w r.1 = 1 := by unfold tripleBlockSum; simp [h3, hs1]
      rw [hs_t1]; simp only [hgt2, and_self, ↓reduceIte, ha.1 hs_t1]
    · have hs_t2 : tripleBlockSum L w r.1 = 2 := by unfold tripleBlockSum; simp [h3, hs2]
      rw [hs_t2]; simp only [show (2 : ℕ) ≠ 1 by decide, hgt1, false_and, ↓reduceIte, and_self, ha.2 hs_t2]
  · have hactf : isActiveTripleB L w r.1 = false := Bool.eq_false_iff.mpr hact
    simp only [hactf, Bool.false_eq_true, ↓reduceIte]
    unfold isActiveTripleB at hactf
    simp only [h3, ↓reduceDIte, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
      decide_eq_false_iff_not, ne_eq] at hactf
    unfold blockWeight
    by_cases h1 : (if w ⟨3 * r.1, by omega⟩ then 1 else 0) +
        (if w ⟨3 * r.1 + 1, by omega⟩ then 1 else 0) +
        (if w ⟨3 * r.1 + 2, h3⟩ then 1 else 0) = 1 ∧ 2 ^ (3 * r.1 + 2) < 3 ^ tripleOnesBefore L w r.1
    · exfalso; rcases hactf.1 with hne | hle; exact hne h1.1; exact hle h1.2
    · by_cases h2 : (if w ⟨3 * r.1, by omega⟩ then 1 else 0) +
          (if w ⟨3 * r.1 + 1, by omega⟩ then 1 else 0) +
          (if w ⟨3 * r.1 + 2, h3⟩ then 1 else 0) = 2 ∧ 2 ^ (3 * r.1 + 1) < 3 ^ tripleOnesBefore L w r.1
      · exfalso; rcases hactf.2 with hne | hle; exact hne h2.1; exact hle h2.2
      · simp only [h1, h2, ↓reduceIte]

private lemma swap3Avg_eq_ballotWords_sum (L : ℕ) (ξ : ZMod (2 ^ L)) :
    swap3Avg L ξ = (∑ w ∈ ballotWords L, ∏ r ∈ activeTripleSet L w, ‖tripleFactorC L w ξ r‖) /
      ((ballotWords L).card : ℝ) := by
  unfold swap3Avg
  have hfib : ∀ w₀ ∈ canonBallotWords3 L,
      ((fiberFinset3 L w₀).card : ℝ) * (∏ r ∈ activeTripleSet L w₀, ‖tripleFactorC L w₀ ξ r‖) =
        ∑ w ∈ fiberFinset3 L w₀, ∏ r ∈ activeTripleSet L w, ‖tripleFactorC L w ξ r‖ := by
    intro w₀ _
    have hconst : ∀ w ∈ fiberFinset3 L w₀,
        (∏ r ∈ activeTripleSet L w, ‖tripleFactorC L w ξ r‖) =
          ∏ r ∈ activeTripleSet L w₀, ‖tripleFactorC L w₀ ξ r‖ := by
      intro w hw
      have hcw : canonWord3 L w = w₀ := (Finset.mem_filter.mp hw).2
      rw [prod_activeTripleSet_eq_prod_blockWeight, prod_activeTripleSet_eq_prod_blockWeight]
      refine Finset.prod_congr rfl fun r _ => ?_
      have h3 : 3 * r.1 + 2 < L := by omega
      have ha_eq : tripleOnesBefore L w r.1 = tripleOnesBefore L w₀ r.1 := by
        rw [← hcw, tripleOnesBefore_canonWord3]
      have hs_eq : (if w ⟨3 * r.1, by omega⟩ then 1 else 0) +
          (if w ⟨3 * r.1 + 1, by omega⟩ then 1 else 0) +
          (if w ⟨3 * r.1 + 2, h3⟩ then 1 else 0) =
          (if w₀ ⟨3 * r.1, by omega⟩ then 1 else 0) +
          (if w₀ ⟨3 * r.1 + 1, by omega⟩ then 1 else 0) +
          (if w₀ ⟨3 * r.1 + 2, h3⟩ then 1 else 0) := by
        rw [← hcw]; exact (canonWord3_sum3 w h3).symm
      unfold blockWeight
      rw [ha_eq, hs_eq]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  calc ∑ w₀ ∈ canonBallotWords3 L,
        ((fiberFinset3 L w₀).card : ℝ) * ∏ r ∈ activeTripleSet L w₀, ‖tripleFactorC L w₀ ξ r‖
      = ∑ w₀ ∈ canonBallotWords3 L,
          ∑ w ∈ fiberFinset3 L w₀, ∏ r ∈ activeTripleSet L w, ‖tripleFactorC L w ξ r‖ :=
          Finset.sum_congr rfl hfib
    _ = ∑ w ∈ (canonBallotWords3 L).biUnion (fiberFinset3 L),
          ∏ r ∈ activeTripleSet L w, ‖tripleFactorC L w ξ r‖ := by
          rw [Finset.sum_biUnion]
          intro w₁ _ w₂ _ hne; exact fiberFinset3_disjoint_of_ne hne
    _ = ∑ w ∈ ballotWords L, ∏ r ∈ activeTripleSet L w, ‖tripleFactorC L w ξ r‖ := by
          rw [← ballotWords_eq_biUnion_canon3]

private lemma swap3_onesTotal_le_len {m : ℕ} (p : Fin m → Bool) :
    onesTotal m (extendWord m p) ≤ m := by
  unfold onesTotal
  exact le_trans (Finset.card_filter_le _ _) (by simp)

private lemma dpBlock_eq_prefix_sum (L : ℕ) (ξ : ZMod (2 ^ L)) (k a : ℕ) :
    dpBlock L ξ k a =
      ∑ p ∈ (Finset.univ : Finset (Fin (3 * k) → Bool)).filter
          (fun p => ballotValidH 1 1 (3 * k) p ∧ onesTotal (3 * k) (extendWord (3 * k) p) = a),
        ∏ r : Fin k, blockWeight L ξ r.1 (tripleOnesBefore (3 * k) p r.1)
          (p ⟨3 * r.1, by omega⟩) (p ⟨3 * r.1 + 1, by omega⟩) (p ⟨3 * r.1 + 2, by omega⟩) := by
  induction k generalizing a with
  | zero =>
    have hun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext p; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim _ _
    have hbal0 : ballotValidH 1 1 0 Fin.elim0 := fun t => Fin.elim0 t
    have hones0 : onesTotal 0 (extendWord 0 Fin.elim0) = 0 := by simp [onesTotal]
    by_cases ha0 : a = 0
    · subst ha0
      have hfil : ((Finset.univ : Finset (Fin 0 → Bool)).filter
          (fun p => ballotValidH 1 1 0 p ∧ onesTotal 0 (extendWord 0 p) = 0)) = {Fin.elim0} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ => Subsingleton.elim _ _, fun h => h ▸ ⟨hbal0, hones0⟩⟩
      simp [dpBlock, hfil]
    · have hfil : ((Finset.univ : Finset (Fin 0 → Bool)).filter
          (fun p => ballotValidH 1 1 0 p ∧ onesTotal 0 (extendWord 0 p) = a)) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨_, heq⟩
        have hs : p = Fin.elim0 := Subsingleton.elim _ _
        subst hs; rw [hones0] at heq; exact ha0 heq.symm
      simp [dpBlock, ha0, hfil]
  | succ k ih =>
    let splitMap : (Fin (3 * (k + 1)) → Bool) → (Fin (3 * k) → Bool) × (Bool × Bool × Bool) :=
      fun w => (fun i => w ⟨i.1, by omega⟩, (w ⟨3 * k, by omega⟩, w ⟨3 * k + 1, by omega⟩, w ⟨3 * k + 2, by omega⟩))
    let joinMap : (Fin (3 * k) → Bool) × (Bool × Bool × Bool) → (Fin (3 * (k + 1)) → Bool) :=
      fun ⟨p, b0, b1, b2⟩ i =>
        if hi : i.1 < 3 * k then p ⟨i.1, hi⟩
        else if i.1 = 3 * k then b0 else if i.1 = 3 * k + 1 then b1 else b2
    have hpre_join : ∀ p b0 b1 b2,
        onesTotal (3 * k) (extendWord (3 * (k + 1)) (joinMap (p, (b0, b1, b2)))) =
          onesTotal (3 * k) (extendWord (3 * k) p) := fun p b0 b1 b2 =>
      onesTotal_extendWord_congr _ _ (by omega) (by omega) (fun j hj => by simp [joinMap, hj])
    have hsum_join : ∀ p b0 b1 b2,
        onesTotal (3 * (k + 1)) (extendWord (3 * (k + 1)) (joinMap (p, (b0, b1, b2)))) =
          onesTotal (3 * k) (extendWord (3 * k) p) + (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) := by
      intro p b0 b1 b2
      conv_lhs => arg 1; rw [show 3 * (k + 1) = 3 * k + 3 by omega]
      rw [onesTotal_succ, onesTotal_succ, onesTotal_succ, hpre_join]
      simp [extendWord, show 3 * k < 3 * (k + 1) by omega, show 3 * k + 1 < 3 * (k + 1) by omega,
        show 3 * k + 2 < 3 * (k + 1) by omega, joinMap, show ¬(3 * k + 1 < 3 * k) by omega,
        show ¬(3 * k + 2 < 3 * k) by omega, Nat.add_assoc]
    let FilterAll := (Finset.univ : Finset (Fin (3 * (k + 1)) → Bool)).filter
      (fun w => ballotValidH 1 1 (3 * (k + 1)) w ∧ onesTotal (3 * (k + 1)) (extendWord (3 * (k + 1)) w) = a)
    let PreSet (ap : ℕ) := (Finset.univ : Finset (Fin (3 * k) → Bool)).filter
      (fun p => ballotValidH 1 1 (3 * k) p ∧ onesTotal (3 * k) (extendWord (3 * k) p) = ap)
    let GoodB (ap : ℕ) := (Finset.univ : Finset (Bool × Bool × Bool)).filter
      (fun t => blockValid3 k ap t.1 t.2.1 t.2.2 = true ∧
        ap + (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0) = a)
    have hpart : FilterAll = (Finset.range (3 * k + 1)).biUnion (fun ap =>
        (PreSet ap).biUnion (fun p => (GoodB ap).image (fun t => joinMap (p, t)))) := by
      ext w
      simp only [FilterAll, PreSet, GoodB, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hbv, hones_w⟩
        let p := (splitMap w).1
        let t := (splitMap w).2
        let ap := onesTotal (3 * k) (extendWord (3 * k) p)
        have hap_le : ap < 3 * k + 1 := Nat.lt_succ_of_le (swap3_onesTotal_le_len p)
        have hp_mem : ballotValidH 1 1 (3 * k) p := fun idx => by
          have ho : onesTotal (idx.1 + 1) (extendWord (3 * k) p) =
              onesTotal (idx.1 + 1) (extendWord (3 * (k + 1)) w) :=
            onesTotal_extendWord_congr p w (by omega) (by omega) (fun j _ => by simp [p, splitMap])
          rw [ho]; exact hbv ⟨idx.1, by omega⟩
        have hjoin_eq : joinMap (p, t) = w := by
          ext i
          by_cases h0 : i.1 < 3 * k
          · simp [joinMap, h0, p, splitMap]
          · by_cases h1 : i.1 = 3 * k
            · have hi_eq : (⟨3 * k, by omega⟩ : Fin (3 * (k + 1))) = i := Fin.ext h1.symm
              simp [joinMap, h1, t, splitMap, hi_eq]
            · by_cases h2 : i.1 = 3 * k + 1
              · have hi_eq : (⟨3 * k + 1, by omega⟩ : Fin (3 * (k + 1))) = i := Fin.ext h2.symm
                simp [joinMap, h2, t, splitMap, hi_eq]
              · have hi3 : i.1 = 3 * k + 2 := by have := i.2; omega
                have hi_eq : (⟨3 * k + 2, by omega⟩ : Fin (3 * (k + 1))) = i := Fin.ext hi3.symm
                simp [joinMap, h0, h1, h2, t, splitMap, hi_eq]
        have ht_valid : blockValid3 k ap t.1 t.2.1 t.2.2 = true := by
          have hb0 := hbv ⟨3 * k, by omega⟩
          have hb1 := hbv ⟨3 * k + 1, by omega⟩
          have hb2 := hbv ⟨3 * k + 2, by omega⟩
          have hpre_eq : onesTotal (3 * k) (extendWord (3 * (k + 1)) w) = ap := by
            rw [← hjoin_eq]; exact hpre_join p t.1 t.2.1 t.2.2
          have ho1 : onesTotal (3 * k + 1) (extendWord (3 * (k + 1)) w) = ap + (if t.1 then 1 else 0) := by
            rw [onesTotal_succ, hpre_eq]; simp [extendWord, show 3 * k < 3 * (k + 1) by omega, t, splitMap]
          have ho2 : onesTotal (3 * k + 2) (extendWord (3 * (k + 1)) w) = ap + (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) := by
            rw [onesTotal_succ, ho1]; simp [extendWord, show 3 * k + 1 < 3 * (k + 1) by omega, t, splitMap, Nat.add_assoc]
          have ho3 : onesTotal (3 * k + 3) (extendWord (3 * (k + 1)) w) = ap + (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0) := by
            rw [onesTotal_succ, ho2]; simp [extendWord, show 3 * k + 2 < 3 * (k + 1) by omega, t, splitMap, Nat.add_assoc]
          simp only [Nat.mul_one] at hb0 hb1 hb2
          rw [show 3 * k + 1 + 1 = 3 * k + 2 by omega] at hb1
          rw [show 3 * k + 2 + 1 = 3 * k + 3 by omega] at hb2
          rw [ho1] at hb0; rw [ho2] at hb1; rw [ho3] at hb2
          unfold blockValid3; dsimp only
          rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
          exact ⟨⟨hb0, hb1⟩, hb2⟩
        have ht_sum : ap + (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0) = a := by
          rw [← hones_w, ← hjoin_eq]; exact (hsum_join p t.1 t.2.1 t.2.2).symm
        exact ⟨ap, hap_le, p, ⟨hp_mem, rfl⟩, t, ⟨ht_valid, ht_sum⟩, hjoin_eq⟩
      · rintro ⟨ap, _, p, ⟨hp_mem, rfl⟩, t, ⟨ht_valid, ht_sum⟩, rfl⟩
        refine ⟨fun idx => ?_, ?_⟩
        · by_cases hidx : idx.1 < 3 * k
          · have ho : onesTotal (idx.1 + 1) (extendWord (3 * (k + 1)) (joinMap (p, t))) =
                onesTotal (idx.1 + 1) (extendWord (3 * k) p) :=
              onesTotal_extendWord_congr _ p (by omega) (by omega) (fun j _ => by simp [joinMap, show j < 3 * k by omega])
            rw [ho]; exact hp_mem ⟨idx.1, hidx⟩
          · unfold blockValid3 at ht_valid
            simp only [Bool.and_eq_true, decide_eq_true_eq] at ht_valid
            have h0 : extendWord (3 * (k + 1)) (joinMap (p, t)) (3 * k) = t.1 := by
              simp [extendWord, show 3 * k < 3 * (k + 1) by omega, joinMap]
            have h1 : extendWord (3 * (k + 1)) (joinMap (p, t)) (3 * k + 1) = t.2.1 := by
              simp [extendWord, show 3 * k + 1 < 3 * (k + 1) by omega, joinMap, show ¬(3 * k + 1 < 3 * k) by omega]
            have h2 : extendWord (3 * (k + 1)) (joinMap (p, t)) (3 * k + 2) = t.2.2 := by
              simp [extendWord, show 3 * k + 2 < 3 * (k + 1) by omega, joinMap, show ¬(3 * k + 2 < 3 * k) by omega]
            simp only [Nat.mul_one]
            rcases (by omega : idx.1 = 3 * k ∨ idx.1 = 3 * k + 1 ∨ idx.1 = 3 * k + 2) with h | h | h
            · rw [h, onesTotal_succ, hpre_join, h0]; exact ht_valid.1.1
            · rw [h, show 3 * k + 1 + 1 = 3 * k + 2 by omega, onesTotal_succ, onesTotal_succ, hpre_join, h0, h1]
              simpa [Nat.add_assoc] using ht_valid.1.2
            · rw [h, show 3 * k + 2 + 1 = 3 * k + 3 by omega, onesTotal_succ, onesTotal_succ, onesTotal_succ, hpre_join, h0, h1, h2]
              simpa [Nat.add_assoc] using ht_valid.2
        · rw [hsum_join]; exact ht_sum
    change ∑ ap ∈ Finset.range (3 * k + 1), dpBlock L ξ k ap * swap3StepMat L ξ k ap a =
      ∑ p ∈ FilterAll, ∏ r : Fin (k + 1), blockWeight L ξ r.1 (tripleOnesBefore (3 * (k + 1)) p r.1)
        (p ⟨3 * r.1, by omega⟩) (p ⟨3 * r.1 + 1, by omega⟩) (p ⟨3 * r.1 + 2, by omega⟩)
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun ap _ => ?_
      rw [ih ap, Finset.sum_biUnion, Finset.sum_mul]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hap_eq : onesTotal (3 * k) (extendWord (3 * k) p) = ap := (Finset.mem_filter.mp hp).2.2
        rw [Finset.sum_image]
        · have hterm_t : ∀ t : Bool × Bool × Bool,
              (∏ r : Fin (k + 1), blockWeight L ξ r.1 (tripleOnesBefore (3 * (k + 1)) (joinMap (p, t)) r.1)
                (joinMap (p, t) ⟨3 * r.1, by omega⟩) (joinMap (p, t) ⟨3 * r.1 + 1, by omega⟩)
                (joinMap (p, t) ⟨3 * r.1 + 2, by omega⟩)) =
              (∏ r : Fin k, blockWeight L ξ r.1 (tripleOnesBefore (3 * k) p r.1)
                (p ⟨3 * r.1, by omega⟩) (p ⟨3 * r.1 + 1, by omega⟩) (p ⟨3 * r.1 + 2, by omega⟩)) *
                blockWeight L ξ k ap t.1 t.2.1 t.2.2 := by
            intro t
            rw [Fin.prod_univ_castSucc]
            congr 1
            · refine Finset.prod_congr rfl fun r _ => ?_
              have ho_eq : tripleOnesBefore (3 * (k + 1)) (joinMap (p, t)) r.1 = tripleOnesBefore (3 * k) p r.1 :=
                onesTotal_extendWord_congr _ p (by omega) (by omega) (fun j _ => by simp [joinMap, show j < 3 * k by omega])
              simp [ho_eq, joinMap, show 3 * r.1 < 3 * k by omega,
                show 3 * r.1 + 1 < 3 * k by omega, show 3 * r.1 + 2 < 3 * k by omega]
            · simp only [Fin.val_last, tripleOnesBefore, hpre_join, hap_eq, joinMap,
                show ¬(3 * k < 3 * k) by omega, show ¬(3 * k + 1 < 3 * k) by omega,
                show ¬(3 * k + 2 < 3 * k) by omega, show ¬(3 * k + 1 = 3 * k) by omega,
                show ¬(3 * k + 2 = 3 * k) by omega, show ¬(3 * k + 2 = 3 * k + 1) by omega, ↓reduceDIte, ↓reduceIte]
          simp_rw [hterm_t, ← Finset.mul_sum]
          congr 1
          unfold swap3StepMat
          rw [← Finset.sum_filter]
        · intro t₁ _ t₂ _ heq
          have hb0 := congrFun heq ⟨3 * k, by omega⟩
          have hb1 := congrFun heq ⟨3 * k + 1, by omega⟩
          have hb2 := congrFun heq ⟨3 * k + 2, by omega⟩
          simp [joinMap, show ¬(3 * k + 1 < 3 * k) by omega, show ¬(3 * k + 2 < 3 * k) by omega] at hb0 hb1 hb2
          ext <;> simp [hb0, hb1, hb2]
      · intro p₁ _ p₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro w hw1 hw2
        rcases Finset.mem_image.mp hw1 with ⟨t₁, _, rfl⟩; rcases Finset.mem_image.mp hw2 with ⟨t₂, _, heq⟩
        apply hne; ext i; simpa [joinMap, i.2] using (congrFun heq ⟨i.1, by omega⟩).symm
    · intro ap₁ _ ap₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro w hw1 hw2
      rcases Finset.mem_biUnion.mp hw1 with ⟨p₁, hp1, hw1'⟩; rcases Finset.mem_image.mp hw1' with ⟨t₁, ht1, rfl⟩
      rcases Finset.mem_biUnion.mp hw2 with ⟨p₂, hp2, hw2'⟩; rcases Finset.mem_image.mp hw2' with ⟨t₂, ht2, heq⟩
      have h0 : onesTotal (3 * k) (extendWord (3 * (k + 1)) (joinMap (p₁, t₁))) =
          onesTotal (3 * k) (extendWord (3 * (k + 1)) (joinMap (p₂, t₂))) :=
        congrArg (fun w => onesTotal (3 * k) (extendWord (3 * (k + 1)) w)) heq.symm
      rw [hpre_join, hpre_join, (Finset.mem_filter.mp hp1).2.2, (Finset.mem_filter.mp hp2).2.2] at h0
      exact hne h0

private lemma dpTail_eq_tail_sum (L : ℕ) (ξ : ZMod (2 ^ L)) (m a : ℕ) :
    dpTail L ξ m a =
      ∑ p ∈ (Finset.univ : Finset (Fin (3 * (L / 3) + m) → Bool)).filter
          (fun p => ballotValidH 1 1 (3 * (L / 3) + m) p ∧
            onesTotal (3 * (L / 3) + m) (extendWord (3 * (L / 3) + m) p) = a),
        ∏ r : Fin (L / 3), blockWeight L ξ r.1 (tripleOnesBefore (3 * (L / 3) + m) p r.1)
          (p ⟨3 * r.1, by omega⟩) (p ⟨3 * r.1 + 1, by omega⟩) (p ⟨3 * r.1 + 2, by omega⟩) := by
  induction m generalizing a with
  | zero =>
    simpa [dpTail] using dpBlock_eq_prefix_sum L ξ (L / 3) a
  | succ m ih =>
    let K := 3 * (L / 3) + m
    let splitMap : (Fin (K + 1) → Bool) → (Fin K → Bool) × Bool :=
      fun w => (fun i => w ⟨i.1, by omega⟩, w ⟨K, by omega⟩)
    let joinMap : (Fin K → Bool) × Bool → (Fin (K + 1) → Bool) :=
      fun ⟨p, b⟩ i => if hi : i.1 < K then p ⟨i.1, hi⟩ else b
    have hpre_join : ∀ p b, onesTotal K (extendWord (K + 1) (joinMap (p, b))) = onesTotal K (extendWord K p) :=
      fun p b => onesTotal_extendWord_congr _ p (by omega) (by omega) (fun j hj => by simp [joinMap, hj])
    have hsum_join : ∀ p b, onesTotal (K + 1) (extendWord (K + 1) (joinMap (p, b))) =
        onesTotal K (extendWord K p) + (if b then 1 else 0) := fun p b => by
      rw [onesTotal_succ, hpre_join]; simp [extendWord, joinMap]
    let FilterAll := (Finset.univ : Finset (Fin (K + 1) → Bool)).filter
      (fun w => ballotValidH 1 1 (K + 1) w ∧ onesTotal (K + 1) (extendWord (K + 1) w) = a)
    let PreSet (ap : ℕ) := (Finset.univ : Finset (Fin K → Bool)).filter
      (fun p => ballotValidH 1 1 K p ∧ onesTotal K (extendWord K p) = ap)
    let GoodB (ap : ℕ) := (Finset.univ : Finset Bool).filter
      (fun b => 2 ^ (K + 1) < 3 ^ (ap + if b then 1 else 0) ∧ ap + (if b then 1 else 0) = a)
    have hpart : FilterAll = (Finset.range (K + 1)).biUnion (fun ap =>
        (PreSet ap).biUnion (fun p => (GoodB ap).image (fun b => joinMap (p, b)))) := by
      ext w
      simp only [FilterAll, PreSet, GoodB, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hbv, hones_w⟩
        let p := (splitMap w).1; let b := (splitMap w).2
        let ap := onesTotal K (extendWord K p)
        have hjoin_eq : joinMap (p, b) = w := by
          ext i
          by_cases h0 : i.1 < K
          · simp [joinMap, h0, p, splitMap]
          · have hi_eq : i.1 = K := by have := i.2; omega
            have hfeq : (⟨K, by omega⟩ : Fin (K + 1)) = i := Fin.ext hi_eq.symm
            simp [joinMap, h0, b, splitMap, hfeq]
        have hbt := hbv ⟨K, by omega⟩
        have hpre_eq : onesTotal K (extendWord (K + 1) w) = ap := by
          rw [← hjoin_eq]; exact hpre_join p b
        have ho_step : onesTotal (K + 1) (extendWord (K + 1) w) = ap + (if b then 1 else 0) := by
          rw [onesTotal_succ, hpre_eq]; simp [extendWord, show K < K + 1 by omega, b, splitMap]
        simp only [Nat.mul_one] at hbt
        have hbt' : 2 ^ (K + 1) < 3 ^ onesTotal (K + 1) (extendWord (K + 1) w) := by
          simpa [K] using hbt
        rw [ho_step] at hbt'
        refine ⟨ap, Nat.lt_succ_of_le (swap3_onesTotal_le_len p), p, ⟨fun idx => ?_, rfl⟩, b,
          ⟨hbt', by rw [← hones_w, ← ho_step]⟩, hjoin_eq⟩
        have ho : onesTotal (idx.1 + 1) (extendWord K p) = onesTotal (idx.1 + 1) (extendWord (K + 1) w) :=
          onesTotal_extendWord_congr p w (by omega) (by omega) (fun j _ => by simp [p, splitMap])
        rw [ho]; exact hbv ⟨idx.1, by omega⟩
      · rintro ⟨ap, _, p, ⟨hp_mem, rfl⟩, b, ⟨hb_val, hb_sum⟩, rfl⟩
        refine ⟨fun idx => ?_, by rw [hsum_join]; exact hb_sum⟩
        by_cases hidx : idx.1 < K
        · have ho : onesTotal (idx.1 + 1) (extendWord (K + 1) (joinMap (p, b))) =
              onesTotal (idx.1 + 1) (extendWord K p) :=
            onesTotal_extendWord_congr _ p (by omega) (by omega) (fun j _ => by simp [joinMap, show j < K by omega])
          rw [ho]; exact hp_mem ⟨idx.1, hidx⟩
        · have hidx_eq : idx.1 = K := by have := idx.2; dsimp [K] at this ⊢; omega
          rw [hidx_eq, hsum_join]; simpa only [Nat.mul_one] using hb_val
    change ∑ ap ∈ Finset.range (K + 1), dpTail L ξ m ap * swap3TailMat K ap a =
      ∑ p ∈ (Finset.univ : Finset (Fin (3 * (L / 3) + (m + 1)) → Bool)).filter
          (fun p => ballotValidH 1 1 (3 * (L / 3) + (m + 1)) p ∧
            onesTotal (3 * (L / 3) + (m + 1)) (extendWord (3 * (L / 3) + (m + 1)) p) = a),
        ∏ r : Fin (L / 3), blockWeight L ξ r.1 (tripleOnesBefore (3 * (L / 3) + (m + 1)) p r.1)
          (p ⟨3 * r.1, by omega⟩) (p ⟨3 * r.1 + 1, by omega⟩) (p ⟨3 * r.1 + 2, by omega⟩)
    have hrw_bij : (∑ p ∈ FilterAll, ∏ r : Fin (L / 3), blockWeight L ξ r.1 (tripleOnesBefore (K + 1) p r.1)
          (p ⟨3 * r.1, by omega⟩) (p ⟨3 * r.1 + 1, by omega⟩) (p ⟨3 * r.1 + 2, by omega⟩)) =
        ∑ p ∈ (Finset.univ : Finset (Fin (3 * (L / 3) + (m + 1)) → Bool)).filter
            (fun p => ballotValidH 1 1 (3 * (L / 3) + (m + 1)) p ∧
              onesTotal (3 * (L / 3) + (m + 1)) (extendWord (3 * (L / 3) + (m + 1)) p) = a),
          ∏ r : Fin (L / 3), blockWeight L ξ r.1 (tripleOnesBefore (3 * (L / 3) + (m + 1)) p r.1)
            (p ⟨3 * r.1, by omega⟩) (p ⟨3 * r.1 + 1, by omega⟩) (p ⟨3 * r.1 + 2, by omega⟩) := by
      refine Finset.sum_bij
          (fun p _ => (fun (i : Fin (3 * (L / 3) + (m + 1))) => p ⟨i.1, by dsimp [K]; omega⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [FilterAll, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have ho_eq : ∀ n (hn1 : n ≤ K + 1) (hn2 : n ≤ 3 * (L / 3) + (m + 1)),
            onesTotal n (extendWord (K + 1) p) =
              onesTotal n (extendWord (3 * (L / 3) + (m + 1))
                (fun i => p ⟨i.1, by dsimp [K]; omega⟩)) :=
          fun n hn1 hn2 => onesTotal_extendWord_congr p _ hn1 hn2 (fun _ _ => rfl)
        refine ⟨fun idx => ?_, ?_⟩
        · rw [← ho_eq (idx.1 + 1) (by omega) (by omega)]; exact hp.1 ⟨idx.1, by dsimp [K]; omega⟩
        · rw [← ho_eq (3 * (L / 3) + (m + 1)) (by dsimp [K]; omega) le_rfl]; exact hp.2
      · intro p₁ _ p₂ _ heq; ext i; exact congrFun heq ⟨i.1, by dsimp [K]; omega⟩
      · intro q hq
        simp only [FilterAll, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        refine ⟨fun (i : Fin (K + 1)) => q ⟨i.1, by dsimp [K]; omega⟩, ⟨fun idx => ?_, ?_⟩, ?_⟩
        · have ho : onesTotal (idx.1 + 1) (extendWord (K + 1) (fun (i : Fin (K + 1)) => q ⟨i.1, by dsimp [K]; omega⟩)) =
              onesTotal (idx.1 + 1) (extendWord (3 * (L / 3) + (m + 1)) q) :=
            onesTotal_extendWord_congr _ q (by omega) (by omega) (fun _ _ => rfl)
          rw [ho]; exact hq.1 ⟨idx.1, by omega⟩
        · have ho : onesTotal (K + 1) (extendWord (K + 1) (fun (i : Fin (K + 1)) => q ⟨i.1, by dsimp [K]; omega⟩)) =
              onesTotal (3 * (L / 3) + (m + 1)) (extendWord (3 * (L / 3) + (m + 1)) q) := by
            have h1 := onesTotal_extendWord_congr (fun (i : Fin (K + 1)) => q ⟨i.1, by dsimp [K]; omega⟩) q
              le_rfl (by dsimp [K]; omega) (fun _ _ => rfl)
            calc onesTotal (K + 1) _ = onesTotal (K + 1) (extendWord (3 * (L / 3) + (m + 1)) q) := h1
              _ = _ := by rw [show K + 1 = 3 * (L / 3) + (m + 1) by dsimp [K]; omega]
          rw [ho]; exact hq.2
        · ext i; rfl
      · intro p _; refine Finset.prod_congr rfl fun r _ => ?_
        have ho : tripleOnesBefore (K + 1) p r.1 =
            tripleOnesBefore (3 * (L / 3) + (m + 1)) (fun (i : Fin (3 * (L / 3) + (m + 1))) => p ⟨i.1, by dsimp [K]; omega⟩) r.1 :=
          onesTotal_extendWord_congr p _ (by dsimp [K]; omega) (by omega) (fun _ _ => rfl)
        simp [ho]
    rw [← hrw_bij, hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun ap _ => ?_
      rw [ih ap, Finset.sum_biUnion, Finset.sum_mul]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hap_eq : onesTotal K (extendWord K p) = ap := (Finset.mem_filter.mp hp).2.2
        rw [Finset.sum_image]
        · have hterm_b : ∀ b : Bool,
              (∏ r : Fin (L / 3), blockWeight L ξ r.1 (tripleOnesBefore (K + 1) (joinMap (p, b)) r.1)
                (joinMap (p, b) ⟨3 * r.1, by omega⟩) (joinMap (p, b) ⟨3 * r.1 + 1, by omega⟩)
                (joinMap (p, b) ⟨3 * r.1 + 2, by omega⟩)) =
              (∏ r : Fin (L / 3), blockWeight L ξ r.1 (tripleOnesBefore K p r.1)
                (p ⟨3 * r.1, by omega⟩) (p ⟨3 * r.1 + 1, by omega⟩) (p ⟨3 * r.1 + 2, by omega⟩)) * 1 := by
            intro b; rw [mul_one]; refine Finset.prod_congr rfl fun r _ => ?_
            have hkr : 3 * r.1 + 2 < K := by dsimp [K]; omega
            have ho_eq : tripleOnesBefore (K + 1) (joinMap (p, b)) r.1 = tripleOnesBefore K p r.1 :=
              onesTotal_extendWord_congr _ p (by omega) (by omega) (fun j _ => by simp [joinMap, show j < K by omega])
            simp [ho_eq, joinMap, show 3 * r.1 < K by omega, show 3 * r.1 + 1 < K by omega, hkr]
          simp_rw [hterm_b, ← Finset.mul_sum]
          congr 1; unfold swap3TailMat; rw [← Finset.sum_filter]
        · intro b₁ _ b₂ _ heq; simpa [joinMap] using congrFun heq ⟨K, by omega⟩
      · intro p₁ _ p₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro w hw1 hw2
        rcases Finset.mem_image.mp hw1 with ⟨b₁, _, rfl⟩; rcases Finset.mem_image.mp hw2 with ⟨b₂, _, heq⟩
        apply hne; ext i; simpa [joinMap, i.2] using (congrFun heq ⟨i.1, by omega⟩).symm
    · intro ap₁ _ ap₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro w hw1 hw2
      rcases Finset.mem_biUnion.mp hw1 with ⟨p₁, hp1, hw1'⟩; rcases Finset.mem_image.mp hw1' with ⟨b₁, _, rfl⟩
      rcases Finset.mem_biUnion.mp hw2 with ⟨p₂, hp2, hw2'⟩; rcases Finset.mem_image.mp hw2' with ⟨b₂, _, heq⟩
      have h0 : onesTotal K (extendWord (K + 1) (joinMap (p₁, b₁))) =
          onesTotal K (extendWord (K + 1) (joinMap (p₂, b₂))) :=
        congrArg (fun w => onesTotal K (extendWord (K + 1) w)) heq.symm
      rw [hpre_join, hpre_join, (Finset.mem_filter.mp hp1).2.2, (Finset.mem_filter.mp hp2).2.2] at h0
      exact hne h0

/-- **Exact 1D Transfer Factorisation of `swap3Avg` (`Track 30A`):**
for all lengths `L` and frequencies `ξ : ZMod (2 ^ L)`, `swap3Avg L ξ` equals the `(L + 1)`-state
1D Markov transfer DP `swap3TransferDP L ξ / |ballotWords L|`. -/
theorem swap3Avg_eq_transfer_dp (L : ℕ) (ξ : ZMod (2 ^ L)) :
    swap3Avg L ξ = swap3TransferDP L ξ / ((ballotWords L).card : ℝ) := by
  rw [swap3Avg_eq_ballotWords_sum]
  congr 1
  have hL_eq : 3 * (L / 3) + (L - 3 * (L / 3)) = L := by omega
  have hpart : ballotWords L = (Finset.range (L + 1)).biUnion (fun a =>
      (ballotWords L).filter (fun w => onesTotal L (extendWord L w) = a)) := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun hw => ⟨onesTotal L (extendWord L w), Nat.lt_succ_of_le (swap3_onesTotal_le_len w), hw, rfl⟩,
      fun ⟨_, _, hw, _⟩ => hw⟩
  rw [hpart, Finset.sum_biUnion]
  · unfold swap3TransferDP
    refine Finset.sum_congr rfl fun a _ => ?_
    have htail := dpTail_eq_tail_sum L ξ (L - 3 * (L / 3)) a
    rw [htail]
    symm
    have hcast : ∀ p : Fin (3 * (L / 3) + (L - 3 * (L / 3))) → Bool,
        let w : Fin L → Bool := fun i => p ⟨i.1, by omega⟩
        (ballotValidH 1 1 (3 * (L / 3) + (L - 3 * (L / 3))) p ↔ ballotValidH 1 1 L w) ∧
        onesTotal (3 * (L / 3) + (L - 3 * (L / 3))) (extendWord _ p) = onesTotal L (extendWord L w) ∧
        (∏ r : Fin (L / 3), blockWeight L ξ r.1 (tripleOnesBefore _ p r.1)
            (p ⟨3 * r.1, by omega⟩) (p ⟨3 * r.1 + 1, by omega⟩) (p ⟨3 * r.1 + 2, by omega⟩)) =
          ∏ r ∈ activeTripleSet L w, ‖tripleFactorC L w ξ r‖ := by
      intro p w
      have ho_le : ∀ m (hm1 : m ≤ 3 * (L / 3) + (L - 3 * (L / 3))) (hm2 : m ≤ L),
          onesTotal m (extendWord _ p) = onesTotal m (extendWord L w) := fun m hm1 hm2 =>
        onesTotal_extendWord_congr p w hm1 hm2 (fun _ _ => rfl)
      have ho_top : onesTotal (3 * (L / 3) + (L - 3 * (L / 3))) (extendWord _ p) =
          onesTotal L (extendWord L w) := by
        calc onesTotal (3 * (L / 3) + (L - 3 * (L / 3))) (extendWord _ p)
            = onesTotal (3 * (L / 3) + (L - 3 * (L / 3))) (extendWord L w) := ho_le _ le_rfl (by omega)
          _ = onesTotal L (extendWord L w) := by rw [hL_eq]
      refine ⟨?_, ho_top, ?_⟩
      · constructor <;> intro h t
        · have ht' := h ⟨t.1, by omega⟩
          rwa [ho_le (t.1 + 1) (by omega) (by omega)] at ht'
        · have ht' := h ⟨t.1, by omega⟩
          rwa [← ho_le (t.1 + 1) (by omega) (by omega)] at ht'
      · rw [prod_activeTripleSet_eq_prod_blockWeight]
        refine Finset.prod_congr rfl fun r _ => ?_
        have hpre : tripleOnesBefore (3 * (L / 3) + (L - 3 * (L / 3))) p r.1 = tripleOnesBefore L w r.1 :=
          ho_le (3 * r.1) (by omega) (by omega)
        simp [hpre, w]
    refine Finset.sum_bij (fun p _ => (fun i : Fin L => p ⟨i.1, by omega⟩)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hc := hcast p
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1.mp hp.1⟩, hc.2.1.symm.trans hp.2⟩
    · intro p₁ _ p₂ _ heq
      ext i; exact congrFun heq ⟨i.1, by omega⟩
    · intro w hw
      simp only [Finset.mem_filter] at hw
      let p : Fin (3 * (L / 3) + (L - 3 * (L / 3))) → Bool := fun i => w ⟨i.1, by omega⟩
      have hc := hcast p
      have hw_bal : ballotValidH 1 1 L w := (Finset.mem_filter.mp hw.1).2
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hc.1.mpr hw_bal, hc.2.1.trans hw.2⟩, ?_⟩
      ext i; rfl
    · intro p _
      exact (hcast p).2.2
  · intro a₁ _ a₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro w h1 h2
    simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)

/-! ## 2. Brownian-Meander Boundary Strip vs Cushioned Interior & Bulk Constant-`Z` Coupling -/

/-- Width-`2` Brownian-meander boundary strip `2^(3r) < 3^a ≤ 2^(3r + 2)` (controlled globally
by `SpitzerBallotRenewalAndMeanderBound`). -/
def IsMeanderBoundaryStrip (r a : ℕ) : Prop :=
  2 ^ (3 * r) < 3 ^ a ∧ 3 ^ a ≤ 2 ^ (3 * r + 2)

/-- Meander-cushioned interior `2^(3r + 2) < 3^a` where all weight-`1` and weight-`2` swaps are active. -/
def IsMeanderCushionedInterior (r a : ℕ) : Prop :=
  2 ^ (3 * r + 2) < 3 ^ a

/-- Every dyadic block `r` contains **at most `2`** boundary-strip exponents `a`. -/
theorem meanderBoundaryStrip_card_le_two (r : ℕ) :
    ((Finset.range (3 * r + 3)).filter (fun a => 2 ^ (3 * r) < 3 ^ a ∧ 3 ^ a ≤ 2 ^ (3 * r + 2))).card ≤ 2 := by
  let S := (Finset.range (3 * r + 3)).filter (fun a => 2 ^ (3 * r) < 3 ^ a ∧ 3 ^ a ≤ 2 ^ (3 * r + 2))
  change S.card ≤ 2
  by_contra hgt
  have hge3 : 3 ≤ S.card := by omega
  have hne1 : S.Nonempty := Finset.card_pos.mp (by omega)
  let a₁ := S.min' hne1
  have ha1_mem : a₁ ∈ S := Finset.min'_mem S hne1
  let S₁ := S.erase a₁
  have hne2 : S₁.Nonempty := by
    have : S₁.card = S.card - 1 := Finset.card_erase_of_mem ha1_mem
    exact Finset.card_pos.mp (by omega)
  let a₂ := S₁.min' hne2
  have ha2_mem : a₂ ∈ S₁ := Finset.min'_mem S₁ hne2
  let S₂ := S₁.erase a₂
  have hne3 : S₂.Nonempty := by
    have h1 : S₁.card = S.card - 1 := Finset.card_erase_of_mem ha1_mem
    have h2 : S₂.card = S₁.card - 1 := Finset.card_erase_of_mem ha2_mem
    exact Finset.card_pos.mp (by omega)
  let a₃ := S₂.min' hne3
  have ha3_mem : a₃ ∈ S₂ := Finset.min'_mem S₂ hne3
  have ha12 : a₁ < a₂ := by
    have h2S : a₂ ∈ S := (Finset.mem_erase.mp ha2_mem).2
    have hne : a₂ ≠ a₁ := (Finset.mem_erase.mp ha2_mem).1
    have hle : a₁ ≤ a₂ := S.min'_le a₂ h2S
    omega
  have ha23 : a₂ < a₃ := by
    have h3S1 : a₃ ∈ S₁ := (Finset.mem_erase.mp ha3_mem).2
    have hne : a₃ ≠ a₂ := (Finset.mem_erase.mp ha3_mem).1
    have hle : a₂ ≤ a₃ := S₁.min'_le a₃ h3S1
    omega
  have ha1_lo : 2 ^ (3 * r) < 3 ^ a₁ := ((Finset.mem_filter.mp ha1_mem).2).1
  have ha3_S : a₃ ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp ha3_mem).2).2
  have ha3_hi : 3 ^ a₃ ≤ 2 ^ (3 * r + 2) := ((Finset.mem_filter.mp ha3_S).2).2
  have ha13_ge : a₁ + 2 ≤ a₃ := by omega
  have hpow3 : 9 * 3 ^ a₁ ≤ 3 ^ a₃ := by
    calc 9 * 3 ^ a₁ = 3 ^ (a₁ + 2) := by rw [pow_add]; ring
      _ ≤ 3 ^ a₃ := Nat.pow_le_pow_right (by decide) ha13_ge
  have hpow2 : 2 ^ (3 * r + 2) = 4 * 2 ^ (3 * r) := by rw [pow_add]; ring
  omega

/-- **Cushioned Interior Single-Step Contraction (`< 43 / 50`):**
for every cushioned interior state `(r, a)` (`2^(3r+2) < 3^a`, `3*r < L`, and
`3 ∤ srem (L - 3 * r) (proj3Residue L ξ r a)`), the normalized 1D transfer row satisfies
`(∑ a' ∈ Finset.range (L + 1), swap3StepMat L ξ r a a') / 8 ≤ 43 / 50`. -/
theorem dual_valuation_row_sum_le_43_div_50 {L r a : ℕ} (hrL : 3 * r < L)
    (hcush : IsMeanderCushionedInterior r a) (ξ : ZMod (2 ^ L))
    (hndvd3 : ¬ ((3 : ℤ) ∣ srem (L - 3 * r) (proj3Residue L ξ r a))) :
    (∑ a' ∈ Finset.range (L + 1), swap3StepMat L ξ r a a') / 8 ≤ (43 / 50 : ℝ) := by
  unfold IsMeanderCushionedInterior at hcush
  have hblockWeight_nn : ∀ t : Bool × Bool × Bool, 0 ≤ blockWeight L ξ r a t.1 t.2.1 t.2.2 := by
    intro t; unfold blockWeight; split_ifs <;> positivity
  have hsum_le_all : (∑ a' ∈ Finset.range (L + 1), swap3StepMat L ξ r a a') ≤
      ∑ t : Bool × Bool × Bool, blockWeight L ξ r a t.1 t.2.1 t.2.2 := by
    unfold swap3StepMat
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun t _ => ?_
    let target := a + (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0)
    have hsplit : ∀ a' : ℕ, (if blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ target = a'
        then blockWeight L ξ r a t.1 t.2.1 t.2.2 else 0) ≤
        if target = a' then blockWeight L ξ r a t.1 t.2.1 t.2.2 else 0 := by
      intro a'; split_ifs with h1 h2
      · exact le_rfl
      · exact absurd h1.2 h2
      · exact hblockWeight_nn t
      · exact le_rfl
    calc ∑ a' ∈ Finset.range (L + 1),
            (if blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ target = a'
              then blockWeight L ξ r a t.1 t.2.1 t.2.2 else 0)
        ≤ ∑ a' ∈ Finset.range (L + 1),
            (if target = a' then blockWeight L ξ r a t.1 t.2.1 t.2.2 else 0) :=
            Finset.sum_le_sum fun a' _ => hsplit a'
      _ ≤ blockWeight L ξ r a t.1 t.2.1 t.2.2 := by
            by_cases hm : target ∈ Finset.range (L + 1)
            · rw [Finset.sum_eq_single target]
              · simp
              · intro x _ hx; simp [hx.symm]
              · intro h; exact absurd hm h
            · simp only [Finset.sum_ite_eq, hm, ↓reduceIte, hblockWeight_nn t]
  have hall_eq : (∑ t : Bool × Bool × Bool, blockWeight L ξ r a t.1 t.2.1 t.2.2) =
      2 + 3 * ‖stateFactor1C L ξ r a‖ + 3 * ‖stateFactor2C L ξ r a‖ := by
    have hc1 : 2 ^ (3 * r + 1) < 3 ^ a :=
      lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)) hcush
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, blockWeight]
    simp [hcush, hc1]; ring
  have htrig := dual_valuation_trig_row_le_43_div_50 hrL ξ hndvd3
  linarith

/-- **Bulk Constant-`Z` Coupling for `3`-Block Non-Contracting Interior Rows:**
embeds 3-block coordinates `(L, k, r, a)` (`3 * r < L`, `a ≤ 3 * r`, `4 * (L + r + 2) < 2^(L - 3*r)`)
into `GeneralKConstantZBulkUniquenessCore` at `(L' := L + r + 2, r' := 2 * r + 1, a' := a + 1)`,
matching `proj3Residue L (-(k : ZMod (2 ^ L))) r a = gridResidue L' k r' a'` and inheriting all
general-`k` bulk `m_C = 1` exclusion and uniqueness theorems. -/
private lemma zmod_eq_val_and_srem {M₁ M₂ : ℕ} (hM : M₁ = M₂) (x : ZMod (2 ^ M₁)) (y : ZMod (2 ^ M₂))
    (hcast : ∀ n : ℕ, (n : ZMod (2 ^ M₁)) = x → (n : ZMod (2 ^ M₂)) = y) :
    x.val = y.val ∧ srem M₁ x = srem M₂ y := by
  subst hM
  have heq : x = y := by
    have hx := ZMod.natCast_zmod_val x
    have hy := hcast x.val hx
    simpa [ZMod.natCast_zmod_val] using hy
  subst heq
  exact ⟨rfl, rfl⟩

/-- **Bulk Constant-`Z` Coupling for `3`-Block Non-Contracting Interior Rows:**
embeds 3-block coordinates `(L, k, r, a)` (`3 * r < L`, `a ≤ 3 * r`, `4 * (L + r + 2) < 2^(L - 3*r)`)
into `GeneralKConstantZBulkUniquenessCore` at `(L' := L + r + 2, r' := 2 * r + 1, a' := a + 1)`,
matching `proj3Residue L (-(k : ZMod (2 ^ L))) r a` with `gridResidue L' k r' a'` and inheriting
all general-`k` bulk `m_C = 1` exclusion and uniqueness theorems. -/
theorem noncontracting_bulk_row_constant_z_coupling {L k r a : ℕ} (hrL : 3 * r < L)
    (ha_le : a ≤ 3 * r) (hbulk : 4 * (L + r + 2) < 2 ^ (L - 3 * r))
    (hbad : 20 * |srem (L - 3 * r) (proj3Residue L (-((k : ℕ) : ZMod (2 ^ L))) r a)| ≤
      (2 : ℤ) ^ (L - 3 * r)) :
    let L' := L + r + 2
    let r' := 2 * r + 1
    let a' := a + 1
    (proj3Residue L (-((k : ℕ) : ZMod (2 ^ L))) r a).val = (gridResidue L' k r' a').val ∧
    srem (L - 3 * r) (proj3Residue L (-((k : ℕ) : ZMod (2 ^ L))) r a) = srem (L' - 2 * r') (gridResidue L' k r' a') ∧
    IsBadGridPoint L' k r' a' ∧
    (¬ (3 ^ a' ∣ k) → zGrid L' k r' a' ≠ -(k : ℤ)) ∧
    (k % 2 = 0 → ∀ v : ℕ, |zGrid L' k r' a'| ≠ (3 : ℤ) ^ v) ∧
    (∀ {w u : ℕ}, k = 2 ^ w * 3 ^ u → u < a' → ∀ v : ℕ, |zGrid L' k r' a'| ≠ (3 : ℤ) ^ v) ∧
    (∀ {r₂ a₂ v₁ v₂ : ℕ}, IsBadGridPoint L' k r₂ a₂ → a₂ ≤ 2 * r₂ →
      4 * L' < 2 ^ (L' - 2 * r₂) →
      |zGrid L' k r' a'| = (3 : ℤ) ^ v₁ → |zGrid L' k r₂ a₂| = (3 : ℤ) ^ v₂ →
      v₁ = v₂ ∧ zGrid L' k r' a' = zGrid L' k r₂ a₂) := by
  intro L' r' a'
  have hM_eq : L - 3 * r = L' - 2 * r' := by dsimp [L', r']; omega
  have hr2_lt : 2 * r' < L' := by dsimp [L', r']; omega
  have ha'_le : a' ≤ 2 * r' := by dsimp [a', r']; omega
  have hproj_pair : (proj3Residue L (-((k : ℕ) : ZMod (2 ^ L))) r a).val = (gridResidue L' k r' a').val ∧
      srem (L - 3 * r) (proj3Residue L (-((k : ℕ) : ZMod (2 ^ L))) r a) =
        srem (L' - 2 * r') (gridResidue L' k r' a') := by
    refine zmod_eq_val_and_srem hM_eq _ _ fun n hn => ?_
    have hML : L - 3 * r ≤ L := Nat.sub_le L (3 * r)
    let f := ZMod.castHom (pow_dvd_pow 2 hML) (ZMod (2 ^ (L - 3 * r)))
    have h3n_eq : ((3 : ZMod (2 ^ (L - 3 * r))) ^ a') * ((n : ZMod (2 ^ (L - 3 * r)))) =
        -((k : ℕ) : ZMod (2 ^ (L - 3 * r))) := by
      rw [hn]
      unfold proj3Residue
      change (3 : ZMod (2 ^ (L - 3 * r))) ^ (a + 1) * f (-((k : ℕ) : ZMod (2 ^ L)) * (inv3ZMod L) ^ (a + 1)) = _
      have hinv3 : f (inv3ZMod L) = inv3ZMod (L - 3 * r) := by
        have h1 : (3 : ZMod (2 ^ (L - 3 * r))) * f (inv3ZMod L) = 1 := by
          have hz : f (3 : ZMod (2 ^ L)) = (3 : ZMod (2 ^ (L - 3 * r))) := by
            change f ((3 : ℕ) : ZMod (2 ^ L)) = ((3 : ℕ) : ZMod (2 ^ (L - 3 * r)))
            exact map_natCast f 3
          calc (3 : ZMod (2 ^ (L - 3 * r))) * f (inv3ZMod L)
              = f (3 : ZMod (2 ^ L)) * f (inv3ZMod L) := by rw [hz]
            _ = f ((3 : ZMod (2 ^ L)) * inv3ZMod L) := (map_mul f _ _).symm
            _ = f 1 := by rw [three_inv3_cancel L]
            _ = 1 := map_one f
        calc f (inv3ZMod L) = (inv3ZMod (L - 3 * r) * (3 : ZMod (2 ^ (L - 3 * r)))) * f (inv3ZMod L) := by
              rw [mul_comm (inv3ZMod (L - 3 * r)) 3, three_inv3_cancel (L - 3 * r), one_mul]
          _ = inv3ZMod (L - 3 * r) * ((3 : ZMod (2 ^ (L - 3 * r))) * f (inv3ZMod L)) := by ring
          _ = inv3ZMod (L - 3 * r) := by rw [h1, mul_one]
      rw [map_mul, map_neg, map_natCast, map_pow, hinv3]
      calc (3 : ZMod (2 ^ (L - 3 * r))) ^ (a + 1) * (-((k : ℕ) : ZMod (2 ^ (L - 3 * r))) * inv3ZMod (L - 3 * r) ^ (a + 1))
          = -((k : ℕ) : ZMod (2 ^ (L - 3 * r))) * ((3 : ZMod (2 ^ (L - 3 * r))) ^ (a + 1) * inv3ZMod (L - 3 * r) ^ (a + 1)) := by ring
        _ = -((k : ℕ) : ZMod (2 ^ (L - 3 * r))) := by rw [inv3_pow_cancel, mul_one]
    have hmul_3' : ((3 : ZMod (2 ^ (L' - 2 * r'))) ^ a') * ((n : ZMod (2 ^ (L' - 2 * r')))) =
        -((k : ℕ) : ZMod (2 ^ (L' - 2 * r'))) := by
      have hdvd : (2 ^ (L' - 2 * r') : ℤ) ∣ (3 : ℤ) ^ a' * (n : ℤ) + (k : ℤ) := by
        rw [← hM_eq]
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ (L - 3 * r))).mp ?_
        push_cast; rw [h3n_eq, neg_add_cancel]
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((3 : ℤ) ^ a' * (n : ℤ) + (k : ℤ)) (2 ^ (L' - 2 * r'))).mpr hdvd
      push_cast at hz
      exact add_eq_zero_iff_eq_neg.mp hz
    unfold gridResidue
    calc (n : ZMod (2 ^ (L' - 2 * r')))
        = (inv3ZMod (L' - 2 * r') ^ a' * (3 : ZMod (2 ^ (L' - 2 * r'))) ^ a') * (n : ZMod (2 ^ (L' - 2 * r'))) := by
            rw [mul_comm (inv3ZMod _ ^ a'), inv3_pow_cancel, one_mul]
      _ = inv3ZMod (L' - 2 * r') ^ a' * ((3 : ZMod (2 ^ (L' - 2 * r'))) ^ a' * (n : ZMod (2 ^ (L' - 2 * r')))) := by ring
      _ = inv3ZMod (L' - 2 * r') ^ a' * -((k : ℕ) : ZMod (2 ^ (L' - 2 * r'))) := by rw [hmul_3']
      _ = -(((k : ℕ) : ZMod (2 ^ (L' - 2 * r'))) * inv3ZMod (L' - 2 * r') ^ a') := by ring
  have hbad' : IsBadGridPoint L' k r' a' := by
    refine ⟨hr2_lt, ?_⟩
    rw [← hproj_pair.2, ← hM_eq]
    exact hbad
  have hbulk' : 4 * L' < 2 ^ (L' - 2 * r') := by rw [← hM_eq]; exact hbulk
  refine ⟨hproj_pair.1, hproj_pair.2, hbad',
    fun hndvd => zGrid_ne_neg_k_of_not_three_pow_dvd hndvd,
    fun heven v => even_k_zGrid_ne_three_pow hr2_lt heven v,
    fun {w u} hw hlt v => by subst hw; exact @smooth_k_bulk_mC_ge_two L' w u r' a' hbad' hlt ha'_le hbulk' v,
    fun hb2 ha2 hb2' hz1 hz2 => general_k_bulk_pure_three_pow_unique hbad' hb2 ha'_le ha2 hbulk' hb2' hz1 hz2⟩

end CollatzAnalytic.Swap3MeanderTransferOperatorCore

-- APAF Bioinformatics | Swap3MeanderTransferOperatorCore.lean | Approved | 2026-12-11
