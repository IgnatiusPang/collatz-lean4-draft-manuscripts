import Mathlib.Tactic
import CollatzAnalytic.IrrationalRaneyAndTimeReversedMeanderBase
import CollatzAnalytic.NegativeBallotWienerHopfBase
import CollatzAnalytic.DampedBallotSuffixAndQRepulsionBridge1Core
import CollatzAnalytic.SpitzerBallotRenewalAndMeanderBound

/-!
# Quarter-Split Time-Reversed Meander & Sublinear Bridge 1 Closure (Campaign 47, Track 47A)

Improves Campaign 46's linear `swap3Avg L ξ ≤ C_lin * L * tiltedSliceMass L ξ (L / 6)`
to `O(√L * tiltedSliceMass L ξ (L / 6))` via a quarter-split `L/6 -> L/4 -> L` factorisation
and time-reversed Spitzer-Wiener-Hopf meander bound:

1. **`tiltedDPBlock_quarter_le_inv_sqrt_sliceMass`:** Quarter-3 uniform flattening `O(1 / √L)`.
2. **`ballotColDP_le_rev_word_sum` & `quarter4_damped_ballot_sum_le_inv_sqrt`:**
   Time-reversed 1-bit ballot-column domination and `O(1 / √L)` damped Spitzer-Raney sum.
3. **`swap3TransferDP_le_inv_L_mul_sliceMass` & `swap3Avg_le_sqrt_mul_tiltedSliceMass`:**
   Sublinear `O(√L)` bound saving `1 / √L` over Campaign 46.
4. **`poly_band_sublinear_slice_mass_closes_bridge1` & `full_horizon_cramer_slope_three_pow_barrier`:**
   Weakens `PolyBandSliceMassDecay δ` to `L^(-1/2 - 5δ)` and certifies `DE-0112`.
-/

namespace CollatzAnalytic.QuarterSplitMeanderAndSublinearBridge1Core

open scoped BigOperators Classical
open Real Filter
open CollatzAnalytic.SpitzerBallotCore CollatzAnalytic.SpitzerBallotLowerBoundCore
open CollatzAnalytic.SpitzerBallotRenewalAndMeanderBound
open CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.Swap3DualValuationTrigBound CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DampedBallotSuffixBridge1Base CollatzAnalytic.DampedBallotSuffixAndQRepulsionBridge1Core
open CollatzAnalytic.IrrationalRaneyAndTimeReversedMeanderBase CollatzAnalytic.NegativeBallotWienerHopfBase
open CollatzAnalytic.BidirectionalSubwordCollisionVise CollatzAnalytic.SwapHypercubeCore
open CollatzAnalytic.ThreeBlockSwapFourierCore CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore

/-! ## 1. Quarter-3 Uniform Flattening (`L / 6 -> L / 4`) -/

/-- Exact ballot support on `tiltedDPBlock L ξ r a` for `r ≥ 1`. -/
lemma tiltedDPBlock_support_ballot {L r a : ℕ} (hr : 1 ≤ r) (ξ : ZMod (2 ^ L))
    (hnot : ¬ 2 ^ (3 * r) < 3 ^ a) : tiltedDPBlock L ξ r a = 0 := by
  rcases r with _ | r'
  · omega
  · unfold tiltedDPBlock
    refine Finset.sum_eq_zero fun a₀ _ => ?_
    have hstep : tiltedStepMat L ξ r' a₀ a = 0 := by
      unfold tiltedStepMat; refine Finset.sum_eq_zero fun t _ => ?_
      by_cases hc : blockValid3 r' a₀ t.1 t.2.1 t.2.2 = true ∧ a₀ + bitWeight3 t.1 t.2.1 t.2.2 = a
      · rcases hc with ⟨hv, rfl⟩
        unfold blockValid3 at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
        exact absurd (by unfold bitWeight3; simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc] using hv.2 :
          2 ^ (3 * (r' + 1)) < 3 ^ (a₀ + bitWeight3 t.1 t.2.1 t.2.2)) hnot
      · simp [hc]
    rw [hstep, mul_zero]

/-- **Quarter-3 Uniform Flattening (`Track 47A`):** -/
theorem tiltedDPBlock_quarter_le_inv_sqrt_sliceMass {L : ℕ} (hL : 64 ≤ L)
    (ξ : ZMod (2 ^ L)) (a₃ : ℕ) :
    tiltedDPBlock L ξ (L / 4) a₃ ≤ (48 / Real.sqrt (L : ℝ)) * tiltedSliceMass L ξ (L / 6) := by
  let R₁ := L / 6; let n₃ := L / 4 - R₁
  have hn₃ : 1 ≤ n₃ := by dsimp [n₃, R₁]; omega
  have hL_le : L ≤ 9 * (3 * n₃) := by dsimp [n₃, R₁]; omega
  have hN1 : 1 ≤ 3 * n₃ := by omega
  have hadd : R₁ + n₃ = L / 4 := by dsimp [n₃, R₁]; omega
  rw [← hadd, tiltedDPBlock_add_nslice L ξ R₁ n₃ a₃]
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hN_pos : (0 : ℝ) < ((3 * n₃ : ℕ) : ℝ) := by exact_mod_cast hN1
  have hsqrt_rel : Real.sqrt (L : ℝ) ≤ 3 * Real.sqrt ((3 * n₃ : ℕ) : ℝ) := by
    calc Real.sqrt (L : ℝ) ≤ Real.sqrt (9 * ((3 * n₃ : ℕ) : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast hL_le)
      _ = 3 * Real.sqrt ((3 * n₃ : ℕ) : ℝ) := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have h16_48 : 16 / Real.sqrt ((3 * n₃ : ℕ) : ℝ) ≤ 48 / Real.sqrt (L : ℝ) := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hN_pos) (Real.sqrt_pos.mpr hLr_pos)]; linarith only [hsqrt_rel]
  calc ∑ a₀ ∈ Finset.range (3 * R₁ + 1), tiltedDPBlock L ξ R₁ a₀ * tiltedNSliceMat L ξ R₁ n₃ a₀ a₃
      ≤ ∑ a₀ ∈ Finset.range (3 * R₁ + 1), tiltedDPBlock L ξ R₁ a₀ * (48 / Real.sqrt (L : ℝ)) := by
        refine Finset.sum_le_sum fun a₀ _ => mul_le_mul_of_nonneg_left ?_ (tiltedDPBlock_nonneg L ξ R₁ a₀)
        by_cases hle : a₀ ≤ a₃
        · exact (tiltedNSliceMat_le_binom L ξ R₁ n₃ a₀ a₃ hle).trans ((cramer_binom_peak_le_sixteen_div_sqrt hN1).trans h16_48)
        · rw [tiltedNSliceMat_eq_zero_of_lt L ξ R₁ n₃ a₀ a₃ (by omega)]; positivity
    _ = (48 / Real.sqrt (L : ℝ)) * tiltedSliceMass L ξ (L / 6) := by
        rw [← Finset.sum_mul]; unfold tiltedSliceMass; dsimp [R₁]; ring

/-! ## 2. Quarter-4 1-Bit Ballot Column Kernel & Time-Reversed Word Domination -/

/-- `k`-step 1-bit ballot column DP starting from `(t₀, a₃)`. -/
noncomputable def ballotColDP (t₀ a₃ : ℕ) : ℕ → ℕ → ℝ
  | 0, a => if a = a₃ then 1 else 0
  | k + 1, a' => ∑ a ∈ Finset.range (t₀ + k + 1), ballotColDP t₀ a₃ k a * tiltedTailMat (t₀ + k) a a'

private lemma ballotColDP_zero_eq (t₀ a₃ a : ℕ) : ballotColDP t₀ a₃ 0 a = if a = a₃ then 1 else 0 := rfl
private lemma ballotColDP_succ_eq (t₀ a₃ k a' : ℕ) :
    ballotColDP t₀ a₃ (k + 1) a' = ∑ a ∈ Finset.range (t₀ + k + 1), ballotColDP t₀ a₃ k a * tiltedTailMat (t₀ + k) a a' := rfl
private lemma tiltedDPBlock_succ_eq_q4 (L : ℕ) (ξ : ZMod (2 ^ L)) (k a' : ℕ) :
    tiltedDPBlock L ξ (k + 1) a' = ∑ a ∈ Finset.range (3 * k + 1), tiltedDPBlock L ξ k a * tiltedStepMat L ξ k a a' := rfl
private lemma tiltedDPTail_zero_eq_q4 (L : ℕ) (ξ : ZMod (2 ^ L)) (a : ℕ) :
    tiltedDPTail L ξ 0 a = tiltedDPBlock L ξ (L / 3) a := rfl
private lemma tiltedDPTail_succ_eq_q4 (L : ℕ) (ξ : ZMod (2 ^ L)) (m a' : ℕ) :
    tiltedDPTail L ξ (m + 1) a' =
      ∑ a ∈ Finset.range (3 * (L / 3) + m + 1), tiltedDPTail L ξ m a * tiltedTailMat (3 * (L / 3) + m) a a' := rfl

lemma ballotColDP_nonneg (t₀ a₃ : ℕ) : ∀ k a : ℕ, 0 ≤ ballotColDP t₀ a₃ k a
  | 0, _ => by rw [ballotColDP_zero_eq]; split_ifs <;> norm_num
  | k + 1, _ => Finset.sum_nonneg fun a _ => mul_nonneg (ballotColDP_nonneg t₀ a₃ k a) (tiltedTailMat_nonneg _ _ _)

private lemma tiltedTailMat_eq_sum_bool (t a a' : ℕ) :
    tiltedTailMat t a a' = ∑ b : Bool,
      if 2 ^ (t + 1) < 3 ^ (a + if b then 1 else 0) ∧ a + (if b then 1 else 0) = a'
        then (if b then cramerP0 else cramerQ0) else 0 := by
  unfold tiltedTailMat; refine Finset.sum_congr rfl fun b _ => ?_; cases b <;> simp

private lemma blockWeight_le_one (L : ℕ) (ξ : ZMod (2 ^ L)) (r a : ℕ) (b₀ b₁ b₂ : Bool) :
    blockWeight L ξ r a b₀ b₁ b₂ ≤ 1 := by
  unfold blockWeight; dsimp only
  by_cases h1 : (if b₀ = true then 1 else 0) + (if b₁ = true then 1 else 0) +
      (if b₂ = true then 1 else 0) = 1 ∧ 2 ^ (3 * r + 2) < 3 ^ a
  · rw [if_pos h1]; exact threeStep_norm_stateFactor1_le_one L ξ r a
  · rw [if_neg h1]
    by_cases h2 : (if b₀ = true then 1 else 0) + (if b₁ = true then 1 else 0) +
        (if b₂ = true then 1 else 0) = 2 ∧ 2 ^ (3 * r + 1) < 3 ^ a
    · rw [if_pos h2]; exact norm_stateFactor2_le_one L ξ r a
    · rw [if_neg h2]

private lemma sum_mul3_bool (f₀ f₁ f₂ : Bool → ℝ) :
    (∑ b₀ : Bool, f₀ b₀) * (∑ b₁ : Bool, f₁ b₁) * (∑ b₂ : Bool, f₂ b₂) =
      ∑ t : Bool × Bool × Bool, (f₀ t.1 * f₁ t.2.1) * f₂ t.2.2 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]; ring

private lemma sum_range2_triple (n₁ n₂ : ℕ) (g : ℕ → ℕ → Bool × Bool × Bool → ℝ) :
    (∑ a₁ ∈ Finset.range n₁, ∑ a₂ ∈ Finset.range n₂, ∑ t : Bool × Bool × Bool, g a₁ a₂ t) =
      ∑ t : Bool × Bool × Bool, ∑ a₁ ∈ Finset.range n₁, ∑ a₂ ∈ Finset.range n₂, g a₁ a₂ t := by
  simp_rw [Finset.sum_comm (s := Finset.range n₂) (t := (Finset.univ : Finset (Bool × Bool × Bool)))]
  exact Finset.sum_comm

private lemma tiltedStepMat_le_tailMat3 (L : ℕ) (ξ : ZMod (2 ^ L)) {r a a' : ℕ} (ha : a ≤ 3 * r) :
    tiltedStepMat L ξ r a a' ≤
      ∑ a₁ ∈ Finset.range (3 * r + 2), ∑ a₂ ∈ Finset.range (3 * r + 3),
        tiltedTailMat (3 * r) a a₁ * tiltedTailMat (3 * r + 1) a₁ a₂ * tiltedTailMat (3 * r + 2) a₂ a' := by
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
    simp_rw [tiltedTailMat_eq_sum_bool, sum_mul3_bool, show ∀ k, 3 * r + k + 1 = 3 * r + (k + 1) by intro k; omega]
    exact sum_range2_triple _ _ _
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
    rw [if_pos ⟨hv, ha'⟩]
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
      rcases t with ⟨_ | _, _ | _, _ | _⟩ <;> simp only [bitWeight3, ↓reduceIte, Bool.false_eq_true, Nat.reduceAdd, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul] <;> ring
    have hv3 : 2 ^ (3 * r + 3) < 3 ^ a' := by
      rw [← ha'']; simpa [bitWeight3, v₀, v₁, v₂, Nat.add_assoc] using hv.2
    have hbw_le : tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 ≤
        (if t.1 then cramerP0 else cramerQ0) * (if t.2.1 then cramerP0 else cramerQ0) * (if t.2.2 then cramerP0 else cramerQ0) := by
      unfold tiltedBlockWeight
      calc cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) * blockWeight L ξ r a t.1 t.2.1 t.2.2
          ≤ cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) * 1 :=
            mul_le_mul_of_nonneg_left (blockWeight_le_one L ξ r a t.1 t.2.1 t.2.2) (by have hp := cramerP0_pos.le; have hq := cramerQ0_pos.le; positivity)
        _ = _ := by rw [mul_one, hbw_split]
    dsimp only [v₀, v₁, v₂] at hv hv3 ha''
    conv_lhs at hsingle => dsimp only [v₀, v₁, v₂]; simp only [ha'', hv.1.1, hv.1.2, hv3, and_self, ↓reduceIte]
    exact hbw_le.trans hsingle
  · rw [if_neg hc]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hterm_nn _ _

private lemma ballotColDP_add_three (t₀ a₃ k a' : ℕ) :
    ballotColDP t₀ a₃ (k + 3) a' =
      ∑ a ∈ Finset.range (t₀ + k + 1), ballotColDP t₀ a₃ k a *
        ∑ a₁ ∈ Finset.range (t₀ + k + 2), ∑ a₂ ∈ Finset.range (t₀ + k + 3),
          tiltedTailMat (t₀ + k) a a₁ * tiltedTailMat (t₀ + k + 1) a₁ a₂ * tiltedTailMat (t₀ + k + 2) a₂ a' := by
  have h1 : ballotColDP t₀ a₃ (k + 3) a' = ∑ a₂ ∈ Finset.range (t₀ + k + 3),
      (∑ a₁ ∈ Finset.range (t₀ + k + 2),
        (∑ a ∈ Finset.range (t₀ + k + 1), ballotColDP t₀ a₃ k a * tiltedTailMat (t₀ + k) a a₁) *
          tiltedTailMat (t₀ + k + 1) a₁ a₂) *
        tiltedTailMat (t₀ + k + 2) a₂ a' := by
    rw [show k + 3 = k + 2 + 1 by rfl, ballotColDP_succ_eq, show t₀ + (k + 2) = t₀ + k + 2 by omega]
    refine Finset.sum_congr rfl fun a₂ _ => congrArg (· * _) ?_
    rw [show k + 2 = k + 1 + 1 by rfl, ballotColDP_succ_eq, show t₀ + (k + 1) = t₀ + k + 1 by omega]
    refine Finset.sum_congr rfl fun a₁ _ => congrArg (· * _) (ballotColDP_succ_eq t₀ a₃ k a₁)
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

private lemma ballotColDP_block_dom {L : ℕ} (hL : 4 ≤ L) (ξ : ZMod (2 ^ L)) :
    ∀ n a, tiltedDPBlock L ξ (L / 4 + n) a ≤
      ∑ a₃ ∈ Finset.range (3 * (L / 4) + 1),
        (if 2 ^ (3 * (L / 4)) < 3 ^ a₃ then tiltedDPBlock L ξ (L / 4) a₃ else 0) *
          ballotColDP (3 * (L / 4)) a₃ (3 * n) a
  | 0, a => by
      have hR3 : 1 ≤ L / 4 := by omega
      rw [Nat.add_zero, Nat.mul_zero]
      by_cases ha : a ∈ Finset.range (3 * (L / 4) + 1)
      · rw [Finset.sum_eq_single a]
        · rw [ballotColDP_zero_eq, if_pos rfl, mul_one]
          by_cases hpow : 2 ^ (3 * (L / 4)) < 3 ^ a
          · rw [if_pos hpow]
          · rw [if_neg hpow, tiltedDPBlock_support_ballot hR3 ξ hpow]
        · intro a₃ _ hne; rw [ballotColDP_zero_eq, if_neg hne.symm, mul_zero]
        · intro h; exact absurd ha h
      · rw [tiltedDPBlock_eq_zero_of_gt ξ (L / 4) a (by simpa using ha)]
        exact Finset.sum_nonneg fun _ _ => mul_nonneg (by split_ifs <;> [exact tiltedDPBlock_nonneg _ _ _ _; exact le_rfl])
          (ballotColDP_nonneg _ _ _ _)
  | n + 1, a' => by
      have ih := ballotColDP_block_dom hL ξ n
      rw [show L / 4 + (n + 1) = (L / 4 + n) + 1 by omega, tiltedDPBlock_succ_eq_q4]
      calc ∑ a ∈ Finset.range (3 * (L / 4 + n) + 1), tiltedDPBlock L ξ (L / 4 + n) a * tiltedStepMat L ξ (L / 4 + n) a a'
          ≤ ∑ a ∈ Finset.range (3 * (L / 4 + n) + 1),
              (∑ a₃ ∈ Finset.range (3 * (L / 4) + 1),
                (if 2 ^ (3 * (L / 4)) < 3 ^ a₃ then tiltedDPBlock L ξ (L / 4) a₃ else 0) *
                  ballotColDP (3 * (L / 4)) a₃ (3 * n) a) *
                (∑ a₁ ∈ Finset.range (3 * (L / 4 + n) + 2), ∑ a₂ ∈ Finset.range (3 * (L / 4 + n) + 3),
                  tiltedTailMat (3 * (L / 4 + n)) a a₁ * tiltedTailMat (3 * (L / 4 + n) + 1) a₁ a₂ *
                    tiltedTailMat (3 * (L / 4 + n) + 2) a₂ a') :=
            Finset.sum_le_sum fun a ha => mul_le_mul (ih a)
              (tiltedStepMat_le_tailMat3 L ξ (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))) (tiltedStepMat_nonneg _ _ _ _ _)
              (Finset.sum_nonneg fun _ _ => mul_nonneg (by split_ifs <;> [exact tiltedDPBlock_nonneg _ _ _ _; exact le_rfl])
                (ballotColDP_nonneg _ _ _ _))
        _ = ∑ a₃ ∈ Finset.range (3 * (L / 4) + 1),
              (if 2 ^ (3 * (L / 4)) < 3 ^ a₃ then tiltedDPBlock L ξ (L / 4) a₃ else 0) *
                ballotColDP (3 * (L / 4)) a₃ (3 * (n + 1)) a' := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a₃ _ => ?_
            rw [show 3 * (n + 1) = 3 * n + 3 by omega, ballotColDP_add_three, show 3 * (L / 4) + 3 * n = 3 * (L / 4 + n) by omega,
              Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma tiltedDPTail_quarter4_dom {L : ℕ} (hL : 4 ≤ L) (ξ : ZMod (2 ^ L)) :
    ∀ m a_L,
      tiltedDPTail L ξ m a_L ≤
        ∑ a₃ ∈ Finset.range (3 * (L / 4) + 1),
          (if 2 ^ (3 * (L / 4)) < 3 ^ a₃ then tiltedDPBlock L ξ (L / 4) a₃ else 0) *
            ballotColDP (3 * (L / 4)) a₃ (3 * (L / 3 - L / 4) + m) a_L
  | 0, a_L => by
      have hb := ballotColDP_block_dom hL ξ (L / 3 - L / 4) a_L
      rw [show L / 4 + (L / 3 - L / 4) = L / 3 by omega] at hb
      rw [tiltedDPTail_zero_eq_q4, Nat.add_zero]
      exact hb
  | m + 1, a_L => by
      have ih := tiltedDPTail_quarter4_dom hL ξ m; rw [tiltedDPTail_succ_eq_q4]
      have hlen : 3 * (L / 4) + (3 * (L / 3 - L / 4) + m) = 3 * (L / 3) + m := by omega
      calc ∑ a ∈ Finset.range (3 * (L / 3) + m + 1), tiltedDPTail L ξ m a * tiltedTailMat (3 * (L / 3) + m) a a_L
          ≤ ∑ a ∈ Finset.range (3 * (L / 3) + m + 1),
              (∑ a₃ ∈ Finset.range (3 * (L / 4) + 1),
                (if 2 ^ (3 * (L / 4)) < 3 ^ a₃ then tiltedDPBlock L ξ (L / 4) a₃ else 0) *
                  ballotColDP (3 * (L / 4)) a₃ (3 * (L / 3 - L / 4) + m) a) *
                tiltedTailMat (3 * (L / 3) + m) a a_L :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (ih a) (tiltedTailMat_nonneg _ _ _)
        _ = ∑ a₃ ∈ Finset.range (3 * (L / 4) + 1),
              (if 2 ^ (3 * (L / 4)) < 3 ^ a₃ then tiltedDPBlock L ξ (L / 4) a₃ else 0) *
                ballotColDP (3 * (L / 4)) a₃ (3 * (L / 3 - L / 4) + (m + 1)) a_L := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a₃ _ => ?_
            rw [show 3 * (L / 3 - L / 4) + (m + 1) = (3 * (L / 3 - L / 4) + m) + 1 by omega,
              ballotColDP_succ_eq, hlen, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

def revBallotFilter (t₀ k a_end : ℕ) : Finset (Fin k → Bool) :=
  Finset.univ.filter fun u : Fin k → Bool =>
    finOnesPrefix k u ≤ a_end ∧ ∀ j : Fin (k + 1), 2 ^ (t₀ + k - j.val) < 3 ^ (a_end - finOnesPrefix j.val u)

private def consSplitEquivQ4 (k : ℕ) : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun u := (u 0, fun i => u i.succ)
  left_inv p := by rcases p with ⟨b, v⟩; ext <;> simp [Fin.cons]
  right_inv u := by ext i; cases i using Fin.cases <;> rfl

private lemma finOnesPrefix_cons_zero {k : ℕ} (b : Bool) (u : Fin k → Bool) :
    finOnesPrefix 0 (Fin.cons b u : Fin (k + 1) → Bool) = 0 := by simp [finOnesPrefix]

private lemma finOnesPrefix_cons_succ {k s : ℕ} (b : Bool) (u : Fin k → Bool) :
    finOnesPrefix (s + 1) (Fin.cons b u : Fin (k + 1) → Bool) = (if b then 1 else 0) + finOnesPrefix s u := by
  unfold finOnesPrefix
  have hsplit : Finset.univ.filter (fun i : Fin (k + 1) => i.val < s + 1 ∧ (Fin.cons b u : Fin (k + 1) → Bool) i = true) =
      (if b then {0} else ∅) ∪ (Finset.univ.filter (fun i : Fin k => i.val < s ∧ u i = true)).image Fin.succ := by
    ext i; cases i using Fin.cases with | zero => cases b <;> simp | succ j => cases b <;> simp
  have hdisj : Disjoint (if b then ({0} : Finset (Fin (k + 1))) else ∅)
      ((Finset.univ.filter (fun i : Fin k => i.val < s ∧ u i = true)).image Fin.succ) := by cases b <;> simp
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (Fin.succ_injective k)]; cases b <;> simp

private lemma mem_revBallotFilter_cons (t₀ k a_end : ℕ) (b : Bool) (u : Fin k → Bool) :
    ((Fin.cons b u : Fin (k + 1) → Bool) ∈ revBallotFilter t₀ (k + 1) a_end) ↔
      (2 ^ (t₀ + (k + 1)) < 3 ^ a_end ∧
        (if b then 1 ≤ a_end ∧ u ∈ revBallotFilter t₀ k (a_end - 1) else u ∈ revBallotFilter t₀ k a_end)) := by
  unfold revBallotFilter; simp only [Finset.mem_filter, Finset.mem_univ, true_and, finOnesPrefix_cons_succ]; constructor
  · rintro ⟨hle, hj⟩; have hj0 := hj 0; simp only [Fin.val_zero, Nat.sub_zero, finOnesPrefix_cons_zero] at hj0; refine ⟨hj0, ?_⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hle ⊢
      exact ⟨hle, fun s => by simpa [finOnesPrefix_cons_succ, show t₀ + (k + 1) - (s.val + 1) = t₀ + k - s.val by omega] using hj s.succ⟩
    · simp only [↓reduceIte] at hle ⊢
      refine ⟨by omega, by omega, fun s => ?_⟩
      have hs := hj s.succ; simp only [Fin.val_succ, finOnesPrefix_cons_succ, ↓reduceIte] at hs
      simpa only [show t₀ + (k + 1) - (s.val + 1) = t₀ + k - s.val by omega, show a_end - (1 + finOnesPrefix s.val u) = a_end - 1 - finOnesPrefix s.val u by omega] using hs
  · rintro ⟨hj0, hrest⟩; cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrest; refine ⟨by simpa using hrest.1, fun j => ?_⟩
      cases j using Fin.cases with | zero => simpa [finOnesPrefix_cons_zero] using hj0 | succ s => simpa [finOnesPrefix_cons_succ, show t₀ + (k + 1) - (s.val + 1) = t₀ + k - s.val by omega] using hrest.2 s
    · simp only [↓reduceIte] at hrest ⊢; rcases hrest with ⟨ha1, hle, hfor⟩; refine ⟨by omega, fun j => ?_⟩
      cases j using Fin.cases with | zero => simpa [finOnesPrefix_cons_zero] using hj0 | succ s => simpa [finOnesPrefix_cons_succ, show t₀ + (k + 1) - (s.val + 1) = t₀ + k - s.val by omega, show a_end - (1 + finOnesPrefix s.val u) = a_end - 1 - finOnesPrefix s.val u by omega] using hfor s

private lemma cramerWordWeight_cons {k : ℕ} (b : Bool) (u : Fin k → Bool) :
    cramerWordWeight (Fin.cons b u : Fin (k + 1) → Bool) = (if b then cramerP0 else cramerQ0) * cramerWordWeight u := by
  rw [cramerWordWeight_eq_pow_finOnes, cramerWordWeight_eq_pow_finOnes, finOnesPrefix_cons_succ]; have hle : finOnesPrefix k u ≤ k := finOnesPrefix_le u
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, show k + 1 - finOnesPrefix k u = (k - finOnesPrefix k u) + 1 by omega, pow_succ]; ring
  · simp only [↓reduceIte, add_comm 1 (finOnesPrefix k u), pow_succ]; rw [show k + 1 - (finOnesPrefix k u + 1) = k - finOnesPrefix k u by omega]; ring

private lemma sum_finset_eq_univ_ite {α : Type*} [Fintype α] (S : Finset α) (g : α → ℝ) :
    ∑ x ∈ S, g x = ∑ x : α, if x ∈ S then g x else 0 := by rw [← Finset.sum_filter (p := (· ∈ S)) (s := Finset.univ)]; congr 1; ext x; simp

private lemma revFilter_step_ub (t₀ k a_end : ℕ) (F : ℕ → ℝ) (hF_nn : ∀ a, 0 ≤ F a) :
    ∑ a ∈ Finset.range (t₀ + k + 1), F a * tiltedTailMat (t₀ + k) a a_end ≤
      if 2 ^ (t₀ + (k + 1)) < 3 ^ a_end then cramerQ0 * F a_end + (if 1 ≤ a_end then cramerP0 * F (a_end - 1) else 0) else 0 := by
  have hpt : ∀ a ∈ Finset.range (t₀ + k + 1), F a * tiltedTailMat (t₀ + k) a a_end ≤
      (if 2 ^ (t₀ + (k + 1)) < 3 ^ a_end ∧ a = a_end then cramerQ0 * F a_end else 0) +
      (if 2 ^ (t₀ + (k + 1)) < 3 ^ a_end ∧ 1 ≤ a_end ∧ a = a_end - 1 then cramerP0 * F (a_end - 1) else 0) := fun a _ => by
    rw [tiltedTailMat_eq_sum_bool, Fintype.sum_bool]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, mul_add]
    have hq : F a * (if 2 ^ (t₀ + k + 1) < 3 ^ a ∧ a = a_end then cramerQ0 else 0) ≤ if 2 ^ (t₀ + (k + 1)) < 3 ^ a_end ∧ a = a_end then cramerQ0 * F a_end else 0 := by
      by_cases h2 : a = a_end
      · subst h2; rw [show t₀ + k + 1 = t₀ + (k + 1) by omega]; by_cases hp : 2 ^ (t₀ + (k + 1)) < 3 ^ a <;> simp [hp, mul_comm]
      · simp [h2]
    have hp_t : F a * (if 2 ^ (t₀ + k + 1) < 3 ^ (a + 1) ∧ a + 1 = a_end then cramerP0 else 0) ≤ if 2 ^ (t₀ + (k + 1)) < 3 ^ a_end ∧ 1 ≤ a_end ∧ a = a_end - 1 then cramerP0 * F (a_end - 1) else 0 := by
      by_cases h2 : 1 ≤ a_end ∧ a = a_end - 1
      · rw [show a + 1 = a_end by omega, show t₀ + k + 1 = t₀ + (k + 1) by omega]; by_cases hp : 2 ^ (t₀ + (k + 1)) < 3 ^ a_end <;> simp [hp, h2, mul_comm]
      · have hne : ¬ (2 ^ (t₀ + k + 1) < 3 ^ (a + 1) ∧ a + 1 = a_end) := fun hh => h2 ⟨by omega, by omega⟩; simp [h2, hne]
    linarith only [hq, hp_t]
  have hsum_pt := (Finset.sum_le_sum hpt).trans_eq Finset.sum_add_distrib
  by_cases hpow : 2 ^ (t₀ + (k + 1)) < 3 ^ a_end
  · rw [if_pos hpow]
    have hsq : ∑ a ∈ Finset.range (t₀ + k + 1), (if 2 ^ (t₀ + (k + 1)) < 3 ^ a_end ∧ a = a_end then cramerQ0 * F a_end else 0) ≤ cramerQ0 * F a_end := by
      by_cases hm : a_end ∈ Finset.range (t₀ + k + 1)
      · rw [Finset.sum_eq_single a_end (fun _ _ hne => by simp [hne]) (fun h => absurd hm h)]; simp [hpow]
      · rw [Finset.sum_eq_zero fun a ha => by simp [show a ≠ a_end from fun he => hm (he ▸ ha)]]; exact mul_nonneg cramerQ0_pos.le (hF_nn a_end)
    have hsp : ∑ a ∈ Finset.range (t₀ + k + 1), (if 2 ^ (t₀ + (k + 1)) < 3 ^ a_end ∧ 1 ≤ a_end ∧ a = a_end - 1 then cramerP0 * F (a_end - 1) else 0) ≤ if 1 ≤ a_end then cramerP0 * F (a_end - 1) else 0 := by
      by_cases ha1 : 1 ≤ a_end
      · rw [if_pos ha1]
        by_cases hm : a_end - 1 ∈ Finset.range (t₀ + k + 1)
        · rw [Finset.sum_eq_single (a_end - 1) (fun _ _ hne => by simp [hne]) (fun h => absurd hm h)]; simp [hpow, ha1]
        · rw [Finset.sum_eq_zero fun a ha => by simp [show a ≠ a_end - 1 from fun he => hm (he ▸ ha)]]; exact mul_nonneg cramerP0_pos.le (hF_nn _)
      · rw [if_neg ha1]; exact le_of_eq (Finset.sum_eq_zero fun _ _ => by simp [ha1])
    exact hsum_pt.trans (add_le_add hsq hsp)
  · rw [if_neg hpow]; exact hsum_pt.trans_eq (by simp [hpow])

private lemma sum_univ_cons_bool {k : ℕ} (f : (Fin (k + 1) → Bool) → ℝ) :
    ∑ u : Fin (k + 1) → Bool, f u =
      (∑ u : Fin k → Bool, f (Fin.cons true u)) + ∑ u : Fin k → Bool, f (Fin.cons false u) := by
  rw [← Equiv.sum_comp (consSplitEquivQ4 k), Fintype.sum_prod_type, Fintype.sum_bool]; rfl

private lemma revBallotFilter_succ_sum (t₀ k a_end : ℕ) (F : ℕ → ℝ) (hF : ∀ a, F a = ∑ u ∈ revBallotFilter t₀ k a, cramerWordWeight u) :
    ∑ u ∈ revBallotFilter t₀ (k + 1) a_end, cramerWordWeight u =
      if 2 ^ (t₀ + (k + 1)) < 3 ^ a_end then cramerQ0 * F a_end + (if 1 ≤ a_end then cramerP0 * F (a_end - 1) else 0) else 0 := by
  rw [sum_finset_eq_univ_ite, sum_univ_cons_bool]
  simp only [mem_revBallotFilter_cons, cramerWordWeight_cons, ↓reduceIte, Bool.false_eq_true]
  by_cases hpow : 2 ^ (t₀ + (k + 1)) < 3 ^ a_end
  · rw [if_pos hpow]
    have ht : (∑ u : Fin k → Bool, if 2 ^ (t₀ + (k + 1)) < 3 ^ a_end ∧ 1 ≤ a_end ∧ u ∈ revBallotFilter t₀ k (a_end - 1) then cramerP0 * cramerWordWeight u else 0) = if 1 ≤ a_end then cramerP0 * F (a_end - 1) else 0 := by
      by_cases ha1 : 1 ≤ a_end
      · simp only [hpow, ha1, true_and, ↓reduceIte]
        rw [← Finset.sum_filter (p := (· ∈ revBallotFilter t₀ k (a_end - 1))) (s := Finset.univ), Finset.filter_univ_mem, ← Finset.mul_sum, hF]
      · simp [ha1]
    have hf : (∑ u : Fin k → Bool, if 2 ^ (t₀ + (k + 1)) < 3 ^ a_end ∧ u ∈ revBallotFilter t₀ k a_end then cramerQ0 * cramerWordWeight u else 0) = cramerQ0 * F a_end := by
      simp only [hpow, true_and]
      rw [← Finset.sum_filter (p := (· ∈ revBallotFilter t₀ k a_end)) (s := Finset.univ), Finset.filter_univ_mem, ← Finset.mul_sum, hF]
    linarith only [ht, hf]
  · rw [if_neg hpow]; simp [hpow]

/-- **Time-Reversed Ballot-Column Domination (`Track 47A`):** -/
theorem ballotColDP_le_rev_word_sum (t₀ : ℕ) :
    ∀ k a_end : ℕ, ∑ a₃ ∈ Finset.range (t₀ + 1), (if 2 ^ t₀ < 3 ^ a₃ then (1 : ℝ) else 0) * ballotColDP t₀ a₃ k a_end ≤ ∑ u ∈ revBallotFilter t₀ k a_end, cramerWordWeight u
  | 0, a_end => by
      have h0 : ∑ a₃ ∈ Finset.range (t₀ + 1), (if 2 ^ t₀ < 3 ^ a₃ then (1 : ℝ) else 0) * ballotColDP t₀ a₃ 0 a_end ≤ if 2 ^ t₀ < 3 ^ a_end then (1 : ℝ) else 0 := by
        by_cases ha : a_end ∈ Finset.range (t₀ + 1)
        · rw [Finset.sum_eq_single a_end]
          · rw [ballotColDP_zero_eq]; simp
          · intro a₃ _ hne; rw [ballotColDP_zero_eq, if_neg hne.symm, mul_zero]
          · intro h; exact absurd ha h
        · rw [Finset.sum_eq_zero fun a₃ hm => by have hne : a₃ ≠ a_end := fun h => ha (h ▸ hm); rw [ballotColDP_zero_eq, if_neg hne.symm, mul_zero]]; split_ifs <;> norm_num
      have hrhs : ∑ u ∈ revBallotFilter t₀ 0 a_end, cramerWordWeight u = if 2 ^ t₀ < 3 ^ a_end then 1 else 0 := by
        let e0 : Fin 0 → Bool := Fin.elim0
        by_cases hpow : 2 ^ t₀ < 3 ^ a_end
        · rw [if_pos hpow, Finset.sum_eq_single e0]
          · simp [cramerWordWeight]
          · intro u _ hne; exact False.elim (hne (Subsingleton.elim u e0))
          · intro hnot; exfalso; apply hnot; unfold revBallotFilter; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Nat.zero_le _, fun j => by fin_cases j; simpa [finOnesPrefix] using hpow⟩
        · rw [if_neg hpow]; refine Finset.sum_eq_zero fun u hu => ?_
          exfalso; unfold revBallotFilter at hu; rw [Finset.mem_filter] at hu; have hj0 := hu.2.2 0; simp only [Fin.val_zero, Nat.add_zero, Nat.sub_zero, finOnesPrefix] at hj0; exact hpow (by simpa using hj0)
      linarith only [h0, hrhs]
  | k + 1, a_end => by
      have ih := ballotColDP_le_rev_word_sum t₀ k; let F : ℕ → ℝ := fun a => ∑ u ∈ revBallotFilter t₀ k a, cramerWordWeight u
      have hswap : ∑ a₃ ∈ Finset.range (t₀ + 1), (if 2 ^ t₀ < 3 ^ a₃ then (1 : ℝ) else 0) * ballotColDP t₀ a₃ (k + 1) a_end =
          ∑ a ∈ Finset.range (t₀ + k + 1), (∑ a₃ ∈ Finset.range (t₀ + 1), (if 2 ^ t₀ < 3 ^ a₃ then (1 : ℝ) else 0) * ballotColDP t₀ a₃ k a) * tiltedTailMat (t₀ + k) a a_end := by
        simp_rw [ballotColDP_succ_eq, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      have h1 : _ ≤ ∑ a ∈ Finset.range (t₀ + k + 1), F a * tiltedTailMat (t₀ + k) a a_end := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (ih a) (tiltedTailMat_nonneg _ _ _)
      have h2 := revFilter_step_ub t₀ k a_end F (fun a => Finset.sum_nonneg fun u _ => cramerWordWeight_nonneg u)
      have hrhs_eq := revBallotFilter_succ_sum t₀ k a_end F (fun _ => rfl); linarith only [hswap, h1, h2, hrhs_eq]

/-! ## 3. Quarter-4 Damped Spitzer-Raney Meander Bound (`O(1 / √L)`) -/

private lemma quarter4_fiber_le_ballot_prod {m : ℕ} (jMax : (Fin m → Bool) → Fin (m + 1))
    (hmax : ∀ u j, natDrift m u j ≤ natDrift m u (jMax u)) {j : ℕ} (hj : j ≤ m) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin m → Bool => (jMax u).val = j),
      cramerWordWeight u * (cramerQ0 / cramerP0) ^ ((finOnesPrefix (jMax u).val u : ℝ) - cramerP0 * ((jMax u).val : ℝ)) ≤
      normBallot j * negBallotMass (m - j) := by
  let Sj := Finset.univ.filter (fun u : Fin m → Bool => (jMax u).val = j)
  let psi : (Fin m → Bool) → (Fin j → Bool) × (Fin (m - j) → Bool) := fun u =>
    (fun i => u ⟨j - 1 - i.val, by have := i.isLt; omega⟩, fun i => u ⟨j + i.val, by have := i.isLt; omega⟩)
  let F : (Fin j → Bool) × (Fin (m - j) → Bool) → ℝ := fun p =>
    (2 : ℝ) ^ (-(binEntropy cramerP0 * (j : ℝ))) * cramerWordWeight p.2
  have hpt : ∀ u ∈ Sj, cramerWordWeight u * (cramerQ0 / cramerP0) ^ ((finOnesPrefix (jMax u).val u : ℝ) - cramerP0 * ((jMax u).val : ℝ)) = F (psi u) := fun u hu => by
    have heq : (jMax u).val = j := (Finset.mem_filter.mp hu).2
    rw [heq]; rcases cramerWordWeight_split_at hj u with ⟨ha1, hw⟩; rw [hw]
    exact cramerWordWeight_mul_damped_max (psi u).1 (psi u).2 (finOnesPrefix j u) ha1.symm
  have hinj : Set.InjOn psi (Sj : Set (Fin m → Bool)) := fun u₁ _ u₂ _ h => by
    ext i; have hi_lt := i.isLt
    by_cases hi : i.val < j
    · have he1 := congrFun (congrArg Prod.fst h) ⟨j - 1 - i.val, by omega⟩; dsimp [psi] at he1
      rwa [show (⟨j - 1 - (j - 1 - i.val), by omega⟩ : Fin m) = i from Fin.ext (by dsimp only; omega)] at he1
    · have he2 := congrFun (congrArg Prod.snd h) ⟨i.val - j, by omega⟩; dsimp [psi] at he2
      rwa [show (⟨j + (i.val - j), by omega⟩ : Fin m) = i from Fin.ext (by dsimp only; omega)] at he2
  have hsub_prod : Sj.image psi ⊆ ballotPosWords j ×ˢ ballotNegWords (m - j) := fun p hp => by
    rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
    have heq : (jMax u).val = j := (Finset.mem_filter.mp hu).2
    have hsp := natDrift_max_splits u (jMax u) (hmax u)
    subst heq; exact Finset.mem_product.mpr hsp
  calc ∑ u ∈ Sj, cramerWordWeight u * (cramerQ0 / cramerP0) ^ ((finOnesPrefix (jMax u).val u : ℝ) - cramerP0 * ((jMax u).val : ℝ))
      = ∑ u ∈ Sj, F (psi u) := Finset.sum_congr rfl hpt
    _ = ∑ p ∈ Sj.image psi, F p := (Finset.sum_image hinj).symm
    _ ≤ ∑ p ∈ ballotPosWords j ×ˢ ballotNegWords (m - j), F p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_prod fun p _ _ => mul_nonneg (by positivity) (cramerWordWeight_nonneg p.2)
    _ = (∑ _u₁ ∈ ballotPosWords j, (2 : ℝ) ^ (-(binEntropy cramerP0 * (j : ℝ)))) * ∑ u₂ ∈ ballotNegWords (m - j), cramerWordWeight u₂ := by
        rw [Finset.sum_product, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    _ = normBallot j * negBallotMass (m - j) := by
        simp only [Finset.sum_const, nsmul_eq_mul, negBallotMass]; unfold normBallot ballotWordCount
        change (ballotPosWords j).card * (2 : ℝ) ^ (-(binEntropy cramerP0 * (j : ℝ))) * _ =
          (ballotPosWords j).card / (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (j : ℝ)) * _
        rw [show cramerP0 = Real.log 2 / Real.log 3 from rfl, Real.rpow_neg (by norm_num), div_eq_mul_inv]; ring

/-- **Quarter-4 Damped Spitzer-Raney Meander Bound (`O(1 / √L)`):** -/
theorem quarter4_damped_ballot_sum_le_inv_sqrt :
    ∃ C_q4 : ℝ, 0 < C_q4 ∧ ∀ {L : ℕ}, 64 ≤ L →
      let t₃ := 3 * (L / 4); let m := L - t₃
      ∑ a_L ∈ (Finset.range (L + 1)).filter (fun a => 2 ^ L < 3 ^ a),
        (cramerQ0 / cramerP0) ^ ((a_L : ℝ) - cramerP0 * (L : ℝ)) *
          ∑ u ∈ revBallotFilter t₃ m a_L, cramerWordWeight u ≤
        C_q4 / Real.sqrt (L : ℝ) := by
  rcases ballot_normalised_series_summable_and_k_inv_three_halves.2.1 with ⟨C₃₂, hC32_pos, hnorm_bd⟩
  refine ⟨6 * (32 * Real.exp 72 + 4 * C₃₂), by positivity, fun {L} hL => ?_⟩
  intro t₃ m
  have hm16 : 16 ≤ m := by dsimp [m, t₃]; omega
  have hmL : m ≤ L := by dsimp [m]; omega
  let S_L := (Finset.range (L + 1)).filter (fun a => 2 ^ L < 3 ^ a)
  let d : ℕ → ℝ := fun a_L => (cramerQ0 / cramerP0) ^ ((a_L : ℝ) - cramerP0 * (L : ℝ))
  have hd_nn : ∀ a_L, 0 ≤ d a_L := fun a_L => Real.rpow_nonneg (div_pos cramerQ0_pos cramerP0_pos).le _
  let jMax : (Fin m → Bool) → Fin (m + 1) := fun u =>
    (Finset.exists_max_image Finset.univ (natDrift m u) Finset.univ_nonempty).choose
  have hjMax_spec : ∀ u (j : Fin (m + 1)), natDrift m u j ≤ natDrift m u (jMax u) := fun u j =>
    (Finset.exists_max_image Finset.univ (natDrift m u) Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ j)
  have hswap : ∑ a_L ∈ S_L, d a_L * ∑ u ∈ revBallotFilter t₃ m a_L, cramerWordWeight u =
      ∑ u : Fin m → Bool, cramerWordWeight u * ∑ a_L ∈ S_L.filter (fun a_L => u ∈ revBallotFilter t₃ m a_L), d a_L := by
    calc ∑ a_L ∈ S_L, d a_L * ∑ u ∈ revBallotFilter t₃ m a_L, cramerWordWeight u
        = ∑ a_L ∈ S_L, ∑ u : Fin m → Bool, (if u ∈ revBallotFilter t₃ m a_L then d a_L * cramerWordWeight u else 0) :=
          Finset.sum_congr rfl fun a_L _ => by rw [Finset.mul_sum, sum_finset_eq_univ_ite]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      _ = ∑ u : Fin m → Bool, ∑ a_L ∈ S_L, (if u ∈ revBallotFilter t₃ m a_L then d a_L * cramerWordWeight u else 0) := Finset.sum_comm
      _ = ∑ u : Fin m → Bool, cramerWordWeight u * ∑ a_L ∈ S_L.filter (fun a_L => u ∈ revBallotFilter t₃ m a_L), d a_L :=
          Finset.sum_congr rfl fun u _ => by
            rw [Finset.sum_filter (p := fun a_L => u ∈ revBallotFilter t₃ m a_L), Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  have hinner_u : ∀ u : Fin m → Bool, cramerWordWeight u * ∑ a_L ∈ S_L.filter (fun a_L => u ∈ revBallotFilter t₃ m a_L), d a_L ≤
        3 * (cramerWordWeight u * (cramerQ0 / cramerP0) ^ ((finOnesPrefix (jMax u).val u : ℝ) - cramerP0 * ((jMax u).val : ℝ))) := fun u => by
    let j := (jMax u).val; let a := finOnesPrefix j u
    have hsub_f : S_L.filter (fun a_L => u ∈ revBallotFilter t₃ m a_L) ⊆
        (Finset.range (L + 1)).filter (fun a_L => 2 ^ (L - j) < 3 ^ (a_L - a) ∧ a ≤ a_L) := fun a_L haL => by
      rw [Finset.mem_filter] at haL ⊢; have hrv := (Finset.mem_filter.mp haL.2).2
      have hpref_j : a ≤ finOnesPrefix m u := by
        unfold finOnesPrefix; exact Finset.card_le_card fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact ⟨lt_of_lt_of_le hi.1 (Nat.lt_succ_iff.mp (jMax u).isLt), hi.2⟩
      have hj_cond := hrv.2 (jMax u); rw [show t₃ + m - j = L - j by dsimp [j, m, t₃]; omega] at hj_cond
      exact ⟨(Finset.mem_filter.mp haL.1).1, hj_cond, hpref_j.trans hrv.1⟩
    nlinarith [mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub_f (fun _ _ _ => hd_nn _)).trans
      (dbsb_geom_damped_sum_shifted L j a (le_trans (Nat.lt_succ_iff.mp (jMax u).isLt) hmL))) (cramerWordWeight_nonneg u)]
  have hpart : ∑ u : Fin m → Bool,
        cramerWordWeight u * (cramerQ0 / cramerP0) ^ ((finOnesPrefix (jMax u).val u : ℝ) - cramerP0 * ((jMax u).val : ℝ)) =
      ∑ j ∈ Finset.range (m + 1), ∑ u ∈ Finset.univ.filter (fun u : Fin m → Bool => (jMax u).val = j),
        cramerWordWeight u * (cramerQ0 / cramerP0) ^ ((finOnesPrefix (jMax u).val u : ℝ) - cramerP0 * ((jMax u).val : ℝ)) := by
    rw [← Finset.sum_biUnion (fun j₁ _ j₂ _ hne => by
      dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro u h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2))]
    congr 1; ext u; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, true_and, true_iff]
    exact ⟨(jMax u).val, (jMax u).isLt, rfl⟩
  have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m))
  have hsqrtL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < L))
  have hsplit_j : Finset.range (m + 1) = Finset.range (m / 2 + 1) ∪ Finset.Icc (m / 2 + 1) m := by
    ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
  have hdisj_j : Disjoint (Finset.range (m / 2 + 1)) (Finset.Icc (m / 2 + 1) m) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
  have hlow_sum : ∑ j ∈ Finset.range (m / 2 + 1), normBallot j * negBallotMass (m - j) ≤ (32 * Real.exp 72) / Real.sqrt (m : ℝ) := by
    have hm_half1 : 1 ≤ m - m / 2 := by omega
    have hsqrt_half : Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt ((m - m / 2 : ℕ) : ℝ) := by
      calc Real.sqrt (m : ℝ) ≤ Real.sqrt (4 * ((m - m / 2 : ℕ) : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m ≤ 4 * (m - m / 2)))
        _ = 2 * Real.sqrt ((m - m / 2 : ℕ) : ℝ) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hneg_bd : ∀ j ∈ Finset.range (m / 2 + 1), negBallotMass (m - j) ≤ 32 / Real.sqrt (m : ℝ) := fun j hj => by
      have hj_le : j ≤ m / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hrat : 16 / Real.sqrt ((m - m / 2 : ℕ) : ℝ) ≤ 32 / Real.sqrt (m : ℝ) := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hm_half1)) hsqrtm_pos]; linarith only [hsqrt_half]
      exact (negBallotMass_antitone (show m - m / 2 ≤ m - j by omega)).trans ((negBallotMass_le_inv_sqrt hm_half1).trans hrat)
    calc ∑ j ∈ Finset.range (m / 2 + 1), normBallot j * negBallotMass (m - j)
        ≤ ∑ j ∈ Finset.range (m / 2 + 1), normBallot j * (32 / Real.sqrt (m : ℝ)) :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hneg_bd j hj) (div_nonneg (Nat.cast_nonneg _) (by positivity))
      _ = (∑ j ∈ Finset.range (m / 2 + 1), normBallot j) * (32 / Real.sqrt (m : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ Real.exp 72 * (32 / Real.sqrt (m : ℝ)) := mul_le_mul_of_nonneg_right (ballot_normalised_series_summable_and_k_inv_three_halves.1 (m / 2)) (by positivity)
      _ = (32 * Real.exp 72) / Real.sqrt (m : ℝ) := by ring
  have hhi_sum : ∑ j ∈ Finset.Icc (m / 2 + 1) m, normBallot j * negBallotMass (m - j) ≤ (4 * C₃₂) / Real.sqrt (m : ℝ) := by
    have hsqrt_le : ∀ j ∈ Finset.Icc (m / 2 + 1) m, normBallot j ≤ 4 * C₃₂ / ((m : ℝ) * Real.sqrt (m : ℝ)) := fun j hj => by
      have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      have hmj : m ≤ 2 * j := by have := (Finset.mem_Icc.mp hj).1; omega
      have hjr_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
      have hmr_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hsq_rel : Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt (j : ℝ) := by
        calc Real.sqrt (m : ℝ) ≤ Real.sqrt (4 * (j : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m ≤ 4 * j))
          _ = 2 * Real.sqrt (j : ℝ) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      have hnorm_j : normBallot j ≤ C₃₂ / ((j : ℝ) * Real.sqrt (j : ℝ)) := by
        unfold normBallot; exact (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr (hnorm_bd j hj1)
      have hden : (m : ℝ) * Real.sqrt (m : ℝ) ≤ 4 * ((j : ℝ) * Real.sqrt (j : ℝ)) := by
        nlinarith [show (m : ℝ) ≤ 2 * (j : ℝ) by exact_mod_cast hmj]
      refine hnorm_j.trans ?_
      rw [div_le_div_iff₀ (mul_pos hjr_pos (Real.sqrt_pos.mpr hjr_pos)) (mul_pos hmr_pos hsqrtm_pos)]; nlinarith
    have hcard_le : ((Finset.Icc (m / 2 + 1) m).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc (m / 2 + 1) m).card ≤ m)
    calc ∑ j ∈ Finset.Icc (m / 2 + 1) m, normBallot j * negBallotMass (m - j)
        ≤ ∑ _j ∈ Finset.Icc (m / 2 + 1) m, (4 * C₃₂ / ((m : ℝ) * Real.sqrt (m : ℝ))) :=
          Finset.sum_le_sum fun j hj => by simpa [mul_one] using mul_le_mul (hsqrt_le j hj) (negBallotMass_le_one _) (negBallotMass_nonneg _) (by positivity)
      _ ≤ (m : ℝ) * (4 * C₃₂ / ((m : ℝ) * Real.sqrt (m : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (4 * C₃₂) / Real.sqrt (m : ℝ) := by
          have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
          rw [← mul_div_assoc, mul_div_mul_left _ _ hm_ne]
  have hsqrtL_m : Real.sqrt (L : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
    calc Real.sqrt (L : ℝ) ≤ Real.sqrt (4 * (m : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast (by dsimp [m, t₃]; omega : L ≤ 4 * m))
      _ = 2 * Real.sqrt (m : ℝ) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  calc ∑ a_L ∈ S_L, d a_L * ∑ u ∈ revBallotFilter t₃ m a_L, cramerWordWeight u
      ≤ 3 * ∑ u : Fin m → Bool, cramerWordWeight u * (cramerQ0 / cramerP0) ^ ((finOnesPrefix (jMax u).val u : ℝ) - cramerP0 * ((jMax u).val : ℝ)) := by
        rw [hswap, Finset.mul_sum]; exact Finset.sum_le_sum fun u _ => hinner_u u
    _ ≤ 3 * ∑ j ∈ Finset.range (m + 1), normBallot j * negBallotMass (m - j) := by
        rw [hpart]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
          quarter4_fiber_le_ballot_prod jMax hjMax_spec (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (by norm_num)
    _ ≤ 3 * ((32 * Real.exp 72 + 4 * C₃₂) / Real.sqrt (m : ℝ)) := by
        rw [hsplit_j, Finset.sum_union hdisj_j]
        exact mul_le_mul_of_nonneg_left (by rw [add_div]; exact add_le_add hlow_sum hhi_sum) (by norm_num)
    _ ≤ 6 * (32 * Real.exp 72 + 4 * C₃₂) / Real.sqrt (L : ℝ) := by
        rw [show 3 * ((32 * Real.exp 72 + 4 * C₃₂) / Real.sqrt (m : ℝ)) = (3 * (32 * Real.exp 72 + 4 * C₃₂)) / Real.sqrt (m : ℝ) by ring, div_le_div_iff₀ hsqrtm_pos hsqrtL_pos]
        have hpos_const : 0 ≤ 3 * (32 * Real.exp 72 + 4 * C₃₂) := by positivity
        nlinarith [hsqrtL_m]

/-! ## 4. `O(√L)` Sublinear Bridge 1 Closure & `DE-0112` Full-Horizon Barrier -/

/-- **Unconditional `O(1 / L)` Transfer DP Bound (`Track 47A`):** -/
theorem swap3TransferDP_le_inv_L_mul_sliceMass :
    ∃ C_dp : ℝ, 0 < C_dp ∧ ∀ {L : ℕ}, 64 ≤ L → ∀ ξ : ZMod (2 ^ L),
      swap3TransferDP L ξ ≤ (C_dp / (L : ℝ)) * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * tiltedSliceMass L ξ (L / 6) := by
  obtain ⟨C_q4, hCq4_pos, hq4⟩ := quarter4_damped_ballot_sum_le_inv_sqrt
  refine ⟨48 * C_q4, by positivity, fun {L} hL ξ => ?_⟩
  rw [swap3TransferDP_eq_two_pow_binEntropy_mul_damped (by omega) ξ]
  let t₃ := 3 * (L / 4); let m := L - t₃
  have hm_eq : 3 * (L / 3 - L / 4) + (L - 3 * (L / 3)) = m := by dsimp [m, t₃]; omega
  let S_L := (Finset.range (L + 1)).filter (fun a => 2 ^ L < 3 ^ a)
  let d : ℕ → ℝ := fun a_L => (cramerQ0 / cramerP0) ^ ((a_L : ℝ) - cramerP0 * (L : ℝ))
  have hd_nn : ∀ a_L, 0 ≤ d a_L := fun a_L => Real.rpow_nonneg (div_pos cramerQ0_pos cramerP0_pos).le _
  have h1 : ∑ a_L ∈ S_L, d a_L * tiltedDPTail L ξ (L - 3 * (L / 3)) a_L ≤ ∑ a_L ∈ S_L, d a_L * ∑ a₃ ∈ Finset.range (t₃ + 1),
      (if 2 ^ t₃ < 3 ^ a₃ then (48 / Real.sqrt (L : ℝ)) * tiltedSliceMass L ξ (L / 6) else 0) * ballotColDP t₃ a₃ m a_L := by
    refine Finset.sum_le_sum fun a_L _ => mul_le_mul_of_nonneg_left ?_ (hd_nn a_L)
    have hdom := tiltedDPTail_quarter4_dom (by omega : 4 ≤ L) ξ (L - 3 * (L / 3)) a_L
    rw [hm_eq] at hdom
    refine hdom.trans (Finset.sum_le_sum fun a₃ _ => mul_le_mul_of_nonneg_right ?_ (ballotColDP_nonneg _ _ _ _))
    split_ifs <;> [exact tiltedDPBlock_quarter_le_inv_sqrt_sliceMass hL ξ a₃; exact le_rfl]
  have h2 : ∑ a_L ∈ S_L, d a_L * ∑ a₃ ∈ Finset.range (t₃ + 1),
        (if 2 ^ t₃ < 3 ^ a₃ then (48 / Real.sqrt (L : ℝ)) * tiltedSliceMass L ξ (L / 6) else 0) * ballotColDP t₃ a₃ m a_L =
      (48 / Real.sqrt (L : ℝ)) * tiltedSliceMass L ξ (L / 6) *
        ∑ a_L ∈ S_L, d a_L * ∑ a₃ ∈ Finset.range (t₃ + 1), (if 2 ^ t₃ < 3 ^ a₃ then (1 : ℝ) else 0) * ballotColDP t₃ a₃ m a_L := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a_L _ => ?_
    simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₃ _ => ?_; split_ifs <;> ring
  have h3 : ∑ a_L ∈ S_L, d a_L * ∑ a₃ ∈ Finset.range (t₃ + 1), (if 2 ^ t₃ < 3 ^ a₃ then (1 : ℝ) else 0) * ballotColDP t₃ a₃ m a_L ≤
      C_q4 / Real.sqrt (L : ℝ) :=
    (Finset.sum_le_sum fun a_L _ => mul_le_mul_of_nonneg_left (ballotColDP_le_rev_word_sum t₃ m a_L) (hd_nn a_L)).trans (hq4 hL)
  have h4 : (48 / Real.sqrt (L : ℝ)) * tiltedSliceMass L ξ (L / 6) * (C_q4 / Real.sqrt (L : ℝ)) =
      ((48 * C_q4) / (L : ℝ)) * tiltedSliceMass L ξ (L / 6) := by
    have hsq : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg L)
    calc _ = (48 * C_q4) / (Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ)) * tiltedSliceMass L ξ (L / 6) := by ring
      _ = ((48 * C_q4) / (L : ℝ)) * tiltedSliceMass L ξ (L / 6) := by rw [hsq]
  have hmain := h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (mul_nonneg (by positivity) (tiltedSliceMass_nonneg L ξ (L / 6))))
  rw [h4] at hmain
  calc (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * ∑ a_L ∈ S_L, d a_L * tiltedDPTail L ξ (L - 3 * (L / 3)) a_L
      ≤ (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * (((48 * C_q4) / (L : ℝ)) * tiltedSliceMass L ξ (L / 6)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = ((48 * C_q4) / (L : ℝ)) * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * tiltedSliceMass L ξ (L / 6) := by ring

/-- **Unconditional `O(√L)` Sublinear Damped `swap3Avg` Bound (`Track 47A`):** -/
theorem swap3Avg_le_sqrt_mul_tiltedSliceMass :
    ∃ C_sub : ℝ, 0 < C_sub ∧ ∀ {L : ℕ}, 64 ≤ L → ∀ ξ : ZMod (2 ^ L),
      swap3Avg L ξ ≤ C_sub * Real.sqrt (L : ℝ) * tiltedSliceMass L ξ (L / 6) := by
  obtain ⟨c₀, hc₀_pos, hspitz⟩ := spitzer_ballot_k_inv_three_halves_lower_bound
  obtain ⟨C_dp, hCdp_pos, hdp_bd⟩ := swap3TransferDP_le_inv_L_mul_sliceMass
  refine ⟨C_dp / c₀, div_pos hCdp_pos hc₀_pos, fun {L} hL ξ => ?_⟩
  have hdp := hdp_bd hL ξ; have hsp := hspitz L (by omega)
  have h2H_pos : 0 < (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) := by positivity
  have hB_pos : 0 < ((SwapHypercubeCore.ballotWords L).card : ℝ) := lt_of_lt_of_le (by positivity) hsp
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hsq_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hLr_pos
  have hlow_inv : (((SwapHypercubeCore.ballotWords L).card : ℝ))⁻¹ ≤
      ((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ))) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hB_pos (by positivity)]
    rw [div_le_iff₀ (mul_pos hLr_pos hsq_pos)] at hsp; linarith only [hsp]
  calc swap3Avg L ξ = swap3TransferDP L ξ * (((SwapHypercubeCore.ballotWords L).card : ℝ))⁻¹ := by rw [swap3Avg_eq_transfer_dp, div_eq_mul_inv]
    _ ≤ ((C_dp / (L : ℝ)) * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * tiltedSliceMass L ξ (L / 6)) *
          (((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)))) :=
        mul_le_mul hdp hlow_inv (inv_nonneg.mpr hB_pos.le) (mul_nonneg (by positivity) (tiltedSliceMass_nonneg L ξ (L / 6)))
    _ = (C_dp / c₀) * Real.sqrt (L : ℝ) * tiltedSliceMass L ξ (L / 6) := by field_simp [hc₀_pos.ne', h2H_pos.ne', hLr_pos.ne']

private lemma pbsmd_ico_single_le (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) {L a b : ℕ} (ha : a ≤ L) (hb : L < b) :
    f L ≤ ∑ i ∈ Finset.Ico a b, f i :=
  Finset.single_le_sum (fun i _ => hf i) (Finset.mem_Ico.mpr ⟨ha, hb⟩)

/-- Weakened sublinear polynomial-band slice-mass decay hypothesis (`O(L^(-1/2 - 5δ))`). -/
def PolyBandSublinearSliceMassDecay (δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → (circDist L ξ : ℝ) < (L : ℝ) ^ (4 * δ) →
      tiltedSliceMass L ξ (L / 6) ≤ C / (L : ℝ) ^ ((1 / 2 : ℝ) + 5 * δ)

/-- **Sublinear Parametric Bridge 1 Threshold Collapse (`Track 47A`):** -/
theorem poly_band_sublinear_slice_mass_closes_bridge1 {δ : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hdec : PolyBandSublinearSliceMassDecay δ) :
    (∃ C_avg : ℝ, 0 < C_avg ∧ ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → (circDist L ξ : ℝ) < (L : ℝ) ^ (4 * δ) →
        swap3Avg L ξ ≤ C_avg * (L : ℝ) ^ (-(5 * δ))) ∧
    (∃ C_tv : ℝ, 0 < C_tv ∧ ∀ L : ℕ, 2 ≤ L →
      cellTV (a_poly_eps δ L) L (ballotProbH 1 1 L) ≤ C_tv * (L : ℝ) ^ (-δ) ∧
      w1Dist L (ballotProbH 1 1 L) ≤ C_tv * (L : ℝ) ^ (-δ)) ∧
    (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      let M : ℕ := Nat.floor ((δ / 4) * Real.logb 2 (K : ℝ))
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
        ballotLiftIndH 1 1 (K + M) x ≤
        (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) * (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ))) := by
  rcases hdec with ⟨C, hC_pos, L₁, _, hL1⟩; obtain ⟨C_sub, hCsub_pos, hsub⟩ := swap3Avg_le_sqrt_mul_tiltedSliceMass
  let C_avg := C_sub * C; have hCavg_pos : 0 < C_avg := mul_pos hCsub_pos hC_pos
  let L_thr := Nat.ceil ((4 : ℝ) ^ (1 / δ)) + 64; let L_cut := max (max 64 L₁) L_thr
  have havg : ∀ L : ℕ, L_cut ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → (circDist L ξ : ℝ) < (L : ℝ) ^ (4 * δ) → swap3Avg L ξ ≤ C_avg * (L : ℝ) ^ (-(5 * δ)) := fun L hL ξ hξ hdist => by
    have hL64 : 64 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
    have hL1' : L₁ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
    have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hrpow_id : Real.sqrt (L : ℝ) * (C / (L : ℝ) ^ ((1 / 2 : ℝ) + 5 * δ)) = C * (L : ℝ) ^ (-(5 * δ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_add hLr_pos, Real.rpow_neg hLr_pos.le]
      field_simp [(Real.rpow_pos_of_pos hLr_pos (1 / 2 : ℝ)).ne', (Real.rpow_pos_of_pos hLr_pos (5 * δ)).ne']
    calc swap3Avg L ξ ≤ C_sub * Real.sqrt (L : ℝ) * tiltedSliceMass L ξ (L / 6) := hsub hL64 ξ
      _ ≤ C_sub * Real.sqrt (L : ℝ) * (C / (L : ℝ) ^ ((1 / 2 : ℝ) + 5 * δ)) := mul_le_mul_of_nonneg_left (hL1 L hL1' ξ hξ hdist) (mul_nonneg hCsub_pos.le (Real.sqrt_nonneg _))
      _ = C_avg * (L : ℝ) ^ (-(5 * δ)) := by rw [mul_assoc, hrpow_id]; dsimp [C_avg]; ring
  let term : ℕ → ℝ := fun L => 2 / (3 ^ a_poly_eps δ L : ℝ) + cellTV (a_poly_eps δ L) L (ballotProbH 1 1 L) + (3 ^ a_poly_eps δ L : ℝ) / (2 ^ L : ℝ)
  have hterm_nn : ∀ i : ℕ, 0 ≤ (i : ℝ) ^ δ * term i := fun i =>
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (add_nonneg (by positivity) (cellTV_nonneg _ _ _)) (by positivity))
  let C_pref : ℝ := ∑ L ∈ Finset.Ico 2 L_cut, (L : ℝ) ^ δ * term L
  let C_tail : ℝ := 20 + 2 * C_avg; let C_tv : ℝ := max C_tail C_pref + 1
  have hCtv_pos : 0 < C_tv := by have hpref_nn : 0 ≤ C_pref := Finset.sum_nonneg fun i _ => hterm_nn i; dsimp [C_tv]; linarith [le_max_right C_tail C_pref, hpref_nn]
  have hterm_all : ∀ L : ℕ, 2 ≤ L → term L ≤ C_tv * (L : ℝ) ^ (-δ) := fun L hL => by
    have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    by_cases hcut : L_cut ≤ L
    · have h4d : (4 : ℝ) ^ (1 / δ) ≤ (L : ℝ) := Nat.ceil_le.mp (le_trans (Nat.le_add_right _ 64) (le_trans (le_max_right _ _) hcut))
      exact (pbsmd_tail_bound hδ_pos hδ_half hCavg_pos (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hcut) h4d (havg L hcut)).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C_tv, C_tail]; linarith [le_max_left C_tail C_pref]) (by positivity))
    · have hle : (L : ℝ) ^ δ * term L ≤ C_pref := pbsmd_ico_single_le (fun i => (i : ℝ) ^ δ * term i) hterm_nn hL (Nat.lt_of_not_le hcut)
      have ht : term L ≤ C_pref * (L : ℝ) ^ (-δ) := by
        rw [Real.rpow_neg hLr_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hLr_pos δ)]; linarith only [hle]
      exact ht.trans (mul_le_mul_of_nonneg_right (by dsimp [C_tv]; linarith [le_max_right C_tail C_pref]) (by positivity))
  have hcell_w1 : ∀ L : ℕ, 2 ≤ L → cellTV (a_poly_eps δ L) L (ballotProbH 1 1 L) ≤ C_tv * (L : ℝ) ^ (-δ) ∧ w1Dist L (ballotProbH 1 1 L) ≤ C_tv * (L : ℝ) ^ (-δ) := fun L hL => by
    have ht := hterm_all L hL; have hwL := ballotProbH_isProbWeight (sum_ballotLiftIndH_one_pos L)
    have h1 := w1Dist_le_cell_mesh_add_w1CellDist (a_poly_eps δ L) L hwL; have h2 := w1CellDist_le_cellTV (a := a_poly_eps δ L) hwL
    dsimp [term] at ht; exact ⟨by linarith only [ht, (by positivity : 0 ≤ 2 / (3 ^ a_poly_eps δ L : ℝ)), (by positivity : 0 ≤ (3 ^ a_poly_eps δ L : ℝ) / (2 ^ L : ℝ))], by linarith only [ht, h1, h2]⟩
  have hpost := (m_step_prepending_cell_transport_and_log_depth_reduction).2.2.1 C_tv δ (a_poly_eps δ) hCtv_pos hδ_pos hterm_all
  exact ⟨⟨C_avg, hCavg_pos, L_cut, le_trans (le_max_left _ _) (le_max_left _ _), havg⟩, ⟨C_tv, hCtv_pos, hcell_w1⟩, hpost⟩

/-- **`DE-0112` Full-Horizon Cramér Slope `3^(θ L)` Barrier:** -/
theorem full_horizon_cramer_slope_three_pow_barrier {θ M : ℝ} (hθ : 0 < θ) (_hM : 0 < M) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ A : ℕ, 2 ^ L < 3 ^ A → M ≤ (3 : ℝ) ^ (θ * (A : ℝ)) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let N_min : ℕ := Nat.ceil (Real.log (max M 1) / (θ * Real.log 3))
  refine ⟨max 2 (2 * N_min), fun L hL A hpow => ?_⟩
  have hL2 : 2 ≤ L := le_trans (le_max_left _ _) hL
  have hN_le : N_min ≤ L / 2 := by have := le_trans (le_max_right 2 (2 * N_min)) hL; omega
  have hhalf_le : L / 2 ≤ A := by
    by_contra hlt; have hA_lt : A < L / 2 := Nat.lt_of_not_le hlt
    have h3A : 3 ^ A < 3 ^ (L / 2) := Nat.pow_lt_pow_right (by decide) hA_lt
    have h3_4 : 3 ^ (L / 2) ≤ 4 ^ (L / 2) := Nat.pow_le_pow_left (by decide) _
    have h4_2 : 4 ^ (L / 2) ≤ 2 ^ L := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hNA : (N_min : ℝ) ≤ (A : ℝ) := by exact_mod_cast le_trans hN_le hhalf_le
  have hlogM : Real.log (max M 1) ≤ θ * (A : ℝ) * Real.log 3 := by
    have hc := (div_le_iff₀ (mul_pos hθ hlog3)).mp (Nat.le_ceil (Real.log (max M 1) / (θ * Real.log 3)))
    nlinarith [mul_pos hθ hlog3]
  have hexp : max M 1 ≤ Real.exp (θ * (A : ℝ) * Real.log 3) := by
    rw [← Real.exp_log (lt_of_lt_of_le (by positivity) (le_max_right M 1))]; exact Real.exp_le_exp.mpr hlogM
  rw [Real.rpow_def_of_pos (by norm_num), show Real.log 3 * (θ * (A : ℝ)) = θ * (A : ℝ) * Real.log 3 by ring]
  exact (le_max_left M 1).trans hexp

end CollatzAnalytic.QuarterSplitMeanderAndSublinearBridge1Core

-- APAF Bioinformatics | QuarterSplitMeanderAndSublinearBridge1Core.lean | Approved | 2026-12-13

