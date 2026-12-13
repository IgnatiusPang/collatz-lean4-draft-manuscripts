/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ABCBridge1ReductionCore

/-!
# `{2, 3}`-Free Ladder Repulsion, Exhausted Anti-Reentry Lock, & Tiny-Gap `abc` (`Track 44A`)

Advances `Bridge 1` across three structural mechanisms:

1. **Unconditional `{2, 3}`-Free Ladder Pairwise Repulsion (`three_free_ladder_pairwise_repulsion`):**
   At any bit horizon `M ≤ L` and non-zero frequency `ξ : ZMod (2 ^ L)`, any two `{2, 3}`-free
   exponents `K₁ < K₂` whose lower residue `u₁` satisfies `3 ∤ u₁` obey
   `3^(K₂ - K₁) * u₂ ≡ u₁ (mod 2^M)` with `3^(K₂ - K₁) * u₂ ≠ u₁` in `ℤ`, forcing
   `2^M ≤ 3^(K₂ - K₁) * |u₂| + |u₁|`.
2. **Global Telescoping Depth Conservation & Unconditional Counting Cap:**
   Along any increasing chain `K₀ < ... < K_m ≤ L` of `{2, 3}`-free `1/4`-box residues,
   bit depths telescope globally to `∑ log(3 · 2^M / (4 |u_{K_i}|)) ≤ L · log 3`, capping
   the global count of `D`-deep `{2, 3}`-free keys at `≤ 2 * L / D + 2` unconditionally.
3. **Unconditional Exhausted-State `1`-Step & `2`-Step Anti-Reentry Locks:**
   Once a `160`-box residual `s₁` exhausts its `3`-adic valuation (`3 ∤ s₁`), every `1`-step
   (`da ≤ 3`) and `2`-step (`da ≤ 4`) `160`-box successor forces `da = 0 ∧ v₃(s₂) = 0 ∧ s₂ = s₁`
   and cannot re-enter `IsStubbornState`.
4. **Tiny-Gap `{2, 3}`-Power `abc` Reduction (`TwoThreeTinyGapSubLogABC`):**
   Weakens `SubLogEffectiveABCConjecture` by restricting the small term `b` to tiny logarithmic
   gaps `b ≤ (log c + 2)^D` while still closing `SubLogLinearThreeFreeFloor` and full `Bridge 1`.
-/

namespace CollatzAnalytic.LadderRepulsionAntiReentryAndTinyGapABCCore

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
open CollatzAnalytic.PathConstrainedNonZeroQBase
open CollatzAnalytic.PathConstrainedNonZeroQBridge1Core
open CollatzAnalytic.CramerBinomialFourthMomentEscapeBase
open CollatzAnalytic.DiffusiveGamblersRuinBridge1Core
open CollatzAnalytic.OneSidedCramerEscapeAndDualClockBase
open CollatzAnalytic.DualClockAlmostLinearBridge1Core
open CollatzAnalytic.DeterministicThreeFreeExhaustionBase
open CollatzAnalytic.ABCBridge1ReductionCore

/-! ## 1. Unconditional `{2, 3}`-Free Ladder Repulsion & Global Depth Conservation -/

/-- Canonical projected dual residue `ξ · 3^(-K)` modulo `2^M` as a signed remainder in `[-2^(M-1), 2^(M-1))`. -/
noncomputable def dualLadderSrem (L M K : ℕ) (hML : M ≤ L) (ξ : ZMod (2 ^ L)) : ℤ :=
  let f := ZMod.castHom (pow_dvd_pow 2 hML) (ZMod (2 ^ M))
  srem M (f ξ * (inv3ZMod M) ^ K)

private lemma lrar_proj3_eq_dualLadder {L r a : ℕ} (_hrL : 3 * r ≤ L) (ξ : ZMod (2 ^ L)) :
    srem (L - 3 * r) (proj3Residue L ξ r a) =
      dualLadderSrem L (L - 3 * r) (a + 1) (Nat.sub_le L (3 * r)) ξ := by
  unfold dualLadderSrem proj3Residue
  congr 1
  let f := ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le L (3 * r))) (ZMod (2 ^ (L - 3 * r)))
  have hinv := threeStep_castHom_inv3 (Nat.sub_le L (3 * r))
  change f (ξ * (inv3ZMod L) ^ (a + 1)) = f ξ * (inv3ZMod (L - 3 * r)) ^ (a + 1)
  rw [map_mul, map_pow, hinv]

private lemma lrar_inv3_cast_pow {M K : ℕ} :
    ((3 : ZMod (2 ^ M)) ^ K) * (inv3ZMod M) ^ K = 1 :=
  inv3_pow_cancel M K

/-- **Unconditional `{2, 3}`-Free Ladder Pairwise Repulsion (`Track 44A`):**
For any modulus `M ≤ L`, frequency `ξ`, and exponents `K₁ < K₂`, the signed remainders `u₁, u₂`
satisfy `(2 : ℤ) ^ M ∣ (3 : ℤ) ^ (K₂ - K₁) * u₂ - u₁`. Whenever `¬ ((3 : ℤ) ∣ u₁)`,
they cannot be equal in `ℤ`, forcing the unconditional repulsion lower bound
`(2 : ℤ) ^ M ≤ (3 : ℤ) ^ (K₂ - K₁) * |u₂| + |u₁|` (and `3 * 2^M ≤ 4 * 3^(K₂ - K₁) * |u₂|`
when `4 * |u₁| ≤ 2^M`). -/
theorem three_free_ladder_pairwise_repulsion {L M K₁ K₂ : ℕ} (hML : M ≤ L) (hK : K₁ < K₂)
    (ξ : ZMod (2 ^ L)) :
    let u₁ := dualLadderSrem L M K₁ hML ξ
    let u₂ := dualLadderSrem L M K₂ hML ξ
    ((2 : ℤ) ^ M ∣ (3 : ℤ) ^ (K₂ - K₁) * u₂ - u₁) ∧
    (¬ ((3 : ℤ) ∣ u₁) →
      (3 : ℤ) ^ (K₂ - K₁) * u₂ ≠ u₁ ∧
      (2 : ℤ) ^ M ≤ (3 : ℤ) ^ (K₂ - K₁) * |u₂| + |u₁| ∧
      (4 * |u₁| ≤ (2 : ℤ) ^ M → 3 * (2 : ℤ) ^ M ≤ 4 * (3 : ℤ) ^ (K₂ - K₁) * |u₂|)) := by
  intro u₁ u₂
  let f := ZMod.castHom (pow_dvd_pow 2 hML) (ZMod (2 ^ M))
  have hdvd : (2 : ℤ) ^ M ∣ (3 : ℤ) ^ (K₂ - K₁) * u₂ - u₁ := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ M)).mp ?_
    rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    dsimp [u₁, u₂, dualLadderSrem]
    rw [srem_cast_zmod, srem_cast_zmod]
    have hpow_inv : (inv3ZMod M) ^ K₂ = (inv3ZMod M) ^ (K₂ - K₁) * (inv3ZMod M) ^ K₁ := by
      rw [← pow_add, Nat.sub_add_cancel hK.le]
    calc ((3 : ZMod (2 ^ M)) ^ (K₂ - K₁)) * (f ξ * (inv3ZMod M) ^ K₂) - f ξ * (inv3ZMod M) ^ K₁
        = f ξ * (((3 : ZMod (2 ^ M)) ^ (K₂ - K₁) * (inv3ZMod M) ^ (K₂ - K₁)) * (inv3ZMod M) ^ K₁) -
            f ξ * (inv3ZMod M) ^ K₁ := by rw [hpow_inv]; ring
      _ = f ξ * (1 * (inv3ZMod M) ^ K₁) - f ξ * (inv3ZMod M) ^ K₁ := by rw [lrar_inv3_cast_pow]
      _ = 0 := by ring
  refine ⟨hdvd, fun hndiv => ?_⟩
  have hne : (3 : ℤ) ^ (K₂ - K₁) * u₂ ≠ u₁ := by
    intro heq
    apply hndiv
    rw [← heq]
    refine dvd_mul_of_dvd_left ?_ u₂
    rw [show K₂ - K₁ = (K₂ - K₁ - 1) + 1 by omega, pow_succ]
    exact dvd_mul_left 3 _
  have hrep : (2 : ℤ) ^ M ≤ (3 : ℤ) ^ (K₂ - K₁) * |u₂| + |u₁| := by
    rcases hdvd with ⟨k, hk⟩
    have hk0 : k ≠ 0 := fun hz => hne (by rw [hz, mul_zero] at hk; exact eq_of_sub_eq_zero hk)
    have h2M_nn : (0 : ℤ) ≤ (2 : ℤ) ^ M := by positivity
    have hlow : (2 : ℤ) ^ M ≤ |(3 : ℤ) ^ (K₂ - K₁) * u₂ - u₁| := by
      rw [hk, abs_mul, abs_of_nonneg h2M_nn]
      exact le_mul_of_one_le_right h2M_nn (Int.one_le_abs hk0)
    have htri : |(3 : ℤ) ^ (K₂ - K₁) * u₂ - u₁| ≤ (3 : ℤ) ^ (K₂ - K₁) * |u₂| + |u₁| := by
      have h1 := abs_sub ((3 : ℤ) ^ (K₂ - K₁) * u₂) u₁
      rwa [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (K₂ - K₁))] at h1
    exact hlow.trans htri
  refine ⟨hne, hrep, fun hq => by linarith only [hrep, hq]⟩

private lemma lrar_log_two_le_log_three : (0 : ℝ) < Real.log 2 ∧ Real.log 3 ≤ 2 * Real.log 2 := by
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h34 : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) := by norm_num
  have hl := Real.log_le_log (by norm_num) h34
  rw [Real.log_pow] at hl
  norm_num at hl
  exact ⟨hpos, hl⟩

private lemma lrar_fin_telescope : ∀ {m : ℕ} (f : Fin (m + 1) → ℝ),
    ∑ i : Fin m, (f i.succ - f i.castSucc) = f ⟨m, Nat.lt_succ_self m⟩ - f ⟨0, Nat.succ_pos m⟩
  | 0, f => by simp
  | m + 1, f => by
      rw [Fin.sum_univ_castSucc]
      have ih := lrar_fin_telescope (fun i : Fin (m + 1) => f i.castSucc)
      change (∑ i : Fin m, (f i.succ.castSucc - f i.castSucc.castSucc)) +
          (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ - f ⟨m, by omega⟩) = _
      have heq : (∑ i : Fin m, (f i.succ.castSucc - f i.castSucc.castSucc)) =
          f ⟨m, by omega⟩ - f ⟨0, Nat.succ_pos (m + 1)⟩ := ih
      rw [heq]
      ring

/-- **Global Telescoping Depth Conservation & Unconditional Deep-Ladder Count Cap (`Track 44A`):**
1. Along any strictly increasing sequence `K₀ < K₁ < ... < K_m ≤ L` of `{2, 3}`-free `1/4`-box
   residues, individual bit-depths telescope globally to
   `∑ i : Fin m, Real.log (3 * (2 : ℝ)^M / (4 * |(u (K i.succ))|)) ≤ (L : ℝ) * Real.log 3`.
2. Unconditionally, at most `(2 * L) / D + 2` (and `((S_D.card - 1 : ℕ) : ℝ) * (D * log 2) ≤ L * log 3`)
   exponents `K ≤ L` satisfy `3 ∤ u_K`, `u_K ≠ 0`, and `4 * 2^D * |u_K| ≤ 3 * 2^M`. -/
theorem three_free_ladder_telescoping_depth_and_count_cap {L M : ℕ} (hML : M ≤ L) (ξ : ZMod (2 ^ L)) :
    (∀ {m : ℕ} (K : Fin (m + 1) → ℕ), StrictMono K → K ⟨m, Nat.lt_succ_self m⟩ ≤ L →
      (∀ i : Fin (m + 1), ¬ ((3 : ℤ) ∣ dualLadderSrem L M (K i) hML ξ) ∧
        dualLadderSrem L M (K i) hML ξ ≠ 0 ∧
        4 * |dualLadderSrem L M (K i) hML ξ| ≤ (2 : ℤ) ^ M) →
      ∑ i : Fin m, Real.log ((3 * (2 : ℝ) ^ M) / (4 * (|(dualLadderSrem L M (K i.succ) hML ξ)| : ℝ))) ≤
        (L : ℝ) * Real.log 3) ∧
    (∀ D : ℕ, 1 ≤ D →
      let S_D := (Finset.range (L + 1)).filter (fun K =>
        ¬ ((3 : ℤ) ∣ dualLadderSrem L M K hML ξ) ∧
        dualLadderSrem L M K hML ξ ≠ 0 ∧
        4 * (2 : ℤ) ^ D * |dualLadderSrem L M K hML ξ| ≤ (2 : ℤ) ^ M)
      ((S_D.card - 1 : ℕ) : ℝ) * ((D : ℝ) * Real.log 2) ≤ (L : ℝ) * Real.log 3 ∧
      S_D.card ≤ (2 * L) / D + 2) := by
  have htel : ∀ {m : ℕ} (K : Fin (m + 1) → ℕ), StrictMono K → K ⟨m, Nat.lt_succ_self m⟩ ≤ L →
      (∀ i : Fin (m + 1), ¬ ((3 : ℤ) ∣ dualLadderSrem L M (K i) hML ξ) ∧
        dualLadderSrem L M (K i) hML ξ ≠ 0 ∧
        4 * |dualLadderSrem L M (K i) hML ξ| ≤ (2 : ℤ) ^ M) →
      ∑ i : Fin m, Real.log ((3 * (2 : ℝ) ^ M) / (4 * (|(dualLadderSrem L M (K i.succ) hML ξ)| : ℝ))) ≤
        (L : ℝ) * Real.log 3 := by
    intro m K hmono hKm hall
    have hstep : ∀ i : Fin m,
        Real.log ((3 * (2 : ℝ) ^ M) / (4 * (|(dualLadderSrem L M (K i.succ) hML ξ)| : ℝ))) ≤
          ((K i.succ : ℝ) - (K i.castSucc : ℝ)) * Real.log 3 := fun i => by
      have hi0 := hall i.castSucc
      have hi1 := hall i.succ
      have hK_lt : K i.castSucc < K i.succ := hmono Fin.castSucc_lt_succ
      have hrep := (three_free_ladder_pairwise_repulsion hML hK_lt ξ).2 hi0.1
      have h3M_int := hrep.2.2 hi0.2.2
      have h3M_R : 3 * (2 : ℝ) ^ M ≤
          4 * (3 : ℝ) ^ (K i.succ - K i.castSucc) * (|(dualLadderSrem L M (K i.succ) hML ξ)| : ℝ) := by
        exact_mod_cast h3M_int
      have hu_pos : (0 : ℝ) < (|(dualLadderSrem L M (K i.succ) hML ξ : ℝ)|) :=
        abs_pos.mpr (by exact_mod_cast hi1.2.1)
      have hdiv : (3 * (2 : ℝ) ^ M) / (4 * (|(dualLadderSrem L M (K i.succ) hML ξ)| : ℝ)) ≤
          (3 : ℝ) ^ (K i.succ - K i.castSucc) := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [h3M_R]
      have hl := Real.log_le_log (by positivity) hdiv
      rw [Real.log_pow, show ((K i.succ - K i.castSucc : ℕ) : ℝ) = (K i.succ : ℝ) - (K i.castSucc : ℝ) by
        rw [Nat.cast_sub hK_lt.le]] at hl
      exact hl
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hstep i
    have htel_eq : (∑ i : Fin m, ((K i.succ : ℝ) - (K i.castSucc : ℝ)) * Real.log 3) =
        ((K ⟨m, Nat.lt_succ_self m⟩ : ℝ) - (K ⟨0, Nat.succ_pos m⟩ : ℝ)) * Real.log 3 := by
      rw [← Finset.sum_mul, lrar_fin_telescope (fun i : Fin (m + 1) => (K i : ℝ))]
    rw [htel_eq] at hsum_le
    have hsub_le : ((K ⟨m, Nat.lt_succ_self m⟩ : ℝ) - (K ⟨0, Nat.succ_pos m⟩ : ℝ)) ≤ (L : ℝ) := by
      have h1 : (K ⟨m, Nat.lt_succ_self m⟩ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hKm
      have h2 : (0 : ℝ) ≤ (K ⟨0, Nat.succ_pos m⟩ : ℝ) := Nat.cast_nonneg _
      linarith only [h1, h2]
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hsub_le (Real.log_nonneg (by norm_num)))
  refine ⟨htel, fun D hD1 => ?_⟩
  intro S_D
  by_cases hcard : S_D.card ≤ 1
  · have hzero : S_D.card - 1 = 0 := by omega
    rw [hzero, Nat.cast_zero, zero_mul]
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)),
      hcard.trans (le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 ((2 * L) / D)))⟩
  · have hm1 : 1 ≤ S_D.card := by omega
    let K0 : Fin S_D.card → ℕ := S_D.orderEmbOfFin rfl
    have hK0_mem : ∀ i : Fin S_D.card, K0 i ∈ S_D := fun i => S_D.orderEmbOfFin_mem rfl i
    have hK0_mono : StrictMono K0 := (S_D.orderEmbOfFin rfl).strictMono
    let m := S_D.card - 1
    have hcard_eq : S_D.card = m + 1 := by omega
    let K : Fin (m + 1) → ℕ := fun i => K0 ⟨i.1, by omega⟩
    have hK_mono : StrictMono K := fun i j hij => hK0_mono hij
    have hK_mem : ∀ i : Fin (m + 1), K i ∈ S_D := fun i => hK0_mem ⟨i.1, by omega⟩
    have hKm : K ⟨m, Nat.lt_succ_self m⟩ ≤ L := by
      have := (Finset.mem_filter.mp (hK_mem ⟨m, Nat.lt_succ_self m⟩)).1
      rw [Finset.mem_range] at this
      omega
    have hall : ∀ i : Fin (m + 1), ¬ ((3 : ℤ) ∣ dualLadderSrem L M (K i) hML ξ) ∧
        dualLadderSrem L M (K i) hML ξ ≠ 0 ∧
        4 * |dualLadderSrem L M (K i) hML ξ| ≤ (2 : ℤ) ^ M := fun i => by
      have hfi := (Finset.mem_filter.mp (hK_mem i)).2
      have h1_le : (1 : ℤ) ≤ (2 : ℤ) ^ D := by exact_mod_cast Nat.one_le_pow D 2 (by decide)
      have h4_le : 4 * (2 : ℤ) ^ D * |dualLadderSrem L M (K i) hML ξ| ≤ (2 : ℤ) ^ M := hfi.2.2
      have habs_nn : 0 ≤ |dualLadderSrem L M (K i) hML ξ| := abs_nonneg _
      have h4_mul : 4 * |dualLadderSrem L M (K i) hML ξ| ≤ 4 * (2 : ℤ) ^ D * |dualLadderSrem L M (K i) hML ξ| := by
        nlinarith only [h1_le, habs_nn]
      exact ⟨hfi.1, hfi.2.1, h4_mul.trans h4_le⟩
    have hsum_le := htel K hK_mono hKm hall
    have hterm_ge : ∀ i : Fin m, (D : ℝ) * Real.log 2 ≤
        Real.log ((3 * (2 : ℝ) ^ M) / (4 * (|(dualLadderSrem L M (K i.succ) hML ξ)| : ℝ))) := fun i => by
      have hfi := (Finset.mem_filter.mp (hK_mem i.succ)).2
      have hu_pos : (0 : ℝ) < (|(dualLadderSrem L M (K i.succ) hML ξ : ℝ)|) :=
        abs_pos.mpr (by exact_mod_cast hfi.2.1)
      have h2D_R : (2 : ℝ) ^ D ≤ (3 * (2 : ℝ) ^ M) / (4 * (|(dualLadderSrem L M (K i.succ) hML ξ)| : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hnat : (2 : ℝ) ^ D * (4 * (|(dualLadderSrem L M (K i.succ) hML ξ)| : ℝ)) ≤ 3 * (2 : ℝ) ^ M := by
          have : (4 * (2 : ℤ) ^ D * |dualLadderSrem L M (K i.succ) hML ξ| : ℤ) ≤ (2 : ℤ) ^ M := hfi.2.2
          have hR : 4 * (2 : ℝ) ^ D * (|(dualLadderSrem L M (K i.succ) hML ξ)| : ℝ) ≤ (2 : ℝ) ^ M := by
            exact_mod_cast this
          linarith only [hR, show (0 : ℝ) ≤ (2 : ℝ) ^ M by positivity]
        exact hnat
      have hl := Real.log_le_log (by positivity) h2D_R
      rwa [Real.log_pow] at hl
    have hlow : (m : ℝ) * ((D : ℝ) * Real.log 2) ≤
        ∑ i : Fin m, Real.log ((3 * (2 : ℝ) ^ M) / (4 * (|(dualLadderSrem L M (K i.succ) hML ξ)| : ℝ))) := by
      calc (m : ℝ) * ((D : ℝ) * Real.log 2) = ∑ _i : Fin m, ((D : ℝ) * Real.log 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => hterm_ge i
    have hreal_bd : ((S_D.card - 1 : ℕ) : ℝ) * ((D : ℝ) * Real.log 2) ≤ (L : ℝ) * Real.log 3 :=
      hlow.trans hsum_le
    refine ⟨hreal_bd, ?_⟩
    obtain ⟨hlog2_pos, hlog3_le⟩ := lrar_log_two_le_log_three
    have hmD_R : ((m * D : ℕ) : ℝ) * Real.log 2 ≤ ((2 * L : ℕ) : ℝ) * Real.log 2 := by
      have h1 : (m : ℝ) * ((D : ℝ) * Real.log 2) ≤ (L : ℝ) * (2 * Real.log 2) :=
        hreal_bd.trans (mul_le_mul_of_nonneg_left hlog3_le (Nat.cast_nonneg _))
      push_cast; linarith only [h1]
    have hmD_le : m * D ≤ 2 * L := by
      exact_mod_cast le_of_mul_le_mul_right hmD_R hlog2_pos
    have hdiv : m ≤ (2 * L) / D := (Nat.le_div_iff_mul_le hD1).mpr hmD_le
    omega

/-! ## 2. Unconditional `1`-Step & `2`-Step Exhausted-State Anti-Reentry Lock -/

/-- **Unconditional Exhausted-State `1`-Step & `2`-Step Anti-Reentry Lock (`Track 44A`):**
Whenever `s₁ := srem (L - 3 * r) (proj3Residue L ξ r a)` lies inside the `160`-box and has
exhausted its `3`-adic valuation (`¬ ((3 : ℤ) ∣ s₁)`):
1. Any `160`-box `1`-step successor `(r + 1, a + da)` with `da ≤ 3` locks `da = 0 ∧ v₃(s₂) = 0 ∧ s₂ = s₁`
   (since `(27 + 8) / 160 = 35 / 160 < 1`) and is strictly non-stubborn.
2. Any `160`-box `2`-step successor `(r + 2, a + da)` with `da ≤ 4` locks `da = 0 ∧ v₃(s₂) = 0 ∧ s₂ = s₁`
   (since `(81 + 64) / 160 = 145 / 160 < 1`) and is strictly non-stubborn. -/
theorem exhausted_stubborn_one_step_and_two_step_anti_reentry_lock {L r a : ℕ}
    (ξ : ZMod (2 ^ L))
    (hbox1 : 160 * |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ (2 : ℤ) ^ (L - 3 * r))
    (hndiv1 : ¬ ((3 : ℤ) ∣ srem (L - 3 * r) (proj3Residue L ξ r a))) :
    (3 * (r + 1) ≤ L → ∀ da : ℕ, da ≤ 3 →
      160 * |srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + da))| ≤
        (2 : ℤ) ^ (L - 3 * (r + 1)) →
      da = 0 ∧ padicValNat 3 (srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + da))).natAbs = 0 ∧
        srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + da)) =
          srem (L - 3 * r) (proj3Residue L ξ r a) ∧
        ¬ IsStubbornState L ξ (r + 1) (a + da)) ∧
    (3 * (r + 2) ≤ L → ∀ da : ℕ, da ≤ 4 →
      160 * |srem (L - 3 * (r + 2)) (proj3Residue L ξ (r + 2) (a + da))| ≤
        (2 : ℤ) ^ (L - 3 * (r + 2)) →
      da = 0 ∧ padicValNat 3 (srem (L - 3 * (r + 2)) (proj3Residue L ξ (r + 2) (a + da))).natAbs = 0 ∧
        srem (L - 3 * (r + 2)) (proj3Residue L ξ (r + 2) (a + da)) =
          srem (L - 3 * r) (proj3Residue L ξ r a) ∧
        ¬ IsStubbornState L ξ (r + 2) (a + da)) := by
  have hlock : ∀ (dr da : ℕ), 3 * (r + dr) ≤ L →
      ((3 : ℤ) ^ da + (2 : ℤ) ^ (3 * dr)) < 160 →
      160 * |srem (L - 3 * (r + dr)) (proj3Residue L ξ (r + dr) (a + da))| ≤
        (2 : ℤ) ^ (L - 3 * (r + dr)) →
      da = 0 ∧
      padicValNat 3 (srem (L - 3 * (r + dr)) (proj3Residue L ξ (r + dr) (a + da))).natAbs = 0 ∧
      srem (L - 3 * (r + dr)) (proj3Residue L ξ (r + dr) (a + da)) =
        srem (L - 3 * r) (proj3Residue L ξ r a) ∧
      ¬ IsStubbornState L ξ (r + dr) (a + da) := by
    intro dr da hrL hcoef hbox2
    let M₁ := L - 3 * r
    let M₂ := L - 3 * (r + dr)
    let s₁ := srem M₁ (proj3Residue L ξ r a)
    let s₂ := srem M₂ (proj3Residue L ξ (r + dr) (a + da))
    have hM21 : M₂ ≤ M₁ := by dsimp [M₁, M₂]; omega
    have hrL1 : 3 * r ≤ L := by omega
    have hs1_eq : s₁ = dualLadderSrem L M₁ (a + 1) (Nat.sub_le L (3 * r)) ξ :=
      lrar_proj3_eq_dualLadder hrL1 ξ
    have hs2_eq : s₂ = dualLadderSrem L M₂ (a + da + 1) (Nat.sub_le L (3 * (r + dr))) ξ :=
      lrar_proj3_eq_dualLadder hrL ξ
    have hdvd2 : (2 : ℤ) ^ M₂ ∣ (3 : ℤ) ^ da * s₂ - s₁ := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ M₂)).mp ?_
      rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hs1_eq, hs2_eq]
      dsimp [dualLadderSrem]
      let f₂ := ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le L (3 * (r + dr)))) (ZMod (2 ^ M₂))
      let f₁ := ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le L (3 * r))) (ZMod (2 ^ M₁))
      let g := ZMod.castHom (pow_dvd_pow 2 hM21) (ZMod (2 ^ M₂))
      change (3 : ZMod (2 ^ M₂)) ^ da * ((srem M₂ (f₂ ξ * (inv3ZMod M₂) ^ (a + da + 1)) : ℤ) : ZMod (2 ^ M₂)) -
          ((srem M₁ (f₁ ξ * (inv3ZMod M₁) ^ (a + 1)) : ℤ) : ZMod (2 ^ M₂)) = 0
      rw [srem_cast_zmod]
      have hs1_cast : ((srem M₁ (f₁ ξ * (inv3ZMod M₁) ^ (a + 1)) : ℤ) : ZMod (2 ^ M₂)) =
          g (f₁ ξ * (inv3ZMod M₁) ^ (a + 1)) := by
        calc ((srem M₁ (f₁ ξ * (inv3ZMod M₁) ^ (a + 1)) : ℤ) : ZMod (2 ^ M₂))
            = g (((srem M₁ (f₁ ξ * (inv3ZMod M₁) ^ (a + 1)) : ℤ) : ZMod (2 ^ M₁))) := (map_intCast g _).symm
          _ = g (f₁ ξ * (inv3ZMod M₁) ^ (a + 1)) := by rw [srem_cast_zmod]
      rw [hs1_cast, map_mul, map_pow]
      have hgf : g (f₁ ξ) = f₂ ξ := by
        conv_lhs => rw [← ZMod.natCast_zmod_val ξ]
        conv_rhs => rw [← ZMod.natCast_zmod_val ξ]
        rw [map_natCast f₁, map_natCast g, map_natCast f₂]
      have hginv : g (inv3ZMod M₁) = inv3ZMod M₂ := by
        let i_fun := ZMod.castHom (pow_dvd_pow 2 hM21) (ZMod (2 ^ M₂))
        have h1 : (3 : ZMod (2 ^ M₂)) * g (inv3ZMod M₁) = 1 := by
          have hz : g (3 : ZMod (2 ^ M₁)) = 3 := map_natCast g 3
          calc (3 : ZMod (2 ^ M₂)) * g (inv3ZMod M₁) = g 3 * g (inv3ZMod M₁) := by rw [hz]
            _ = g ((3 : ZMod (2 ^ M₁)) * inv3ZMod M₁) := (map_mul g _ _).symm
            _ = 1 := by rw [three_inv3_cancel M₁, map_one g]
        calc g (inv3ZMod M₁) = (inv3ZMod M₂ * 3) * g (inv3ZMod M₁) := by
              rw [mul_comm (inv3ZMod M₂) 3, three_inv3_cancel M₂, one_mul]
          _ = inv3ZMod M₂ * (3 * g (inv3ZMod M₁)) := by ring
          _ = inv3ZMod M₂ := by rw [h1, mul_one]
      rw [hgf, hginv, show a + da + 1 = da + (a + 1) by omega, pow_add]
      calc (3 : ZMod (2 ^ M₂)) ^ da * (f₂ ξ * ((inv3ZMod M₂) ^ da * (inv3ZMod M₂) ^ (a + 1))) -
            f₂ ξ * (inv3ZMod M₂) ^ (a + 1)
          = f₂ ξ * (((3 : ZMod (2 ^ M₂)) ^ da * (inv3ZMod M₂) ^ da) * (inv3ZMod M₂) ^ (a + 1)) -
              f₂ ξ * (inv3ZMod M₂) ^ (a + 1) := by ring_nf
        _ = 0 := by rw [lrar_inv3_cast_pow, one_mul, sub_self]
    have hM1_eq : (2 : ℤ) ^ M₁ = (2 : ℤ) ^ (3 * dr) * (2 : ℤ) ^ M₂ := by
      rw [← pow_add, show 3 * dr + M₂ = M₁ by dsimp [M₁, M₂]; omega]
    have habs_lt : |(3 : ℤ) ^ da * s₂ - s₁| < (2 : ℤ) ^ M₂ := by
      have h160_diff : 160 * |(3 : ℤ) ^ da * s₂ - s₁| < 160 * (2 : ℤ) ^ M₂ := by
        have htri : |(3 : ℤ) ^ da * s₂ - s₁| ≤ (3 : ℤ) ^ da * |s₂| + |s₁| := by
          have := abs_sub ((3 : ℤ) ^ da * s₂) s₁
          rwa [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ da)] at this
        have hbox2_scaled := mul_le_mul_of_nonneg_left hbox2 (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ da)
        have h160_mul : 160 * |(3 : ℤ) ^ da * s₂ - s₁| ≤ ((3 : ℤ) ^ da + (2 : ℤ) ^ (3 * dr)) * (2 : ℤ) ^ M₂ := by
          calc 160 * |(3 : ℤ) ^ da * s₂ - s₁| ≤ 160 * ((3 : ℤ) ^ da * |s₂| + |s₁|) := by linarith only [htri]
            _ = (3 : ℤ) ^ da * (160 * |s₂|) + 160 * |s₁| := by ring
            _ ≤ (3 : ℤ) ^ da * (2 : ℤ) ^ M₂ + (2 : ℤ) ^ M₁ := add_le_add hbox2_scaled hbox1
            _ = ((3 : ℤ) ^ da + (2 : ℤ) ^ (3 * dr)) * (2 : ℤ) ^ M₂ := by rw [hM1_eq]; ring
        have hlt_rhs : ((3 : ℤ) ^ da + (2 : ℤ) ^ (3 * dr)) * (2 : ℤ) ^ M₂ < 160 * (2 : ℤ) ^ M₂ :=
          mul_lt_mul_of_pos_right hcoef (by positivity)
        exact h160_mul.trans_lt hlt_rhs
      linarith only [h160_diff]
    have heq_Z : (3 : ℤ) ^ da * s₂ = s₁ := by
      rcases hdvd2 with ⟨k, hk⟩
      by_cases hk0 : k = 0
      · subst hk0; simp only [mul_zero] at hk; exact eq_of_sub_eq_zero hk
      · exfalso
        have h2M_pos : (0 : ℤ) < (2 : ℤ) ^ M₂ := by positivity
        have hge : (2 : ℤ) ^ M₂ ≤ |(3 : ℤ) ^ da * s₂ - s₁| := by
          rw [hk, abs_mul, abs_of_pos h2M_pos]
          exact le_mul_of_one_le_right h2M_pos.le (Int.one_le_abs hk0)
        linarith only [hge, habs_lt]
    have hda0 : da = 0 := by
      by_contra hda_ne
      change ¬ ((3 : ℤ) ∣ s₁) at hndiv1
      apply hndiv1
      rw [← heq_Z, show da = (da - 1) + 1 by omega, pow_succ]
      exact dvd_mul_of_dvd_left (dvd_mul_left 3 _) s₂
    have hs2_eq : s₂ = s₁ := by simpa [hda0, pow_zero, one_mul] using heq_Z
    have hndiv2 : ¬ ((3 : ℤ) ∣ s₂) := by rwa [hs2_eq]
    have hv3_0 : padicValNat 3 s₂.natAbs = 0 := by
      by_contra hv_ne
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      have hdvd_nat : 3 ∣ s₂.natAbs :=
        (pow_dvd_pow 3 (by omega : 1 ≤ padicValNat 3 s₂.natAbs)).trans
          (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 _)
      exact hndiv2 (Int.dvd_natAbs.mp (by exact_mod_cast hdvd_nat))
    have hnonstub : ¬ IsStubbornState L ξ (r + dr) (a + da) := fun hst =>
      hndiv2 (dvd_trans (by decide : (3 : ℤ) ∣ 81) hst.2.2.1)
    exact ⟨hda0, hv3_0, hs2_eq, hnonstub⟩
  refine ⟨fun hrL da hda hbox2 => hlock 1 da hrL ?_ hbox2,
    fun hrL da hda hbox2 => hlock 2 da hrL ?_ hbox2⟩
  · have h3_le : (3 : ℤ) ^ da ≤ 3 ^ 3 := by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) hda
    norm_num at h3_le ⊢; omega
  · have h3_le : (3 : ℤ) ^ da ≤ 3 ^ 4 := by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) hda
    norm_num at h3_le ⊢; omega

/-! ## 3. Tiny-Gap `{2, 3}`-Power `abc` Conjecture & Bridge 1 Closure -/

/-- **Standalone Tiny-Gap Sub-Logarithmic `abc` Conjecture (`Track 44A`):**
Restricts `SubLogEffectiveABCConjecture` to coprime `{2, 3}`-gap triples `a + b = c` whose
gap `b` is polylogarithmic in `c` (`b ≤ (log c + 2)^D`). -/
def TwoThreeTinyGapSubLogABC : Prop :=
  ∀ D : ℕ, ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ,
    1 ≤ a → 1 ≤ b → a + b = c → Nat.Coprime a b →
    (b : ℝ) ≤ (Real.log (c : ℝ) + 2) ^ D →
    (c : ℝ) ≤ K * (natRadical (a * b * c) : ℝ) *
      Real.exp (η * Real.log (c : ℝ) / Real.log (Real.log (c : ℝ) + 2))

/-- **`SubLogEffectiveABCConjecture → TwoThreeTinyGapSubLogABC` (`Track 44A`):** -/
theorem sublog_effective_abc_implies_two_three_tiny_gap_abc :
    SubLogEffectiveABCConjecture → TwoThreeTinyGapSubLogABC := by
  intro habc _ η hη
  obtain ⟨K, hK_pos, hK⟩ := habc η hη
  exact ⟨K, hK_pos, fun a b c ha hb hab hcop _ => hK a b c ha hb hab hcop⟩

private lemma lrar_log_lower_of_pow_ge {L c : ℕ} (hL100 : 100 ≤ L) (hc : 2 ^ (L / 4) ≤ c) :
    (L : ℝ) / 10 ≤ Real.log (c : ℝ) ∧
    (Real.log 2 / 4 : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤ Real.log (Real.log (c : ℝ) + 2) := by
  have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
      have h_sq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by rw [h_sq]; linarith only [Real.exp_one_lt_d9]
      nlinarith only [hlt, Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp.le
  have hlogc' : (L : ℝ) / 10 ≤ Real.log (c : ℝ) := by
    have h5L : L ≤ 5 * (L / 4) := by omega
    have h_nat : (L : ℝ) / 10 ≤ ((L / 4 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
      have hR : (L : ℝ) ≤ 5 * ((L / 4 : ℕ) : ℝ) := by exact_mod_cast h5L
      linarith only [hR]
    have hc_R : (2 : ℝ) ^ (L / 4) ≤ (c : ℝ) := by exact_mod_cast hc
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (L / 4)) hc_R
    rw [Real.log_pow] at h1
    calc (L : ℝ) / 10 ≤ ((L / 4 : ℕ) : ℝ) * (1 / 2 : ℝ) := h_nat
      _ ≤ ((L / 4 : ℕ) : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2_gt (Nat.cast_nonneg _)
      _ ≤ Real.log (c : ℝ) := h1
  exact ⟨hlogc', abc_log_lower_of_pow_ge hL100 hc⟩

/-- **`TwoThreeTinyGapSubLogABC` Closes `SubLogLinearThreeFreeFloor` & Full `Bridge 1` (`Track 44A`):** -/
theorem two_three_tiny_gap_abc_closes_full_bridge1 (htiny : TwoThreeTinyGapSubLogABC) :
    SubLogLinearThreeFreeFloor ∧
    (∀ D N : ℕ, ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ D → swap3Avg L ξ ≤ 1 / (L : ℝ) ^ N) ∧
    (∀ A : ℕ, ∃ C_A : ℝ, 0 < C_A ∧
      (∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_A * (L : ℝ) ^ (-(A : ℝ))) ∧
      (∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_A * (L : ℝ) ^ (-(A : ℝ)))) ∧
    (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      let M : ℕ := Nat.floor (((1 : ℝ) / 4) * Real.logb 2 (K : ℝ))
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
        ballotLiftIndH 1 1 (K + M) x ≤
        (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
          (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ))) := by
  have hfloor : SubLogLinearThreeFreeFloor := by
    intro D C hC
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let η : ℝ := Real.log 2 / (12 * (C : ℝ))
    obtain ⟨K, hK_pos, hK_abc⟩ := htiny (D + 1) η (by positivity)
    let K_tail : ℕ := Nat.ceil (6 * K) + 1
    let C_poly : ℕ := K_tail + 2 * D + 4
    let k_min : ℕ := max 60 (max (D + 2) (4 * C * C_poly + 20))
    obtain ⟨L_big, _, hL_log⟩ := abc_log_params_exist k_min
    refine ⟨max L_big (10 ^ (D + 2) + 100), fun L hL ξ hξ hdist r hr1 hr2 a ha hst hnz => ?_⟩
    have hLbL : L_big ≤ L := le_trans (le_max_left _ _) hL
    have hL10 : 10 ^ (D + 2) + 100 ≤ L := le_trans (le_max_right _ _) hL
    have hL100 : 100 ≤ L := by omega
    obtain ⟨hk_log, hM4⟩ := hL_log L hLbL
    have hM17 : 17 ≤ Nat.log 2 L := by have : 60 ≤ k_min := le_max_left _ _; omega
    have hD1_le : 0 + (D + 1) + 1 ≤ Nat.log 2 L + 1 := by
      have : D + 2 ≤ k_min := le_trans (le_max_left _ _) (le_max_right 60 _)
      omega
    have hL_quarter : L ^ D < 2 ^ (L / 4) := by
      have hlt2 : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by decide) L
      by_cases hD0 : D = 0
      · subst hD0; simpa using Nat.one_lt_pow (by omega : L / 4 ≠ 0) (by decide : 1 < 2)
      · have hpow' : L ^ D < (2 ^ (Nat.log 2 L + 1)) ^ D := Nat.pow_lt_pow_left hlt2 hD0
        rw [← pow_mul] at hpow'
        have hmul : (Nat.log 2 L + 1) * D ≤ L / 4 := by
          have h1 : (Nat.log 2 L + 1) * D ≤ (Nat.log 2 L + 1) ^ 2 := by
            rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
          have hM2 : 4 ≤ Nat.log 2 L + 1 := by omega
          have h16 : 16 ≤ (Nat.log 2 L + 1) ^ 2 := by nlinarith only [hM2]
          have h16m : 16 * (Nat.log 2 L + 1) ^ 2 ≤ (Nat.log 2 L + 1) ^ 4 := by
            calc 16 * (Nat.log 2 L + 1) ^ 2 ≤ (Nat.log 2 L + 1) ^ 2 * (Nat.log 2 L + 1) ^ 2 :=
                  Nat.mul_le_mul_right _ h16
              _ = (Nat.log 2 L + 1) ^ 4 := by ring
          omega
        exact lt_of_lt_of_le hpow' (Nat.pow_le_pow_right (by decide) hmul)
    have hdist_M : circDist L ξ < 2 ^ (L - 3 * r) :=
      lt_of_lt_of_le (hdist.trans hL_quarter) (Nat.pow_le_pow_right (by decide) (by omega : L / 4 ≤ L - 3 * r))
    obtain ⟨a₀, b₀, c₀, q_nat, ha0, hb0, hab0, hcop0, hq1, _, hb_cd, hYcZ, hc0_ub, hrad0⟩ :=
      stubborn_nonzero_q_abc_triple (by omega) hr2 ha ξ hξ hdist_M hst hnz
    let M := L - 3 * r
    let m₀ := (threeFreePart (srem M (proj3Residue L ξ r a))).natAbs
    obtain ⟨hm0_pos, _⟩ := abc_m0_bounds (by omega) ξ hξ hdist_M hst
    have hcd_pos : 1 ≤ circDist L ξ := abc_circDist_pos ξ hξ
    have hc0_ge_quarter : 2 ^ (L / 4) ≤ c₀ := by
      have h1 : 2 ^ (L / 2) ≤ 2 ^ M * q_nat := calc
        2 ^ (L / 2) ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (by omega : L / 2 ≤ M)
        _ ≤ 2 ^ M * q_nat := Nat.le_mul_of_pos_right _ hq1
      have h3 : 2 ^ (L / 4) * circDist L ξ < 2 ^ (L / 2) := calc
        2 ^ (L / 4) * circDist L ξ < 2 ^ (L / 4) * 2 ^ (L / 4) :=
            (Nat.mul_lt_mul_left (pow_pos (by decide) _)).mpr (hdist.trans hL_quarter)
        _ = 2 ^ (2 * (L / 4)) := by rw [← pow_add, two_mul]
        _ ≤ 2 ^ (L / 2) := Nat.pow_le_pow_right (by decide) (by omega)
      by_contra hlt
      have h_mul : c₀ * circDist L ξ < 2 ^ (L / 4) * circDist L ξ :=
        (Nat.mul_lt_mul_right hcd_pos).mpr (not_le.mp hlt)
      have hYcZ' : 2 ^ (L / 2) ≤ c₀ * circDist L ξ :=
        (by dsimp [M] at h1; exact h1 : 2 ^ (L / 2) ≤ 2 ^ (L - 3 * r) * q_nat).trans hYcZ
      exact absurd (hYcZ'.trans_lt (h_mul.trans h3)) (lt_irrefl _)
    obtain ⟨hlogc_lo, hloglog_lo⟩ := lrar_log_lower_of_pow_ge hL100 hc0_ge_quarter
    have hb0_gap : (b₀ : ℝ) ≤ (Real.log (c₀ : ℝ) + 2) ^ (D + 1) := by
      have h10_le : 10 * (10 ^ D : ℕ) ≤ L := by
        have h1 : 10 * 10 ^ D = 10 ^ (D + 1) := by rw [pow_succ']
        have h2 : 10 ^ (D + 1) ≤ 10 ^ (D + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h10D_R : ((10 : ℝ) ^ D) ≤ (L : ℝ) / 10 := by
        have hR : (10 * (10 ^ D : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast h10_le
        push_cast at hR; linarith only [hR]
      have hL10_log : (L : ℝ) / 10 ≤ Real.log (c₀ : ℝ) + 2 := by linarith only [hlogc_lo]
      have hb_lt_L : (b₀ : ℝ) ≤ (L : ℝ) ^ D := by
        exact_mod_cast hb_cd.trans hdist.le
      calc (b₀ : ℝ) ≤ (L : ℝ) ^ D := hb_lt_L
        _ = (10 : ℝ) ^ D * ((L : ℝ) / 10) ^ D := by rw [← mul_pow]; ring_nf
        _ ≤ (Real.log (c₀ : ℝ) + 2) * (Real.log (c₀ : ℝ) + 2) ^ D :=
            mul_le_mul (h10D_R.trans hL10_log) (pow_le_pow_left₀ (by positivity) hL10_log D)
              (by positivity) (by linarith only [h10D_R, hL10_log, show (0 : ℝ) < (10 : ℝ) ^ D by positivity])
        _ = (Real.log (c₀ : ℝ) + 2) ^ (D + 1) := (pow_succ' _ D).symm
    let M_L := Nat.log 2 L + 1
    let B := L / (C * M_L)
    have hML_pos : (0 : ℝ) < (M_L : ℝ) := by exact_mod_cast (Nat.succ_pos _)
    have hexp_abc : η * Real.log (c₀ : ℝ) / Real.log (Real.log (c₀ : ℝ) + 2) ≤
        ((Real.log 2 / (C : ℝ)) * ((L : ℝ) / (M_L : ℝ))) := by
      have hlogc_ub : Real.log (c₀ : ℝ) ≤ (3 * (L : ℝ)) * Real.log 2 := by
        have hl := Real.log_le_log (by exact_mod_cast (by omega : 0 < c₀) : (0 : ℝ) < c₀)
          (by exact_mod_cast hc0_ub : (c₀ : ℝ) ≤ (2 : ℝ) ^ (2 * L + 2))
        rw [Real.log_pow] at hl
        have h3L : ((2 * L + 2 : ℕ) : ℝ) ≤ 3 * (L : ℝ) := by exact_mod_cast (by omega : 2 * L + 2 ≤ 3 * L)
        exact hl.trans (mul_le_mul_of_nonneg_right h3L hlog2_pos.le)
      have hloglog_pos : 0 < Real.log (Real.log (c₀ : ℝ) + 2) := lt_of_lt_of_le (by positivity) hloglog_lo
      have hnum : η * Real.log (c₀ : ℝ) ≤ (Real.log 2 / (C : ℝ)) * (L : ℝ) * (Real.log 2 / 4) := by
        have h1 := mul_le_mul_of_nonneg_left hlogc_ub (by positivity : 0 ≤ η)
        have hC_ne : (C : ℝ) ≠ 0 := by exact_mod_cast (by omega : C ≠ 0)
        have hid : η * ((3 * (L : ℝ)) * Real.log 2) = (Real.log 2 / (C : ℝ)) * (L : ℝ) * (Real.log 2 / 4) := by
          dsimp [η]; field_simp [hC_ne]; ring
        linarith only [h1, hid]
      rw [div_le_iff₀ hloglog_pos]
      have hden : (Real.log 2 / (C : ℝ)) * ((L : ℝ) / (M_L : ℝ)) * (Real.log 2 / 4 * (M_L : ℝ)) =
          (Real.log 2 / (C : ℝ)) * (L : ℝ) * (Real.log 2 / 4) := by field_simp [hML_pos.ne']
      have hmul_lo := mul_le_mul_of_nonneg_left hloglog_lo (by positivity : 0 ≤ (Real.log 2 / (C : ℝ)) * ((L : ℝ) / (M_L : ℝ)))
      linarith only [hnum, hden, hmul_lo]
    have h6K := abc_sixK_circDist_sq_le K_tail K ξ hdist rfl (Nat.lt_pow_succ_log_self (by decide) L)
    have hgap : (K_tail + 2 * D * M_L : ℝ) + ((L : ℝ) / ((C : ℝ) * (M_L : ℝ))) < 3 * (B : ℝ) := by
      have hB_ge : (L : ℝ) / ((C : ℝ) * (M_L : ℝ)) - 1 ≤ (B : ℝ) := by
        have h1 : L < (B + 1) * (C * M_L) := by
          rw [mul_comm]; exact Nat.lt_mul_div_succ L (Nat.mul_pos hC (Nat.succ_pos _))
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
        exact_mod_cast h1.le
      have hM_poly : 4 * C * C_poly ≤ M_L := by
        have h1 : 4 * C * C_poly + 20 ≤ k_min := (le_max_right _ _).trans (le_max_right 60 _)
        exact le_trans (by omega) (le_trans h1 hk_log)
      have hM3_L : M_L ^ 3 ≤ L :=
        (Nat.pow_le_pow_right (by omega : 1 ≤ M_L) (by decide : 3 ≤ 4)).trans hM4
      have hM_ge : C * (K_tail + 2 * D * M_L + 4) ≤ M_L ^ 2 := by
        have h1 : K_tail + 2 * D * M_L + 4 ≤ C_poly * M_L := by
          have hM1 : 1 ≤ M_L := by omega
          dsimp [C_poly]; nlinarith only [hM1]
        have h2 : C * (C_poly * M_L) ≤ M_L * M_L := by
          have hCCp : C * C_poly ≤ M_L := by
            have h1 := Nat.le_mul_of_pos_left (C * C_poly) (by decide : 0 < 4)
            have h4 : 4 * (C * C_poly) ≤ M_L := by linarith only [hM_poly]
            exact h1.trans h4
          rw [show C * (C_poly * M_L) = (C * C_poly) * M_L by ring]
          exact Nat.mul_le_mul_right M_L hCCp
        rw [sq]; exact (Nat.mul_le_mul_left C h1).trans h2
      have hCM3 : (K_tail + 2 * D * M_L + 4) * (C * M_L) ≤ L := calc
        (K_tail + 2 * D * M_L + 4) * (C * M_L) = C * (K_tail + 2 * D * M_L + 4) * M_L := by ring
        _ ≤ M_L ^ 2 * M_L := Nat.mul_le_mul_right M_L hM_ge
        _ = M_L ^ 3 := by ring
        _ ≤ L := hM3_L
      have hR : ((K_tail + 2 * D * M_L + 4 : ℕ) : ℝ) ≤ (L : ℝ) / ((C : ℝ) * (M_L : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast hCM3
      push_cast at hR
      linarith only [hB_ge, hR]
    have h2M_R := abc_q_cancel_lower_bound hq1 hcd_pos hK_pos.le (Real.exp_pos _).le hYcZ
      (natRadical (a₀ * b₀ * c₀)) hrad0 (hK_abc a₀ b₀ c₀ ha0 hb0 hab0 hcop0 hb0_gap)
    have hcomb : 6 * K * (circDist L ξ : ℝ) ^ 2 *
        Real.exp (η * Real.log (c₀ : ℝ) / Real.log (Real.log (c₀ : ℝ) + 2)) < (2 : ℝ) ^ (3 * B) := by
      have he1 : (2 : ℝ) ^ (K_tail + 2 * D * M_L) =
          Real.exp (((K_tail + 2 * D * M_L : ℕ) : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast (2 : ℝ), Real.rpow_def_of_pos (by norm_num), mul_comm]
      have he2 : (2 : ℝ) ^ (3 * B) = Real.exp (((3 * B : ℕ) : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast (2 : ℝ), Real.rpow_def_of_pos (by norm_num), mul_comm]
      have hexp1 : Real.exp (η * Real.log (c₀ : ℝ) / Real.log (Real.log (c₀ : ℝ) + 2)) ≤
          Real.exp (((L : ℝ) / ((C : ℝ) * (M_L : ℝ))) * Real.log 2) := by
        rw [Real.exp_le_exp]
        linarith only [hexp_abc, show (L : ℝ) / ((C : ℝ) * (M_L : ℝ)) * Real.log 2 =
          Real.log 2 / (C : ℝ) * ((L : ℝ) / (M_L : ℝ)) by ring]
      calc 6 * K * (circDist L ξ : ℝ) ^ 2 * Real.exp (η * Real.log (c₀ : ℝ) / Real.log (Real.log (c₀ : ℝ) + 2))
          ≤ (2 : ℝ) ^ (K_tail + 2 * D * M_L) * Real.exp (((L : ℝ) / ((C : ℝ) * (M_L : ℝ))) * Real.log 2) :=
            mul_le_mul h6K hexp1 (Real.exp_pos _).le (by positivity)
        _ = Real.exp ((((K_tail + 2 * D * M_L : ℝ)) + ((L : ℝ) / ((C : ℝ) * (M_L : ℝ)))) * Real.log 2) := by
            rw [he1, ← Real.exp_add]; push_cast; ring_nf
        _ < Real.exp (((3 * B : ℕ) : ℝ) * Real.log 2) := by
            rw [Real.exp_lt_exp]; push_cast; exact mul_lt_mul_of_pos_right hgap hlog2_pos
        _ = (2 : ℝ) ^ (3 * B) := he2.symm
    have h2M_lt : (2 : ℝ) ^ M < 160 * (2 : ℝ) ^ (3 * B) * (m₀ : ℝ) := calc
      (2 : ℝ) ^ M ≤ (6 * K * (circDist L ξ : ℝ) ^ 2 *
          Real.exp (η * Real.log (c₀ : ℝ) / Real.log (Real.log (c₀ : ℝ) + 2))) * (m₀ : ℝ) := h2M_R
      _ < (2 : ℝ) ^ (3 * B) * (m₀ : ℝ) := mul_lt_mul_of_pos_right hcomb (by exact_mod_cast hm0_pos)
      _ ≤ 160 * (2 : ℝ) ^ (3 * B) * (m₀ : ℝ) := by nlinarith only [show (0 : ℝ) < (2 : ℝ) ^ (3 * B) * (m₀ : ℝ) by positivity]
    have h2M_int : (2 : ℤ) ^ M < 160 * (2 : ℤ) ^ (3 * B) * (m₀ : ℤ) := by exact_mod_cast h2M_lt
    rwa [← Int.abs_eq_natAbs] at h2M_int
  exact ⟨hfloor, sublog_linear_three_free_floor_closes_superpoly_bridge1 hfloor⟩

end CollatzAnalytic.LadderRepulsionAntiReentryAndTinyGapABCCore

-- APAF Bioinformatics | LadderRepulsionAntiReentryAndTinyGapABCCore.lean | Approved | 2026-12-13
