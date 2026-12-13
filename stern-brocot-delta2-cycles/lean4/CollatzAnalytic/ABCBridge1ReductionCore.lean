/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DeterministicThreeFreeExhaustionBase

/-!
# Classical `abc` Bridge 1 Reduction (`Track 43A` Part 2)

Reduces Bridge 1 directly to standalone classical `abc` formulations (stated purely over
coprime `a + b = c` and `natRadical (a * b * c)` with zero Collatz vocabulary):

1. **`StandardABCConjecture`, `SubLogEffectiveABCConjecture`, & `RSTSharpABCConjecture`:**
   Together with `rst_sharp_abc_implies_sublog_effective_abc`.
2. **`stubborn_nonzero_q_abc_triple` & `abc_q_cancel_lower_bound`:**
   Exact `{2, 3}`-unit `abc` reduction with clean `|q|` cancellation.
3. **`standard_abc_implies_polyband_tiltedTransferDP_tendsto_zero` & `sublog_effective_abc_closes_full_bridge1`:**
   Ineffective `abc` proves uniform `tiltedTransferDP L ξ → 0` across every polynomial band;
   `SubLogEffectiveABCConjecture` (hence `RSTSharpABCConjecture`) closes `SubLogLinearThreeFreeFloor`
   and all of `Bridge 1`.
-/

namespace CollatzAnalytic.ABCBridge1ReductionCore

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

/-! ## 1. Standalone Classical `abc` Conjectures -/

/-- **Standard Classical `abc` Conjecture (Masser–Oesterlé, Ineffective):** -/
def StandardABCConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a + b = c →
    Nat.Coprime a b → (c : ℝ) ≤ K * (natRadical (a * b * c) : ℝ) ^ ((1 : ℝ) + ε)

/-- **Sub-Logarithmic Effective `abc` Conjecture (`Track 43A`):** -/
def SubLogEffectiveABCConjecture : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a + b = c →
    Nat.Coprime a b → (c : ℝ) ≤ K * (natRadical (a * b * c) : ℝ) *
      Real.exp (η * Real.log (c : ℝ) / Real.log (Real.log (c : ℝ) + 2))

/-- **Robert–Stewart–Tenenbaum Sharp Effective `abc` Conjecture (2014):** -/
def RSTSharpABCConjecture : Prop :=
  ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a + b = c →
    Nat.Coprime a b → (c : ℝ) ≤ K * (natRadical (a * b * c) : ℝ) *
      Real.exp (C * Real.sqrt (Real.log (c : ℝ)))

/-- **`RSTSharpABCConjecture → SubLogEffectiveABCConjecture` (`Track 43A`):** -/
theorem rst_sharp_abc_implies_sublog_effective_abc :
    RSTSharpABCConjecture → SubLogEffectiveABCConjecture := by
  rintro ⟨C, K, hC_pos, hK_pos, hrst⟩ η hη_pos
  let U : ℝ := max 16 ((8 * C / η) ^ 4)
  let K' : ℝ := K * Real.exp (C * Real.sqrt U)
  refine ⟨K', mul_pos hK_pos (Real.exp_pos _), fun a b c ha hb hab hcop => ?_⟩
  have hr := hrst a b c ha hb hab hcop
  have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : 2 ≤ c)
  let u : ℝ := Real.log (c : ℝ)
  have hu_pos : 0 < u := Real.log_pos (by linarith only [hc2])
  have hlog_u2_pos : 0 < Real.log (u + 2) := Real.log_pos (by linarith only [hu_pos])
  have h_exp : Real.exp (C * Real.sqrt u) ≤
      Real.exp (C * Real.sqrt U) * Real.exp (η * u / Real.log (u + 2)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    by_cases hU : u ≤ U
    · have h1 : C * Real.sqrt u ≤ C * Real.sqrt U := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hU) hC_pos.le
      have h2 : 0 ≤ η * u / Real.log (u + 2) := div_nonneg (mul_nonneg hη_pos.le hu_pos.le) hlog_u2_pos.le
      linarith only [h1, h2]
    · have hU_lt : U < u := not_le.mp hU
      have h16_le_u : 16 ≤ u := le_trans (le_max_left _ _) hU_lt.le
      have h8C_le_u : (8 * C / η) ^ 4 ≤ u := le_trans (le_max_right _ _) hU_lt.le
      let t : ℝ := Real.sqrt (Real.sqrt (u + 2))
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
      have ht4 : t ^ 4 = u + 2 := by
        dsimp [t]
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
      have hlog_t4 : Real.log (u + 2) ≤ 4 * t := by
        rw [← ht4, Real.log_pow]
        have hlt := Real.log_le_sub_one_of_pos ht_pos
        push_cast
        linarith only [hlt]
      have hpow4 : (4 * C * t) ^ 4 ≤ (η * Real.sqrt u) ^ 4 := by
        have h1 : (4 * C * t) ^ 4 = 256 * C ^ 4 * (u + 2) := by
          calc (4 * C * t) ^ 4 = 256 * C ^ 4 * t ^ 4 := by ring
            _ = 256 * C ^ 4 * (u + 2) := by rw [ht4]
        have h2 : (η * Real.sqrt u) ^ 4 = η ^ 4 * u ^ 2 := by
          calc (η * Real.sqrt u) ^ 4 = η ^ 4 * ((Real.sqrt u) ^ 2) ^ 2 := by ring
            _ = η ^ 4 * u ^ 2 := by rw [Real.sq_sqrt hu_pos.le]
        have h512 : 512 * C ^ 4 ≤ η ^ 4 * u := by
          have hmul := mul_le_mul_of_nonneg_left h8C_le_u (pow_nonneg hη_pos.le 4)
          have hlhs : η ^ 4 * (8 * C / η) ^ 4 = 4096 * C ^ 4 := by field_simp [hη_pos.ne']; ring
          rw [hlhs] at hmul
          have hC4_nn : 0 ≤ C ^ 4 := pow_nonneg hC_pos.le 4
          linarith only [hmul, hC4_nn]
        have hu2_le : u + 2 ≤ 2 * u := by linarith only [h16_le_u]
        have hC4_nn : 0 ≤ C ^ 4 := pow_nonneg hC_pos.le 4
        have hmul_u : 256 * C ^ 4 * (u + 2) ≤ 512 * C ^ 4 * u := by nlinarith only [hu2_le, hC4_nn]
        have hmul_u2 : 512 * C ^ 4 * u ≤ η ^ 4 * u ^ 2 := by
          rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h512 hu_pos.le
        linarith only [h1, h2, hmul_u, hmul_u2]
      have h4C_le : 4 * C * t ≤ η * Real.sqrt u := by
        by_contra hlt
        have hpow_lt : (η * Real.sqrt u) ^ 4 < (4 * C * t) ^ 4 :=
          pow_lt_pow_left₀ (not_le.mp hlt) (mul_nonneg hη_pos.le (Real.sqrt_nonneg _)) (by decide)
        linarith only [hpow4, hpow_lt]
      have hmul_log : C * Real.log (u + 2) ≤ η * Real.sqrt u :=
        (mul_le_mul_of_nonneg_left hlog_t4 hC_pos.le).trans (by linarith only [h4C_le])
      have hmul_sqrt : C * Real.sqrt u * Real.log (u + 2) ≤ η * u := calc
        C * Real.sqrt u * Real.log (u + 2) = Real.sqrt u * (C * Real.log (u + 2)) := by ring
        _ ≤ Real.sqrt u * (η * Real.sqrt u) := mul_le_mul_of_nonneg_left hmul_log (Real.sqrt_nonneg _)
        _ = η * (Real.sqrt u) ^ 2 := by ring
        _ = η * u := by rw [Real.sq_sqrt hu_pos.le]
      have hdiv : C * Real.sqrt u ≤ η * u / Real.log (u + 2) := (le_div_iff₀ hlog_u2_pos).mpr hmul_sqrt
      linarith only [hdiv, mul_nonneg hC_pos.le (Real.sqrt_nonneg U)]
  calc (c : ℝ) ≤ K * (natRadical (a * b * c) : ℝ) * Real.exp (C * Real.sqrt u) := hr
    _ ≤ K * (natRadical (a * b * c) : ℝ) *
          (Real.exp (C * Real.sqrt U) * Real.exp (η * u / Real.log (u + 2))) :=
        mul_le_mul_of_nonneg_left h_exp (by positivity)
    _ = K' * (natRadical (a * b * c) : ℝ) *
          Real.exp (η * Real.log (c : ℝ) / Real.log (Real.log (c : ℝ) + 2)) := by
        dsimp [K', u]; ring

/-! ## 2. Algebraic `{2, 3}`-Unit `abc` Triple & Shared Cancellation Helpers -/

private lemma abc_abs_add_eq_or_sub {A B C : ℤ} (h : A = B + C) (hCB : C.natAbs < B.natAbs) :
    A.natAbs + C.natAbs = B.natAbs ∨ B.natAbs + C.natAbs = A.natAbs := by
  have hCB_Z : |C| < |B| := by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; exact_mod_cast hCB
  have hZ : |A| + |C| = |B| ∨ |B| + |C| = |A| := by
    rcases le_total 0 B with hB | hB <;> rcases le_total 0 C with hC | hC
    · rw [abs_of_nonneg hB] at hCB_Z
      rw [abs_of_nonneg hB, abs_of_nonneg hC, abs_of_nonneg (by linarith)]
      right; linarith
    · rw [abs_of_nonneg hB, abs_of_nonpos hC] at hCB_Z
      rw [abs_of_nonneg hB, abs_of_nonpos hC, abs_of_nonneg (by linarith)]
      left; linarith
    · rw [abs_of_nonpos hB, abs_of_nonneg hC] at hCB_Z
      rw [abs_of_nonpos hB, abs_of_nonneg hC, abs_of_nonpos (by linarith)]
      left; linarith
    · rw [abs_of_nonpos hB, abs_of_nonpos hC, abs_of_nonpos (by linarith)]
      right; linarith
  rcases hZ with h1 | h2
  · left
    rw [Int.abs_eq_natAbs A, Int.abs_eq_natAbs B, Int.abs_eq_natAbs C] at h1
    exact_mod_cast h1
  · right
    rw [Int.abs_eq_natAbs A, Int.abs_eq_natAbs B, Int.abs_eq_natAbs C] at h2
    exact_mod_cast h2

lemma abc_circDist_pos {L : ℕ} (ξ : ZMod (2 ^ L)) (hξ : ξ ≠ 0) : 1 ≤ circDist L ξ := by
  by_contra h0
  have hzd : circDist L ξ = 0 := by omega
  have hs0 : srem L ξ = 0 := Int.natAbs_eq_zero.mp (acorr_srem_natAbs_eq_circDist L ξ ▸ hzd)
  apply hξ
  rw [← srem_cast_zmod L ξ, hs0, Int.cast_zero]

private lemma abc_coprime_of_add_coprime_ac {a b c : ℕ} (hab : a + b = c) (hac : Nat.Coprime a c) :
    Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one] at hac ⊢
  refine Nat.eq_one_of_dvd_one ?_
  rw [← hac]
  refine Nat.dvd_gcd (Nat.gcd_dvd_left a b) ?_
  rw [← hab]
  exact Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

/-- **Core Algebraic `{2, 3}`-Unit `abc` Triple (`Track 43A`):** -/
theorem stubborn_nonzero_q_abc_triple {L r a : ℕ} (hL2 : 2 ≤ L) (hr6 : r < L / 6) (ha : a ≤ 3 * r)
    (ξ : ZMod (2 ^ L)) (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L - 3 * r))
    (hst : IsStubbornState L ξ r a) (hnz : ¬ isZeroQStubborn L ξ r a) :
    let M := L - 3 * r
    let s := srem M (proj3Residue L ξ r a)
    let m₀ := (threeFreePart s).natAbs
    ∃ a₀ b₀ c₀ q_nat : ℕ,
      1 ≤ a₀ ∧ 1 ≤ b₀ ∧ a₀ + b₀ = c₀ ∧ Nat.Coprime a₀ b₀ ∧
      1 ≤ q_nat ∧ q_nat ≤ 2 ^ L ∧
      b₀ ≤ circDist L ξ ∧
      2 ^ M * q_nat ≤ c₀ * circDist L ξ ∧
      c₀ ≤ 2 ^ (2 * L + 2) ∧
      natRadical (a₀ * b₀ * c₀) ≤ 6 * m₀ * q_nat * circDist L ξ := by
  intro M s m₀
  have hrL : 3 * r ≤ L := by omega
  have hs_ne : s ≠ 0 := srem_proj3Residue_ne_zero_of_circDist_lt hrL ξ hξ hdist
  have htf := threeFreePart_spec hs_ne
  let v := padicValNat 3 s.natAbs
  let u := threeFreePart s
  obtain ⟨q, ⟨hq_eq, _, hq_nz⟩, _⟩ := stubborn_q_duality_and_q0_burnin_cap hrL ξ hs_ne hst.2.1
  have hq0 : q ≠ 0 := by
    intro hq_zero
    apply hnz
    refine ⟨hst, ?_⟩
    have hmul : (3 : ℤ) ^ (a + 1 + v) * u = srem L ξ := by rw [hq_eq, hq_zero, mul_zero, zero_add]
    calc (3 : ℤ) ^ (a + 1) * s = (3 : ℤ) ^ (a + 1) * ((3 : ℤ) ^ v * u) := by rw [htf.1]
      _ = (3 : ℤ) ^ (a + 1 + v) * u := by rw [pow_add]; ring
      _ = srem L ξ := hmul
  have hcd_eq : (srem L ξ).natAbs = circDist L ξ := acorr_srem_natAbs_eq_circDist L ξ
  have hcd_pos : 1 ≤ circDist L ξ := abc_circDist_pos ξ hξ
  have hq_box := (hq_nz hq0).2 (by
    have h1 : |srem L ξ| = (circDist L ξ : ℤ) := by rw [Int.abs_eq_natAbs, hcd_eq]
    rw [h1]; exact_mod_cast hdist)
  let X := 3 ^ (a + 1 + v) * m₀
  let Y := 2 ^ M * q.natAbs
  let Z := circDist L ξ
  have hX_eq : ((3 : ℤ) ^ (a + 1 + v) * u).natAbs = X := by rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
  have hY_eq : ((2 : ℤ) ^ M * q).natAbs = Y := by rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
  have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hq0
  have hZ_lt_Y : Z < Y := lt_of_lt_of_le hdist (Nat.le_mul_of_pos_right _ hq1)
  have hX_pos : 1 ≤ X := Nat.mul_pos (pow_pos (by decide) _) (Int.natAbs_pos.mpr htf.2.1)
  have hY_pos : 1 ≤ Y := Nat.mul_pos (pow_pos (by decide) _) hq1
  have hab_or : X + Z = Y ∨ Y + Z = X := by
    have h0 := abc_abs_add_eq_or_sub hq_eq (by rw [hcd_eq, hY_eq]; exact hZ_lt_Y)
    rwa [hX_eq, hcd_eq, hY_eq] at h0
  let g := Nat.gcd X Y
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left Y hX_pos
  have hgX : g ∣ X := Nat.gcd_dvd_left X Y
  have hgY : g ∣ Y := Nat.gcd_dvd_right X Y
  have hgZ : g ∣ Z := by
    rcases hab_or with hxy | hyx
    · rw [show Z = Y - X by omega]; exact Nat.dvd_sub hgY hgX
    · rw [show Z = X - Y by omega]; exact Nat.dvd_sub hgX hgY
  have hg_le_Z : g ≤ Z := Nat.le_of_dvd hcd_pos hgZ
  have hcopXY : Nat.Coprime (X / g) (Y / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hq_le_2L : q.natAbs ≤ 2 ^ L := by
    have ha_le : a + 1 ≤ L / 2 := by omega
    have h3_le : 3 ^ (a + 1) ≤ 3 ^ (L / 2) := Nat.pow_le_pow_right (by decide) ha_le
    have h34 : 3 ^ (L / 2) ≤ 4 ^ (L / 2) := Nat.pow_le_pow_left (by decide) _
    have h42 : 4 ^ (L / 2) = 2 ^ (2 * (L / 2)) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
    have h2L : 2 ^ (2 * (L / 2)) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
    have hq_int : 160 * (q.natAbs : ℤ) ≤ (3 : ℤ) ^ (a + 1) + 160 := by
      rw [← Int.abs_eq_natAbs q]; exact hq_box
    have hq_nat : 160 * q.natAbs ≤ 3 ^ (a + 1) + 160 := by exact_mod_cast hq_int
    have h4 : 4 ≤ 2 ^ L := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hL2)
    omega
  have hY_le_22L : 2 * Y + Z ≤ 2 ^ (2 * L + 2) := by
    have h2M_le : 2 ^ M ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (Nat.sub_le L (3 * r))
    have hY_le : Y ≤ 2 ^ (2 * L) := calc
      Y ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul h2M_le hq_le_2L
      _ = 2 ^ (2 * L) := by rw [← pow_add]; ring_nf
    have hZ_le : Z ≤ 2 ^ (2 * L) := hdist.le.trans (h2M_le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    calc 2 * Y + Z ≤ 4 * 2 ^ (2 * L) := by omega
      _ = 2 ^ (2 * L + 2) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add, add_comm 2]
  have hrad_XYZ : natRadical (X * Y * Z) ≤ 6 * m₀ * q.natAbs * Z := by
    have hX : natRadical X ≤ 3 * m₀ :=
      (natRadical_mul_le _ _).trans (Nat.mul_le_mul (natRadical_pow_le (by decide : Nat.Prime 3) _)
        (natRadical_le_self (Int.natAbs_ne_zero.mpr htf.2.1)))
    have hY : natRadical Y ≤ 2 * q.natAbs :=
      (natRadical_mul_le _ _).trans (Nat.mul_le_mul (natRadical_pow_le (by decide : Nat.Prime 2) _)
        (natRadical_le_self (Int.natAbs_ne_zero.mpr hq0)))
    have hZ : natRadical Z ≤ Z := natRadical_le_self (by omega)
    calc natRadical (X * Y * Z) ≤ natRadical (X * Y) * natRadical Z := natRadical_mul_le _ _
      _ ≤ (natRadical X * natRadical Y) * natRadical Z := Nat.mul_le_mul_right _ (natRadical_mul_le X Y)
      _ ≤ (3 * m₀ * (2 * q.natAbs)) * Z := Nat.mul_le_mul (Nat.mul_le_mul hX hY) hZ
      _ = 6 * m₀ * q.natAbs * Z := by ring
  rcases hab_or with hxy | hyx
  · refine ⟨X / g, Z / g, Y / g, q.natAbs, Nat.div_pos (Nat.le_of_dvd hX_pos hgX) hg_pos,
      Nat.div_pos hg_le_Z hg_pos, ?_, ?_, hq1, hq_le_2L, Nat.div_le_self Z g, ?_,
      (Nat.div_le_self Y g).trans (by omega), ?_⟩
    · rw [← Nat.add_div_of_dvd_right hgX, hxy]
    · exact abc_coprime_of_add_coprime_ac (by rw [← Nat.add_div_of_dvd_right hgX, hxy]) hcopXY
    · calc Y = (Y / g) * g := (Nat.div_mul_cancel hgY).symm
        _ ≤ (Y / g) * Z := Nat.mul_le_mul_left _ hg_le_Z
    · have hdvd : (X / g) * (Z / g) * (Y / g) ∣ X * Y * Z := by
        rw [show X * Y * Z = X * Z * Y by ring]
        exact mul_dvd_mul (mul_dvd_mul (Nat.div_dvd_of_dvd hgX) (Nat.div_dvd_of_dvd hgZ))
          (Nat.div_dvd_of_dvd hgY)
      exact (natRadical_dvd_le (by positivity) hdvd).trans hrad_XYZ
  · refine ⟨Y / g, Z / g, X / g, q.natAbs, Nat.div_pos (Nat.le_of_dvd hY_pos hgY) hg_pos,
      Nat.div_pos hg_le_Z hg_pos, ?_, ?_, hq1, hq_le_2L, Nat.div_le_self Z g, ?_,
      (Nat.div_le_self X g).trans (by omega), ?_⟩
    · rw [← Nat.add_div_of_dvd_right hgY, hyx]
    · exact abc_coprime_of_add_coprime_ac (by rw [← Nat.add_div_of_dvd_right hgY, hyx]) hcopXY.symm
    · calc Y ≤ X := by omega
        _ = (X / g) * g := (Nat.div_mul_cancel hgX).symm
        _ ≤ (X / g) * Z := Nat.mul_le_mul_left _ hg_le_Z
    · have hdvd : (Y / g) * (Z / g) * (X / g) ∣ X * Y * Z := by
        rw [show X * Y * Z = Y * Z * X by ring]
        exact mul_dvd_mul (mul_dvd_mul (Nat.div_dvd_of_dvd hgY) (Nat.div_dvd_of_dvd hgZ))
          (Nat.div_dvd_of_dvd hgX)
      exact (natRadical_dvd_le (by positivity) hdvd).trans hrad_XYZ

lemma abc_q_cancel_lower_bound {M q_nat c₀ Z m₀ : ℕ} {K F : ℝ}
    (hq1 : 1 ≤ q_nat) (hZ1 : 1 ≤ Z) (hK : 0 ≤ K) (hF : 0 ≤ F)
    (hYcZ : 2 ^ M * q_nat ≤ c₀ * Z) (natRadical_prod : ℕ)
    (h_rad_le : natRadical_prod ≤ 6 * m₀ * q_nat * Z)
    (hc0_le : (c₀ : ℝ) ≤ K * (natRadical_prod : ℝ) * F) :
    (2 : ℝ) ^ M ≤ (6 * K * (Z : ℝ) ^ 2 * F) * (m₀ : ℝ) := by
  have hq_pos : (0 : ℝ) < (q_nat : ℝ) := by exact_mod_cast hq1
  have hZ_pos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast hZ1
  have hYcZ_R : (2 : ℝ) ^ M * (q_nat : ℝ) ≤ (c₀ : ℝ) * (Z : ℝ) := by exact_mod_cast hYcZ
  have hrad_R : (natRadical_prod : ℝ) ≤ 6 * (m₀ : ℝ) * (q_nat : ℝ) * (Z : ℝ) := by exact_mod_cast h_rad_le
  have hc0_R : (c₀ : ℝ) ≤ K * (6 * (m₀ : ℝ) * (q_nat : ℝ) * (Z : ℝ)) * F :=
    hc0_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrad_R hK) hF)
  have hmul := mul_le_mul_of_nonneg_right hc0_R hZ_pos.le
  have hq_mul : (2 : ℝ) ^ M * (q_nat : ℝ) ≤ ((6 * K * (Z : ℝ) ^ 2 * F) * (m₀ : ℝ)) * (q_nat : ℝ) := by
    linarith only [hYcZ_R, hmul]
  exact le_of_mul_le_mul_right hq_mul hq_pos

lemma abc_sixK_circDist_sq_le {L D M_L : ℕ} (K_tail : ℕ) (K : ℝ) (ξ : ZMod (2 ^ L))
    (hdist : circDist L ξ < L ^ D) (hK_ceil : K_tail = Nat.ceil (6 * K) + 1)
    (hLlt : L < 2 ^ M_L) :
    6 * K * (circDist L ξ : ℝ) ^ 2 ≤ (2 : ℝ) ^ (K_tail + 2 * D * M_L) := by
  have hK_le : 6 * K ≤ (2 : ℝ) ^ K_tail := by
    have h1 : 6 * K ≤ (K_tail : ℝ) := by have := Nat.le_ceil (6 * K); rw [hK_ceil]; push_cast; linarith
    exact h1.trans (by exact_mod_cast (Nat.lt_pow_self (by decide : 1 < 2)).le)
  have hcd_le : (circDist L ξ : ℝ) ≤ (2 : ℝ) ^ (D * M_L) := by
    have h1 : circDist L ξ ≤ (2 ^ M_L) ^ D := hdist.le.trans (Nat.pow_le_pow_left hLlt.le D)
    rw [← pow_mul, mul_comm M_L D] at h1
    exact_mod_cast h1
  calc 6 * K * (circDist L ξ : ℝ) ^ 2
      ≤ (2 : ℝ) ^ K_tail * ((2 : ℝ) ^ (D * M_L)) ^ 2 :=
        mul_le_mul hK_le (pow_le_pow_left₀ (Nat.cast_nonneg _) hcd_le 2) (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (K_tail + 2 * D * M_L) := by rw [← pow_mul, ← pow_add]; ring_nf

lemma abc_m0_bounds {L r a : ℕ} (hrL : 3 * r ≤ L) (ξ : ZMod (2 ^ L)) (hξ : ξ ≠ 0)
    (hdist_M : circDist L ξ < 2 ^ (L - 3 * r)) (hst : IsStubbornState L ξ r a) :
    let m₀ := (threeFreePart (srem (L - 3 * r) (proj3Residue L ξ r a))).natAbs
    1 ≤ m₀ ∧ m₀ ≤ 2 ^ L := by
  intro m₀
  have hs_ne := srem_proj3Residue_ne_zero_of_circDist_lt (a := a) hrL ξ hξ hdist_M
  have htf := threeFreePart_spec hs_ne
  refine ⟨Int.natAbs_pos.mpr htf.2.1, ?_⟩
  have h1 : (m₀ : ℤ) ≤ |srem (L - 3 * r) (proj3Residue L ξ r a)| := by
    have h13 : (1 : ℤ) ≤ (3 : ℤ) ^ padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs :=
      by exact_mod_cast Nat.one_le_pow _ 3 (by decide)
    have habs : (m₀ : ℤ) = |threeFreePart (srem (L - 3 * r) (proj3Residue L ξ r a))| :=
      (Int.abs_eq_natAbs _).symm
    calc (m₀ : ℤ) ≤ (3 : ℤ) ^ padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs *
          |threeFreePart (srem (L - 3 * r) (proj3Residue L ξ r a))| := by nlinarith only [h13, habs]
      _ = |srem (L - 3 * r) (proj3Residue L ξ r a)| := by
          rw [← abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ _), ← abs_mul, htf.1]
  have h2M_le : (2 : ℤ) ^ (L - 3 * r) ≤ (2 : ℤ) ^ L := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.sub_le L (3 * r))
  have hm_le_2L : (m₀ : ℤ) ≤ (2 : ℤ) ^ L := by
    have h160 : |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ (2 : ℤ) ^ L := by
      have hsbox := hst.2.1
      have habs_nn := abs_nonneg (srem (L - 3 * r) (proj3Residue L ξ r a))
      linarith only [habs_nn, hsbox, h2M_le]
    exact h1.trans h160
  exact_mod_cast hm_le_2L

/-! ## 3. Bridge 1 Consequences of Classical `abc` -/

private lemma abc_two_pow_rpow_le_ceil {L : ℕ} {ε : ℝ} :
    ((2 : ℝ) ^ L) ^ ε ≤ (2 : ℝ) ^ Nat.ceil ((L : ℝ) * ε) := by
  have h1 : ((2 : ℝ) ^ L) ^ ε = (2 : ℝ) ^ ((L : ℝ) * ε) := by
    rw [← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num)]
  have h2 : (2 : ℝ) ^ ((L : ℝ) * ε) ≤ (2 : ℝ) ^ ((Nat.ceil ((L : ℝ) * ε) : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  rw [Real.rpow_natCast] at h2
  exact h1.trans_le h2

/-- **Standard Classical `abc` Forces Uniform Polynomial-Band `tiltedTransferDP → 0` (`Track 43A`):** -/
theorem standard_abc_implies_polyband_tiltedTransferDP_tendsto_zero
    (habc : StandardABCConjecture) :
    ∀ D : ℕ, ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ D → tiltedTransferDP L ξ ≤ δ := by
  intro D δ hδ_pos
  obtain ⟨k_need, hk_need⟩ : ∃ k : ℕ, 1 ≤ k ∧ (1 - 1 / 101250 : ℝ) ^ k ≤ δ / 2 := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by linarith only [hδ_pos] : (0 : ℝ) < δ / 2)
      (by norm_num : (1 - 1 / 101250 : ℝ) < 1)
    exact ⟨max k 1, le_max_right _ _, (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)).trans hk.le⟩
  obtain ⟨r_need, hr_need⟩ : ∃ r : ℕ, (91 / 100 : ℝ) ^ r ≤ δ / 2 := by
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (by linarith only [hδ_pos] : (0 : ℝ) < δ / 2)
      (by norm_num : (91 / 100 : ℝ) < 1)
    exact ⟨r, hr.le⟩
  let ε : ℝ := 1 / (72 * (k_need : ℝ) + 1)
  obtain ⟨K, hK_pos, hK_abc⟩ := habc ε (by positivity)
  let K_tail : ℕ := Nat.ceil (6 * K) + 1
  let k_min := max 60 (max (100 * D + 200) (max (D + 1) (144 * k_need * D + 200)))
  obtain ⟨L_big, h156, hL_log⟩ := abc_log_params_exist k_min
  let thr_exp := max 16 (max (12 * r_need + 24) (72 * k_need * (K_tail + 4 * D + 20)))
  refine ⟨max L_big (2 ^ thr_exp), fun L hL ξ hξ hdist => ?_⟩
  have hL_big : L_big ≤ L := le_trans (le_max_left _ _) hL
  have hL_pow : 2 ^ thr_exp ≤ L := le_trans (le_max_right _ _) hL
  obtain ⟨hk_log, hM4⟩ := hL_log L hL_big
  have hM17 : 17 ≤ Nat.log 2 L := by have : 60 ≤ k_min := le_max_left _ _; omega
  have hM_D : 100 * D + 200 ≤ Nat.log 2 L + 1 :=
    le_trans (le_trans (le_max_left _ _) (le_max_right 60 _)) hk_log
  have hD1_le : 0 + D + 1 ≤ Nat.log 2 L + 1 := by
    have := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right 60 _))) hk_log
    omega
  have hM_Dk : 144 * k_need * D ≤ Nat.log 2 L + 1 := by
    have := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right 60 _))) hk_log
    omega
  have hL_half : L ^ (D + 1) < 2 ^ (L / 2) := by
    simpa using abc_pow_lt_half_of_log_ge (N := 0) hM4 hM17 hD1_le
  let M_L := Nat.log 2 L + 1
  have hthr_le_L : thr_exp ≤ L := (Nat.lt_pow_self (by decide : 1 < 2)).le.trans hL_pow
  have hr_le : r_need ≤ L / 12 := by
    have : 12 * r_need + 24 ≤ thr_exp := (le_max_left _ _).trans (le_max_right 16 _)
    omega
  let B : ℕ := L / (24 * k_need)
  have h72 : 72 * k_need * (K_tail + 4 * D + 20) ≤ L :=
    ((le_max_right _ _).trans (le_max_right 16 _)).trans hthr_le_L
  have hk_mul : k_need * (B + 3) ≤ L / 6 - L / 12 := by
    have ht1 : k_need * B ≤ L / 24 := by
      have hmul := Nat.mul_div_le L (24 * k_need)
      rw [show 24 * k_need * (L / (24 * k_need)) = 24 * (k_need * B) by dsimp [B]; ring] at hmul
      omega
    have ht2 : k_need * 3 ≤ L / 48 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 48)).mpr (by nlinarith only [h72, hk_need.1])
    have heq : k_need * (B + 3) = k_need * B + k_need * 3 := by ring
    omega
  have hfloor : ∀ ξ' : ZMod (2 ^ L), ξ' ≠ 0 → circDist L ξ' < L ^ D →
      ∀ r' a' : ℕ, L / 12 ≤ r' → r' < L / 6 → a' ≤ 3 * r' →
        IsStubbornState L ξ' r' a' → ¬ isZeroQStubborn L ξ' r' a' →
        (2 : ℤ) ^ (L - 3 * r') <
          160 * (2 : ℤ) ^ (3 * B) * |threeFreePart (srem (L - 3 * r') (proj3Residue L ξ' r' a'))| := by
    intro ξ' hξ' hdist' r' a' hr'1 hr'2 ha' hst' hnz'
    have hdist_M : circDist L ξ' < 2 ^ (L - 3 * r') :=
      lt_of_lt_of_le hdist' ((Nat.pow_le_pow_right (by omega : 1 ≤ L) (by omega : D ≤ D + 1)).trans
        (hL_half.le.trans (Nat.pow_le_pow_right (by decide) (by omega : L / 2 ≤ L - 3 * r'))))
    obtain ⟨a₀, b₀, c₀, q_nat, ha0, hb0, hab0, hcop0, hq1, hq2L, _, hYcZ, _, hrad0⟩ :=
      stubborn_nonzero_q_abc_triple (by omega) hr'2 ha' ξ' hξ' hdist_M hst' hnz'
    let M := L - 3 * r'
    let m₀ := (threeFreePart (srem M (proj3Residue L ξ' r' a'))).natAbs
    obtain ⟨hm0_pos, hm0_le⟩ := abc_m0_bounds (by omega) ξ' hξ' hdist_M hst'
    have hcd_le : circDist L ξ' ≤ 2 ^ L := by
      have h1 : L ^ D ≤ 2 ^ (L / 2) := (Nat.pow_le_pow_right (by omega) (by omega : D ≤ D + 1)).trans hL_half.le
      exact (hdist'.le.trans h1).trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self L 2))
    have hrad_ub : natRadical (a₀ * b₀ * c₀) ≤ 2 ^ (3 * L + 3) := calc
      natRadical (a₀ * b₀ * c₀) ≤ 6 * m₀ * q_nat * circDist L ξ' := hrad0
      _ ≤ 8 * 2 ^ L * 2 ^ L * 2 ^ L := by gcongr; decide
      _ = 2 ^ (3 * L + 3) := by rw [show (8 : ℕ) = 2 ^ 3 by rfl]; ring_nf
    have hrad_pos : 1 ≤ natRadical (a₀ * b₀ * c₀) := natRadical_pos (a₀ * b₀ * c₀)
    have hrad_eps : (natRadical (a₀ * b₀ * c₀) : ℝ) ^ ε ≤ (2 : ℝ) ^ Nat.ceil (((3 * L + 3 : ℕ) : ℝ) * ε) :=
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hrad_ub) (by positivity)).trans abc_two_pow_rpow_le_ceil
    have habc_r : (c₀ : ℝ) ≤ K * (natRadical (a₀ * b₀ * c₀) : ℝ) * (2 : ℝ) ^ Nat.ceil (((3 * L + 3 : ℕ) : ℝ) * ε) := by
      have hrp : (natRadical (a₀ * b₀ * c₀) : ℝ) ^ ((1 : ℝ) + ε) =
          (natRadical (a₀ * b₀ * c₀) : ℝ) * (natRadical (a₀ * b₀ * c₀) : ℝ) ^ ε := by
        rw [Real.rpow_add (by exact_mod_cast hrad_pos), Real.rpow_one]
      have hrad_mul := mul_le_mul_of_nonneg_left hrad_eps (Nat.cast_nonneg (natRadical (a₀ * b₀ * c₀)))
      calc (c₀ : ℝ) ≤ K * (natRadical (a₀ * b₀ * c₀) : ℝ) ^ ((1 : ℝ) + ε) := hK_abc a₀ b₀ c₀ ha0 hb0 hab0 hcop0
        _ = K * ((natRadical (a₀ * b₀ * c₀) : ℝ) * (natRadical (a₀ * b₀ * c₀) : ℝ) ^ ε) := by rw [hrp]
        _ ≤ K * ((natRadical (a₀ * b₀ * c₀) : ℝ) * (2 : ℝ) ^ Nat.ceil (((3 * L + 3 : ℕ) : ℝ) * ε)) :=
            mul_le_mul_of_nonneg_left hrad_mul hK_pos.le
        _ = K * (natRadical (a₀ * b₀ * c₀) : ℝ) * (2 : ℝ) ^ Nat.ceil (((3 * L + 3 : ℕ) : ℝ) * ε) := by ring
    have hcd_pos : 1 ≤ circDist L ξ' := abc_circDist_pos ξ' hξ'
    have h2M_R := abc_q_cancel_lower_bound hq1 hcd_pos hK_pos.le (by positivity) hYcZ
      (natRadical (a₀ * b₀ * c₀)) hrad0 habc_r
    have h6K := abc_sixK_circDist_sq_le K_tail K ξ' hdist' rfl (Nat.lt_pow_succ_log_self (by decide) L)
    have h_exp_le : K_tail + 2 * D * M_L + Nat.ceil (((3 * L + 3 : ℕ) : ℝ) * ε) < 3 * B := by
      have hk1 := hk_need.1
      have hL_ge : 1440 * k_need ≤ L := by nlinarith only [h72, hk1]
      have hceil_le : Nat.ceil (((3 * L + 3 : ℕ) : ℝ) * ε) ≤ L / (16 * k_need) + 1 := by
        refine Nat.ceil_le.mpr ?_
        have h16 := Nat.lt_mul_div_succ L (by omega : 0 < 16 * k_need)
        have h4 : 3 * L + 3 ≤ 4 * (16 * k_need * (L / (16 * k_need) + 1)) := by nlinarith only [h16, hL_ge, hk1]
        have h64_72 : 4 * (16 * k_need * (L / (16 * k_need) + 1)) ≤ 72 * k_need * (L / (16 * k_need) + 1) := by
          calc 4 * (16 * k_need * (L / (16 * k_need) + 1)) = (64 * k_need) * (L / (16 * k_need) + 1) := by ring
            _ ≤ (72 * k_need) * (L / (16 * k_need) + 1) := Nat.mul_le_mul_right _ (by omega)
        have h_nat : 3 * L + 3 ≤ 72 * k_need * (L / (16 * k_need) + 1) := h4.trans h64_72
        have h_real : ((3 * L + 3 : ℕ) : ℝ) ≤ (72 * (k_need : ℝ) + 1) * ((L / (16 * k_need) + 1 : ℕ) : ℝ) := by
          have h1 : ((3 * L + 3 : ℕ) : ℝ) ≤ (72 * (k_need : ℝ)) * ((L / (16 * k_need) + 1 : ℕ) : ℝ) := by exact_mod_cast h_nat
          nlinarith only [h1, show (0 : ℝ) ≤ ((L / (16 * k_need) + 1 : ℕ) : ℝ) by positivity]
        dsimp [ε]; rw [mul_one_div, div_le_iff₀ (by positivity)]
        push_cast at h_real ⊢; linarith only [h_real]
      have hM2_L : M_L ^ 2 ≤ L :=
        (Nat.pow_le_pow_right (by omega : 1 ≤ M_L) (by decide : 2 ≤ 4)).trans hM4
      have h_k2DM : 72 * k_need * (2 * D * M_L) ≤ L := by
        have h1 : 144 * k_need * D * M_L ≤ M_L * M_L := Nat.mul_le_mul_right M_L hM_Dk
        have h2 : 72 * k_need * (2 * D * M_L) = 144 * k_need * D * M_L := by ring
        rw [h2]; exact h1.trans (by rwa [← sq])
      have h_kK : 72 * k_need * K_tail ≤ L := by nlinarith only [h72]
      have h144_ceil : 144 * k_need * Nat.ceil (((3 * L + 3 : ℕ) : ℝ) * ε) ≤ 9 * L + 144 * k_need := by
        have h1 : 16 * k_need * (L / (16 * k_need)) ≤ L := by
          rw [mul_comm]; exact Nat.div_mul_le_self L (16 * k_need)
        have h2 : 144 * k_need * (L / (16 * k_need) + 1) = 9 * (16 * k_need * (L / (16 * k_need))) + 144 * k_need := by ring
        calc 144 * k_need * Nat.ceil (((3 * L + 3 : ℕ) : ℝ) * ε)
            ≤ 144 * k_need * (L / (16 * k_need) + 1) := Nat.mul_le_mul_left _ hceil_le
          _ ≤ 9 * L + 144 * k_need := by linarith only [h1, h2]
      have h144_lhs : 144 * k_need * (K_tail + 2 * D * M_L + Nat.ceil (((3 * L + 3 : ℕ) : ℝ) * ε)) ≤ 14 * L := by
        have h_exp : 144 * k_need * (K_tail + 2 * D * M_L + Nat.ceil (((3 * L + 3 : ℕ) : ℝ) * ε)) =
            2 * (72 * k_need * K_tail) + 2 * (72 * k_need * (2 * D * M_L)) +
              144 * k_need * Nat.ceil (((3 * L + 3 : ℕ) : ℝ) * ε) := by ring
        linarith only [h_exp, h_kK, h_k2DM, h144_ceil, hL_ge]
      have h144_rhs : 17 * L ≤ 144 * k_need * (3 * B) := by
        have hB_succ : L < (B + 1) * (24 * k_need) := by
          rw [mul_comm]; exact Nat.lt_mul_div_succ L (by omega : 0 < 24 * k_need)
        have h1 : 144 * k_need * (3 * B) = 18 * (B * (24 * k_need)) := by ring
        have h2 : 18 * L ≤ 18 * (B * (24 * k_need)) + 432 * k_need := by linarith only [hB_succ]
        linarith only [h1, h2, hL_ge]
      have hL_pos : 1 ≤ L := by omega
      have hlt144 : 144 * k_need * (K_tail + 2 * D * M_L + Nat.ceil (((3 * L + 3 : ℕ) : ℝ) * ε)) <
          144 * k_need * (3 * B) := by linarith only [h144_lhs, h144_rhs, hL_pos]
      exact (Nat.mul_lt_mul_left (by omega : 0 < 144 * k_need)).mp hlt144
    have h2M_lt : (2 : ℝ) ^ M < 160 * (2 : ℝ) ^ (3 * B) * (m₀ : ℝ) := calc
      (2 : ℝ) ^ M ≤ (6 * K * (circDist L ξ' : ℝ) ^ 2 * (2 : ℝ) ^ Nat.ceil (((3 * L + 3 : ℕ) : ℝ) * ε)) * (m₀ : ℝ) := h2M_R
      _ ≤ (2 : ℝ) ^ (K_tail + 2 * D * M_L + Nat.ceil (((3 * L + 3 : ℕ) : ℝ) * ε)) * (m₀ : ℝ) := by
          rw [pow_add]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6K (by positivity)) (Nat.cast_nonneg _)
      _ < (2 : ℝ) ^ (3 * B) * (m₀ : ℝ) :=
          mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num) h_exp_le) (by exact_mod_cast hm0_pos)
      _ ≤ 160 * (2 : ℝ) ^ (3 * B) * (m₀ : ℝ) := by nlinarith only [show (0 : ℝ) < (2 : ℝ) ^ (3 * B) * (m₀ : ℝ) by positivity]
    have h2M_int : (2 : ℤ) ^ M < 160 * (2 : ℤ) ^ (3 * B) * (m₀ : ℤ) := by exact_mod_cast h2M_lt
    rwa [← Int.abs_eq_natAbs] at h2M_int
  have hdp := abc_tilted_from_uniform_block (h156.trans hL_big) hM_D hM4 hL_half hk_mul hfloor ξ hξ hdist
  have hr1_le : (91 / 100 : ℝ) ^ (L / 12) ≤ (91 / 100 : ℝ) ^ r_need :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hr_le
  linarith only [hdp, hr1_le, hr_need, hk_need.2]

lemma abc_log_lower_of_pow_ge {L c : ℕ} (hL100 : 100 ≤ L) (hc : 2 ^ (L / 4) ≤ c) :
    (Real.log 2 / 4 : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤ Real.log (Real.log (c : ℝ) + 2) := by
  have hL_pos : 1 ≤ L := by omega
  have hc_R : (2 : ℝ) ^ (L / 4) ≤ (c : ℝ) := by exact_mod_cast hc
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
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (L / 4)) hc_R
    rw [Real.log_pow] at h1
    calc (L : ℝ) / 10 ≤ ((L / 4 : ℕ) : ℝ) * (1 / 2 : ℝ) := h_nat
      _ ≤ ((L / 4 : ℕ) : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2_gt (Nat.cast_nonneg _)
      _ ≤ Real.log (c : ℝ) := h1
  have hL_ge10 : (10 : ℝ) ≤ (L : ℝ) / 10 := by
    have : (100 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL100
    linarith only [this]
  have hlog_ge : Real.log ((L : ℝ) / 10) ≤ Real.log (Real.log (c : ℝ) + 2) :=
    Real.log_le_log (by linarith only [hL_ge10]) (by linarith only [hlogc'])
  have hlog_L10 : (1 / 2 : ℝ) * Real.log (L : ℝ) ≤ Real.log ((L : ℝ) / 10) := by
    have hsqrt_le : Real.sqrt (L : ℝ) ≤ (L : ℝ) / 10 := by
      have h100R : (100 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL100
      have hsq : (Real.sqrt (L : ℝ)) ^ 2 ≤ ((L : ℝ) / 10) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; nlinarith only [h100R]
      nlinarith only [hsq, Real.sqrt_nonneg (L : ℝ), h100R]
    rw [show (1 / 2 : ℝ) * Real.log (L : ℝ) = Real.log (Real.sqrt (L : ℝ)) by rw [Real.log_sqrt (Nat.cast_nonneg _)]; ring]
    exact Real.log_le_log (Real.sqrt_pos.mpr (by exact_mod_cast hL_pos)) hsqrt_le
  have hlog2_L : (Real.log 2 / 2 : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤ Real.log (L : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 L)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ Nat.log 2 L ≤ (L : ℝ))
    rw [Real.log_pow] at h1
    have hlog_ge6 : 6 ≤ Nat.log 2 L := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
    have h2_le : ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤ 2 * (Nat.log 2 L : ℝ) := by
      have : Nat.log 2 L + 1 ≤ 2 * Nat.log 2 L := by omega
      exact_mod_cast this
    calc (Real.log 2 / 2 : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ)
        ≤ (Real.log 2 / 2 : ℝ) * (2 * (Nat.log 2 L : ℝ)) := mul_le_mul_of_nonneg_left h2_le (by positivity)
      _ = (Nat.log 2 L : ℝ) * Real.log 2 := by ring
      _ ≤ Real.log (L : ℝ) := h1
  calc (Real.log 2 / 4 : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ)
      = (1 / 2 : ℝ) * ((Real.log 2 / 2 : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ)) := by ring
    _ ≤ (1 / 2 : ℝ) * Real.log (L : ℝ) := mul_le_mul_of_nonneg_left hlog2_L (by norm_num)
    _ ≤ Real.log ((L : ℝ) / 10) := hlog_L10
    _ ≤ Real.log (Real.log (c : ℝ) + 2) := hlog_ge

/-- **`SubLogEffectiveABCConjecture` Closes `SubLogLinearThreeFreeFloor` & Full Bridge 1 (`Track 43A`):** -/
theorem sublog_effective_abc_closes_full_bridge1
    (habc : SubLogEffectiveABCConjecture) :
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
    let η : ℝ := (Real.log 2) / (12 * (C : ℝ))
    obtain ⟨K, hK_pos, hK_abc⟩ := habc η (by positivity)
    let K_tail : ℕ := Nat.ceil (6 * K) + 1
    let C_poly : ℕ := K_tail + 2 * D + 10
    let k_min := max 60 (max (100 * D + 200) (4 * C * C_poly + 20))
    obtain ⟨L_big, h156, hL_log⟩ := abc_log_params_exist k_min
    refine ⟨L_big, fun L hL ξ hξ hdist r hr1 hr2 a ha hst hnz => ?_⟩
    obtain ⟨hk_log, hM4⟩ := hL_log L hL
    have hL100 : 100 ≤ L := by omega
    have hM17 : 17 ≤ Nat.log 2 L := by have : 60 ≤ k_min := le_max_left _ _; omega
    have hM_D : 100 * D + 200 ≤ Nat.log 2 L + 1 :=
      le_trans (le_trans (le_max_left _ _) (le_max_right 60 _)) hk_log
    have hL_quarter : L ^ D < 2 ^ (L / 4) := by
      cases D with
      | zero =>
          have h14 : 1 ≤ L / 4 := by omega
          calc L ^ 0 = 1 := pow_zero L
            _ < 2 ^ 1 := by decide
            _ ≤ 2 ^ (L / 4) := Nat.pow_le_pow_right (by decide) h14
      | succ d =>
          have hD_le : d + 1 ≤ Nat.log 2 L + 1 := by omega
          have hlt2 : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by decide) L
          have hpow : L ^ (d + 1) < (2 ^ (Nat.log 2 L + 1)) ^ (d + 1) :=
            Nat.pow_lt_pow_left hlt2 (Nat.succ_ne_zero d)
          rw [← pow_mul] at hpow
          have hmul : (Nat.log 2 L + 1) * (d + 1) ≤ (Nat.log 2 L + 1) ^ 2 := by
            rw [sq]; exact Nat.mul_le_mul_left _ hD_le
          have hsq4 : (Nat.log 2 L + 1) ^ 2 ≤ L / 4 := by
            have hM2 : 4 ≤ Nat.log 2 L + 1 := by omega
            have h16 : 16 ≤ (Nat.log 2 L + 1) ^ 2 := by nlinarith only [hM2]
            have h16m : 16 * (Nat.log 2 L + 1) ^ 2 ≤ (Nat.log 2 L + 1) ^ 4 := calc
              16 * (Nat.log 2 L + 1) ^ 2 ≤ (Nat.log 2 L + 1) ^ 2 * (Nat.log 2 L + 1) ^ 2 := Nat.mul_le_mul_right _ h16
              _ = (Nat.log 2 L + 1) ^ 4 := by ring
            omega
          exact lt_of_lt_of_le hpow (Nat.pow_le_pow_right (by decide) (hmul.trans hsq4))
    have hdist_M : circDist L ξ < 2 ^ (L - 3 * r) :=
      lt_of_lt_of_le (hdist.trans hL_quarter) (Nat.pow_le_pow_right (by decide) (by omega : L / 4 ≤ L - 3 * r))
    obtain ⟨a₀, b₀, c₀, q_nat, ha0, hb0, hab0, hcop0, hq1, _, _, hYcZ, hc0_ub, hrad0⟩ :=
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
      have hlog_lo := abc_log_lower_of_pow_ge hL100 hc0_ge_quarter
      have hloglog_pos : 0 < Real.log (Real.log (c₀ : ℝ) + 2) := lt_of_lt_of_le (by positivity) hlog_lo
      have hnum : η * Real.log (c₀ : ℝ) ≤ (Real.log 2 / (C : ℝ)) * (L : ℝ) * (Real.log 2 / 4) := by
        have h1 := mul_le_mul_of_nonneg_left hlogc_ub (by positivity : 0 ≤ η)
        have hC_ne : (C : ℝ) ≠ 0 := by exact_mod_cast (by omega : C ≠ 0)
        have hid : η * ((3 * (L : ℝ)) * Real.log 2) = (Real.log 2 / (C : ℝ)) * (L : ℝ) * (Real.log 2 / 4) := by
          dsimp [η]; field_simp [hC_ne]; ring
        linarith only [h1, hid]
      rw [div_le_iff₀ hloglog_pos]
      have hden : (Real.log 2 / (C : ℝ)) * ((L : ℝ) / (M_L : ℝ)) * (Real.log 2 / 4 * (M_L : ℝ)) =
          (Real.log 2 / (C : ℝ)) * (L : ℝ) * (Real.log 2 / 4) := by field_simp [hML_pos.ne']
      have hmul_lo := mul_le_mul_of_nonneg_left hlog_lo (by positivity : 0 ≤ (Real.log 2 / (C : ℝ)) * ((L : ℝ) / (M_L : ℝ)))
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
      (natRadical (a₀ * b₀ * c₀)) hrad0 (hK_abc a₀ b₀ c₀ ha0 hb0 hab0 hcop0)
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

end CollatzAnalytic.ABCBridge1ReductionCore

-- APAF Bioinformatics | ABCBridge1ReductionCore.lean | Approved | 2026-12-13