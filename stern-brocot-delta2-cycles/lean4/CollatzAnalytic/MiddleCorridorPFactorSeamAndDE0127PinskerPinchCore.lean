/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ValleyTwoAdicSubgroupLockAndLowTubeExcursionCore
import CollatzAnalytic.ElevatedSubcriticalBandSplitAndForcedOscillationCore
import CollatzAnalytic.MultiExcursionCauchyPinskerAndMiddleCorridorSynthesisCore
import CollatzAnalytic.W113TubeFrostmanPointBallAndPrefixRadixDischargeCore

/-!
# Oscillating Middle-Corridor `P`-Factor Seam (`DE-0127`/`DE-0131`) & `B = P^{3/10}` Pinsker Pinch (`Track 69B`, `#482`)

Attacks the oscillating middle-corridor `P`-factor seam (`DE-0127`/`DE-0131`) by uniting
`#376` (`[1, 5.30]` expulsion), `#431`/`#481` (`EffectiveABC`-free `[5.30, 35]` expulsion),
`#379` (`B`-cancelling Steiner identity at `B = P^{3/10}`), and `#381` (multi-excursion
Cauchy-Schwarz Pinsker deficit):

1. **`EffectiveABC`-Free `[1, 35]` Combined Expulsion & Exit-Free Cutoff (`0` Premises Beyond
   `TubeFrostmanPointBallBound` + `TwoThreeLogIrrationalityExponentTwo`):**
   Eliminates `EffectiveABCHypothesis` from `[1, 35]` cycle bounds by pairing `#376` (`I_low`)
   and `#431` (`I_hov`): any cycle inside `[x_min, 35 * x_min]` satisfies
   `S ≤ (E_low + 2 * E_hov) * (hoverBoxScale x_min 35 + 128) + C_135 * S^(9794 / 10000)`,
   forcing either exit-free period cutoff `S < S₀` or `Ω(S / log S)` boundary crossings.
2. **`B = P^{3/10}` Steiner-vs-Tube Pinch on `DE-0127`/`DE-0131`:**
   Couples `#379`'s `elevated_b_cancelling_valley_harmonic_steiner_bound` at `B = P^{3/10}`
   (`ε = 1 / 100`) with `c_hov * P^(17217 / 10000) ≤ 35 * x_min` (`1.71 < 1.7217`), proving
   `|V_{≤ P^{0.30}}| ≥ c_val * P^(7117 / 10000)` above an explicit `P₀`.
3. **Middle-Corridor Multi-Excursion Pinsker Linear Collapse (`#381`):**
   Shows that `E ≥ c_e * P / log P` excursions of skew `Δ ≥ β * log P` cancel `(log P)^2`
   exactly to produce a **linear** KL divergence lower bound `((2 / log 2) * c_e^2 * β^2) * P`.
-/

namespace CollatzAnalytic.MiddleCorridorPFactorSeamAndDE0127PinskerPinchCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ValleyTwoAdicSubgroupLockAndLowTubeExcursionCore
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.ElevatedSubcriticalBandSplitAndForcedOscillationCore
open CollatzAnalytic.MultiExcursionCauchyPinskerAndMiddleCorridorSynthesisCore
open CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore
open CollatzAnalytic.W113TubeFrostmanPointBallAndPrefixRadixDischargeCore

/-! ## 1. `EffectiveABC`-Free `[1, 35]` Combined Residence-Excursion Expulsion -/

/-- **`EffectiveABC`-Free `[1, 35]` Combined Expulsion (`#376` + `#431` + `#481`):**
Under `TubeFrostmanPointBallBound` and `TwoThreeLogIrrationalityExponentTwo` (with zero
`EffectiveABCHypothesis`), every primitive shortcut cycle inside `[x_min, 35 * x_min]` obeys
`S ≤ (|E_low| + 2 * |E_hov|) * (hoverBoxScale x_min 35 + 128) + C_135 * S^(9794 / 10000)`
and therefore has an explicit period cap `S < S₀` whenever `E_low = ∅ ∧ E_hov = ∅`. -/
theorem effective_abc_free_1_35_combined_expulsion
    (hpb : TubeFrostmanPointBallBound) (hmu : TwoThreeLogIrrationalityExponentTwo) :
    ∃ (C_135 : ℝ) (S₀ : ℕ), 0 < C_135 ∧ 2 ≤ S₀ ∧
      ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        (∀ t : ℕ, (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) ∧
          (iterShortcut t x_min : ℝ) ≤ 35 * (x_min : ℝ)) →
        let E_low := (Finset.range S).filter (fun t =>
          10 * iterShortcut t x_min ≤ 53 * x_min ∧ 53 * x_min < 10 * iterShortcut ((t + 1) % S) x_min)
        let E_hov := hoverExitSet S x_min (53 / 10) 35
        (S : ℝ) ≤ ((E_low.card : ℝ) + 2 * (E_hov.card : ℝ)) *
            ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) +
            C_135 * (S : ℝ) ^ (9794 / 10000 : ℝ) ∧
        (E_low = ∅ → E_hov = ∅ → S < S₀) := by
  obtain ⟨C_κ, _, hmeas⟩ := irrationality_exponent_two_implies_hasTwoLogMeasure_one_add_eps hmu
    (1 / 100) (by norm_num)
  obtain ⟨C_low, hCl_pos, hlow_bd⟩ := shortcut_low_tube_residence_excursion_expulsion
    (1 / 100) C_κ (by norm_num) (by norm_num) hmeas
  obtain ⟨C_hov, hCh_pos, hhov_bd⟩ :=
    w113_tube_frostman_point_ball_and_prefix_radix_discharge.2.2.2.2 hpb hmu
  let C_135 : ℝ := C_low + C_hov
  have hC135_pos : 0 < C_135 := add_pos hCl_pos hCh_pos
  have hexp_gap : (0 : ℝ) < 1 - 9794 / 10000 := by norm_num
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C_135 ^ ((10000 : ℝ) / 206))
  let S₀ : ℕ := max 2 N₀
  refine ⟨C_135, S₀, hC135_pos, le_max_left 2 N₀, fun S x_min hS hx3 hcyc hprim hband => ?_⟩
  intro E_low E_hov
  let I_low := (Finset.range S).filter (fun t => 10 * iterShortcut t x_min ≤ 53 * x_min)
  let I_hov := hoverBandSet S x_min (53 / 10) 35
  have hcov : Finset.range S ⊆ I_low ∪ I_hov := by
    intro t ht
    rw [Finset.mem_union]
    by_cases h53 : 10 * iterShortcut t x_min ≤ 53 * x_min
    · left; exact Finset.mem_filter.mpr ⟨ht, h53⟩
    · right
      have h53_R : (53 / 10 : ℝ) * (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) := by
        have hlt : 53 * x_min < 10 * iterShortcut t x_min := Nat.lt_of_not_ge h53
        have hltR : (53 : ℝ) * (x_min : ℝ) < 10 * (iterShortcut t x_min : ℝ) := by exact_mod_cast hlt
        linarith
      exact Finset.mem_filter.mpr ⟨ht, h53_R, (hband t).2⟩
  have hS_le_sum : S ≤ I_low.card + I_hov.card := by
    calc S = (Finset.range S).card := (Finset.card_range S).symm
      _ ≤ (I_low ∪ I_hov).card := Finset.card_le_card hcov
      _ ≤ I_low.card + I_hov.card := Finset.card_union_le _ _
  have hlb1 := hlow_bd S x_min hS hx3 hcyc hprim (fun t => by exact_mod_cast (hband t).1)
  have hlb2 := hhov_bd S x_min hS hx3 hcyc hprim (fun t => by exact_mod_cast (hband t).1)
  dsimp only at hlb1 hlb2
  have hk_le : Nat.log 2 (11 * x_min) + 2 + 128 ≤ hoverBoxScale x_min 35 + 128 := by
    unfold hoverBoxScale
    have hceil35 : 35 ≤ Nat.ceil (35 : ℝ) + 1 := by
      have : (35 : ℝ) ≤ (Nat.ceil (35 : ℝ) : ℝ) := Nat.le_ceil _
      have : 35 ≤ Nat.ceil (35 : ℝ) := by exact_mod_cast this
      omega
    have hlog := Nat.log_mono_right (b := 2) (Nat.mul_le_mul_right x_min (by omega : 11 ≤ Nat.ceil (35 : ℝ) + 1))
    omega
  have hk_le_R : ((Nat.log 2 (11 * x_min) + 2 + 128 : ℕ) : ℝ) ≤ ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hk_le
  have hE1_mul : (E_low.card : ℝ) * ((Nat.log 2 (11 * x_min) + 2 + 128 : ℕ) : ℝ) ≤
      (E_low.card : ℝ) * ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hk_le_R (Nat.cast_nonneg _)
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hpow95 : (S : ℝ) ^ (95 / 100 : ℝ) ≤ (S : ℝ) ^ (9794 / 10000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have hpow_rew : (9694 / 10000 : ℝ) + 1 / 100 = 9794 / 10000 := by norm_num
  rw [hpow_rew] at hlb1
  have hmain : (S : ℝ) ≤ ((E_low.card : ℝ) + 2 * (E_hov.card : ℝ)) *
      ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) + C_135 * (S : ℝ) ^ (9794 / 10000 : ℝ) := by
    have hSR : (S : ℝ) ≤ (I_low.card : ℝ) + (I_hov.card : ℝ) := by exact_mod_cast hS_le_sum
    have hC2 : C_hov * (S : ℝ) ^ (95 / 100 : ℝ) ≤ C_hov * (S : ℝ) ^ (9794 / 10000 : ℝ) :=
      mul_le_mul_of_nonneg_left hpow95 hCh_pos.le
    dsimp [C_135]
    linarith [hSR, hlb1, hlb2, hE1_mul, hC2]
  refine ⟨hmain, fun hEl hEh => ?_⟩
  by_contra hS_ge
  have hS_ge' : S₀ ≤ S := Nat.le_of_not_lt hS_ge
  have hN0_le : N₀ ≤ S := (le_max_right 2 N₀).trans hS_ge'
  have hS_gt_pow : C_135 ^ ((10000 : ℝ) / 206) < (S : ℝ) :=
    hN₀.trans_le (by exact_mod_cast hN0_le)
  have hS_bd_0 : (S : ℝ) ≤ C_135 * (S : ℝ) ^ (9794 / 10000 : ℝ) := by
    have h1 := hmain
    rw [hEl, hEh] at h1
    simpa using h1
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hrp : C_135 < (S : ℝ) ^ (206 / 10000 : ℝ) := by
    have hp := Real.rpow_lt_rpow (by positivity) hS_gt_pow (by norm_num : (0 : ℝ) < 206 / 10000)
    rw [← Real.rpow_mul hC135_pos.le,
      show ((10000 : ℝ) / 206) * (206 / 10000) = 1 by norm_num, Real.rpow_one] at hp
    exact hp
  have hmul_lt : C_135 * (S : ℝ) ^ (9794 / 10000 : ℝ) < (S : ℝ) := by
    calc C_135 * (S : ℝ) ^ (9794 / 10000 : ℝ)
        < (S : ℝ) ^ (206 / 10000 : ℝ) * (S : ℝ) ^ (9794 / 10000 : ℝ) :=
          mul_lt_mul_of_pos_right hrp (Real.rpow_pos_of_pos hS_pos _)
      _ = (S : ℝ) ^ ((206 / 10000 : ℝ) + 9794 / 10000) := (Real.rpow_add hS_pos _ _).symm
      _ = (S : ℝ) ^ (1 : ℝ) := by norm_num
      _ = (S : ℝ) := Real.rpow_one _
  linarith

/-! ## 2. `B = P^{3/10}` Steiner-vs-Tube Pinch on `DE-0127` / `DE-0131` -/

/-- **`B = P^{3/10}` Steiner-vs-Tube Pinch (`#379` -> `#482`):**
Pairing `#379`'s elevated `B`-cancelling Steiner identity at `B = P^{3/10}` (`κ = 101/100`)
with the `W = 113` `65/41` lower bound `c_hov * P^{17217/10000} ≤ 35 * x_min` (`1.71 < 1.7217`)
forces `|V_{≤ P^{3/10}}| ≥ c_val * P^{7117/10000}` for all sufficiently large `P`. -/
theorem b_cancelling_p30_steiner_vs_tube_pinch {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t)
    {C_κ c_hov : ℝ} (hmeas : CollatzAnalytic.HasTwoLogMeasure (101 / 100) C_κ)
    (hch : 0 < c_hov) (hc1 : 1 ≤ c)
    (v_min : Fin m) (hv_min : v_min ∈ cycleValleys hp.2.2.2.1 a)
    (hv_min_le : ∀ v ∈ cycleValleys hp.2.2.2.1 a, x v_min ≤ x v)
    (htube : c_hov * ((∑ t : Fin m, a t : ℕ) : ℝ) ^ (17217 / 10000 : ℝ) ≤ 35 * (x v_min : ℝ)) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    let B : ℝ := (P : ℝ) ^ (3 / 10 : ℝ)
    let V_le_B := V.filter (fun v => (x v : ℝ) ≤ B * (x v_min : ℝ))
    let c_coeff := c_hov / (35 * (c : ℝ) * C_κ)
    c_coeff * (P : ℝ) ^ (10117 / 10000 : ℝ) ≤ B * (V_le_B.card : ℝ) + (P : ℝ) ∧
    ((2 / c_coeff) ^ ((10000 : ℝ) / 117) ≤ (P : ℝ) →
      (c_coeff / 2) * (P : ℝ) ^ (7117 / 10000 : ℝ) ≤ (V_le_B.card : ℝ)) := by
  intro hm V P B V_le_B c_coeff
  have hP1 : 1 ≤ P := calc
    1 ≤ m := hm
    _ = ∑ _t : Fin m, 1 := by simp
    _ ≤ ∑ t : Fin m, a t := Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP1
  have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1
  have hB_ge1 : 1 ≤ B := Real.one_le_rpow hP_ge1 (by norm_num)
  have hB_pos : 0 < B := by linarith
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  have hCκ_pos : 0 < C_κ := hmeas.2.1
  have hstein := elevated_b_cancelling_valley_harmonic_steiner_bound x a hp hgt hmeas hB_ge1
    v_min hv_min hv_min_le
  dsimp only at hstein
  have hden_pos : 0 < 35 * (c : ℝ) * C_κ * (P : ℝ) ^ (101 / 100 : ℝ) := by positivity
  have hB_x : (c_hov / 35) * B * (P : ℝ) ^ (17217 / 10000 : ℝ) ≤ B * (x v_min : ℝ) := by
    have h1 : (c_hov / 35) * (P : ℝ) ^ (17217 / 10000 : ℝ) ≤ (x v_min : ℝ) := by linarith
    calc (c_hov / 35) * B * (P : ℝ) ^ (17217 / 10000 : ℝ)
        = B * ((c_hov / 35) * (P : ℝ) ^ (17217 / 10000 : ℝ)) := by ring
      _ ≤ B * (x v_min : ℝ) := mul_le_mul_of_nonneg_left h1 hB_pos.le
  have hcomb : (c_hov / 35) * B * (P : ℝ) ^ (17217 / 10000 : ℝ) ≤
      (c : ℝ) * C_κ * (B * (V_le_B.card : ℝ) + (P : ℝ)) * (P : ℝ) ^ (101 / 100 : ℝ) :=
    hB_x.trans hstein
  have hdiv : ((c_hov / 35) * B * (P : ℝ) ^ (17217 / 10000 : ℝ)) /
      ((c : ℝ) * C_κ * (P : ℝ) ^ (101 / 100 : ℝ)) ≤ B * (V_le_B.card : ℝ) + (P : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hpow_lhs : ((c_hov / 35) * B * (P : ℝ) ^ (17217 / 10000 : ℝ)) /
      ((c : ℝ) * C_κ * (P : ℝ) ^ (101 / 100 : ℝ)) =
      c_coeff * (P : ℝ) ^ (10117 / 10000 : ℝ) := by
    have hsplit : B * (P : ℝ) ^ (17217 / 10000 : ℝ) =
        (P : ℝ) ^ (10117 / 10000 : ℝ) * (P : ℝ) ^ (101 / 100 : ℝ) := by
      dsimp [B]
      rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]
      congr 1; norm_num
    rw [mul_assoc (c_hov / 35), hsplit]
    have hP101_ne : (P : ℝ) ^ (101 / 100 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hP_pos _).ne'
    dsimp [c_coeff]
    field_simp [hc_pos.ne', hCκ_pos.ne', hP101_ne]
  have hmain : c_coeff * (P : ℝ) ^ (10117 / 10000 : ℝ) ≤ B * (V_le_B.card : ℝ) + (P : ℝ) := by
    rwa [hpow_lhs] at hdiv
  refine ⟨hmain, fun hP_large => ?_⟩
  have hcc_pos : 0 < c_coeff := by dsimp [c_coeff]; positivity
  have h2_le : 2 / c_coeff ≤ (P : ℝ) ^ (117 / 10000 : ℝ) := by
    have hp := Real.rpow_le_rpow (by positivity) hP_large (by norm_num : (0 : ℝ) ≤ 117 / 10000)
    rw [← Real.rpow_mul (by positivity),
      show ((10000 : ℝ) / 117) * (117 / 10000) = 1 by norm_num, Real.rpow_one] at hp
    exact hp
  have hP_le_half : (P : ℝ) ≤ (c_coeff / 2) * (P : ℝ) ^ (10117 / 10000 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (c_coeff / 2) * (P : ℝ) ^ (117 / 10000 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left h2_le (by positivity : (0 : ℝ) ≤ c_coeff / 2)
      have hrew : (c_coeff / 2) * (2 / c_coeff) = 1 := by field_simp [hcc_pos.ne']
      linarith
    calc (P : ℝ) = (P : ℝ) * 1 := (mul_one _).symm
      _ ≤ (P : ℝ) * ((c_coeff / 2) * (P : ℝ) ^ (117 / 10000 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hP_pos.le
      _ = (c_coeff / 2) * ((P : ℝ) ^ (1 : ℝ) * (P : ℝ) ^ (117 / 10000 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = (c_coeff / 2) * (P : ℝ) ^ (10117 / 10000 : ℝ) := by
          rw [← Real.rpow_add hP_pos]; congr 2; norm_num
  have hBV : (c_coeff / 2) * (P : ℝ) ^ (10117 / 10000 : ℝ) ≤ B * (V_le_B.card : ℝ) := by
    linarith
  have hpowB : (P : ℝ) ^ (10117 / 10000 : ℝ) = B * (P : ℝ) ^ (7117 / 10000 : ℝ) := by
    dsimp [B]
    rw [← Real.rpow_add hP_pos]
    congr 1; norm_num
  rw [hpowB] at hBV
  nlinarith [hB_pos]

/-! ## 3. Middle-Corridor Multi-Excursion Pinsker Linear Collapse (`#381`) -/

/-- **Middle-Corridor Multi-Excursion Pinsker Linear Collapse (`#381` -> `#482`):**
Across `E ≥ 1` disjoint excursions with count `c_e * P / log P ≤ E` (`3 ≤ P`) and per-excursion
skew `β * log P ≤ L_e * p₀ - K_e`, the logarithmic factors `(log P)^2` cancel identically inside
`#381` to yield the linear-in-`P` KL divergence lower bound `((2 / log 2) * c_e^2 * β^2) * P`. -/
theorem middle_corridor_linear_pinsker_collapse {E P : ℕ} (hE : 1 ≤ E) (hP3 : 3 ≤ P)
    (L K : Fin E → ℕ) (hL : ∀ e, 1 ≤ L e) (hL_sum : ∑ e : Fin E, L e ≤ P)
    (hK : ∀ e, K e ≤ L e) {c_e β : ℝ} (hce : 0 ≤ c_e) (hβ : 0 ≤ β)
    (hE_lb : c_e * (P : ℝ) / Real.log (P : ℝ) ≤ (E : ℝ))
    (hskew : ∀ e : Fin E, β * Real.log (P : ℝ) ≤ (L e : ℝ) * (Real.log 2 / Real.log 3) - (K e : ℝ)) :
    let p₀ := Real.log 2 / Real.log 3
    ((2 / Real.log 2) * c_e ^ 2 * β ^ 2) * (P : ℝ) ≤
      ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
        ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀) := by
  intro p₀
  have hP1 : 1 ≤ P := by omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΔ_nn : 0 ≤ β * Real.log (P : ℝ) := mul_nonneg hβ hlogP_pos.le
  have hpin := (multi_excursion_cauchy_schwarz_pinsker_deficit hE hP1 L K hL hL_sum hK hΔ_nn hskew).1
  have hE2_lb : (c_e * (P : ℝ) / Real.log (P : ℝ)) ^ 2 ≤ (E : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hE_lb 2
  have hlhs_eq :
      ((2 / Real.log 2) * (c_e * (P : ℝ) / Real.log (P : ℝ)) ^ 2 * (β * Real.log (P : ℝ)) ^ 2) / (P : ℝ) =
      ((2 / Real.log 2) * c_e ^ 2 * β ^ 2) * (P : ℝ) := by
    field_simp [hl2.ne', hP_pos.ne', hlogP_pos.ne']
  have hlhs_le : ((2 / Real.log 2) * (c_e * (P : ℝ) / Real.log (P : ℝ)) ^ 2 * (β * Real.log (P : ℝ)) ^ 2) / (P : ℝ) ≤
      ((2 / Real.log 2) * (E : ℝ) ^ 2 * (β * Real.log (P : ℝ)) ^ 2) / (P : ℝ) := by
    gcongr
  rw [hlhs_eq] at hlhs_le
  exact hlhs_le.trans hpin

/-- **Principal Declaration `#482` (`Track 69B`: `EffectiveABC`-Free `[1, 35]` Combined Expulsion,
`B = P^{3/10}` Steiner-vs-Tube Pinch on `DE-0127`/`DE-0131`, & Middle-Corridor Linear Pinsker Collapse):** -/
theorem middle_corridor_pfactor_seam_and_de0127_pinsker_pinch :
    (TubeFrostmanPointBallBound → TwoThreeLogIrrationalityExponentTwo →
      ∃ (C_135 : ℝ) (S₀ : ℕ), 0 < C_135 ∧ 2 ≤ S₀ ∧
        ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
          (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
          (∀ t : ℕ, (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) ∧
            (iterShortcut t x_min : ℝ) ≤ 35 * (x_min : ℝ)) →
          let E_low := (Finset.range S).filter (fun t =>
            10 * iterShortcut t x_min ≤ 53 * x_min ∧ 53 * x_min < 10 * iterShortcut ((t + 1) % S) x_min)
          let E_hov := hoverExitSet S x_min (53 / 10) 35
          (S : ℝ) ≤ ((E_low.card : ℝ) + 2 * (E_hov.card : ℝ)) *
              ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) +
              C_135 * (S : ℝ) ^ (9794 / 10000 : ℝ) ∧
          (E_low = ∅ → E_hov = ∅ → S < S₀)) ∧
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a),
      (∀ t : Fin m, c < x t) → ∀ {C_κ c_hov : ℝ},
      CollatzAnalytic.HasTwoLogMeasure (101 / 100) C_κ → 0 < c_hov → 1 ≤ c →
      ∀ (v_min : Fin m), v_min ∈ cycleValleys hp.2.2.2.1 a →
      (∀ v ∈ cycleValleys hp.2.2.2.1 a, x v_min ≤ x v) →
      c_hov * ((∑ t : Fin m, a t : ℕ) : ℝ) ^ (17217 / 10000 : ℝ) ≤ 35 * (x v_min : ℝ) →
      let P := ∑ t : Fin m, a t
      let B : ℝ := (P : ℝ) ^ (3 / 10 : ℝ)
      let V_le_B := (cycleValleys hp.2.2.2.1 a).filter (fun v => (x v : ℝ) ≤ B * (x v_min : ℝ))
      let c_coeff := c_hov / (35 * (c : ℝ) * C_κ)
      c_coeff * (P : ℝ) ^ (10117 / 10000 : ℝ) ≤ B * (V_le_B.card : ℝ) + (P : ℝ) ∧
      ((2 / c_coeff) ^ ((10000 : ℝ) / 117) ≤ (P : ℝ) →
        (c_coeff / 2) * (P : ℝ) ^ (7117 / 10000 : ℝ) ≤ (V_le_B.card : ℝ))) ∧
    (∀ {E P : ℕ}, 1 ≤ E → 3 ≤ P → ∀ (L K : Fin E → ℕ),
      (∀ e, 1 ≤ L e) → (∑ e : Fin E, L e ≤ P) → (∀ e, K e ≤ L e) →
      ∀ {c_e β : ℝ}, 0 ≤ c_e → 0 ≤ β →
      c_e * (P : ℝ) / Real.log (P : ℝ) ≤ (E : ℝ) →
      (∀ e : Fin E, β * Real.log (P : ℝ) ≤ (L e : ℝ) * (Real.log 2 / Real.log 3) - (K e : ℝ)) →
      let p₀ := Real.log 2 / Real.log 3
      ((2 / Real.log 2) * c_e ^ 2 * β ^ 2) * (P : ℝ) ≤
        ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
          ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀)) := by
  refine ⟨effective_abc_free_1_35_combined_expulsion, ?_, ?_⟩
  · intro c m x a hp hgt C_κ c_hov hmeas hch hc1 v_min hv_min hv_min_le htube
    exact b_cancelling_p30_steiner_vs_tube_pinch x a hp hgt hmeas hch hc1 v_min hv_min hv_min_le htube
  · intro E P hE hP L K hL hLs hK c_e β hce hβ hElb hsk
    exact middle_corridor_linear_pinsker_collapse hE hP L K hL hLs hK hce hβ hElb hsk

end CollatzAnalytic.MiddleCorridorPFactorSeamAndDE0127PinskerPinchCore

-- APAF Bioinformatics | MiddleCorridorPFactorSeamAndDE0127PinskerPinchCore.lean | Approved | 2026-12-16
