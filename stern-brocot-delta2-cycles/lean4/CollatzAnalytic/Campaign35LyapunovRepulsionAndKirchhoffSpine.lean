/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.EffectiveCorridorBridge1ClosureCore
import CollatzAnalytic.ThreeAdicLTERepulsionAndDeepGapCore
import CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore

/-!
# Campaign 35 Facade: Universal Non-Stubborn Lyapunov Contraction, `3`-Adic LTE Repulsion, & Syracuse Spine Kirchhoff Laws

Exports the three kernel-audited Campaign 35 principal declarations (`321..323`):

1. **`campaign35_universal_nonstubborn_lyapunov_block_and_effective_bridge1_closure` (`Track 35A` / `DE-0103` repair):**
   Unifies boundary-strip `1 - 1 / 19683` contraction, universal non-stubborn `1 - 1 / 101250`
   contraction, `(2 * K + 5)`-slice `corridorQ` Lyapunov block contraction (`1 - 1 / 303753`),
   `DE-0103`-safe effective sub-logarithmic closure (`cellTV = O(L⁻¹)`, `w1Dist = O(L⁻¹)`,
   Post-Meander `K^(-3/2 - η)`), and fractional bounded-corridor closure of **Sub-Main Threshold A**.
2. **`campaign35_deep_interblock_gap_three_adic_lte_repulsion_and_equal_cofactor_cap` (`Track 35A` / `3`-adic LTE):**
   Unifies same-slice deep stubborn `a₁ + n + 5 ≤ a₂` inter-block gap, dual `3`-adic LTE bounds
   `3^v_3(2^k ± 1) ≤ 3*k`, cross-slice shared-`|q|` single post-logarithmic lock
   `2^(3*r₁ + 8) < 9*(r₂ - r₁)*q₀.natAbs`, and unconditional equal-cofactor `corridorQ ≤ C_eq * ξ^4 * (L+1)^18`.
3. **`campaign35_div3_dyadic_collapse_syracuse_spine_kirchhoff_and_affine_steiner_bracket` (`Track 35B` & `Track 35C`):**
   Unifies multiple-of-`3` unconditional pure-dyadic collapse (`0` natural density, `≤ Nat.log 2 X + 1`),
   `D`-branch odd coprime-to-`3` Syracuse spine Kirchhoff `seedReachCount` splitting, and
   two-sided scale-matched affine `3x + c` Steiner rational brackets + uniform-in-`c` `κ = 9` ceiling.
-/

namespace CollatzAnalytic.Campaign35LyapunovRepulsionAndKirchhoffSpine

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction
open CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore
open CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore
open CollatzAnalytic.DeterministicCrossingAndCorridorPinchCore
open CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore
open CollatzAnalytic.StubbornBlockGapAndShortBlockBinomCore
open CollatzAnalytic.RidoutProjectiveTriadAndLTEExtinctionCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.UniversalNonStubbornAndLyapunovBlockCore
open CollatzAnalytic.EffectiveCorridorBridge1ClosureCore
open CollatzAnalytic.ThreeAdicLTERepulsionAndDeepGapCore
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore

/-- **Campaign 35 Principal Declaration 1 (`Track 35A` / `DE-0103` repair):**
Universal boundary-strip and non-stubborn Cramér contractions, `(2 * K + 5)`-slice `corridorQ`
Lyapunov block contraction, effective sub-logarithmic Bridge 1 closure (`O(L⁻¹)` / `K^(-3/2 - η)`),
and fractional bounded-corridor closure of **Sub-Main Threshold A**. -/
theorem campaign35_universal_nonstubborn_lyapunov_block_and_effective_bridge1_closure :
    (∀ {L r a S : ℕ} (ξ : ZMod (2 ^ L)),
      a ≤ 3 * r → ¬ IsThreeStepCushioned r a →
      ∑ a₃ ∈ Finset.range S, tiltedThreeStepMat L ξ r a a₃ ≤ 1 - 1 / 19683) ∧
    (∀ {L r a S : ℕ} (ξ : ZMod (2 ^ L)),
      3 * (r + 2) < L → a ≤ 3 * r → ¬ IsStubbornState L ξ r a →
      ∑ a₃ ∈ Finset.range S, tiltedThreeStepMat L ξ r a a₃ ≤ 1 - 1 / 101250) ∧
    (∀ {L K r₀ : ℕ} (ξ : ZMod (2 ^ L)),
      3 * (r₀ + 2 * K + 5) ≤ L → ξ ≠ 0 →
      circDist L ξ < 2 ^ (L - 3 * (r₀ + 2 * K + 3)) →
      (∀ i ≤ 2 * K + 3, IsCorridorBoundedSlice L ξ K (r₀ + i)) →
      tiltedSliceMass L ξ (r₀ + 2 * K + 5) ≤ (1 - 1 / 303753 : ℝ) * tiltedSliceMass L ξ r₀) ∧
    (EffectiveSubLogCorridorPinch →
      ∃ C_poly : ℝ, 0 < C_poly ∧
        (∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
        (∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
        (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
          let M : ℕ := Nat.floor (((1 : ℝ) / 4) * Real.logb 2 (K : ℝ))
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
            ballotLiftIndH 1 1 (K + M) x ≤
            (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
              (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ)))) ∧
    (∀ {ρ : ℝ} {K₀ : ℕ},
      FractionalBoundedCorridorBudget ρ K₀ (R_corridor ρ K₀) →
      ∃ γ_tv C_exp : ℝ, 0 < γ_tv ∧ 0 < C_exp ∧
        (∀ L : ℕ, 1 ≤ L → cellTV (a_corridor ρ K₀ L) L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
        (∀ L : ℕ, 1 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
        (∃ δ₀ C' : ℝ, 0 < δ₀ ∧ 0 < C' ∧ ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K →
          let M : ℕ := Nat.floor ((min (1 / 2 : ℝ) (γ_tv / 4)) * (K : ℝ))
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
            ballotLiftIndH 1 1 (K + M) x ≤
            C' * (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - δ₀) * (K : ℝ)))) :=
  ⟨fun ξ ha hn => boundaryStrip_three_step_cramer_contraction ξ ha hn,
   fun ξ hrL2 ha hnstub => nonStubborn_three_step_cramer_contraction_universal ξ hrL2 ha hnstub,
   fun ξ hrL hξ hdist hbdd => corridorQ_lyapunov_block_contraction ξ hrL hξ hdist hbdd,
   effective_sublog_corridor_closes_poly_bridge1,
   fun hbud => fractional_bounded_corridor_closes_threshold_a hbud⟩

/-- **Campaign 35 Principal Declaration 2 (`Track 35A` / `3`-adic LTE & Deep Inter-Block Gap):**
Same-slice `a₁ + n + 5 ≤ a₂` inter-block repulsion, dual `3`-adic LTE bounds `3^v_3(2^k ± 1) ≤ 3*k`,
cross-slice shared-`|q|` single post-logarithmic lock, and unconditional equal-cofactor `corridorQ` cap. -/
theorem campaign35_deep_interblock_gap_three_adic_lte_repulsion_and_equal_cofactor_cap :
    (∀ {L r a₁ a₂ n : ℕ}, a₁ ≤ a₂ → ∀ (ξ : ZMod (2 ^ L)),
      160 * |srem (L - 3 * r) (proj3Residue L ξ r a₁)| ≤ (2 : ℤ) ^ (L - 3 * r) →
      160 * |srem (L - 3 * r) (proj3Residue L ξ r a₂)| ≤ (2 : ℤ) ^ (L - 3 * r) →
      srem (L - 3 * r) (proj3Residue L ξ r a₁) ≠
        (3 : ℤ) ^ (a₂ - a₁) * srem (L - 3 * r) (proj3Residue L ξ r a₂) →
      (3 : ℤ) ^ n ∣ srem (L - 3 * r) (proj3Residue L ξ r a₁) →
      (3 : ℤ) ^ n ∣ srem (L - 3 * r) (proj3Residue L ξ r a₂) →
      a₁ + n + 5 ≤ a₂) ∧
    (∀ {k A : ℕ}, 1 ≤ k →
      ((3 : ℤ) ^ A ∣ (2 : ℤ) ^ k - 1 → 3 ^ A ≤ 3 * k) ∧
      ((3 : ℤ) ^ A ∣ (2 : ℤ) ^ k + 1 → 3 ^ A ≤ 3 * k)) ∧
    (∀ {L r₁ r₂ a₁ a₂ v₁ v₂ : ℕ} {s₁ s₂ q₁ q₂ q₀ ξ_z : ℤ},
      r₁ < r₂ → 3 * r₂ ≤ L → q₀ ≠ 0 →
      q₁.natAbs = q₀.natAbs → q₂.natAbs = q₀.natAbs →
      (3 : ℤ) ^ v₁ ∣ s₁ → (3 : ℤ) ^ v₂ ∣ s₂ →
      (3 : ℤ) ^ (a₁ + 1) * s₁ - (2 : ℤ) ^ (L - 3 * r₁) * q₁ = ξ_z →
      (3 : ℤ) ^ (a₂ + 1) * s₂ - (2 : ℤ) ^ (L - 3 * r₂) * q₂ = ξ_z →
      let A := min (a₁ + 1 + v₁) (a₂ + 1 + v₂)
      3 ^ A ≤ 9 * (r₂ - r₁) * q₀.natAbs ∧
        (IsThreeStepCushioned r₁ a₁ → IsThreeStepCushioned r₂ a₂ →
          2 ^ (3 * r₁ + 8) < 9 * (r₂ - r₁) * q₀.natAbs)) ∧
    (∃ C_eq : ℝ, 0 < C_eq ∧
      ∀ {L r a ξ_nat : ℕ} {q₀ : ℤ},
        3 * r < L → a ≤ 3 * r → 1 ≤ ξ_nat → q₀ ≠ 0 →
        srem (L - 3 * r) (proj3Residue L (ξ_nat : ZMod (2 ^ L)) r a) ≠ 0 →
        (3 : ℤ) ^ (a + 1) *
            srem (L - 3 * r) (proj3Residue L (ξ_nat : ZMod (2 ^ L)) r a) -
          (2 : ℤ) ^ (L - 3 * r) * q₀ = (ξ_nat : ℤ) →
        let s₀ := srem (L - 3 * r) (proj3Residue L (ξ_nat : ZMod (2 ^ L)) r a)
        (s₀ / (3 : ℤ) ^ padicValNat 3 s₀.natAbs).natAbs =
          (q₀ / (2 : ℤ) ^ padicValNat 2 q₀.natAbs).natAbs →
        corridorQ L r s₀ ≤ C_eq * ((ξ_nat : ℝ) ^ 4) * (((L + 1 : ℕ) : ℝ) ^ 18)) :=
  ⟨fun ha ξ h1 h2 hdvd1 hdvd2 h3 => same_slice_deep_stubborn_interblock_gap ha ξ h1 h2 hdvd1 hdvd2 h3,
   fun hk => three_pow_dvd_two_pow_pm_one_le_three_mul hk,
   fun hr12 hr2L hq0 hq1 hq2 hv1 hv2 hc1 hc2 =>
     cross_slice_shared_q_abs_single_postlog_lock hr12 hr2L hq0 hq1 hq2 hv1 hv2 hc1 hc2,
   equal_cofactor_corridorQ_polylog_cap_unconditional⟩

/-- **Campaign 35 Principal Declaration 3 (`Track 35B` & `Track 35C`):**
Multiple-of-`3` unconditional pure-dyadic collapse (`≤ Nat.log 2 X + 1`, zero natural density),
`D`-branch odd coprime-to-`3` Syracuse spine Kirchhoff splitting, and two-sided scale-matched
affine `3x + c` Steiner rational brackets with uniform-in-`c` `κ = 9` Archimedean ceiling. -/
theorem campaign35_div3_dyadic_collapse_syracuse_spine_kirchhoff_and_affine_steiner_bracket :
    (∀ {m : ℕ}, 1 ≤ m → m % 3 = 0 →
      (∀ n : ℕ, 1 ≤ n → (ReachesSeed m n ↔ ∃ k : ℕ, n = 2 ^ k * m)) ∧
      (∀ X : ℕ, seedReachCount (ReachesSeed m) X ≤ Nat.log 2 X + 1) ∧
      (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (seedReachCount (ReachesSeed m) X : ℝ) ≤ ε * (X : ℝ))) ∧
    (∀ {u : ℕ}, 1 ≤ u → u % 2 = 1 → u % 3 ≠ 0 → (∀ t : ℕ, 1 ≤ t → iterShortcut t u ≠ u) → ∀ D : ℕ,
      (∀ j : ℕ, 1 ≤ syracuseSpineBranch u j ∧ syracuseSpineBranch u j % 2 = 1 ∧
        shortcutStep (syracuseSpineBranch u j) =
          (if u % 3 = 1 then 2 ^ (2 * j + 1) * u else 2 ^ (2 * j) * u)) ∧
      (∀ n : ℕ, 1 ≤ n →
        (ReachesSeed u n ↔
          (∃ k < 2 * D, n = 2 ^ k * u) ∨
          (∃ j < D, ReachesSeed (syracuseSpineBranch u j) n) ∨
          ReachesSeed (2 ^ (2 * D) * u) n)) ∧
      (∀ j₁ < D, ∀ j₂ < D, j₁ ≠ j₂ → ∀ n : ℕ,
        ¬ (ReachesSeed (syracuseSpineBranch u j₁) n ∧ ReachesSeed (syracuseSpineBranch u j₂) n)) ∧
      (∀ j < D, ∀ n : ℕ,
        ¬ (ReachesSeed (syracuseSpineBranch u j) n ∧ ReachesSeed (2 ^ (2 * D) * u) n)) ∧
      (∀ X : ℕ,
        seedReachCount (ReachesSeed u) X =
          seedReachCount (ReachesSeed (2 ^ (2 * D) * u)) X +
          (∑ j ∈ Finset.range D, seedReachCount (ReachesSeed (syracuseSpineBranch u j)) X) +
          (∑ k ∈ Finset.range (2 * D), (if 2 ^ k * u ≤ X then 1 else 0)))) ∧
    ((∀ {c m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ) (x_min x_max : ℕ),
        1 ≤ c → (∀ t : Fin m, c < x t ∧ 1 ≤ a t) →
        (∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + c) →
        (∃ t₀ : Fin m, x t₀ = x_min) → (∃ t₁ : Fin m, x t₁ = x_max) →
        (∀ t : Fin m, x_min ≤ x t ∧ x t ≤ x_max) →
        let P := ∑ t : Fin m, a t
        let δ : ℝ := (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
        0 < δ ∧
        δ = ∑ t : Fin m, Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) ∧
        (c : ℝ) ≤ (3 * (x_min : ℝ) + (c : ℝ)) * δ ∧
        (m : ℝ) * (c : ℝ) ≤ (3 * (x_max : ℝ) + (c : ℝ)) * δ ∧
        3 * (x_min : ℝ) * δ ≤ (m : ℝ) * (c : ℝ)) ∧
     (∃ C₉ : ℝ, 0 < C₉ ∧
       ∀ {c m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ) (x_min : ℕ),
         1 ≤ c → (∀ t : Fin m, c < x t ∧ 1 ≤ a t) →
         (∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + c) →
         (∀ t : Fin m, x_min ≤ x t) →
         (x_min : ℝ) ≤ (C₉ / 3) * (c : ℝ) * (m : ℝ) * (((∑ t : Fin m, a t : ℕ) : ℝ) ^ 9))) :=
  ⟨fun hm hm3 => div3_nonperiodic_reachesSeed_pure_dyadic hm hm3,
   fun hu hodd hu3 hnp D => odd_coprime3_syracuse_spine_kirchhoff_split hu hodd hu3 hnp D,
   scale_matched_affine_cycle_two_sided_steiner_and_kappa9_bracket⟩

end CollatzAnalytic.Campaign35LyapunovRepulsionAndKirchhoffSpine

-- APAF Bioinformatics | Campaign35LyapunovRepulsionAndKirchhoffSpine.lean | Approved | 2026-12-12
