/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
import CollatzAnalytic.ElevatedSubcriticalBandSplitAndForcedOscillationCore
import CollatzAnalytic.ProperArcExponentBoundAndParametricCorePinchBase
import CollatzAnalytic.ElevatedPlateauCoreInjectivityAndSlidingWindowDiversityCore
import CollatzAnalytic.SubExponentialCloudSteinerFactorPShavingBase
import CollatzAnalytic.MultiExcursionCauchyPinskerAndMiddleCorridorSynthesisCore
import CollatzAnalytic.ModTwentySevenMartingaleEigenvectorAndSiblingZeroSumBase
import CollatzAnalytic.SyracuseSiblingRayRenormalisationAndMod27TaoClosureCore

/-!
# Campaign 54 Facade: Elevated-Hover Factor-of-`P` Shaving (`Track 54A`), Proper-Arc Core Pinch & Plateau Injectivity (`Track 54B`), Sub-Exponential Cloud Steiner Shaving (`Track 54C`), & Mod-`27` Sibling-Ray Tao Closure (`Track 54D`)

Exports the four machine-checked principal Campaign 54 declarations `#379..#382`
for end-to-end Lean 4 kernel auditing in `KernelVerification/Part2.lean`.
-/

namespace CollatzAnalytic.Campaign54ElevatedHoverShavingProperArcPinchAndMod27Renorm

open scoped BigOperators Classical
open Real Filter CollatzLean
open CollatzAnalytic.CycleWordFoundations CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ValleyCoreCouplingAndAllRSixFreeFinitenessCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
open CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase
open CollatzAnalytic.ModNineKirchhoffHarmonicFluxAndZeroDriftCore
open CollatzAnalytic.DyadicKirchhoffShellTelescopingAndAlphaOneBase
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.ValleyOnlyHarmonicEquivalenceAndInfiniteProductCore
open CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore
open CollatzAnalytic.AbelianSummationByPartsAndSubcriticalSaturationBase
open CollatzAnalytic.TailRecordWuSupercriticalHorizonAndFirstPeakLockCore
open CollatzAnalytic.TailRecordSideRootAntiStarvationCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.UnconditionalTailRecordAndTrapFreeCesaroCascadeCore
open CollatzAnalytic.PostRecordTopTritEquidistributionTaoClosureCore
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.ElevatedSubcriticalBandSplitAndForcedOscillationCore
open CollatzAnalytic.ProperArcExponentBoundAndParametricCorePinchBase
open CollatzAnalytic.ElevatedPlateauCoreInjectivityAndSlidingWindowDiversityCore
open CollatzAnalytic.SubExponentialCloudSteinerFactorPShavingBase
open CollatzAnalytic.MultiExcursionCauchyPinskerAndMiddleCorridorSynthesisCore
open CollatzAnalytic.ModTwentySevenMartingaleEigenvectorAndSiblingZeroSumBase
open CollatzAnalytic.SyracuseSiblingRayRenormalisationAndMod27TaoClosureCore

/-- **Principal Declaration `#379` (`Track 54A`: Elevated-Hover `65/41` Exponent Shaving `> 72.1%`, `B`-Cancelling Steiner Identity, Two-Band `53/10` Forced Oscillation, & `DE-0127`):** -/
theorem campaign54_elevated_hover_band_exponent_shaving_and_forced_oscillation :
    (∀ {B₁ B₂ c₀ : ℝ}, 1 ≤ B₁ → B₁ ≤ B₂ → B₂ / B₁ ≤ 350 / 53 → 0 < c₀ → c₀ ≤ 1 →
      ∃ c_hov : ℝ, 0 < c_hov ∧
        ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
          (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
          c₀ * (S : ℝ) ≤ ((hoverBandSet S x_min B₁ B₂).card : ℝ) -
            ((hoverExitSet S x_min B₁ B₂).card : ℝ) * ((hoverBoxScale x_min B₂ + 128 : ℕ) : ℝ) →
          c_hov * (S : ℝ) ^ (17217 / 10000 : ℝ) ≤ B₂ * (x_min : ℝ)) ∧
    (∀ {ε C_κ B₁ B₂ : ℝ}, 0 < ε → ε ≤ 1 / 32 →
      CollatzAnalytic.HasTwoLogMeasure (1 + ε) C_κ → 1 ≤ B₁ → B₁ ≤ B₂ → B₂ / B₁ ≤ 53 / 10 →
      ∃ C_exp : ℝ, 0 < C_exp ∧
        ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
          (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
          (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
          ((hoverBandSet S x_min B₁ B₂).card : ℝ) ≤
            ((hoverExitSet S x_min B₁ B₂).card : ℝ) * ((hoverBoxScale x_min B₂ + 128 : ℕ) : ℝ) +
            C_exp * (S : ℝ) ^ (985 / 1000 : ℝ)) ∧
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a), (∀ t : Fin m, c < x t) →
      ∀ {κ C_κ B : ℝ}, CollatzAnalytic.HasTwoLogMeasure κ C_κ → 1 ≤ B →
      let hm := hp.2.2.2.1; let V := cycleValleys hm a; let P := ∑ t : Fin m, a t
      ∀ v_min ∈ V, (∀ v ∈ V, x v_min ≤ x v) →
        let V_le_B := V.filter (fun v => (x v : ℝ) ≤ B * (x v_min : ℝ))
        B * (x v_min : ℝ) ≤ (c : ℝ) * C_κ * (B * (V_le_B.card : ℝ) + (P : ℝ)) * (P : ℝ) ^ κ) ∧
    (∀ {ε C_κ c₀ : ℝ}, 0 < ε → ε ≤ 1 / 32 →
      CollatzAnalytic.HasTwoLogMeasure (1 + ε) C_κ → 0 < c₀ → c₀ ≤ 1 →
      ∃ (c_osc c_hov : ℝ) (S₀ : ℕ), 0 < c_osc ∧ 0 < c_hov ∧ 2 ≤ S₀ ∧
        ∀ (S x_min : ℕ), S₀ ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
          (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
          (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
          c₀ * (S : ℝ) ≤ ((hoverBandSet S x_min (53 / 10) 35).card : ℝ) →
          let E₁ := hoverExitSet S x_min (53 / 10) (2809 / 100)
          let E₂ := hoverExitSet S x_min (2809 / 100) (148877 / 1000)
          c_osc * (S : ℝ) / Real.log (S : ℝ) ≤ (E₁.card : ℝ) + (E₂.card : ℝ) ∧
          (c_hov * (S : ℝ) ^ (17217 / 10000 : ℝ) ≤ 35 * (x_min : ℝ) ∨
            c_osc * (S : ℝ) / Real.log (S : ℝ) ≤ ((hoverExitSet S x_min (53 / 10) 35).card : ℝ))) ∧
    ((17217 / 10000 - 1 : ℝ) / (2 - 1 : ℝ) = 7217 / 10000 ∧
      (let P : ℝ := (10 : ℝ) ^ (12 : ℕ); let x_min : ℝ := P ^ (37 / 20 : ℝ)
       P ^ (-(101 / 100 : ℝ)) < (35 / 1000 : ℝ) * P / x_min ∧ P < (35 * x_min) ^ (539 / 928 : ℝ))) :=
  ⟨fun {_ _ _} hB1 hB12 hRatio hc0 hc0_le => elevated_hover_band_65_41_exponent_shaving_lock hB1 hB12 hRatio hc0 hc0_le,
   fun {_ _ _ _} hε0 hε_hi hmeas hB1 hB12 hRatio => elevated_subcritical_53_10_strip_residence_expulsion _ _ _ _ hε0 hε_hi hmeas hB1 hB12 hRatio,
   fun {_ _} x a hp hgt {_ _ _} hmeas hB => elevated_b_cancelling_valley_harmonic_steiner_bound x a hp hgt hmeas hB,
   fun {_ _ _} hε0 hε_hi hmeas hc0 hc0_le => by
     obtain ⟨c_osc, c_hov, S₀, ho, hh, hS, H⟩ := elevated_hover_two_band_forced_oscillation _ _ _ hε0 hε_hi hmeas hc0 hc0_le
     refine ⟨c_osc, c_hov, S₀, ho, hh, hS, fun S x_min h1 h2 h3 h4 h5 h6 => ?_⟩
     have hres := H S x_min h1 h2 h3 h4 h5 h6
     exact ⟨hres.1, hres.2.2.2⟩,
   de0127_narrowed_hover_window_and_raney_survivor_cert⟩

/-- **Principal Declaration `#380` (`Track 54B`: Proper-Arc `A ≤ P - 2 < P`, Parametric `{2, 3}`-Free Core Pinch, `F2(5)/F2(13)` Sharpness, & Plateau Core Injectivity):** -/
theorem campaign54_proper_arc_core_pinch_and_elevated_plateau_core_injectivity :
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a), (∀ t : Fin m, c < x t) →
      ∀ {h d u : Fin m → ℕ} {nextV : Fin m → Fin m},
      Set.BijOn nextV (cycleValleys hp.2.2.2.1 a : Set (Fin m)) (cycleValleys hp.2.2.2.1 a : Set (Fin m)) →
      (cycleValleys hp.2.2.2.1 a).Nonempty →
      (∑ v ∈ cycleValleys hp.2.2.2.1 a, (h v + d v) = ∑ t : Fin m, a t) →
      (∀ v ∈ cycleValleys hp.2.2.2.1 a, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
        x v + c = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + c = 3 ^ h v * u v) →
      ∀ {v₀ : Fin m}, v₀ ∈ cycleValleys hp.2.2.2.1 a →
      ∀ {ℓ : ℕ}, 1 ≤ ℓ → ℓ < (cycleValleys hp.2.2.2.1 a).card →
      let P := ∑ t : Fin m, a t; let y : ℕ → Fin m := fun t => nextV^[t] v₀
      let A := ∑ t ∈ Finset.range ℓ, h (y t) + ∑ t ∈ Finset.range ℓ, d (y t) + h (y ℓ) - h (y 0)
      1 ≤ A ∧ A + 2 ≤ P ∧ A ≤ P - 2 ∧ A < P) ∧
    (∀ {κ C_κ : ℝ}, 0 < κ → CollatzAnalytic.HasTwoLogMeasure κ C_κ →
      ∀ {c m ℓ M_lo : ℕ}, 1 ≤ c → ∀ (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a),
        (∀ t : Fin m, c < x t) → ∀ {h d u : Fin m → ℕ} {nextV : Fin m → Fin m},
        Set.BijOn nextV (cycleValleys hp.2.2.2.1 a : Set (Fin m)) (cycleValleys hp.2.2.2.1 a : Set (Fin m)) →
        (cycleValleys hp.2.2.2.1 a).Nonempty →
        (∑ v ∈ cycleValleys hp.2.2.2.1 a, (h v + d v) = ∑ t : Fin m, a t) →
        (∀ v ∈ cycleValleys hp.2.2.2.1 a, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
          x v + c = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + c = 3 ^ h v * u v) →
        ∀ {v₀ : Fin m}, v₀ ∈ cycleValleys hp.2.2.2.1 a →
        1 ≤ ℓ → ℓ < (cycleValleys hp.2.2.2.1 a).card → 2 * c * ℓ ≤ M_lo →
        (∀ t : ℕ, t < ℓ → M_lo ≤ x (nextV^[t + 1] v₀)) →
        threeFreeNat (u (nextV^[ℓ] v₀)) = threeFreeNat (u v₀) →
        let P := ∑ t : Fin m, a t
        (M_lo : ℝ) < (c : ℝ) * C_κ * (ℓ : ℝ) * ((P - 2 : ℕ) : ℝ) ^ κ ∧ (M_lo : ℝ) < (c : ℝ) * C_κ * (ℓ : ℝ) * (P : ℝ) ^ κ) ∧
    (∑ t : Fin 3, f2c5A t = 5 ∧ (1 + 1 + 2 - 1 = 5 - 2) ∧ ∑ t : Fin 15, f2c13A t = 24 ∧ (18 + 5 - 1 = 24 - 2)) ∧
    (∀ {ε C_κ : ℝ}, 0 < ε → CollatzAnalytic.HasTwoLogMeasure (1 + ε) C_κ →
      ∀ {c m L_V M_lo : ℕ}, 1 ≤ c → ∀ (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a),
        (∀ t : Fin m, c < x t) → ∀ {h d u : Fin m → ℕ} {nextV : Fin m → Fin m},
        Set.BijOn nextV (cycleValleys hp.2.2.2.1 a : Set (Fin m)) (cycleValleys hp.2.2.2.1 a : Set (Fin m)) →
        (cycleValleys hp.2.2.2.1 a).Nonempty →
        (∑ v ∈ cycleValleys hp.2.2.2.1 a, (h v + d v) = ∑ t : Fin m, a t) →
        (∀ v ∈ cycleValleys hp.2.2.2.1 a, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
          x v + c = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + c = 3 ^ h v * u v) →
        ∀ {v₀ : Fin m}, v₀ ∈ cycleValleys hp.2.2.2.1 a →
        1 ≤ L_V → L_V ≤ (cycleValleys hp.2.2.2.1 a).card → 2 * c * L_V ≤ M_lo →
        (∀ t : Fin m, M_lo ≤ x t) →
        (c : ℝ) * C_κ * (L_V : ℝ) * ((∑ t : Fin m, a t : ℕ) : ℝ) ^ (1 + ε) ≤ (M_lo : ℝ) →
        Function.Injective (fun i : Fin L_V => threeFreeNat (u (nextV^[i.1] v₀))) ∧
        ((Finset.range L_V).image (fun t => threeFreeNat (u (nextV^[t] v₀)))).card = L_V ∧
        L_V ≤ ((cycleValleys hp.2.2.2.1 a).image (fun v => threeFreeNat (u v))).card) :=
  ⟨fun {_ _} x a hp hgt {_ _ _ _} hbij hneV hsum_hd hcoup {_} hv₀ {_} hℓ1 hℓ_lt => by
     have hs := proper_valley_subarc_exponent_le_P_sub_two x a hp hgt hbij hneV hsum_hd hcoup hv₀ hℓ1 hℓ_lt
     exact ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩,
   fun {_ _} hκ hmeas {_ _ _ _} hc x a hp hgt {_ _ _ _} hbij hneV hsum_hd hcoup {_} hv₀ hℓ hℓ_lt hMlo hM_arc hW =>
     proper_subarc_parametric_core_pinch_le_P_sub_two hκ hmeas hc x a hp hgt hbij hneV hsum_hd hcoup hv₀ hℓ hℓ_lt hMlo hM_arc hW,
   ⟨f2_proper_arc_exponent_sharpness_cert.1.1, f2_proper_arc_exponent_sharpness_cert.1.2.2.2.2.2.2,
    f2_proper_arc_exponent_sharpness_cert.2.1, f2_proper_arc_exponent_sharpness_cert.2.2.2.2⟩,
   fun {_ _} hε hmeas {_ _ _ _} hc x a hp hgt {_ _ _ _} hbij hneV hsum_hd hcoup {_} hv₀ hLV1 hLV_le hMlo hM_all hM_dom =>
     ⟨elevated_plateau_sixFree_core_injectivity hε hmeas hc x a hp hgt hbij hneV hsum_hd hcoup hv₀ hLV1 hLV_le hMlo (fun t _ _ => hM_all _) hM_dom,
      sliding_window_sixFree_core_diversity_floor hε hmeas hc x a hp hgt hbij hneV hsum_hd hcoup hM_all hLV1 hLV_le hMlo hM_dom _ hv₀⟩⟩

/-- **Principal Declaration `#381` (`Track 54C`: Sub-Exponential High-Cloud Tail `< 1 / x_min`, Factor-of-`P` Shaving, Multi-Excursion CS Pinsker, & `DE-0128`):** -/
theorem campaign54_subexponential_cloud_factor_p_shaving_and_multi_excursion_pinsker :
    (∀ {m x_min P : ℕ} (x : Fin m → ℕ) (V : Finset (Fin m)), 1 ≤ x_min → 1 ≤ P →
      (V.filter (fun v => (P : ℝ) * (x_min : ℝ) < (x v : ℝ))).card < P →
      let V_hi := V.filter (fun v => (P : ℝ) * (x_min : ℝ) < (x v : ℝ))
      ∑ v ∈ V_hi, (1 : ℝ) / (x v : ℝ) ≤ (V_hi.card : ℝ) / ((P : ℝ) * (x_min : ℝ)) ∧
      ∑ v ∈ V_hi, (1 : ℝ) / (x v : ℝ) < (1 : ℝ) / (x_min : ℝ)) ∧
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a), (∀ t : Fin m, c < x t) →
      ∀ {ε C_κ : ℝ}, 0 < ε → CollatzAnalytic.HasTwoLogMeasure (1 + ε) C_κ →
      ∀ (v_min : Fin m), v_min ∈ cycleValleys hp.2.2.2.1 a →
      (∀ v ∈ cycleValleys hp.2.2.2.1 a, x v_min ≤ x v) → 2 ≤ ∑ t : Fin m, a t →
      let V := cycleValleys hp.2.2.2.1 a; let P := ∑ t : Fin m, a t
      let V_le_P := V.filter (fun v => (x v : ℝ) ≤ (P : ℝ) * (x v_min : ℝ))
      (x v_min : ℝ) ≤ (c : ℝ) * C_κ * ((V_le_P.card : ℝ) + 1) * (P : ℝ) ^ (1 + ε) ∧
      (∃ j < Nat.log 2 P + 1, (V_le_P.card : ℝ) / ((Nat.log 2 P + 1 : ℕ) : ℝ) ≤
        ((V_le_P.filter (fun v => 2 ^ j * x v_min ≤ x v ∧ x v < 2 ^ (j + 1) * x v_min)).card : ℝ)) ∧
      (∀ {E : ℕ}, 1 ≤ E → ∀ (L K : Fin E → ℕ), (∀ e, 1 ≤ L e) → (∑ e : Fin E, L e ≤ P) →
        (∀ e, K e ≤ L e) → ∀ {Δ : ℝ}, 0 ≤ Δ →
        (∀ e : Fin E, Δ ≤ (L e : ℝ) * (Real.log 2 / Real.log 3) - (K e : ℝ)) →
        ((2 / Real.log 2) * (E : ℝ) ^ 2 * Δ ^ 2) / (P : ℝ) ≤
          ∑ e : Fin E, ((L e : ℝ) * (binEntropy (Real.log 2 / Real.log 3) - binEntropy ((K e : ℝ) / (L e : ℝ))) +
            ((K e : ℝ) - (L e : ℝ) * (Real.log 2 / Real.log 3)) * binEntropyDeriv (Real.log 2 / Real.log 3)))) ∧
    (let p₀ := Real.log 2 / Real.log 3; let β : ℝ := 36 / 1000
     (1 : ℝ) < (1 + β) * binEntropy (max (1 / 2 : ℝ) (p₀ - p₀ * β / (1 + β)))) :=
  ⟨fun {_ _ _} x V hx hP hV => subexp_high_cloud_valley_harmonic_lt_inv_xmin x V hx hP hV,
   fun {_ _} x a hp hgt {_ _} hε hmeas v_min hv_min hv_min_le hP2 =>
     middle_corridor_subexponential_cloud_synthesis x a hp hgt hε hmeas v_min hv_min hv_min_le hP2,
   de0128_sharp_global_concavity_cutoff_cert⟩

/-- **Principal Declaration `#382` (`Track 54D`: Mod-`27` Martingale `1387 * v^(3)`, Sibling `(a, a+6, a+12)` Zero-Sum, Syracuse Renormalisation, `DE-0129`, & Residue-Aware Tao Cascade):** -/
theorem campaign54_mod27_martingale_sibling_renormalisation_and_tao_cascade :
    ((∀ r : ℕ, r % 3 ≠ 0 →
        (1598 / 1387 : ℝ) ≤ mod27EigVec r ∧ mod27EigVec r ≤ (46570 / 1387 : ℝ) ∧ |siblingRayG r| ≤ 15) ∧
      (∀ r ∈ coprimeClasses 3, ∑ c ∈ coprimeClasses 3, critOneTransferMat 3 r c * mod27EigVec c = mod27EigVec r)) ∧
    ((∀ r₀ ∈ coprimeClasses 2,
        (mod27EigVec r₀ + mod27EigVec (r₀ + 9) + mod27EigVec (r₀ + 18)) / 3 = modNineEigVec r₀) ∧
      ((∑ r₀ ∈ coprimeClasses 2, |modNineTopTritFluc r₀|) / (∑ r₀ ∈ coprimeClasses 2, modNineEigVec r₀) = (10 / 21 : ℝ)) ∧
      ((∑ r ∈ coprimeClasses 3, |siblingRayG r|) / (∑ r ∈ coprimeClasses 3, mod27EigVec r) = (622 / 1533 : ℝ)) ∧
      ((622 / 1533 : ℝ) < (10 / 21 : ℝ))) ∧
    (∀ {p a : ℕ}, p % 3 ≠ 0 → 1 ≤ a → (2 ^ a * p) % 3 = 1 →
      let n₀ := (2 ^ a * p - 1) / 3; let n₆ := (2 ^ (a + 6) * p - 1) / 3; let n₁₂ := (2 ^ (a + 12) * p - 1) / 3
      (n₀ % 3 ≠ 0 → n₆ % 9 = (n₀ + 3) % 9 ∧ n₁₂ % 9 = (n₀ + 6) % 9 ∧
        modNineTopTritFluc n₀ + modNineTopTritFluc n₆ + modNineTopTritFluc n₁₂ = 0)) ∧
    ((modNineTopTritFluc 7 / 7 = (-5 / 7 : ℝ) ∧ (-5 / 7 : ℝ) < (-1 / 11 : ℝ)) ∧
      (modNineEigVec 11 / 11 + modThreeFibreAvg 7 / (7 * (3 * 7 + 1)) + modNineTopTritFluc 7 / 7 = (11 / 14 : ℝ) ∧
        (0 : ℝ) < 11 / 14) ∧
      ((3 / 2 : ℝ) < mod27EigVec 26 / modNineEigVec 8)) ∧
    (∀ {w X : ℕ}, 5 ≤ w → w % 2 = 1 → w % 3 ≠ 0 → (∀ k : ℕ, 1 ≤ k → iterShortcut k w ≠ w) → w ≤ X →
      ∃ (curv tail : ℕ → ℝ),
        modNineEigVec w / (w : ℝ) + ∑ m ∈ oddInSet w X, oddTopTritFluc m =
          mod27EigVec w / (w : ℝ) + ∑ p ∈ (oddAllSet w X).erase w, siblingRayG p / (p : ℝ) +
          ∑ p ∈ oddAllSet w X, (curv p - tail p) ∧
        (∀ p ∈ oddAllSet w X, 5 ≤ p ∧ |curv p| ≤ 10 / (p : ℝ) ^ 2 ∧ |tail p| ≤ 30 / (X : ℝ)) ∧
        (1598 / (1387 * (w : ℝ)) ≤ mod27EigVec w / (w : ℝ))) ∧
    (TaoAlmostAllArbitrarilySmall → PostRecordMod27SiblingRenormalisedBudget →
      ∀ {x₀ : ℕ}, 1 ≤ x₀ → UnboundedOrbit x₀ →
      ∃ (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (C C₉ : ℝ), 0 < C ∧ 0 < C₉ ∧
        HasTwoLogMeasure 9 C₉ ∧
        (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) ∧
        Tendsto (fun N : ℕ => syrArchimedeanRemainder u hu N / (u N : ℝ)) atTop (nhds 0) ∧
        Tendsto u atTop atTop ∧ Tendsto (syrValleyHarmonicTail u hu) atTop (nhds 0) ∧
        ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ (∀ M : ℕ, N < M → u N + 2 ≤ u M) ∧
          0 < syrValleyHarmonicTail u hu N ∧
          (∀ k : ℕ, 1 ≤ k →
            let ΔS := ∑ j ∈ Finset.range k, syrExp u hu (N + j)
            ((ΔS : ℝ) ^ 9 * (C₉ * syrValleyHarmonicTail u hu N) ≤ 1 → 2 ^ ΔS < 3 ^ k) ∧
            (3 ^ k < 2 ^ ΔS → 1 < C₉ * syrValleyHarmonicTail u hu N * (ΔS : ℝ) ^ 9)) ∧
          (∀ t₁ t₂ : ℕ, N ≤ t₁ → N ≤ t₂ → t₁ ≠ t₂ → ∀ n : ℕ,
            ¬ (ReachesSeed (orbitLiveSideRoot u (t₁ + 1)) n ∧ ReachesSeed (orbitLiveSideRoot u (t₂ + 1)) n))) :=
  ⟨⟨fun r hr => ⟨(mod27_eigvec_stationary_and_bounds.1 r hr).1,
      (mod27_eigvec_stationary_and_bounds.1 r hr).2.1, (mod27_eigvec_stationary_and_bounds.1 r hr).2.2.2⟩,
    mod27_eigvec_stationary_and_bounds.2⟩,
   mod27_three_adic_martingale_and_l1_decay,
   fun {_ _} hp3 ha hmod => (syracuse_sibling_triple_mod9_zero_sum hp3 ha hmod).2.2.2,
   de0129_residue_blind_refutation_and_residue_aware_positivity_cert,
   fun {_ _} hw5 hwo hwc hnp hX => syracuse_sibling_ray_finite_horizon_renormalisation hw5 hwo hwc hnp hX,
   fun htao hmod27 {_} hx0 hunb => by
     obtain ⟨u, hu, C, C₉, hC, hC9, hm, hb, _, _, _, hrem, _, htop, hval, hhor⟩ :=
       tao_2019_plus_mod27_sibling_budget_drives_wu_baker_cascade htao hmod27 hx0 hunb
     refine ⟨u, hu, C, C₉, hC, hC9, hm, hb, hrem, htop, hval, fun N₀ => ?_⟩
     obtain ⟨N, hN, hrec, hpos, hwu, _, hdisj⟩ := hhor N₀
     exact ⟨N, hN, hrec, hpos, hwu, hdisj⟩⟩

end CollatzAnalytic.Campaign54ElevatedHoverShavingProperArcPinchAndMod27Renorm
/- APAF Bioinformatics | Campaign54ElevatedHoverShavingProperArcPinchAndMod27Renorm.lean | Approved | 2026-12-14 -/
