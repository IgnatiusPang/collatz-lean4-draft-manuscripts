/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.GrowingPolySpreadWeightLockAndLowValleyCollapseCore
import CollatzAnalytic.ValleyTwoAdicSubgroupLockAndLowTubeExcursionCore
import CollatzAnalytic.ModNineKirchhoffHarmonicFluxAndZeroDriftCore
import CollatzAnalytic.PostRecordTopTritEquidistributionTaoClosureCore

/-!
# Campaign 53 Facade: Tier 3A `P / log P` Valleys & `2`-Adic / Low-Tube Lock (`Tracks 53A-I/II`), Mod-`9` Zero-Drift Kirchhoff (`Track 53B`), & Dyadic Top-Trit Tao Cascade (`Track 53C`)

Exports the four machine-checked principal Campaign 53 declarations `#375..#378`
for end-to-end Lean 4 kernel auditing in `KernelVerification/Part2.lean`.
-/

namespace CollatzAnalytic.Campaign53TransformC1ZeroDriftKirchhoffAndGrowingSpread

open scoped BigOperators Classical
open Real Filter
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
open CollatzAnalytic.SharpEntropyValleyAndCarryModes
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.TwoBucketPairCarryForcing
open CollatzAnalytic.DualArcTallExcursionPinskerCollapseCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.ValleyOnlyHarmonicEquivalenceAndInfiniteProductCore
open CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.UnconditionalTailRecordAndTrapFreeCesaroCascadeCore
open CollatzAnalytic.RisingRunPeakAndUnconditionalPolyValleyMultiplicityBase
open CollatzAnalytic.GrowingPolySpreadWeightLockAndLowValleyCollapseCore
open CollatzAnalytic.ValleyTwoAdicSubgroupLockAndLowTubeExcursionCore
open CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase
open CollatzAnalytic.ModNineKirchhoffHarmonicFluxAndZeroDriftCore
open CollatzAnalytic.DyadicKirchhoffShellTelescopingAndAlphaOneBase
open CollatzAnalytic.PostRecordTopTritEquidistributionTaoClosureCore

/-- **Principal Declaration `#375` (`Track 53A-I`: Rising-Run Peak Identity, Unconditional `P / log P` Valleys, & `β = 1/32` Growing-Spread Weight Lock):** -/
theorem campaign53_rising_run_peak_unconditional_poly_valleys_and_growing_spread :
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a),
      (∀ t : Fin m, c < x t) →
      let hm := hp.2.2.2.1; let V := cycleValleys hm a; let P := ∑ t : Fin m, a t
      ∃ h d u : Fin m → ℕ, ∃ peakIdx nextV : Fin m → Fin m,
        Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧ (∑ v ∈ V, h v = m) ∧ (∑ v ∈ V, (h v + d v) = P) ∧
        (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
          peakIdx v = ⟨(v.1 + (h v - 1)) % m, Nat.mod_lt _ hm⟩ ∧
          x v + c = 2 ^ h v * u v ∧ x (peakIdx v) + c = 2 * 3 ^ (h v - 1) * u v ∧
          2 ^ d v * x (nextV v) + c = 3 ^ h v * u v)) ∧
    (let x : Fin 3 → ℕ := ![19, 31, 49]; let a : Fin 3 → ℕ := ![1, 1, 3]
      let V := cycleValleys (by decide : 1 ≤ 3) a
      IsPrimitiveAffineSyracuseCycle 5 3 x a ∧ (∀ t : Fin 3, 5 < x t) ∧
      V = {⟨0, by decide⟩} ∧ x ⟨(0 + (3 - 1)) % 3, by decide⟩ + 5 = 2 * 3 ^ (3 - 1) * 3 ∧ 3 ≤ V.card * 4) ∧
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a) (_hgt : ∀ t : Fin m, c < x t)
      {x_max : ℕ} (_hmax : ∀ t : Fin m, x t ≤ x_max),
      let hm := hp.2.2.2.1; let V := cycleValleys hm a
      (m : ℝ) ≤ (V.card : ℝ) * (Real.log (((x_max : ℝ) + (c : ℝ)) / 2) / Real.log 3 + 1)) ∧
    (∀ (D : ℕ) (C_sp : ℝ), 1 ≤ C_sp → ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a), (∀ t : Fin m, 1 < x t) →
        let hm := hp.2.2.2.1; let V := cycleValleys hm a; let P := ∑ t : Fin m, a t
        ∀ v_min : Fin m, (∀ t : Fin m, x v_min ≤ x t) → ∀ x_max : ℕ, (∀ t : Fin m, x t ≤ x_max) →
          (x_max : ℝ) ≤ C_sp * (P : ℝ) ^ D * (x v_min : ℝ) → c₀ * ((P : ℝ) / Real.log (P : ℝ)) ≤ (V.card : ℝ)) ∧
    (let p₀ := Real.log 2 / Real.log 3;
      (306 / 485 : ℝ) < p₀ ∧ p₀ < (53 / 84 : ℝ) ∧ |binEntropyDeriv p₀| < (24 / 31 : ℝ) ∧
      p₀ * |binEntropyDeriv p₀| < (106 / 217 : ℝ) ∧ binEntropy p₀ < (19 / 20 : ℝ) ∧
      (1 / 32 : ℝ) < (1 - binEntropy p₀) / (binEntropy p₀ + p₀ * |binEntropyDeriv p₀|) ∧
      (1 + (1 / 32 : ℝ)) * binEntropy p₀ + (1 / 32 : ℝ) * p₀ * |binEntropyDeriv p₀| < (995 / 1000 : ℝ) ∧
      (10053 / 10000 : ℝ) < (1 - (1 / 32 : ℝ) * p₀ * |binEntropyDeriv p₀|) / binEntropy p₀ - (1 / 32 : ℝ)) ∧
    (∀ {C_sp β : ℝ}, 2 ≤ C_sp → 0 ≤ β → ∀ {S k x₀ x_low : ℕ}, 1 ≤ S → 3 ≤ x_low → k ≤ 3 * x_low →
      (∀ j ≤ k, x_low ≤ iterShortcut j x₀ ∧ (iterShortcut j x₀ : ℝ) ≤ C_sp * (S : ℝ) ^ β * (x_low : ℝ)) →
      let A := shortcutOnes (parityVec k x₀); let p₀ := Real.log 2 / Real.log 3
      |(A : ℝ) - p₀ * (k : ℝ)| ≤ β * p₀ * (Real.log (S : ℝ) / Real.log 2) + Real.log C_sp / Real.log 3 + 1) ∧
    (∀ {C_sp β α : ℝ}, 2 ≤ C_sp → 0 ≤ β → 0 < α →
      α < (1 - β * (Real.log 2 / Real.log 3) * |binEntropyDeriv (Real.log 2 / Real.log 3)|) /
        binEntropy (Real.log 2 / Real.log 3) - β →
      ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (S x₀ x_low x_max : ℕ), 1 ≤ S → 3 ≤ x_low → iterShortcut S x₀ = x₀ →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
        (∀ t < S, x_low ≤ iterShortcut t x₀ ∧ iterShortcut t x₀ ≤ x_max) →
        (x_max : ℝ) ≤ C_sp * (S : ℝ) ^ β * (x_low : ℝ) → c₁ * (S : ℝ) ^ α ≤ (x_low : ℝ)) ∧
    (∀ {C_sp β α ε C_κ : ℝ}, 2 ≤ C_sp → 0 ≤ β → 0 < ε → 1 + ε < α →
      α < (1 - β * (Real.log 2 / Real.log 3) * |binEntropyDeriv (Real.log 2 / Real.log 3)|) /
        binEntropy (Real.log 2 / Real.log 3) - β →
      HasTwoLogMeasure (1 + ε) C_κ →
      ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ P₀ : ℕ, 1 ≤ P₀ ∧
        ∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a) (_hgt : ∀ t : Fin m, 1 < x t),
          let hm := hp.2.2.2.1; let V := cycleValleys hm a; let P := ∑ t : Fin m, a t
          ∀ v_min : Fin m, (∀ t : Fin m, x v_min ≤ x t) →
            (∀ t : Fin m, (x t : ℝ) ≤ C_sp * (P : ℝ) ^ β * (x v_min : ℝ)) → P₀ ≤ P →
            c₂ * (P : ℝ) ^ (α - 1 - ε) ≤ (V.card : ℝ)) :=
  ⟨fun {_ _} x a hp hgt => rising_run_valley_peak_identity x a hp hgt,
   f2_c5_rising_run_peak_witness,
   fun {_ _} x a hp hgt {_} hmax => scale_matched_cycle_length_le_valleys_mul_log3_peak x a hp hgt hmax,
   fun D C_sp hCsp => unconditional_poly_spread_valley_multiplicity_p_div_log_p D C_sp hCsp,
   growing_poly_spread_beta_32_tangent_corridor_cert,
   fun {_ _} hCsp hβ {_ _ _ _} hS hx hk hbd => growing_spread_subword_weight_lock hCsp hβ hS hx hk hbd,
   fun {_ _ _} hCsp hβ hα hα_lt => all_slice_growing_poly_spread_superlinear_weight_lock hCsp hβ hα hα_lt,
   fun {_ _ _ _ _} hCsp hβ hε0 hε_lt hα_lt hmeas => kappa_one_plus_eps_growing_spread_forces_power_valleys hCsp hβ hε0 hε_lt hα_lt hmeas⟩

/-- **Principal Declaration `#376` (`Track 53A-II`: `2`-Adic `<3>`-Subgroup Valley Lock, Identical-`(h, d)` Difference Cancellation, & Shortcut `[1, 5.30]` Expulsion):** -/
theorem campaign53_valley_two_adic_subgroup_lock_homogeneous_diff_and_low_tube_excursion :
    (∀ {h d u x_next : ℕ}, 1 ≤ d → u % 2 = 1 → 2 ^ d * x_next + 1 = 3 ^ h * u →
      2 ^ d ∣ 3 ^ h * u - 1 ∧ (3 ^ h * u) % 2 ^ d = 1 % 2 ^ d ∧
      (3 ≤ d → (u % 8 = 1 ∨ u % 8 = 3) ∧ (Even h ↔ u % 8 = 1))) ∧
    (1393 + 13 = 2 ^ 1 * 703 ∧ 2 ^ 4 * 131 + 13 = 3 ^ 1 * 703 ∧ 703 % 8 = 7 ∧
      (3 ^ 1 * 703 - 1) % 2 ^ 4 = 12 ∧ ¬ (2 ^ 4 ∣ 3 ^ 1 * 703 - 1)) ∧
    (∀ {h d x₁ x₂ u₁ u₂ x_next₁ x_next₂ : ℕ}, 1 ≤ d → 1 ≤ u₁ → 1 ≤ u₂ →
      x₁ + 1 = 2 ^ h * u₁ → x₂ + 1 = 2 ^ h * u₂ →
      2 ^ d * x_next₁ + 1 = 3 ^ h * u₁ → 2 ^ d * x_next₂ + 1 = 3 ^ h * u₂ →
      x_next₁ < 3 ^ h → x_next₂ < 3 ^ h →
      u₁ < 2 ^ d ∧ u₂ < 2 ^ d ∧ u₁ = u₂ ∧ x₁ = x₂ ∧ x_next₁ = x_next₂) ∧
    (∀ {h d x_next : ℕ}, 3 ≤ d → 2 ^ d * x_next + 1 = 3 ^ h * 1 → 2 ^ (d - 2) ∣ h) ∧
    (∀ {c h d x₁ x₂ u₁ u₂ x_next₁ x_next₂ : ℕ},
      x₁ + c = 2 ^ h * u₁ → x₂ + c = 2 ^ h * u₂ →
      2 ^ d * x_next₁ + c = 3 ^ h * u₁ → 2 ^ d * x_next₂ + c = 3 ^ h * u₂ →
      (2 : ℤ) ^ (h + d) * ((x_next₂ : ℤ) - (x_next₁ : ℤ)) = (3 : ℤ) ^ h * ((x₂ : ℤ) - (x₁ : ℤ)) ∧
      (2 : ℤ) ^ (h + d) ∣ ((x₂ : ℤ) - (x₁ : ℤ)) ∧ (3 : ℤ) ^ h ∣ ((x_next₂ : ℤ) - (x_next₁ : ℤ))) ∧
    (((2 : ℤ) ^ (2 + 1) * ((175 : ℤ) - 13) = (3 : ℤ) ^ 2 * ((1231 : ℤ) - 1087) ∧ (2 : ℤ) ^ (2 + 1) ∣ ((1231 : ℤ) - 1087)) ∧
      (∀ S_blk L_dx : ℝ, 0 < S_blk → 0 < L_dx → (S_blk + L_dx) / (2 * L_dx + S_blk) < 1)) ∧
    (∀ (ε C_κ : ℝ), 0 < ε → ε ≤ 1 / 32 → HasTwoLogMeasure (1 + ε) C_κ →
      ∃ C_exp : ℝ, 0 < C_exp ∧
        ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
          (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) → (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
          let k₀ := Nat.log 2 (11 * x_min) + 2
          let I_low := (Finset.range S).filter (fun t => 10 * iterShortcut t x_min ≤ 53 * x_min)
          let E_exit := (Finset.range S).filter (fun t =>
            10 * iterShortcut t x_min ≤ 53 * x_min ∧ 53 * x_min < 10 * iterShortcut ((t + 1) % S) x_min)
          (I_low.card : ℝ) ≤ (E_exit.card : ℝ) * ((k₀ + 128 : ℕ) : ℝ) + C_exp * (S : ℝ) ^ (9694 / 10000 + ε)) ∧
    ((53 / 10 : ℝ) < (8 / 3 : ℝ) ^ 2) :=
  ⟨fun hd hu_odd heq => c1_valley_two_adic_subgroup_lock_and_mod8_extinction hd hu_odd heq,
   f2_c13_valley_1393_mod8_separation,
   fun hd hu1 hu2 hx1 hx2 hn1 hn2 hlt1 hlt2 => c1_valley_hd_state_uniqueness hd hu1 hu2 hx1 hx2 hn1 hn2 hlt1 hlt2,
   fun hd heq => c1_mersenne_valley_two_adic_lte_div hd heq,
   fun hx1 hx2 hn1 hn2 => identical_hd_valley_difference_divisibility hx1 hx2 hn1 hn2,
   f2_c13_identical_hd_and_de0125_abc_deficit,
   fun ε C_κ hε0 hε_hi hmeas => shortcut_low_tube_residence_excursion_expulsion ε C_κ hε0 hε_hi hmeas,
   de0126_two_step_d2_cascade_escape⟩

/-- **Principal Declaration `#377` (`Track 53B`: Transform C1 Column-Stochastic `(ℤ / 3^k ℤ)^×` Operator & Mod-`9` Zero-Drift Kirchhoff Harmonic Flux):** -/
theorem campaign53_transform_c1_column_stochastic_and_mod9_zero_drift_kirchhoff :
    (∀ (k : ℕ), 2 ≤ k → ∀ (c : ℕ), c ∈ coprimeClasses k → ∑ r ∈ coprimeClasses k, critOneTransferMat k r c = 1) ∧
    (∀ r : ℕ, (r % 3 ≠ 0 → 2 ≤ modNineEigVec r ∧ modNineEigVec r ≤ 22) ∧ (0 ≤ modThreeFibreAvg r)) ∧
    (modNineTopTritFluc 1 + modNineTopTritFluc 4 + modNineTopTritFluc 7 = 0 ∧
      modNineTopTritFluc 2 + modNineTopTritFluc 5 + modNineTopTritFluc 8 = 0) ∧
    (∀ r ∈ coprimeClasses 2, ∑ c ∈ coprimeClasses 2, critOneTransferMat 2 r c * modNineEigVec c = modNineEigVec r) ∧
    (∀ {m : ℕ}, m % 3 ≠ 0 →
      ((m % 9 ≠ 2 ∧ m % 9 ≠ 8) → (1 / 2 : ℝ) * modNineEigVec (2 * m) = modNineEigVec m) ∧
      (m % 9 = 2 → (1 / 2 : ℝ) * modNineEigVec (2 * m) + (3 / 2 : ℝ) * modThreeFibreAvg 1 = modNineEigVec m) ∧
      (m % 9 = 8 → (1 / 2 : ℝ) * modNineEigVec (2 * m) + (3 / 2 : ℝ) * modThreeFibreAvg 2 = modNineEigVec m)) ∧
    (|modNineTopTritFluc 5| / modNineEigVec 5 = (5 / 2 : ℝ) ∧ (165 / 100 : ℝ) < |modNineTopTritFluc 5| / modNineEigVec 5) ∧
    (∀ {x₀ X : ℕ}, 3 ≤ x₀ → x₀ % 2 = 1 → x₀ % 3 ≠ 0 → (∀ k : ℕ, 1 ≤ k → iterShortcut k x₀ ≠ x₀) → x₀ ≤ X →
      (1 / 2 : ℝ) * ∑ m ∈ evenShellSet x₀ X, (1 : ℝ) / (m : ℝ) - ∑ n ∈ oddExitSet x₀ X, (1 : ℝ) / (n : ℝ) =
        (1 : ℝ) / (x₀ : ℝ) + ∑ m ∈ modNineTwoEightSet x₀ X, (3 : ℝ) / (2 * (m : ℝ) * (2 * (m : ℝ) - 1)) +
          (1 / 2 : ℝ) * (3 * ∑ m ∈ modNineTwoEightSet x₀ X, (1 : ℝ) / (m : ℝ) - ∑ m ∈ reachCop3Set x₀ X, (1 : ℝ) / (m : ℝ))) ∧
    (∀ {x₀ X : ℕ}, 3 ≤ x₀ → x₀ % 2 = 1 → x₀ % 3 ≠ 0 → (∀ k : ℕ, 1 ≤ k → iterShortcut k x₀ ≠ x₀) → x₀ ≤ X →
      (1 / 2 : ℝ) * ∑ m ∈ evenShellSet x₀ X, modNineEigVec (2 * m) / (m : ℝ) =
        modNineEigVec x₀ / (x₀ : ℝ) + ∑ n ∈ oddExitSet x₀ X, modNineEigVec n / (n : ℝ) +
          ∑ n ∈ oddInSet x₀ X, modThreeFibreAvg n / ((n : ℝ) * (3 * (n : ℝ) + 1)) +
          ∑ n ∈ oddInSet x₀ X, modNineTopTritFluc n / (n : ℝ)) :=
  ⟨fun k hk c hc => critOneTransferMat_col_stochastic k hk c hc,
   fun r => modNineEigVec_bounds r,
   modNineTopTritFluc_fibre_zero_sum,
   fun r hr => modNineEigVec_right_eigenvector_k2 r hr,
   fun hm3 => modNineEigVec_doubling_piecewise hm3,
   de0124_mod9_linf_relative_oscillation_spike,
   fun hx0_ge3 hx0_odd hx0_cop3 hnp hx0_X => uniform_mod9_kirchhoff_harmonic_flux_identity hx0_ge3 hx0_odd hx0_cop3 hnp hx0_X,
   fun hx0_ge3 hx0_odd hx0_cop3 hnp hx0_X => zero_drift_eigvec_mod9_kirchhoff_harmonic_flux_identity hx0_ge3 hx0_odd hx0_cop3 hnp hx0_X⟩

/-- **Principal Declaration `#378` (`Track 53C`: Dyadic Kirchhoff Shell Telescoping, `PostRecordOddTopTritZeroDriftBudget`, & Full Tao Cascade):** -/
theorem campaign53_dyadic_kirchhoff_telescoping_and_top_trit_tao_cascade :
    (∀ {x₀ : ℕ}, 3 ≤ x₀ → x₀ % 2 = 1 → x₀ % 3 ≠ 0 → (∀ k : ℕ, 1 ≤ k → iterShortcut k x₀ ≠ x₀) → ∀ J : ℕ,
      (J : ℝ) * (modNineEigVec x₀ / (x₀ : ℝ)) + ∑ j ∈ Finset.range J, ∑ n ∈ oddInSet x₀ (2 ^ j * x₀), oddTopTritFluc n ≤
        11 * logHarmonicSum (ReachesSeed x₀) (2 ^ J * x₀)) ∧
    (∀ {x₀ X : ℕ}, 3 ≤ x₀ → x₀ % 2 = 1 → x₀ % 3 ≠ 0 → (∀ k : ℕ, 1 ≤ k → iterShortcut k x₀ ≠ x₀) → 2 * x₀ ≤ X →
      (let J := Nat.log 2 (X / x₀); -((J : ℝ) / (x₀ : ℝ)) ≤ ∑ j ∈ Finset.range J, ∑ n ∈ oddInSet x₀ (2 ^ j * x₀), oddTopTritFluc n) →
      (1 / (11 * Real.log 2)) * ((1 : ℝ) / (x₀ : ℝ)) * (Real.log ((X : ℝ) / (x₀ : ℝ)) - Real.log 2) ≤
        logHarmonicSum (ReachesSeed x₀) X) ∧
    (∀ {u : ℕ → ℕ} (_hu : IsNonperiodicSyracuseOrbit u) (N_rec : ℕ),
      (∀ m : ℕ, N_rec < m → u N_rec + 2 ≤ u m) → ∀ {t : ℕ}, N_rec + 1 ≤ t →
      let w := orbitLiveSideRoot u t
      3 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧ (∀ k : ℕ, 1 ≤ k → iterShortcut k w ≠ w)) ∧
    (PostRecordOddTopTritZeroDriftBudget → PostRecordTrapFreeCesaroValleyLogDensity) ∧
    (TaoAlmostAllArbitrarilySmall → PostRecordOddTopTritZeroDriftBudget → ∀ {x₀ : ℕ}, 1 ≤ x₀ → UnboundedOrbit x₀ →
      ∃ (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (C C₉ : ℝ), 0 < C ∧ 0 < C₉ ∧
        HasTwoLogMeasure 9 C₉ ∧
        (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) ∧
        (∀ N : ℕ, (2 : ℝ) ^ (∑ i ∈ Finset.range N, syrExp u hu i) *
            ((u N : ℝ) + syrArchimedeanRemainder u hu N) = (3 : ℝ) ^ N * syrArchimedeanLimit u hu) ∧
        (∀ N : ℕ, 1 < syrArchimedeanRemainder u hu N) ∧
        (∀ N : ℕ, 1 + syrArchimedeanRemainder u hu N / (u N : ℝ) ≤ Real.exp (syrHarmonicTail u N / 3)) ∧
        Tendsto (fun N : ℕ => syrArchimedeanRemainder u hu N / (u N : ℝ)) atTop (nhds 0) ∧
        (∀ N m : ℕ, (3 / 5 : ℝ) ^ m * syrHarmonicTail u N ≤ syrHarmonicTail u (N + m)) ∧
        Tendsto u atTop atTop ∧ Tendsto (syrValleyHarmonicTail u hu) atTop (nhds 0) ∧
        ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ (∀ M : ℕ, N < M → u N + 2 ≤ u M) ∧ 0 < syrValleyHarmonicTail u hu N ∧
          (∀ k : ℕ, 1 ≤ k → let ΔS := ∑ j ∈ Finset.range k, syrExp u hu (N + j)
            ((ΔS : ℝ) ^ 9 * (C₉ * syrValleyHarmonicTail u hu N) ≤ 1 → 2 ^ ΔS < 3 ^ k) ∧
            (3 ^ k < 2 ^ ΔS → 1 < C₉ * syrValleyHarmonicTail u hu N * (ΔS : ℝ) ^ 9)) ∧
          (∀ t : ℕ, N ≤ t → let w_t := orbitLiveSideRoot u (t + 1)
            syrStepNat w_t = u (t + 1) ∧ u N + 2 ≤ syrStepNat w_t ∧
            (∀ k : ℕ, 1 ≤ k → w_t ≠ fourPowLiveRoot k) ∧
            (∀ F : Set ℕ, (∀ x ∈ F, syrStepNat x ∈ F) → (∀ x ∈ F, x ≤ u N + 1) → w_t ∉ F)) ∧
          (∀ t₁ t₂ : ℕ, N ≤ t₁ → N ≤ t₂ → t₁ ≠ t₂ → ∀ n : ℕ,
            ¬ (ReachesSeed (orbitLiveSideRoot u (t₁ + 1)) n ∧ ReachesSeed (orbitLiveSideRoot u (t₂ + 1)) n))) :=
  ⟨fun {_x₀} hx0_ge3 hx0_odd hx0_cop3 hnp J => dyadic_kirchhoff_shell_telescoping_bound hx0_ge3 hx0_odd hx0_cop3 hnp J,
   fun {_x₀ _X} hx0_ge3 hx0_odd hx0_cop3 hnp hX hfluc => dyadic_kirchhoff_alpha_one_linear_divergence hx0_ge3 hx0_odd hx0_cop3 hnp hX hfluc,
   fun {_u} hu N_rec hrec {_t} ht => post_record_sideRoot_kirchhoff_eligible hu N_rec hrec ht,
   fun hdrift => post_record_top_trit_zero_drift_implies_trap_free_cesaro hdrift,
   fun htao hdrift {_x₀} hx0 hunb => tao_2019_plus_top_trit_zero_drift_drives_wu_baker_cascade htao hdrift hx0 hunb⟩

end CollatzAnalytic.Campaign53TransformC1ZeroDriftKirchhoffAndGrowingSpread

-- APAF Bioinformatics | Campaign53TransformC1ZeroDriftKirchhoffAndGrowingSpread.lean | Approved | 2026-12-14
