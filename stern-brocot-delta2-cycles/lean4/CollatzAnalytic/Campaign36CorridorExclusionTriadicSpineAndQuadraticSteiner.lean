/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AsymmetricCorridorDisjointnessAndBurnInCore
import CollatzAnalytic.TriadicSyracuseSpineAndMultigenTreeCore
import CollatzAnalytic.ExcursionSplitAndQuadraticSteinerCore

/-!
# Campaign 36 Facade: Post-Burn-In Asymmetric Two-Corridor Exclusion, Triadic `(1 : 2)` Syracuse Spine, & Quadratic Steiner-`κ = 9` Bounds

Exports the three kernel-audited Campaign 36 principal declarations (`324..326`):

1. **`campaign36_post_burnin_asymmetric_corridor_exclusion_and_bridge1_repair` (`Track 36A` / `DE-0104` repair):**
   Unifies the post-burn-in `q₀ ≠ 0` & `2^(L - 3r) ≤ 2 * 3^(a+1) * |s₀|` lock, the
   zero-symmetry `a₁ + v₃(|s₁|) + 5 ≤ a₂` same-slice corridor gap, the cross-slice
   `2^(L - 3*r₂)` divisibility dichotomy across `r₁ ≤ r₂`, and the `DE-0104`-safe
   `PostBurnInSubLogCorridorPinch` closure (`cellTV = O(L⁻¹)`, `w1Dist = O(L⁻¹)`,
   Post-Meander `K^(-3/2 - η) · 2^(H₂(log₃ 2) K)`).
2. **`campaign36_triadic_syracuse_spine_bijection_and_multigen_live_trees` (`Track 36B` / `H-B1`):**
   Unifies the mod-`9` `(1 Dead : 2 Live)` triadic `{0, 1, 2}` bijection on every
   consecutive triple `syracuseSpineBranch u (3 * m + r)` (`3 ∤ u`) and the `2^G`
   generation-`G` pairwise-disjoint odd coprime-to-`3` non-periodic subtree decomposition
   of `ReachesSeed u`.
3. **`campaign36_excursion_split_quadratic_steiner_and_kappa9_joint_bound` (`Track 36C` / `H-C1*`):**
   Unifies pointwise quadratic Taylor bounds on `log (1 + u)`, excursion-split `(x_min, x_max)`
   Steiner brackets, quadratic-deficit upper/lower cycle drift bounds, and the joint `(x_min, x_max)`
   `TwoLogWuPadeKappa9` ceiling `3 * x_min * x_max ≤ C₉ * c * ((m - 1) * x_max + x_min) * P^9`.
-/

namespace CollatzAnalytic.Campaign36CorridorExclusionTriadicSpineAndQuadraticSteiner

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
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.DeterministicCrossingCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.EffectiveCorridorBridge1ClosureCore
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore
open CollatzAnalytic.AsymmetricCorridorDisjointnessAndBurnInCore
open CollatzAnalytic.TriadicSyracuseSpineAndMultigenTreeCore
open CollatzAnalytic.ExcursionSplitAndQuadraticSteinerCore

/-- **Campaign 36 Principal Declaration 1 (`Track 36A` / `DE-0104` Repair):**
Post-burn-in `q₀ ≠ 0` lock, asymmetric same-slice `a₁ + v₃(|s₁|) + 5 ≤ a₂` gap, cross-slice
`2^M₂` divisibility dichotomy, and `PostBurnInSubLogCorridorPinch` Bridge 1 closure. -/
theorem campaign36_post_burnin_asymmetric_corridor_exclusion_and_bridge1_repair :
    (∀ {L r a : ℕ} (_hrL : 3 * r ≤ L) (ξ : ZMod (2 ^ L)),
      ξ ≠ 0 → circDist L ξ ≤ 2 ^ (3 * r + 8) → 2 * circDist L ξ ≤ 2 ^ (L - 3 * r) →
      IsThreeStepCushioned r a →
      let s₀ := srem (L - 3 * r) (proj3Residue L ξ r a)
      s₀ ≠ 0 ∧
      (∃ q₀ : ℤ, (3 : ℤ) ^ (a + 1) * s₀ - (2 : ℤ) ^ (L - 3 * r) * q₀ = srem L ξ) ∧
      (∀ q₀ : ℤ, (3 : ℤ) ^ (a + 1) * s₀ - (2 : ℤ) ^ (L - 3 * r) * q₀ = srem L ξ →
        q₀ ≠ 0 ∧ 2 ^ (L - 3 * r) ≤ 2 * 3 ^ (a + 1) * s₀.natAbs)) ∧
    (∀ {L r a₁ a₂ : ℕ}, a₁ ≤ a₂ → ∀ (ξ : ZMod (2 ^ L)),
      160 * |srem (L - 3 * r) (proj3Residue L ξ r a₁)| ≤ (2 : ℤ) ^ (L - 3 * r) →
      160 * |srem (L - 3 * r) (proj3Residue L ξ r a₂)| ≤ (2 : ℤ) ^ (L - 3 * r) →
      srem (L - 3 * r) (proj3Residue L ξ r a₁) ≠
        (3 : ℤ) ^ (a₂ - a₁) * srem (L - 3 * r) (proj3Residue L ξ r a₂) →
      (∀ n : ℕ, (3 : ℤ) ^ n ∣ srem (L - 3 * r) (proj3Residue L ξ r a₁) → a₁ + n + 5 ≤ a₂) ∧
        a₁ + padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a₁)).natAbs + 5 ≤ a₂) ∧
    (∀ {L r₁ r₂ a₁ a₂ : ℕ}, r₁ ≤ r₂ → 3 * r₂ ≤ L → ∀ (ξ : ZMod (2 ^ L)),
      160 * |srem (L - 3 * r₁) (proj3Residue L ξ r₁ a₁)| ≤ (2 : ℤ) ^ (L - 3 * r₁) →
      160 * |srem (L - 3 * r₂) (proj3Residue L ξ r₂ a₂)| ≤ (2 : ℤ) ^ (L - 3 * r₂) →
      (3 : ℤ) ^ (a₁ + 1) * srem (L - 3 * r₁) (proj3Residue L ξ r₁ a₁) ≠
        (3 : ℤ) ^ (a₂ + 1) * srem (L - 3 * r₂) (proj3Residue L ξ r₂ a₂) →
      let v₁ := padicValNat 3 (srem (L - 3 * r₁) (proj3Residue L ξ r₁ a₁)).natAbs
      let v₂ := padicValNat 3 (srem (L - 3 * r₂) (proj3Residue L ξ r₂ a₂)).natAbs
      159 * 3 ^ (a₂ + v₂) ≤ 8 ^ (r₂ - r₁) * 3 ^ a₁ ∨
        80 * 3 ^ v₁ ≤ 8 ^ (r₂ - r₁) ∨
        a₁ + v₁ + 4 ≤ a₂) ∧
    (PostBurnInSubLogCorridorPinch →
      ∃ C_poly : ℝ, 0 < C_poly ∧
        (∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
        (∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
        (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
          let M : ℕ := Nat.floor (((1 : ℝ) / 4) * Real.logb 2 (K : ℝ))
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
            ballotLiftIndH 1 1 (K + M) x ≤
            (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
              (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ)))) :=
  ⟨fun hrL ξ hξ hburn hdist hcush =>
     post_burnin_cushioned_q_nonzero_and_s_lower_bound hrL ξ hξ hburn hdist hcush,
   fun ha ξ h1 h2 hdiff => same_slice_asymmetric_corridor_interval_gap ha ξ h1 h2 hdiff,
   fun hr12 hr2L ξ h1 h2 hdiff => cross_slice_two_corridor_divisibility_dichotomy hr12 hr2L ξ h1 h2 hdiff,
   post_burnin_sublog_corridor_closes_poly_bridge1⟩

/-- **Campaign 36 Principal Declaration 2 (`Track 36B` / `H-B1` Triadic Syracuse Spine):**
Exact mod-`9` `{0, 1, 2}` bijection on every triple `syracuseSpineBranch u (3 * m + r)` (`3 ∤ u`)
and `2^G` pairwise-disjoint generation-`G` live odd coprime-to-`3` subtree decomposition. -/
theorem campaign36_triadic_syracuse_spine_bijection_and_multigen_live_trees :
    (∀ {u : ℕ}, 1 ≤ u → u % 2 = 1 → u % 3 ≠ 0 → ∀ m : ℕ,
      let g : Fin 3 → Fin 3 := fun r => ⟨syracuseSpineBranch u (3 * m + r.1) % 3, Nat.mod_lt _ (by decide)⟩
      Function.Bijective g ∧
      (∃! r : Fin 3, syracuseSpineBranch u (3 * m + r.1) % 3 = 0) ∧
      (∃! r : Fin 3, syracuseSpineBranch u (3 * m + r.1) % 3 = 1) ∧
      (∃! r : Fin 3, syracuseSpineBranch u (3 * m + r.1) % 3 = 2) ∧
      (∀ r : Fin 3, syracuseSpineBranch u (3 * m + r.1) % 3 = 0 →
        (∀ X : ℕ, seedReachCount (ReachesSeed (syracuseSpineBranch u (3 * m + r.1))) X ≤ Nat.log 2 X + 1) ∧
        (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          (seedReachCount (ReachesSeed (syracuseSpineBranch u (3 * m + r.1))) X : ℝ) ≤ ε * (X : ℝ)))) ∧
    (∀ G u : ℕ, 1 ≤ u → u % 2 = 1 → u % 3 ≠ 0 → (∀ t : ℕ, 1 ≤ t → iterShortcut t u ≠ u) →
      (∀ j : ℕ, ∀ t : ℕ, 1 ≤ t → iterShortcut t (syracuseSpineBranch u j) ≠ syracuseSpineBranch u j) ∧
      (∀ f : Fin G → Bool,
        let v := multigenSyracuseNode u (List.ofFn f)
        1 ≤ v ∧ v % 2 = 1 ∧ v % 3 ≠ 0 ∧ (∀ t : ℕ, 1 ≤ t → iterShortcut t v ≠ v) ∧
          (∀ n : ℕ, ReachesSeed v n → ReachesSeed u n)) ∧
      (∀ f₁ f₂ : Fin G → Bool, f₁ ≠ f₂ → ∀ n : ℕ,
        ¬ (ReachesSeed (multigenSyracuseNode u (List.ofFn f₁)) n ∧
           ReachesSeed (multigenSyracuseNode u (List.ofFn f₂)) n)) ∧
      Function.Injective (fun f : Fin G → Bool => multigenSyracuseNode u (List.ofFn f)) ∧
      (∀ X : ℕ,
        ∑ f : (Fin G → Bool), seedReachCount (ReachesSeed (multigenSyracuseNode u (List.ofFn f))) X ≤
          seedReachCount (ReachesSeed u) X)) :=
  ⟨fun hu hodd hu3 m => syracuseSpineBranch_triadic_mod3_bijection hu hodd hu3 m,
   live_syracuseSpineBranch_nonperiodic_and_multigen_tree⟩

/-- **Campaign 36 Principal Declaration 3 (`Track 36C` / `H-C1*` Quadratic Steiner):**
Pointwise quadratic Taylor bounds on `log (1 + u)`, excursion-split `(x_min, x_max)` Steiner
brackets, quadratic-deficit upper/lower bounds, and the joint `(x_min, x_max)` `κ = 9` cap. -/
theorem campaign36_excursion_split_quadratic_steiner_and_kappa9_joint_bound :
    (∀ {u : ℝ}, 0 < u →
      u - u ^ 2 / 2 ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u - u ^ 2 / (2 * (1 + u))) ∧
    (∀ {c m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ) (x_min x_max : ℕ),
      1 ≤ c → (∀ t : Fin m, c < x t ∧ 1 ≤ a t) →
      (∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + c) →
      (∃ t₀ : Fin m, x t₀ = x_min) → (∃ t₁ : Fin m, x t₁ = x_max) →
      (∀ t : Fin m, x_min ≤ x t ∧ x t ≤ x_max) →
      let P := ∑ t : Fin m, a t
      let δ : ℝ := (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
      3 * (x_min : ℝ) * (x_max : ℝ) * δ ≤
        (c : ℝ) * (((m : ℝ) - 1) * (x_max : ℝ) + (x_min : ℝ)) ∧
      δ ≤ ((m : ℝ) * (c : ℝ)) / (3 * (x_min : ℝ)) -
          ((m : ℝ) * (c : ℝ) ^ 2) / (2 * (3 * (x_max : ℝ) + (c : ℝ)) ^ 2) ∧
      (∑ t : Fin m, (c : ℝ) / (3 * (x t : ℝ))) -
          ((m : ℝ) * (c : ℝ) ^ 2) / (18 * (x_min : ℝ) ^ 2) ≤ δ) ∧
    (∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ {c m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ) (x_min x_max : ℕ),
        1 ≤ c → (∀ t : Fin m, c < x t ∧ 1 ≤ a t) →
        (∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + c) →
        (∃ t₁ : Fin m, x t₁ = x_max) →
        (∀ t : Fin m, x_min ≤ x t ∧ x t ≤ x_max) →
        3 * (x_min : ℝ) * (x_max : ℝ) ≤
          C₉ * (c : ℝ) * (((m : ℝ) - 1) * (x_max : ℝ) + (x_min : ℝ)) *
            (((∑ t : Fin m, a t : ℕ) : ℝ) ^ 9)) :=
  excursion_split_and_quadratic_affine_steiner_bounds

end CollatzAnalytic.Campaign36CorridorExclusionTriadicSpineAndQuadraticSteiner

-- APAF Bioinformatics | Campaign36CorridorExclusionTriadicSpineAndQuadraticSteiner.lean | Approved | 2026-12-12
