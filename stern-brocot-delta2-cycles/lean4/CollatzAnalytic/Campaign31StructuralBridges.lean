/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ThreeStepBinomialCorridorCore
import CollatzAnalytic.MultiStepMeanderConeContractionCore
import CollatzAnalytic.PostExhaustionFibreQuotientInjectionCore
import CollatzAnalytic.Backward3AdicIntegralityTowerCore

/-!
# Campaign 31 Structural Bridges: Multi-Step Cone Contraction, Post-Exhaustion Quotient Injection, & `k`-Step Backward `3`-Adic Pruning

Unifies the Campaign 31 formalisations (`Tracks 31A, 31B, 31C`):
1. **`campaign31_multistep_meander_cone_and_corridor_contraction` (`Track 31A`):**
   Exact `d = 3` composed transfer kernel `swap3ThreeStepMat`, width-`6` `3`-step meander boundary
   strip (`≤ 6`), sloped `m_C = 1` corridor isolation outside `27 ∣ srem`, unconditional
   `≤ 399 / 400` normalised `3`-step cone contraction, and Foster-Lyapunov inequality on `dpBlock`.
2. **`campaign31_post_exhaustion_fibre_quotient_injection` (`Track 31B`):**
   `100%` containment and injectivity of `boxSeed K w ∈ [2 ^ K, 2 ^ (K + 1))` (`iterShortcut K = postExhaustionState K`),
   exact `ℤ`-valued `carryQuotient` swap-injection identity (`3 ∤ carryQuotient K w i`), full `2 ^ m`
   active-pair hypercube injectivity, active `3`-block `3`-state distinctness, and exact `(K, M)`
   moderate-overhang post-exhaustion bilinear reduction.
3. **`campaign31_backward_3adic_tower_and_all_ones_cap` (`Track 31C`):**
   Modulo `2 * 3 ^ (k + 1)` periodicity of backward `3`-adic admissibility, exact closed-form
   `2`-class theorem for `k`-step `a = 1` runs (density `3 ^ (-k)`), universal `k`-step
   sliding-window cycle height bound `∑ minWindowHalvingK k B (x t) ≤ k * P`, exact `17 / 54`
   (`k = 3, B = 5`) critical-slope pruning certificate modulo `162` with `F1` (`min = 17`)
   refutation, and autonomous extraction directly from periodic `iterShortcut`.
-/

namespace CollatzAnalytic.Campaign31StructuralBridges

open scoped BigOperators
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.SharpEntropyCarryAndTilt
open CollatzAnalytic.SwapHypercubeCore
open CollatzAnalytic.ThreeBlockSwapHypercubeCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore
open CollatzAnalytic.PostExhaustionFibreQuotientInjectionCore
open CollatzAnalytic.Backward3AdicIntegralityTowerCore

/-- **Campaign 31 Principal Declaration 1 (`Track 31A`):**
Unifies the `3`-step transfer composition `dpBlock_add_three_eq`, width-`6` `3`-step meander strip
bound, sloped `27 ∣ srem` unique-`m_C = 1` corridor isolation, unconditional `≤ 399 / 400`
normalised `3`-step cone contraction, and Foster-Lyapunov inequality on `dpBlock`. -/
theorem campaign31_multistep_meander_cone_and_corridor_contraction :
    (∀ (L : ℕ) (ξ : ZMod (2 ^ L)) (r₀ a₃ : ℕ),
      dpBlock L ξ (r₀ + 3) a₃ =
        ∑ a₀ ∈ Finset.range (3 * r₀ + 1), dpBlock L ξ r₀ a₀ * swap3ThreeStepMat L ξ r₀ a₀ a₃) ∧
    (∀ r₀ : ℕ,
      ((Finset.range (3 * r₀ + 9)).filter
        (fun a => 2 ^ (3 * r₀) < 3 ^ a ∧ 3 ^ a ≤ 2 ^ (3 * (r₀ + 2) + 2))).card ≤ 6) ∧
    (∀ {L k r₀ a₀ : ℕ}, 3 * r₀ < L → a₀ ≤ 3 * r₀ → 4 * (L + r₀ + 2) < 2 ^ (L - 3 * r₀) →
      20 * |srem (L - 3 * r₀) (proj3Residue L (-((k : ℕ) : ZMod (2 ^ L))) r₀ a₀)| ≤ (2 : ℤ) ^ (L - 3 * r₀) →
      (27 : ℤ) ∣ srem (L - 3 * r₀) (proj3Residue L (-((k : ℕ) : ZMod (2 ^ L))) r₀ a₀) →
      let L' := L + r₀ + 2
      let r' := 2 * r₀ + 1
      let a' := a₀ + 1
      (k % 2 = 0 → ∀ v : ℕ, |zGrid L' k r' a'| ≠ (3 : ℤ) ^ v) ∧
      (∀ {w u : ℕ}, k = 2 ^ w * 3 ^ u → u < a' → ∀ v : ℕ, |zGrid L' k r' a'| ≠ (3 : ℤ) ^ v) ∧
      (∀ {v : ℕ}, |zGrid L' k r' a'| = (3 : ℤ) ^ v →
        (∀ {r₂ a₂ v₂ : ℕ}, IsBadGridPoint L' k r₂ a₂ → a₂ ≤ 2 * r₂ → 4 * L' < 2 ^ (L' - 2 * r₂) →
          |zGrid L' k r₂ a₂| = (3 : ℤ) ^ v₂ → v = v₂ ∧ zGrid L' k r' a' = zGrid L' k r₂ a₂) ∧
        (a₀ + 4 ≤ v ∧ 20 * (3 : ℤ) ^ (v - a₀ - 1) ≤ (2 : ℤ) ^ (L - 3 * r₀)))) ∧
    (∀ {L r₀ a₀ S : ℕ}, 3 * (r₀ + 2) < L → a₀ ≤ 3 * r₀ → IsThreeStepCushioned r₀ a₀ →
      ∀ (ξ : ZMod (2 ^ L)), ¬ ((27 : ℤ) ∣ srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)) →
      (∑ a₃ ∈ Finset.range S, swap3ThreeStepMat L ξ r₀ a₀ a₃) / 512 ≤ (399 / 400 : ℝ)) ∧
    (∀ {L r₀ S : ℕ}, 3 * (r₀ + 2) < L → ∀ (ξ : ZMod (2 ^ L)),
      let GoodSet := (Finset.range (3 * r₀ + 1)).filter
        (fun a₀ => IsThreeStepCushioned r₀ a₀ ∧ ¬ ((27 : ℤ) ∣ srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)))
      let CorridorOrStripSet := (Finset.range (3 * r₀ + 1)).filter
        (fun a₀ => ¬ (IsThreeStepCushioned r₀ a₀ ∧ ¬ ((27 : ℤ) ∣ srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀))))
      ∑ a₃ ∈ Finset.range S, dpBlock L ξ (r₀ + 3) a₃ ≤
        (399 / 400 : ℝ) * 512 * (∑ a₀ ∈ GoodSet, dpBlock L ξ r₀ a₀) +
          512 * (∑ a₀ ∈ CorridorOrStripSet, dpBlock L ξ r₀ a₀)) :=
  ⟨dpBlock_add_three_eq,
   three_step_meander_strip_card_le_six,
   fun hrL ha hbulk hsmall hdvd27 => noncontracting_three_step_corridor_isolation hrL ha hbulk hsmall hdvd27,
   fun hrL2 ha hcush ξ hndvd27 => three_step_cushioned_cone_contraction_le_399_div_400 hrL2 ha hcush ξ hndvd27,
   fun hrL2 ξ => foster_lyapunov_three_step_dpBlock_bound hrL2 ξ⟩

/-- **Campaign 31 Principal Declaration 2 (`Track 31B`):**
Unifies dyadic shell box closure and injectivity of `boxSeed`, exact `ℤ`-valued `carryQuotient`
swap injection (`3 ∤ carryQuotient`), full `2 ^ m` active-pair hypercube `postExhaustionState`
injectivity, active `3`-block `3`-state distinctness, and the `(K, M)` moderate-overhang bilinear split. -/
theorem campaign31_post_exhaustion_fibre_quotient_injection :
    (∀ (K : ℕ) (w₀ : Fin K → Bool),
      (∀ w : Fin K → Bool, boxSeed K w ∈ Finset.Ico (2 ^ K) (2 ^ (K + 1))) ∧
      ((fiberFinset3 K w₀).image (boxSeed K)).card = (fiberFinset3 K w₀).card ∧
      (∀ w : Fin K → Bool,
        2 ^ K * postExhaustionState K w = 3 ^ onesTotal K (extendWord K w) * boxSeed K w + wordC K (extendWord K w) ∧
        iterShortcut K (boxSeed K w) = postExhaustionState K w) ∧
      (∀ w ∈ ballotWords K, ∀ t : Fin K, boxSeed K w < iterShortcut (t.1 + 1) (boxSeed K w))) ∧
    (∀ {K i : ℕ} (hi : i + 1 < K) (w : Fin K → Bool),
      w ⟨i, by omega⟩ = true → w ⟨i + 1, hi⟩ = false →
      let w' : Fin K → Bool := fun j => flipAdjPair i (extendWord K w) j.1
      let A := onesTotal K (extendWord K w)
      let a_i := onesTotal i (extendWord K w)
      onesTotal K (extendWord K w') = A ∧ a_i + 1 ≤ A ∧
      ((2 : ℤ) ^ K ∣ (3 : ℤ) ^ (a_i + 1) * ((boxSeed K w' : ℤ) - (boxSeed K w : ℤ)) + (2 : ℤ) ^ i) ∧
      carryQuotient K w i ≠ 0 ∧ ¬ ((3 : ℤ) ∣ carryQuotient K w i) ∧
      (postExhaustionState K w' : ℤ) - (postExhaustionState K w : ℤ) =
        (3 : ℤ) ^ (A - a_i - 1) * carryQuotient K w i ∧
      postExhaustionState K w' ≠ postExhaustionState K w) ∧
    (∀ {K : ℕ} {w₀ : Fin K → Bool}, w₀ ∈ canonBallotWords K →
      Set.InjOn (postExhaustionState K) ↑(fiberFinset K w₀) ∧
      ((fiberFinset K w₀).image (postExhaustionState K)).card = 2 ^ (activePairSet K w₀).card) ∧
    (∀ {K r : ℕ} (w : Fin K → Bool) (hact : isActiveTripleB K w r = true),
      3 * r + 2 < K ∧
      let h3 := lt_of_isActiveTripleB hact
      let u01 := setTripleBits K r true false false w
      let u02 := setTripleBits K r false true false w
      let u03 := setTripleBits K r false false true w
      let u21 := setTripleBits K r true true false w
      let u22 := setTripleBits K r true false true w
      let u23 := setTripleBits K r false true true w
      ((if w ⟨3 * r, by omega⟩ then 1 else 0) + (if w ⟨3 * r + 1, by omega⟩ then 1 else 0) +
        (if w ⟨3 * r + 2, h3⟩ then 1 else 0) = 1 →
        postExhaustionState K u01 ≠ postExhaustionState K u02 ∧
        postExhaustionState K u01 ≠ postExhaustionState K u03 ∧
        postExhaustionState K u02 ≠ postExhaustionState K u03) ∧
      ((if w ⟨3 * r, by omega⟩ then 1 else 0) + (if w ⟨3 * r + 1, by omega⟩ then 1 else 0) +
        (if w ⟨3 * r + 2, h3⟩ then 1 else 0) = 2 →
        postExhaustionState K u21 ≠ postExhaustionState K u22 ∧
        postExhaustionState K u21 ≠ postExhaustionState K u23 ∧
        postExhaustionState K u22 ≠ postExhaustionState K u23)) ∧
    (∀ (K M : ℕ), 1 ≤ M → ∀ (w_pre : Fin K → Bool) (w_suf : Fin M → Bool) (x₀ : ℕ),
      x₀ ∈ Finset.Ico (2 ^ K) (2 ^ (K + 1)) →
      let W := concatWord K M w_pre w_suf
      let A_suf := onesTotal M (extendWord M w_suf)
      (2 ^ (K + M) ∣ 3 ^ onesTotal (K + M) W * x₀ + wordC (K + M) W ↔
        x₀ = boxSeed K w_pre ∧
        2 ^ M ∣ 3 ^ A_suf * postExhaustionState K w_pre + wordC M (extendWord M w_suf)) ∧
      (x₀ = boxSeed K w_pre →
        2 ^ M ∣ 3 ^ A_suf * postExhaustionState K w_pre + wordC M (extendWord M w_suf) →
        2 ^ M * iterShortcut (K + M) x₀ =
          3 ^ A_suf * postExhaustionState K w_pre + wordC M (extendWord M w_suf))) :=
  ⟨boxSeed_mem_dyadic_shell_and_iterShortcut_eq,
   fun hi w ht hf => carry_quotient_swap_injection_identity hi w ht hf,
   fun hw₀ => active_pair_hypercube_postExhaustionState_injOn hw₀,
   fun w hact => active_triple_block_three_states_distinct w hact,
   fun K M hM w_pre w_suf x₀ hx₀ => moderate_overhang_post_exhaustion_bilinear_split K M hM w_pre w_suf x₀ hx₀⟩

/-- **Campaign 31 Principal Declaration 3 (`Track 31C`):**
Unifies modulo `2 * 3 ^ (k + 1)` backward admissibility invariance, exact closed-form `2`-class
characterisation of `k`-step `a = 1` runs, universal `k`-step sliding-window cycle height bound,
exact `17 / 54` (`k = 3, B = 5`) critical-slope pruning with `F1` (`min = 17`) refutation, and
autonomous shortcut-cycle extraction. -/
theorem campaign31_backward_3adic_tower_and_all_ones_cap :
    (∀ (as : List ℕ) {z₁ z₂ : ℕ},
      z₁ % (2 * 3 ^ (as.length + 1)) = z₂ % (2 * 3 ^ (as.length + 1)) →
      (AdmitsBackwardRun as z₁ ↔ AdmitsBackwardRun as z₂)) ∧
    (∀ {k : ℕ}, 1 ≤ k → ∀ z : ℕ,
      AdmitsBackwardRun (List.replicate k 1) z ↔
        z % (2 * 3 ^ (k + 1)) = allOnesResA k ∨ z % (2 * 3 ^ (k + 1)) = allOnesResB k) ∧
    (∀ {m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ),
      (∀ t : Fin m, 1 ≤ a t) → (∀ t : Fin m, x t % 2 = 1 ∧ x t % 3 ≠ 0) →
      (∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + 1) →
      ∀ k B : ℕ, ∑ t : Fin m, minWindowHalvingK k B (x t) ≤ k * ∑ t : Fin m, a t) ∧
    (((Finset.range 162).filter (fun z => z % 2 = 1 ∧ z % 3 ≠ 0 ∧ minWindowHalvingK 3 5 z ≤ 5)).card = 17 ∧
     ((Finset.range 162).filter (fun z => z % 2 = 1 ∧ z % 3 ≠ 0 ∧ 6 ≤ minWindowHalvingK 3 5 z)).card = 37 ∧
     (let x₃ : Fin 7 → ℕ := ![17, 25, 37, 55, 41, 61, 91]
      let a₃ : Fin 7 → ℕ := ![1, 1, 1, 2, 1, 1, 4]
      (∀ t : Fin 7, 2 ^ (a₃ t) * x₃ ⟨(t.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩ = 3 * x₃ t - 1) ∧
        3 * ∑ t : Fin 7, a₃ t < ∑ t : Fin 7, minWindowHalvingK 3 5 (x₃ t))) ∧
    (∀ {x₀ S : ℕ}, 1 ≤ x₀ → 1 ≤ S → iterShortcut S x₀ = x₀ → (∀ t : ℕ, iterShortcut t x₀ ≠ 1) →
      ∃ (x_min P m : ℕ) (_hm : 2 ≤ m) (x a : Fin m → ℕ),
        7 ≤ x_min ∧ m < P ∧ P ≤ S ∧ (∑ t : Fin m, a t) = P ∧
        (∀ t : Fin m, x_min ≤ x t ∧ 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + 1) ∧
        (∀ k B : ℕ, ∑ t : Fin m, minWindowHalvingK k B (x t) ≤ k * P) ∧
        (∀ (t₀ : Fin m) (r : ℕ), 1 ≤ r →
          (∀ j : ℕ, j < r → a ⟨(t₀.1 + j) % m, Nat.mod_lt _ (by omega)⟩ = 1) →
          2 * 3 ^ r ≤ x ⟨(t₀.1 + r) % m, Nat.mod_lt _ (by omega)⟩ + 1)) :=
  ⟨admitsBackwardRun_mod_eq_iff,
   fun hk z => all_ones_backward_run_two_classes_iff hk z,
   fun hm x a ha1 hx hstep k B => cycle_kstep_sliding_window_height_nonneg hm x a ha1 hx hstep k B,
   critical_slope_k3_pruning_17_of_54,
   fun hx₀ hS hcyc hno1 => autonomous_cycle_backward_3adic_tower_and_all_ones_cap hx₀ hS hcyc hno1⟩

end CollatzAnalytic.Campaign31StructuralBridges

-- APAF Bioinformatics | Campaign31StructuralBridges.lean | Approved | 2026-12-11
