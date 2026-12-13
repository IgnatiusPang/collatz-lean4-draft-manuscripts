/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ProperArcExponentBoundAndParametricCorePinchBase
import CollatzAnalytic.GlobalValleyBudgetCrashAndRegimeTwoCoreInjectivityCore

/-!
# Elevated-Plateau `{2, 3}`-Free Core Injectivity & Sliding-Window Diversity (`Track 54B` Part 2)

Closes Track 54B on top of `ProperArcExponentBoundAndParametricCorePinchBase`:

1. **`elevated_plateau_sixFree_core_injectivity`:** Under `HasTwoLogMeasure (1 + ε) C_κ` (`0 < ε`),
   every elevated plateau arc `nextV^[0] v₀, ..., nextV^[L_V - 1] v₀` (`1 ≤ L_V ≤ |V|`, staying
   at height `≥ M_lo` for `0 < t < L_V` with `2 * c * L_V ≤ M_lo` and
   `c * C_κ * L_V * P^(1 + ε) ≤ M_lo`) has `100%` pairwise-distinct `{2, 3}`-free valley cores
   `threeFreeNat (u (nextV^[i] v₀))`.
2. **`sliding_window_sixFree_core_diversity_floor`:** On any scale-matched primitive `3x + c`
   cycle with `∀ t, M_lo ≤ x t` (`2 * c * L_V ≤ M_lo` and `c * C_κ * L_V * P^(1 + ε) ≤ M_lo`),
   every window of `L_V` consecutive valleys yields `L_V` distinct `{2, 3}`-free cores and forces
   global core diversity `((cycleValleys hm a).image (fun v => threeFreeNat (u v))).card ≥ L_V`.
-/

namespace CollatzAnalytic.ElevatedPlateauCoreInjectivityAndSlidingWindowDiversityCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ValleyCoreCouplingAndAllRSixFreeFinitenessCore
open CollatzAnalytic.MultiValleyCoreDiversityFinitenessAndThreeAdicLTECore
open CollatzAnalytic.GlobalValleyTransitivityAndBudgetCore
open CollatzAnalytic.GlobalValleyBudgetCrashAndRegimeTwoCoreInjectivityCore
open CollatzAnalytic.ProperArcExponentBoundAndParametricCorePinchBase

private lemma epc_plateau_ordered_distinct {ε C_κ : ℝ} (hε : 0 < ε)
    (hmeas : CollatzAnalytic.HasTwoLogMeasure (1 + ε) C_κ)
    {c m L_V M_lo : ℕ} (hc : 1 ≤ c) (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t)
    {h d u : Fin m → ℕ} {nextV : Fin m → Fin m}
    (hbij : Set.BijOn nextV (cycleValleys hp.2.2.2.1 a : Set (Fin m)) (cycleValleys hp.2.2.2.1 a : Set (Fin m)))
    (hneV : (cycleValleys hp.2.2.2.1 a).Nonempty)
    (hsum_hd : ∑ v ∈ cycleValleys hp.2.2.2.1 a, (h v + d v) = ∑ t : Fin m, a t)
    (hcoup : ∀ v ∈ cycleValleys hp.2.2.2.1 a, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
      x v + c = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + c = 3 ^ h v * u v)
    {v₀ : Fin m} (hv₀ : v₀ ∈ cycleValleys hp.2.2.2.1 a)
    (hLV_le : L_V ≤ (cycleValleys hp.2.2.2.1 a).card)
    (hMlo : 2 * c * L_V ≤ M_lo)
    (hM_plat : ∀ t : ℕ, 0 < t → t < L_V → M_lo ≤ x (nextV^[t] v₀))
    (hM_dom : (c : ℝ) * C_κ * (L_V : ℝ) * ((∑ t : Fin m, a t : ℕ) : ℝ) ^ (1 + ε) ≤ (M_lo : ℝ))
    {i j : Fin L_V} (hij : i.1 < j.1) :
    threeFreeNat (u (nextV^[i.1] v₀)) ≠ threeFreeNat (u (nextV^[j.1] v₀)) := by
  intro heq
  set ℓ := j.1 - i.1
  set v₁ := nextV^[i.1] v₀
  have hv1 : v₁ ∈ cycleValleys hp.2.2.2.1 a := cycleValleys_iter_mem hbij hv₀ i.1
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓ_ltV : ℓ < (cycleValleys hp.2.2.2.1 a).card := by omega
  have hMlo_ℓ : 2 * c * ℓ ≤ M_lo := le_trans (Nat.mul_le_mul_left _ (by omega : ℓ ≤ L_V)) hMlo
  have hiter_add : ∀ k : ℕ, nextV^[k] v₁ = nextV^[k + i.1] v₀ := fun k => by
    dsimp [v₁]; rw [← Function.iterate_add_apply nextV k i.1]
  have hM_arc : ∀ t : ℕ, t < ℓ → M_lo ≤ x (nextV^[t + 1] v₁) := fun t ht => by
    rw [hiter_add (t + 1)]
    exact hM_plat (t + 1 + i.1) (by omega) (by omega)
  have hW : threeFreeNat (u (nextV^[ℓ] v₁)) = threeFreeNat (u v₁) := by
    rw [hiter_add ℓ, show ℓ + i.1 = j.1 by omega]; exact heq.symm
  have hpinch := (proper_subarc_parametric_core_pinch_le_P_sub_two (κ := 1 + ε) (by linarith) hmeas hc x a
    hp hgt hbij hneV hsum_hd hcoup hv1 hℓ1 hℓ_ltV hMlo_ℓ hM_arc hW).2
  set P := ∑ t : Fin m, a t
  have hCκ_nn : 0 ≤ C_κ := hmeas.2.1.le
  have hP_nn : 0 ≤ (P : ℝ) ^ (1 + ε) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hℓ_leR : (ℓ : ℝ) ≤ (L_V : ℝ) := by exact_mod_cast (by omega : ℓ ≤ L_V)
  have hmono : (c : ℝ) * C_κ * (ℓ : ℝ) * (P : ℝ) ^ (1 + ε) ≤
      (c : ℝ) * C_κ * (L_V : ℝ) * (P : ℝ) ^ (1 + ε) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hℓ_leR (mul_nonneg (Nat.cast_nonneg _) hCκ_nn)) hP_nn
  linarith only [hpinch, hmono, hM_dom]

/-- **Elevated-Plateau `100%` `{2, 3}`-Free Core Injectivity (`Track 54B` Part 2):**
On any arc of `L_V ≤ |V|` consecutive valleys staying `≥ M_lo` (`2 * c * L_V ≤ M_lo`) with
`c * C_κ * L_V * P^(1 + ε) ≤ M_lo`, the map `i ↦ threeFreeNat (u (nextV^[i] v₀))` is injective. -/
theorem elevated_plateau_sixFree_core_injectivity {ε C_κ : ℝ} (hε : 0 < ε)
    (hmeas : CollatzAnalytic.HasTwoLogMeasure (1 + ε) C_κ)
    {c m L_V M_lo : ℕ} (hc : 1 ≤ c) (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t)
    {h d u : Fin m → ℕ} {nextV : Fin m → Fin m}
    (hbij : Set.BijOn nextV (cycleValleys hp.2.2.2.1 a : Set (Fin m)) (cycleValleys hp.2.2.2.1 a : Set (Fin m)))
    (hneV : (cycleValleys hp.2.2.2.1 a).Nonempty)
    (hsum_hd : ∑ v ∈ cycleValleys hp.2.2.2.1 a, (h v + d v) = ∑ t : Fin m, a t)
    (hcoup : ∀ v ∈ cycleValleys hp.2.2.2.1 a, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
      x v + c = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + c = 3 ^ h v * u v)
    {v₀ : Fin m} (hv₀ : v₀ ∈ cycleValleys hp.2.2.2.1 a)
    (_hLV1 : 1 ≤ L_V) (hLV_le : L_V ≤ (cycleValleys hp.2.2.2.1 a).card)
    (hMlo : 2 * c * L_V ≤ M_lo)
    (hM_plat : ∀ t : ℕ, 0 < t → t < L_V → M_lo ≤ x (nextV^[t] v₀))
    (hM_dom : (c : ℝ) * C_κ * (L_V : ℝ) * ((∑ t : Fin m, a t : ℕ) : ℝ) ^ (1 + ε) ≤ (M_lo : ℝ)) :
    Function.Injective (fun i : Fin L_V => threeFreeNat (u (nextV^[i.1] v₀))) := by
  intro i j heq
  rcases lt_trichotomy i.1 j.1 with hij | hij | hji
  · exact absurd heq (epc_plateau_ordered_distinct hε hmeas hc x a hp hgt hbij hneV hsum_hd hcoup hv₀
      hLV_le hMlo hM_plat hM_dom hij)
  · exact Fin.ext hij
  · exact absurd heq.symm (epc_plateau_ordered_distinct hε hmeas hc x a hp hgt hbij hneV hsum_hd hcoup hv₀
      hLV_le hMlo hM_plat hM_dom hji)

/-- **Sliding-Window & Global `{2, 3}`-Free Core Diversity Floor (`Track 54B` Part 2):**
When `∀ t, M_lo ≤ x t` with `2 * c * L_V ≤ M_lo` and `c * C_κ * L_V * P^(1 + ε) ≤ M_lo` (`1 ≤ L_V ≤ |V|`),
every window of `L_V` valleys carries `L_V` distinct `{2, 3}`-free cores, forcing global diversity `≥ L_V`. -/
theorem sliding_window_sixFree_core_diversity_floor {ε C_κ : ℝ} (hε : 0 < ε)
    (hmeas : CollatzAnalytic.HasTwoLogMeasure (1 + ε) C_κ)
    {c m L_V M_lo : ℕ} (hc : 1 ≤ c) (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t)
    {h d u : Fin m → ℕ} {nextV : Fin m → Fin m}
    (hbij : Set.BijOn nextV (cycleValleys hp.2.2.2.1 a : Set (Fin m)) (cycleValleys hp.2.2.2.1 a : Set (Fin m)))
    (hneV : (cycleValleys hp.2.2.2.1 a).Nonempty)
    (hsum_hd : ∑ v ∈ cycleValleys hp.2.2.2.1 a, (h v + d v) = ∑ t : Fin m, a t)
    (hcoup : ∀ v ∈ cycleValleys hp.2.2.2.1 a, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
      x v + c = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + c = 3 ^ h v * u v)
    (hM_all : ∀ t : Fin m, M_lo ≤ x t)
    (hLV1 : 1 ≤ L_V) (hLV_le : L_V ≤ (cycleValleys hp.2.2.2.1 a).card)
    (hMlo : 2 * c * L_V ≤ M_lo)
    (hM_dom : (c : ℝ) * C_κ * (L_V : ℝ) * ((∑ t : Fin m, a t : ℕ) : ℝ) ^ (1 + ε) ≤ (M_lo : ℝ))
    (v₀ : Fin m) (hv₀ : v₀ ∈ cycleValleys hp.2.2.2.1 a) :
    ((Finset.range L_V).image (fun t => threeFreeNat (u (nextV^[t] v₀)))).card = L_V ∧
    L_V ≤ ((cycleValleys hp.2.2.2.1 a).image (fun v => threeFreeNat (u v))).card := by
  have hinj := elevated_plateau_sixFree_core_injectivity hε hmeas hc x a hp hgt hbij hneV hsum_hd hcoup
    hv₀ hLV1 hLV_le hMlo (fun t _ _ => hM_all _) hM_dom
  have hinjOn : Set.InjOn (fun t => threeFreeNat (u (nextV^[t] v₀))) (Finset.range L_V : Set ℕ) := by
    intro t₁ ht1 t₂ ht2 heq
    have h1 := Finset.mem_range.mp (Finset.mem_coe.mp ht1)
    have h2 := Finset.mem_range.mp (Finset.mem_coe.mp ht2)
    exact congrArg Fin.val (@hinj ⟨t₁, h1⟩ ⟨t₂, h2⟩ heq)
  have hwin : ((Finset.range L_V).image (fun t => threeFreeNat (u (nextV^[t] v₀)))).card = L_V := by
    rw [Finset.card_image_of_injOn hinjOn, Finset.card_range]
  have hsub : (Finset.range L_V).image (fun t => threeFreeNat (u (nextV^[t] v₀))) ⊆
      (cycleValleys hp.2.2.2.1 a).image (fun v => threeFreeNat (u v)) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨t, _, rfl⟩
    exact Finset.mem_image.mpr ⟨nextV^[t] v₀, cycleValleys_iter_mem hbij hv₀ t, rfl⟩
  exact ⟨hwin, by rw [← hwin]; exact Finset.card_le_card hsub⟩

end CollatzAnalytic.ElevatedPlateauCoreInjectivityAndSlidingWindowDiversityCore

-- APAF Bioinformatics | ElevatedPlateauCoreInjectivityAndSlidingWindowDiversityCore.lean | Approved | 2026-12-14