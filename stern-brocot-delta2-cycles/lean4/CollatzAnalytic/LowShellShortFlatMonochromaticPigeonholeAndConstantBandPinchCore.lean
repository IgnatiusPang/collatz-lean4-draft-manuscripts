/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LowShellTallVsFlatExcursionDichotomyAndShortReturnPinchCore

/-!
# Low-Shell Monochromatic `(L_*, K_*)` Pigeonhole & 4-Way Constant-Band Pinch (`Track 73D`, `#504`)

Closes the remaining short-and-flat low-shell excursion branch of `DE-0127`/`DE-0131` left by
Campaign 72 (`#499`, `#500`):

1. **Short-Flat Monochromatic `(L_*, K_*)` Pigeonhole (`0` Premises):**
   When strictly more than `E / 3` return excursions satisfy `1 ≤ L_e ≤ 3 * P / E` and
   `|K_e - p₀ * L_e| ≤ 2` (`p₀ = log 2 / log 3`), each `L_e` allows at most `5` integers `K_e`,
   leaving at most `15 * P / E` admissible pairs `(L_e, K_e)`. Pigeonhole forces a monochromatic
   pair `(L_*, K_*)` attained by at least `E² / (45 * P)` distinct excursions (`= Ω(P^{0.4434} / log² P)`
   at `θ - κ = 0.7217 - ε`).
2. **Low-Shell 4-Way Constant-Band Pinch Synthesis (`0` Premises):**
   Splits the low-shell excursion dichotomy (`#500`) at density threshold
   `E_dense = (3 * c_h / log₂(35 / 2)) * P`: either `Ω(P)` Pinsker KL fires inside low shells,
   OR `> E / 3` excursions stay in the constant-ratio `[X₀, 35 * X₀]` band (`h_e ≤ log₂(35 / 2)`),
   OR `≥ E² / (45 * P)` excursions concentrate at one monochromatic `(L_*, K_*)`.
-/

namespace CollatzAnalytic.LowShellShortFlatMonochromaticPigeonholeAndConstantBandPinchCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.MultiShellLogFreePinskerPinchAndGlobalSteinerLogScaleCore
open CollatzAnalytic.LowShellTallVsFlatExcursionDichotomyAndShortReturnPinchCore

/-! ## 1. Monochromatic `(L_*, K_*)` Pigeonhole (`0` Premises) -/

/-- **Short-Flat Monochromatic `(L_*, K_*)` Pigeonhole (`0` Premises, `#504`):**
Given `S_sf ⊆ Fin E` with `E / 3 < |S_sf|` whose excursions satisfy `1 ≤ L e ≤ 3 * P / E` and
`|K e - p₀ * L e| ≤ 2`, pigeonhole over `≤ 15 * P / E` pairs forces a monochromatic `(L_*, K_*)`
with `E² / (45 * P) ≤ |{e ∈ S_sf | L e = L_* ∧ K e = K_*}|`. -/
theorem short_flat_excursion_same_length_weight_pigeonhole {E P : ℕ} (hE : 1 ≤ E) (hP : 1 ≤ P)
    (L K : Fin E → ℕ) (S_sf : Finset (Fin E))
    (hS_large : (E : ℝ) / 3 < (S_sf.card : ℝ))
    (hS_bound : ∀ e ∈ S_sf, 1 ≤ L e ∧ (L e : ℝ) ≤ 3 * (P : ℝ) / (E : ℝ) ∧
      |(K e : ℝ) - (Real.log 2 / Real.log 3) * (L e : ℝ)| ≤ 2) :
    let p₀ := Real.log 2 / Real.log 3
    ∃ L_star K_star : ℕ, 1 ≤ L_star ∧ (L_star : ℝ) ≤ 3 * (P : ℝ) / (E : ℝ) ∧
      |(K_star : ℝ) - p₀ * (L_star : ℝ)| ≤ 2 ∧
      (E : ℝ) ^ 2 / (45 * (P : ℝ)) ≤
        ((S_sf.filter (fun e => L e = L_star ∧ K e = K_star)).card : ℝ) := by
  intro p₀
  have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp0_pos : 0 < p₀ := div_pos hl2_pos hl3_pos
  let L_max : ℕ := Nat.floor (3 * (P : ℝ) / (E : ℝ))
  let boxK : ℕ → Finset ℕ := fun L_val =>
    let k0 := Nat.floor (p₀ * (L_val : ℝ))
    Finset.Icc (k0 - 2) (k0 + 2)
  let pairs : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 L_max).biUnion (fun L_val => (boxK L_val).image (fun K_val => (L_val, K_val)))
  have hbox_card : ∀ L_val : ℕ, (boxK L_val).card ≤ 5 := fun L_val => by
    dsimp [boxK]
    rw [Nat.card_Icc]
    omega
  have hpairs_card : (pairs.card : ℝ) ≤ 15 * (P : ℝ) / (E : ℝ) := by
    have hNat : pairs.card ≤ ∑ L_val ∈ Finset.Icc 1 L_max, ((boxK L_val).image (fun K_val => (L_val, K_val))).card :=
      Finset.card_biUnion_le
    have hNat2 : pairs.card ≤ 5 * L_max := calc
      pairs.card ≤ ∑ L_val ∈ Finset.Icc 1 L_max,
          ((boxK L_val).image (fun K_val => (L_val, K_val))).card := hNat
      _ ≤ ∑ L_val ∈ Finset.Icc 1 L_max, (boxK L_val).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ ≤ ∑ _L_val ∈ Finset.Icc 1 L_max, 5 :=
            Finset.sum_le_sum fun L_val _ => hbox_card L_val
      _ = 5 * L_max := by rw [Finset.sum_const, Nat.card_Icc]; ring_nf; simp [mul_comm]
    have hR2 : (pairs.card : ℝ) ≤ 5 * (L_max : ℝ) := by exact_mod_cast hNat2
    have hLmax_le : (L_max : ℝ) ≤ 3 * (P : ℝ) / (E : ℝ) := Nat.floor_le (by positivity)
    calc (pairs.card : ℝ) ≤ 5 * (L_max : ℝ) := hR2
      _ ≤ 5 * (3 * (P : ℝ) / (E : ℝ)) := mul_le_mul_of_nonneg_left hLmax_le (by norm_num)
      _ = 15 * (P : ℝ) / (E : ℝ) := by ring
  have hS_ne : S_sf.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have h0R : (S_sf.card : ℝ) = 0 := by exact_mod_cast (by omega : S_sf.card = 0)
    linarith
  have hmem_pairs : ∀ e ∈ S_sf, (L e, K e) ∈ pairs := fun e he => by
    obtain ⟨hL1, hLP, hKp⟩ := hS_bound e he
    have hL_le_max : L e ≤ L_max := Nat.le_floor hLP
    refine Finset.mem_biUnion.mpr ⟨L e, Finset.mem_Icc.mpr ⟨hL1, hL_le_max⟩,
      Finset.mem_image.mpr ⟨K e, ?_, rfl⟩⟩
    have hpL_nn : 0 ≤ p₀ * (L e : ℝ) := mul_nonneg hp0_pos.le (Nat.cast_nonneg _)
    set k0 := Nat.floor (p₀ * (L e : ℝ))
    have hk0_le : (k0 : ℝ) ≤ p₀ * (L e : ℝ) := Nat.floor_le hpL_nn
    have hlt_k0 : p₀ * (L e : ℝ) < (k0 : ℝ) + 1 := Nat.lt_floor_add_one _
    have habs := abs_le.mp hKp
    have hK_le : K e ≤ k0 + 2 := by
      have hlt : (K e : ℝ) < ((k0 + 3 : ℕ) : ℝ) := by push_cast; linarith
      have hltN : K e < k0 + 3 := by exact_mod_cast hlt
      omega
    have hk0_le_K : k0 - 2 ≤ K e := by
      by_cases hk2 : 2 ≤ k0
      · have hleR : ((k0 - 2 : ℕ) : ℝ) ≤ (K e : ℝ) := by
          have hk0_le' : (k0 : ℝ) ≤ (Real.log 2 / Real.log 3) * (L e : ℝ) := hk0_le
          have hsub : ((k0 - 2 : ℕ) : ℝ) = (k0 : ℝ) - 2 := Nat.cast_sub hk2
          linarith only [hk0_le', habs.1, hsub]
        exact_mod_cast hleR
      · omega
    exact Finset.mem_Icc.mpr ⟨hk0_le_K, hK_le⟩
  have hpart : S_sf = pairs.biUnion (fun p => S_sf.filter (fun e => L e = p.1 ∧ K e = p.2)) := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun he => ⟨(L e, K e), hmem_pairs e he, he, rfl, rfl⟩, fun ⟨_, _, he, _⟩ => he⟩
  have hdisj : (pairs : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p => S_sf.filter (fun e => L e = p.1 ∧ K e = p.2)) := by
    intro p₁ _ p₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro e he1 he2
    have h1 := (Finset.mem_filter.mp he1).2
    have h2 := (Finset.mem_filter.mp he2).2
    exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  have hsum_card : (S_sf.card : ℝ) =
      ∑ p ∈ pairs, ((S_sf.filter (fun e => L e = p.1 ∧ K e = p.2)).card : ℝ) := by
    have hNat : S_sf.card = ∑ p ∈ pairs, (S_sf.filter (fun e => L e = p.1 ∧ K e = p.2)).card := by
      conv_lhs => rw [hpart]
      exact Finset.card_biUnion hdisj
    exact_mod_cast hNat
  have hpairs_ne : pairs.Nonempty := by
    rcases hS_ne with ⟨e₀, he₀⟩
    exact ⟨(L e₀, K e₀), hmem_pairs e₀ he₀⟩
  have hpairs_pos : (0 : ℝ) < (pairs.card : ℝ) := Nat.cast_pos.mpr hpairs_ne.card_pos
  have hex_pigeon : ∃ p ∈ pairs, (E : ℝ) ^ 2 / (45 * (P : ℝ)) ≤
      ((S_sf.filter (fun e => L e = p.1 ∧ K e = p.2)).card : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hlt_pair : ∀ p ∈ pairs,
        ((S_sf.filter (fun e => L e = p.1 ∧ K e = p.2)).card : ℝ) < (E : ℝ) ^ 2 / (45 * (P : ℝ)) :=
      hnone
    have hlt_sum : (S_sf.card : ℝ) < (pairs.card : ℝ) * ((E : ℝ) ^ 2 / (45 * (P : ℝ))) := by
      rw [hsum_card]
      exact (Finset.sum_lt_sum_of_nonempty hpairs_ne hlt_pair).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have hrhs_le : (pairs.card : ℝ) * ((E : ℝ) ^ 2 / (45 * (P : ℝ))) ≤ (E : ℝ) / 3 := by
      have hm := mul_le_mul_of_nonneg_right hpairs_card (by positivity : 0 ≤ (E : ℝ) ^ 2 / (45 * (P : ℝ)))
      have heq : (15 * (P : ℝ) / (E : ℝ)) * ((E : ℝ) ^ 2 / (45 * (P : ℝ))) = (E : ℝ) / 3 := by
        field_simp [hE_pos.ne', hP_pos.ne']
        norm_num
      exact hm.trans_eq heq
    linarith [hS_large, hlt_sum, hrhs_le]
  rcases hex_pigeon with ⟨⟨L_star, K_star⟩, _, hfib_ge⟩
  have hfib_pos : 0 < (S_sf.filter (fun e => L e = L_star ∧ K e = K_star)).card := by
    have hlt : (0 : ℝ) < ((S_sf.filter (fun e => L e = L_star ∧ K e = K_star)).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hfib_ge
    exact Nat.cast_pos.mp hlt
  obtain ⟨e_w, he_w⟩ := Finset.card_pos.mp hfib_pos
  have he_m := Finset.mem_filter.mp he_w
  have he_b := hS_bound e_w he_m.1
  rw [he_m.2.1, he_m.2.2] at he_b
  exact ⟨L_star, K_star, he_b.1, he_b.2.1, he_b.2.2, hfib_ge⟩

/-! ## 2. Low-Shell 4-Way Constant-Band Pinch Synthesis (`0` Premises) -/

/-- **Low-Shell 4-Way Constant-Band / Monochromatic Pinch (`0` Premises, `#504`):**
Combines `#500`'s tall-vs-flat excursion dichotomy with `short_flat_excursion_same_length_weight_pigeonhole`
at the `[X₀, 35 * X₀]` density threshold `E_dense = (3 * c_h / log₂(35 / 2)) * P`:
1. Tall low-shell branch (`c_h * P ≤ ∑ h_e`): linear `Ω(P)` Pinsker KL collapse inside low shells.
2. Dense flat low-shell branch (`E_dense ≤ E`): `> E / 3` excursions have `h_e ≤ log₂(35 / 2)`
   (confined to `[X₀, 35 * X₀]`).
3. Moderate flat low-shell branch (`E < E_dense`): `≥ E² / (45 * P)` short-and-flat excursions share
   one monochromatic `(L_*, K_*)`. -/
theorem low_shell_flat_constant_band_or_monochromatic_pigeonhole_pinch
    {E P : ℕ} (hE : 1 ≤ E) (hP : 1 ≤ P)
    (L K : Fin E → ℕ) (hL : ∀ e, 1 ≤ L e) (hL_sum : ∑ e : Fin E, L e ≤ P)
    (hK : ∀ e, K e ≤ L e) (h : Fin E → ℝ) (hh_nn : ∀ e, 0 ≤ h e)
    (hh_skew : ∀ e : Fin E,
      h e * (Real.log 2 / Real.log 3) ≤ (L e : ℝ) * (Real.log 2 / Real.log 3) - (K e : ℝ))
    (hh_ret : ∀ e : Fin E, |(K e : ℝ) - (Real.log 2 / Real.log 3) * (L e : ℝ)| ≤ 2)
    {c_h : ℝ} (hch : 0 < c_h) :
    let p₀ := Real.log 2 / Real.log 3
    let S_sf := Finset.univ.filter (fun e : Fin E =>
      (L e : ℝ) ≤ 3 * (P : ℝ) / (E : ℝ) ∧ h e ≤ 3 * c_h * (P : ℝ) / (E : ℝ))
    let log35_2 := Real.log (35 / 2 : ℝ) / Real.log 2
    (((2 / Real.log 2) * (c_h * p₀) ^ 2) * (P : ℝ) ≤
      ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
        ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀)) ∨
    ((E : ℝ) / 3 < (S_sf.card : ℝ) ∧ (∀ e ∈ S_sf, h e ≤ log35_2)) ∨
    (∃ L_star K_star : ℕ, 1 ≤ L_star ∧ (L_star : ℝ) ≤ 3 * (P : ℝ) / (E : ℝ) ∧
      |(K_star : ℝ) - p₀ * (L_star : ℝ)| ≤ 2 ∧
      (E : ℝ) ^ 2 / (45 * (P : ℝ)) ≤
        ((S_sf.filter (fun e => L e = L_star ∧ K e = K_star)).card : ℝ)) := by
  intro p₀ S_sf log35_2
  rcases low_shell_tall_vs_flat_excursion_dichotomy hE hP L K hL hL_sum hK h hh_nn hh_skew hch with
    hkl | hsf
  · exact Or.inl hkl
  · right
    have hsf' : (E : ℝ) / 3 < (S_sf.card : ℝ) := hsf
    by_cases hdense : (3 * c_h / log35_2) * (P : ℝ) ≤ (E : ℝ)
    · left
      refine ⟨hsf', fun e he => ?_⟩
      have he_f := (Finset.mem_filter.mp he).2
      have hlog_pos : 0 < log35_2 := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
      have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE
      have hmul : 3 * c_h * (P : ℝ) ≤ log35_2 * (E : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hdense hlog_pos.le
        have heq : log35_2 * ((3 * c_h / log35_2) * (P : ℝ)) = 3 * c_h * (P : ℝ) := by
          field_simp [hlog_pos.ne']
        linarith
      have hdiv : 3 * c_h * (P : ℝ) / (E : ℝ) ≤ log35_2 := (div_le_iff₀ hE_pos).mpr hmul
      exact he_f.2.trans hdiv
    · right
      refine short_flat_excursion_same_length_weight_pigeonhole hE hP L K S_sf hsf' fun e he => ?_
      have he_f := (Finset.mem_filter.mp he).2
      exact ⟨hL e, he_f.1, hh_ret e⟩

/-- **Principal Declaration `#504` (`Track 73D`: Monochromatic `(L_*, K_*)` Pigeonhole & 4-Way Pinch):** -/
theorem low_shell_short_flat_monochromatic_pigeonhole_and_constant_band_pinch :
    (∀ {E P : ℕ}, 1 ≤ E → 1 ≤ P → ∀ (L K : Fin E → ℕ) (S_sf : Finset (Fin E)),
      (E : ℝ) / 3 < (S_sf.card : ℝ) →
      (∀ e ∈ S_sf, 1 ≤ L e ∧ (L e : ℝ) ≤ 3 * (P : ℝ) / (E : ℝ) ∧
        |(K e : ℝ) - (Real.log 2 / Real.log 3) * (L e : ℝ)| ≤ 2) →
      let p₀ := Real.log 2 / Real.log 3
      ∃ L_star K_star : ℕ, 1 ≤ L_star ∧ (L_star : ℝ) ≤ 3 * (P : ℝ) / (E : ℝ) ∧
        |(K_star : ℝ) - p₀ * (L_star : ℝ)| ≤ 2 ∧
        (E : ℝ) ^ 2 / (45 * (P : ℝ)) ≤
          ((S_sf.filter (fun e => L e = L_star ∧ K e = K_star)).card : ℝ)) ∧
    (∀ {E P : ℕ}, 1 ≤ E → 1 ≤ P → ∀ (L K : Fin E → ℕ),
      (∀ e, 1 ≤ L e) → (∑ e : Fin E, L e ≤ P) → (∀ e, K e ≤ L e) →
      ∀ (h : Fin E → ℝ), (∀ e, 0 ≤ h e) →
      (∀ e : Fin E,
        h e * (Real.log 2 / Real.log 3) ≤ (L e : ℝ) * (Real.log 2 / Real.log 3) - (K e : ℝ)) →
      (∀ e : Fin E, |(K e : ℝ) - (Real.log 2 / Real.log 3) * (L e : ℝ)| ≤ 2) →
      ∀ {c_h : ℝ}, 0 < c_h →
      let p₀ := Real.log 2 / Real.log 3
      let S_sf := Finset.univ.filter (fun e : Fin E =>
        (L e : ℝ) ≤ 3 * (P : ℝ) / (E : ℝ) ∧ h e ≤ 3 * c_h * (P : ℝ) / (E : ℝ))
      let log35_2 := Real.log (35 / 2 : ℝ) / Real.log 2
      (((2 / Real.log 2) * (c_h * p₀) ^ 2) * (P : ℝ) ≤
        ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
          ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀)) ∨
      ((E : ℝ) / 3 < (S_sf.card : ℝ) ∧ (∀ e ∈ S_sf, h e ≤ log35_2)) ∨
      (∃ L_star K_star : ℕ, 1 ≤ L_star ∧ (L_star : ℝ) ≤ 3 * (P : ℝ) / (E : ℝ) ∧
        |(K_star : ℝ) - p₀ * (L_star : ℝ)| ≤ 2 ∧
        (E : ℝ) ^ 2 / (45 * (P : ℝ)) ≤
          ((S_sf.filter (fun e => L e = L_star ∧ K e = K_star)).card : ℝ))) :=
  ⟨fun hE hP L K S_sf hSl hSb => short_flat_excursion_same_length_weight_pigeonhole hE hP L K S_sf hSl hSb,
   fun hE hP L K hL hLs hK h hh_nn hh_sk hh_ret _ hch =>
     low_shell_flat_constant_band_or_monochromatic_pigeonhole_pinch hE hP L K hL hLs hK h hh_nn hh_sk hh_ret hch⟩

end CollatzAnalytic.LowShellShortFlatMonochromaticPigeonholeAndConstantBandPinchCore

-- APAF Bioinformatics | LowShellShortFlatMonochromaticPigeonholeAndConstantBandPinchCore.lean | Approved | 2026-12-17
