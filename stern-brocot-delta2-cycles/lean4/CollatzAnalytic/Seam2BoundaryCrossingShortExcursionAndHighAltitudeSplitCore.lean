/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore
import CollatzAnalytic.Tier3ATwoSeamIsolationAndExitFreeCollapseCore

/-!
# Seam-2 Boundary-Crossing Short-Excursion & High-Altitude Split (`Track 82B`, `#534`)

Decomposes `GlobalCycleNonDeepExcursionReturnSeam` unconditionally (`0` extra hypotheses) using
`E_above := {t < S | 35 * x_min < x_t}` and `E_exit := hoverExitSet S x_min 1 35`:
1. **`seam2_exterior_or_boundary_exit_mass_lower_bound`:**
   `(I_deep.card : ℝ) < (1 / 2) * S` implies `(1 / 2) * S < E_above.card + W_box * E_exit.card`.
2. **`boundary_exit_entry_cap_53_xmin` & `short_excursion_above_35_peak_bound`:**
   Any exit step `x ≤ 35 * x_min` enters at `iterShortcut 1 x ≤ 53 * x_min`, and every excursion of
   length `L_e ≤ 2 * W_box` obeys the polynomial ceiling `(53 * C_x) * S^(201/100 + 2 * C_box)`.
3. **`seam2a_short_excursion_pigeonhole`:**
   When `E_above.card < (1 / 4) * S` and `(1 / 4) * S < W_box * E_exit.card`, pairwise disjointness of
   open excursions above `35 * x_min` yields `E_short ⊆ E_exit` with `S / (8 * W_box) ≤ E_short.card`
   and all excursion lengths `≤ 2 * W_box`.
4. **`Seam2A_ShortPolynomialPeakExcursions`, `Seam2B_MacroscopicHighAltitudeResidence`, & `#534`:**
   Reduces `GlobalCycleNonDeepExcursionReturnSeam` cleanly to `Seam2A ∧ Seam2B`.
-/

namespace CollatzAnalytic.Seam2BoundaryCrossingShortExcursionAndHighAltitudeSplitCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CompositeModulusSkewProductAndCRTBase
open CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore
open CollatzAnalytic.Tier3AFrontierProblem
open CollatzAnalytic.Tier3ATwoSeamIsolationAndExitFreeCollapseCore

/-! ## 1. Exterior / Boundary-Exit Mass Lower Bound (`0` Premises) -/

/-- Exact `W_box`-horizon near-exit count: every point of `hoverBandSet S x_min 1 35 \ I_deep`
exits `[x_min, 35 * x_min]` within `< W_box` steps, yielding `(I_hov \ I_deep).card ≤ E_exit.card * W_box`. -/
lemma hoverBand_diff_deep_card_le_exit_mul_box (W : FrontierCycleWitness) :
    let W_box := hoverBoxScale W.x_min 35 + 128
    let I_hov := hoverBandSet W.S W.x_min 1 35
    let I_deep := (Finset.range W.S).filter (fun t =>
      ∀ j < W_box, (W.x_min : ℝ) ≤ (iterShortcut (t + j) W.x_min : ℝ) ∧
        (iterShortcut (t + j) W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ))
    let E_exit := hoverExitSet W.S W.x_min 1 35
    (I_hov \ I_deep).card ≤ E_exit.card * W_box := by
  intro W_box I_hov I_deep E_exit
  let I_near := I_hov \ I_deep
  have hex_j : ∀ t ∈ I_near, ∃ j : ℕ, 1 ≤ j ∧ j < W_box ∧ (t + j - 1) % W.S ∈ E_exit := fun t ht => by
    have ht_mem := Finset.mem_sdiff.mp ht
    have ht_band := (Finset.mem_filter.mp ht_mem.1).2
    have hbad : ∃ j < W_box, ¬ ((W.x_min : ℝ) ≤ (iterShortcut (t + j) W.x_min : ℝ) ∧
        (iterShortcut (t + j) W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ)) := by
      by_contra hnone
      push Not at hnone
      exact ht_mem.2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht_mem.1).1, hnone⟩)
    let j := Nat.find hbad
    have hj_spec := Nat.find_spec hbad
    have hj1 : 1 ≤ j := by
      by_contra hj0
      have hjz : j = 0 := by omega
      have hj2' : ¬ ((W.x_min : ℝ) ≤ (iterShortcut (t + j) W.x_min : ℝ) ∧
          (iterShortcut (t + j) W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ)) := hj_spec.2
      rw [hjz, add_zero] at hj2'
      exact absurd ⟨by simpa [one_mul] using ht_band.1, ht_band.2⟩ hj2'
    have hj_prev : ∀ i < j, (W.x_min : ℝ) ≤ (iterShortcut (t + i) W.x_min : ℝ) ∧
        (iterShortcut (t + i) W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ) := fun i hi => by
      by_contra hnot
      exact Nat.find_min hbad hi ⟨by omega, hnot⟩
    refine ⟨j, hj1, hj_spec.1, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ W.hS), ?_⟩, ?_⟩⟩
    · rw [← iterShortcut_periodic_mod W.hcyc (t + j - 1), show t + j - 1 = t + (j - 1) by omega, one_mul]
      exact hj_prev (j - 1) (by omega)
    · intro hnext
      have hn2 := (Finset.mem_filter.mp hnext).2
      have hmod_next : ((t + j - 1) % W.S + 1) % W.S = (t + j) % W.S := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show t + j - 1 + 1 = t + j by omega]
      rw [hmod_next, ← iterShortcut_periodic_mod W.hcyc (t + j), one_mul] at hn2
      exact hj_spec.2 hn2
  let phi : ℕ → ℕ × ℕ := fun t =>
    if h : t ∈ I_near then let j := (hex_j t h).choose; ((t + j - 1) % W.S, j - 1) else (0, 0)
  have hmaps : Set.MapsTo phi (I_near : Set ℕ)
      ((E_exit ×ˢ Finset.range W_box : Finset (ℕ × ℕ)) : Set _) := fun t ht => by
    have ht' := Finset.mem_coe.mp ht
    simp only [phi, ht', ↓reduceDIte]
    rcases (hex_j t ht').choose_spec with ⟨hj1, hj_lt, he_mem⟩
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨he_mem, Finset.mem_range.mpr (by omega)⟩)
  have hinj : Set.InjOn phi (I_near : Set ℕ) := fun t₁ ht1 t₂ ht2 heq => by
    have ht1' := Finset.mem_coe.mp ht1
    have ht2' := Finset.mem_coe.mp ht2
    simp only [phi, ht1', ht2', ↓reduceDIte] at heq
    have ht1_lt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht1').1).1
    have ht2_lt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht2').1).1
    set j₁ := (hex_j t₁ ht1').choose
    set j₂ := (hex_j t₂ ht2').choose
    have hj1 := (hex_j t₁ ht1').choose_spec.1
    have hj2 := (hex_j t₂ ht2').choose_spec.1
    have hj_eq : j₁ - 1 = j₂ - 1 := congrArg Prod.snd heq
    have hmod1 : (t₁ + (j₁ - 1)) % W.S = (t₂ + (j₁ - 1)) % W.S := by
      have he_mod : (t₁ + j₁ - 1) % W.S = (t₂ + j₂ - 1) % W.S := congrArg Prod.fst heq
      rwa [show t₁ + (j₁ - 1) = t₁ + j₁ - 1 by omega, show t₂ + (j₁ - 1) = t₂ + j₂ - 1 by omega]
    have hdvdS : (W.S : ℤ) ∣ ((t₁ : ℤ) - t₂) := by
      apply Int.dvd_of_emod_eq_zero
      have hsub := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
        (by exact_mod_cast hmod1 :
          (((t₁ + (j₁ - 1) : ℕ) : ℤ) % W.S) = (((t₂ + (j₁ - 1) : ℕ) : ℤ) % W.S))
      push_cast at hsub
      simpa [show (t₁ : ℤ) + (j₁ - 1) - ((t₂ : ℤ) + (j₁ - 1)) = (t₁ : ℤ) - t₂ by ring] using hsub
    obtain ⟨q, hq⟩ := hdvdS
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero] at hq; omega
    · have h1 : (W.S : ℤ) ≤ |((t₁ : ℤ) - t₂)| := by
        rw [hq, abs_mul, abs_of_pos (by exact_mod_cast W.hS)]
        exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hq0)
      have h2 : |((t₁ : ℤ) - t₂)| < (W.S : ℤ) := by rw [abs_lt]; constructor <;> omega
      linarith
  exact (Finset.card_le_card_of_injOn phi hmaps hinj).trans (by rw [Finset.card_product, Finset.card_range])

/-- **Exterior or Boundary-Exit Mass Lower Bound (`0` Premises):**
Any non-deep witness `(I_deep.card : ℝ) < (1 / 2) * S` satisfies
`(1 / 2) * S < E_above.card + W_box * E_exit.card`. -/
theorem seam2_exterior_or_boundary_exit_mass_lower_bound (W : FrontierCycleWitness)
    (hlt : (((Finset.range W.S).filter (fun t =>
      ∀ j < hoverBoxScale W.x_min 35 + 128,
        (W.x_min : ℝ) ≤ (iterShortcut (t + j) W.x_min : ℝ) ∧
        (iterShortcut (t + j) W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ))).card : ℝ) < (1 / 2 : ℝ) * (W.S : ℝ)) :
    let W_box := hoverBoxScale W.x_min 35 + 128
    let E_above := (Finset.range W.S).filter (fun t =>
      35 * (W.x_min : ℝ) < (iterShortcut t W.x_min : ℝ))
    let E_exit := hoverExitSet W.S W.x_min 1 35
    (1 / 2 : ℝ) * (W.S : ℝ) < (E_above.card : ℝ) + (W_box : ℝ) * (E_exit.card : ℝ) := by
  intro W_box E_above E_exit
  let I_hov := hoverBandSet W.S W.x_min 1 35
  let I_deep := (Finset.range W.S).filter (fun t =>
    ∀ j < W_box, (W.x_min : ℝ) ≤ (iterShortcut (t + j) W.x_min : ℝ) ∧
      (iterShortcut (t + j) W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ))
  have hcov : Finset.range W.S ⊆ E_above ∪ I_hov := fun t ht => by
    have ht_lt : t ∈ Finset.range W.S := ht
    have hmin_t : (W.x_min : ℝ) ≤ (iterShortcut t W.x_min : ℝ) := by exact_mod_cast W.hmin t
    by_cases hab : 35 * (W.x_min : ℝ) < (iterShortcut t W.x_min : ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht_lt, hab⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht_lt, by simpa [one_mul] using hmin_t, not_lt.mp hab⟩)
  have hS_le : W.S ≤ E_above.card + I_hov.card := by
    calc W.S = (Finset.range W.S).card := (Finset.card_range W.S).symm
      _ ≤ (E_above ∪ I_hov).card := Finset.card_le_card hcov
      _ ≤ E_above.card + I_hov.card := Finset.card_union_le _ _
  have hdeep_sub : I_deep ⊆ I_hov := fun t ht => by
    have hm := Finset.mem_filter.mp ht
    have h0 := hm.2 0 (by dsimp [W_box]; omega)
    rw [add_zero] at h0
    exact Finset.mem_filter.mpr ⟨hm.1, by simpa [one_mul] using h0⟩
  have hI_split : I_hov.card = (I_hov \ I_deep).card + I_deep.card := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hdeep_sub]
  have hnear : (I_hov \ I_deep).card ≤ E_exit.card * W_box :=
    hoverBand_diff_deep_card_le_exit_mul_box W
  have htot : W.S ≤ E_above.card + E_exit.card * W_box + I_deep.card := by omega
  have htotR : (W.S : ℝ) ≤ (E_above.card : ℝ) + (W_box : ℝ) * (E_exit.card : ℝ) + (I_deep.card : ℝ) := by
    exact_mod_cast (by simpa [mul_comm (E_exit.card) W_box] using htot)
  linarith

/-! ## 2. Entry Cap `53 * x_min` & Polynomial Peak Ceiling (`0` Premises) -/

/-- Any step `x ≤ 35 * x_min` (`1 ≤ x_min`) exits in one shortcut step to `iterShortcut 1 x ≤ 53 * x_min`. -/
theorem boundary_exit_entry_cap_53_xmin {x_min x : ℕ} (hx1 : 1 ≤ x_min)
    (hx_ub : (x : ℝ) ≤ 35 * (x_min : ℝ)) :
    (iterShortcut 1 x : ℝ) ≤ 53 * (x_min : ℝ) := by
  have hxN : x ≤ 35 * x_min := by exact_mod_cast hx_ub
  have h1N : iterShortcut 1 x ≤ 53 * x_min := by
    change shortcutStep x ≤ 53 * x_min
    unfold shortcutStep
    split_ifs <;> omega
  exact_mod_cast h1N

private lemma iterShortcut_le_two_pow_mul_aux (j y : ℕ) :
    iterShortcut j y ≤ 2 ^ j * y := by
  induction j generalizing y with
  | zero => simp [iterShortcut]
  | succ j ih =>
      rw [iterShortcut]
      have hst : shortcutStep y ≤ 2 * y := by
        unfold shortcutStep
        split_ifs <;> omega
      calc iterShortcut j (shortcutStep y)
          ≤ 2 ^ j * shortcutStep y := ih (shortcutStep y)
        _ ≤ 2 ^ j * (2 * y) := Nat.mul_le_mul_left _ hst
        _ = 2 ^ (j + 1) * y := by rw [pow_succ']; ring

/-- Any excursion starting from `iterShortcut t x_min ≤ 35 * x_min` satisfies
`iterShortcut (t + 1 + j) x_min ≤ 53 * x_min * 2^j`, and whenever `x_min ≤ C_x * S^(201/100)`,
`W_box ≤ C_box * log₂ S`, and `j ≤ 2 * W_box`, it stays below `(53 * C_x) * S^(201/100 + 2 * C_box)`. -/
theorem short_excursion_above_35_peak_bound {S x_min t W_box j : ℕ} {C_x C_box : ℝ}
    (hS2 : 2 ≤ S) (hx1 : 1 ≤ x_min) (hCx : 1 ≤ C_x) (hCbox : 0 < C_box)
    (hxt : (iterShortcut t x_min : ℝ) ≤ 35 * (x_min : ℝ))
    (hxmin_bd : (x_min : ℝ) ≤ C_x * (S : ℝ) ^ (201 / 100 : ℝ))
    (hbox_bd : (W_box : ℝ) ≤ C_box * (Real.log (S : ℝ) / Real.log 2))
    (hj_le : j ≤ 2 * W_box) :
    (iterShortcut (t + 1 + j) x_min : ℝ) ≤ 53 * (x_min : ℝ) * (2 : ℝ) ^ j ∧
    (iterShortcut (t + 1 + j) x_min : ℝ) ≤ (53 * C_x) * (S : ℝ) ^ (201 / 100 + 2 * C_box) := by
  have hstep1 := boundary_exit_entry_cap_53_xmin hx1 hxt
  have hstep1' : (iterShortcut (t + 1) x_min : ℝ) ≤ 53 * (x_min : ℝ) := by
    rw [iterShortcut_add t 1 x_min]
    exact hstep1
  have h2pow : (iterShortcut (t + 1 + j) x_min : ℝ) ≤ (2 : ℝ) ^ j * (iterShortcut (t + 1) x_min : ℝ) := by
    rw [iterShortcut_add (t + 1) j x_min]
    exact_mod_cast iterShortcut_le_two_pow_mul_aux j (iterShortcut (t + 1) x_min)
  have h53_pow : (iterShortcut (t + 1 + j) x_min : ℝ) ≤ 53 * (x_min : ℝ) * (2 : ℝ) ^ j := by
    calc (iterShortcut (t + 1 + j) x_min : ℝ)
        ≤ (2 : ℝ) ^ j * (iterShortcut (t + 1) x_min : ℝ) := h2pow
      _ ≤ (2 : ℝ) ^ j * (53 * (x_min : ℝ)) := mul_le_mul_of_nonneg_left hstep1' (by positivity)
      _ = 53 * (x_min : ℝ) * (2 : ℝ) ^ j := by ring
  refine ⟨h53_pow, ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hS_ge2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS2
  have hlS : 0 < Real.log (S : ℝ) := Real.log_pos (by linarith)
  have hj_log : (j : ℝ) ≤ (2 * C_box) * (Real.log (S : ℝ) / Real.log 2) := by
    have hjR : (j : ℝ) ≤ 2 * (W_box : ℝ) := by exact_mod_cast hj_le
    linarith [mul_le_mul_of_nonneg_left hbox_bd (by norm_num : (0 : ℝ) ≤ 2)]
  have h2j_le_S : (2 : ℝ) ^ j ≤ (S : ℝ) ^ (2 * C_box) := by
    rw [← Real.rpow_natCast (2 : ℝ) j]
    calc (2 : ℝ) ^ (j : ℝ)
        ≤ (2 : ℝ) ^ ((2 * C_box) * (Real.log (S : ℝ) / Real.log 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hj_log
      _ = (S : ℝ) ^ (2 * C_box) := by
          rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hS_pos]
          congr 1; field_simp [hl2.ne']
  have hS201_nn : 0 ≤ (S : ℝ) ^ (201 / 100 : ℝ) := (Real.rpow_pos_of_pos hS_pos _).le
  have hx_mul : 53 * (x_min : ℝ) * (2 : ℝ) ^ j ≤
      (53 * C_x) * ((S : ℝ) ^ (201 / 100 : ℝ) * (S : ℝ) ^ (2 * C_box)) := by
    calc 53 * (x_min : ℝ) * (2 : ℝ) ^ j
        ≤ 53 * (C_x * (S : ℝ) ^ (201 / 100 : ℝ)) * (2 : ℝ) ^ j := by
          gcongr
      _ ≤ 53 * (C_x * (S : ℝ) ^ (201 / 100 : ℝ)) * (S : ℝ) ^ (2 * C_box) := by
          gcongr
      _ = (53 * C_x) * ((S : ℝ) ^ (201 / 100 : ℝ) * (S : ℝ) ^ (2 * C_box)) := by ring
  rw [← Real.rpow_add hS_pos] at hx_mul
  exact h53_pow.trans hx_mul

/-! ## 3. Disjoint Excursion Return Times & Markov Short-Excursion Pigeonhole (`0` Premises) -/

/-- Exact return-excursion lengths `L_ret : ℕ → ℕ` and pairwise disjoint open excursions above `35 * x_min`:
if `E_above.card < (1 / 4) * S` and `(1 / 4) * S < W_box * E_exit.card`, then the short-excursion filter
`E_short := E_exit.filter (fun t => L_ret t ≤ 2 * W_box)` satisfies `S / (8 * W_box) ≤ E_short.card`. -/
theorem seam2a_short_excursion_pigeonhole (W : FrontierCycleWitness)
    (h_abv : (((Finset.range W.S).filter (fun t =>
      35 * (W.x_min : ℝ) < (iterShortcut t W.x_min : ℝ))).card : ℝ) < (1 / 4 : ℝ) * (W.S : ℝ))
    (h_exit : (1 / 4 : ℝ) * (W.S : ℝ) <
      ((hoverBoxScale W.x_min 35 + 128 : ℕ) : ℝ) * ((hoverExitSet W.S W.x_min 1 35).card : ℝ)) :
    let W_box := hoverBoxScale W.x_min 35 + 128
    let E_exit := hoverExitSet W.S W.x_min 1 35
    ∃ (E_short : Finset ℕ) (L_ret : ℕ → ℕ),
      E_short ⊆ E_exit ∧
      (W.S : ℝ) / (8 * (W_box : ℝ)) ≤ (E_short.card : ℝ) ∧
      (∀ t₁ ∈ E_short, ∀ t₂ ∈ E_short, ∀ j₁ < L_ret t₁, ∀ j₂ < L_ret t₂,
        (t₁ + 1 + j₁) % W.S = (t₂ + 1 + j₂) % W.S → t₁ = t₂ ∧ j₁ = j₂) ∧
      ∀ t ∈ E_short,
        1 ≤ L_ret t ∧ L_ret t ≤ 2 * W_box ∧
        (∀ j < L_ret t, 35 * (W.x_min : ℝ) < (iterShortcut (t + 1 + j) W.x_min : ℝ)) ∧
        (iterShortcut (t + 1 + L_ret t) W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ) := by
  intro W_box E_exit
  let E_above := (Finset.range W.S).filter (fun t => 35 * (W.x_min : ℝ) < (iterShortcut t W.x_min : ℝ))
  have hex_ret : ∀ t : ℕ, t ∈ E_exit →
      ∃ k : ℕ, 1 ≤ k ∧ (iterShortcut (t + k) W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ) := fun t ht => by
    have ht_band := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    refine ⟨W.S, W.hS, ?_⟩
    rw [iterShortcut_periodic_mod W.hcyc (t + W.S), show (t + W.S) % W.S = t % W.S by simp,
      ← iterShortcut_periodic_mod W.hcyc t]
    exact ht_band.2
  let k_ret : ℕ → ℕ := fun t =>
    if h : t ∈ E_exit then Nat.find (hex_ret t h) else 1
  let L_ret : ℕ → ℕ := fun t => k_ret t - 1
  have hk_spec : ∀ t (ht : t ∈ E_exit),
      2 ≤ k_ret t ∧ k_ret t ≤ W.S ∧
      (∀ j < L_ret t, 35 * (W.x_min : ℝ) < (iterShortcut (t + 1 + j) W.x_min : ℝ)) ∧
      (iterShortcut (t + 1 + L_ret t) W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ) := by
    intro t ht
    have hsp := Nat.find_spec (hex_ret t ht)
    have hleS : Nat.find (hex_ret t ht) ≤ W.S := by
      apply Nat.find_min'
      have ht_band := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
      refine ⟨W.hS, ?_⟩
      rw [iterShortcut_periodic_mod W.hcyc (t + W.S), show (t + W.S) % W.S = t % W.S by simp,
        ← iterShortcut_periodic_mod W.hcyc t]
      exact ht_band.2
    have hk_ne1 : Nat.find (hex_ret t ht) ≠ 1 := by
      intro hk1
      have h1 := hsp.2
      rw [hk1] at h1
      have hnot := (Finset.mem_filter.mp ht).2
      apply hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ W.hS), ?_, ?_⟩
      · simpa [one_mul] using (by exact_mod_cast W.hmin ((t + 1) % W.S))
      · rw [← iterShortcut_periodic_mod W.hcyc (t + 1)]
        exact h1
    have hk2 : 2 ≤ k_ret t := by simp only [k_ret, ht, ↓reduceDIte]; omega
    have hk_le : k_ret t ≤ W.S := by simp only [k_ret, ht, ↓reduceDIte]; exact hleS
    have hgt : ∀ j < L_ret t, 35 * (W.x_min : ℝ) < (iterShortcut (t + 1 + j) W.x_min : ℝ) := fun j hj => by
      have hj_lt : 1 + j < Nat.find (hex_ret t ht) := by
        dsimp [L_ret, k_ret] at hj; simp only [ht, ↓reduceDIte] at hj; omega
      by_contra hle
      have hmin := Nat.find_min (hex_ret t ht) hj_lt
      push Not at hle
      apply hmin
      refine ⟨by omega, ?_⟩
      simpa [add_assoc] using hle
    have hret : (iterShortcut (t + 1 + L_ret t) W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ) := by
      have hid : t + 1 + L_ret t = t + k_ret t := by dsimp [L_ret]; omega
      rw [hid]; simp only [k_ret, ht, ↓reduceDIte]; exact hsp.2
    exact ⟨hk2, hk_le, hgt, hret⟩
  have hdisj : ∀ t₁ ∈ E_exit, ∀ t₂ ∈ E_exit, ∀ j₁ < L_ret t₁, ∀ j₂ < L_ret t₂,
      (t₁ + 1 + j₁) % W.S = (t₂ + 1 + j₂) % W.S → t₁ = t₂ ∧ j₁ = j₂ := by
    intro t₁ ht1 t₂ ht2 j₁ hj1 j₂ hj2 hmod
    wlog hj_le : j₁ ≤ j₂ generalizing t₁ t₂ j₁ j₂
    · have hsw := this t₂ ht2 t₁ ht1 j₂ hj2 j₁ hj1 hmod.symm (by omega)
      exact ⟨hsw.1.symm, hsw.2.symm⟩
    have ht1_lt : t₁ < W.S := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht1).1).1
    have ht2_lt : t₂ < W.S := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht2).1).1
    by_cases heq_j : j₁ = j₂
    · subst heq_j
      have hdvd : (W.S : ℤ) ∣ ((t₁ : ℤ) - t₂) := by
        apply Int.dvd_of_emod_eq_zero
        have hsub := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
          (by exact_mod_cast hmod : (((t₁ + 1 + j₁ : ℕ) : ℤ) % W.S) = (((t₂ + 1 + j₁ : ℕ) : ℤ) % W.S))
        push_cast at hsub
        simpa [show (t₁ : ℤ) + 1 + j₁ - (t₂ + 1 + j₁) = (t₁ : ℤ) - t₂ by ring] using hsub
      obtain ⟨q, hq⟩ := hdvd
      by_cases hq0 : q = 0
      · rw [hq0, mul_zero] at hq; exact ⟨by omega, rfl⟩
      · have h1 : (W.S : ℤ) ≤ |((t₁ : ℤ) - t₂)| := by
          rw [hq, abs_mul, abs_of_pos (by exact_mod_cast W.hS)]
          exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hq0)
        have h2 : |((t₁ : ℤ) - t₂)| < (W.S : ℤ) := by rw [abs_lt]; constructor <;> omega
        omega
    · have hδ_pos : 1 ≤ j₂ - j₁ := by omega
      have hδ_lt : j₂ - j₁ - 1 < L_ret t₂ := by omega
      have hmod_t1 : t₁ % W.S = (t₂ + 1 + (j₂ - j₁ - 1)) % W.S := by
        have hsub := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
          (by exact_mod_cast hmod :
            (((t₁ + 1 + j₁ : ℕ) : ℤ) % W.S) = (((t₂ + 1 + j₂ : ℕ) : ℤ) % W.S))
        have hid : (t₁ : ℤ) - ((t₂ + 1 + (j₂ - j₁ - 1) : ℕ) : ℤ) =
            ((t₁ + 1 + j₁ : ℕ) : ℤ) - ((t₂ + 1 + j₂ : ℕ) : ℤ) := by omega
        rw [← hid] at hsub
        exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub
      have ht1_band : (iterShortcut t₁ W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp ht1).1).2.2
      rw [iterShortcut_periodic_mod W.hcyc t₁, hmod_t1,
        ← iterShortcut_periodic_mod W.hcyc (t₂ + 1 + (j₂ - j₁ - 1))] at ht1_band
      have hgt2 := (hk_spec t₂ ht2).2.2.1 (j₂ - j₁ - 1) hδ_lt
      linarith
  let Pairs : Finset (Σ _ : ℕ, ℕ) := E_exit.sigma (fun t => Finset.range (L_ret t))
  let psi : (Σ _ : ℕ, ℕ) → ℕ := fun p => (p.1 + 1 + p.2) % W.S
  have hmaps_abv : Set.MapsTo psi (Pairs : Set (Σ _ : ℕ, ℕ)) (E_above : Set ℕ) := fun p hp => by
    have hmem := Finset.mem_sigma.mp (Finset.mem_coe.mp hp)
    have hgt := (hk_spec p.1 hmem.1).2.2.1 p.2 (Finset.mem_range.mp hmem.2)
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ W.hS), ?_⟩)
    dsimp only [psi]
    rwa [← iterShortcut_periodic_mod W.hcyc (p.1 + 1 + p.2)]
  have hinj_abv : Set.InjOn psi (Pairs : Set (Σ _ : ℕ, ℕ)) := fun p₁ hp1 p₂ hp2 heq => by
    have hm1 := Finset.mem_sigma.mp (Finset.mem_coe.mp hp1)
    have hm2 := Finset.mem_sigma.mp (Finset.mem_coe.mp hp2)
    obtain ⟨ht_eq, hj_eq⟩ := hdisj p₁.1 hm1.1 p₂.1 hm2.1 p₁.2 (Finset.mem_range.mp hm1.2)
      p₂.2 (Finset.mem_range.mp hm2.2) heq
    cases p₁; cases p₂; dsimp at ht_eq hj_eq; subst ht_eq; subst hj_eq; rfl
  have hsum_le : ∑ t ∈ E_exit, L_ret t ≤ E_above.card := by
    have hcard_sig : Pairs.card = ∑ t ∈ E_exit, L_ret t := by
      simp [Pairs, Finset.card_sigma]
    rw [← hcard_sig]
    exact Finset.card_le_card_of_injOn psi hmaps_abv hinj_abv
  let E_short := E_exit.filter (fun t => L_ret t ≤ 2 * W_box)
  let E_long := E_exit \ E_short
  have hlong_sum : E_long.card * (2 * W_box) ≤ E_above.card := by
    have hlow : ∑ _t ∈ E_long, (2 * W_box) ≤ ∑ t ∈ E_long, L_ret t := by
      refine Finset.sum_le_sum fun t ht => ?_
      have ht_mem := Finset.mem_sdiff.mp ht
      have hnot : ¬ L_ret t ≤ 2 * W_box := fun h => ht_mem.2 (Finset.mem_filter.mpr ⟨ht_mem.1, h⟩)
      omega
    have hsub : ∑ t ∈ E_long, L_ret t ≤ ∑ t ∈ E_exit, L_ret t :=
      Finset.sum_le_sum_of_subset (Finset.sdiff_subset)
    simpa [Finset.sum_const, smul_eq_mul] using hlow.trans (hsub.trans hsum_le)
  have hWbox_pos : (0 : ℝ) < (W_box : ℝ) := by
    exact_mod_cast (by dsimp [W_box]; omega : 0 < W_box)
  have hlong_R : (E_long.card : ℝ) * (2 * (W_box : ℝ)) ≤ (E_above.card : ℝ) := by
    exact_mod_cast hlong_sum
  have hsplit_card : E_exit.card = E_long.card + E_short.card := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
      Finset.sdiff_union_of_subset (Finset.filter_subset _ _)]
  have hshort_large : (W.S : ℝ) / (8 * (W_box : ℝ)) ≤ (E_short.card : ℝ) := by
    have hlong_lt_half : 2 * (E_long.card : ℝ) < (E_exit.card : ℝ) := by
      have hmul : (E_long.card : ℝ) * (2 * (W_box : ℝ)) < (W_box : ℝ) * (E_exit.card : ℝ) :=
        hlong_R.trans_lt (h_abv.trans h_exit)
      nlinarith
    have hshort_gt_half : (E_exit.card : ℝ) < 2 * (E_short.card : ℝ) := by
      have hR : (E_exit.card : ℝ) = (E_long.card : ℝ) + (E_short.card : ℝ) := by exact_mod_cast hsplit_card
      linarith
    have hWshort : (W.S : ℝ) < 8 * (W_box : ℝ) * (E_short.card : ℝ) := by
      have hmul : (W_box : ℝ) * (E_exit.card : ℝ) ≤ (W_box : ℝ) * (2 * (E_short.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hshort_gt_half.le hWbox_pos.le
      linarith
    exact (div_le_iff₀ (by positivity : 0 < 8 * (W_box : ℝ))).mpr (by linarith)
  refine ⟨E_short, L_ret, Finset.filter_subset _ _, hshort_large, ?_, ?_⟩
  · intro t₁ ht1 t₂ ht2 j₁ hj1 j₂ hj2 heq
    exact hdisj t₁ (Finset.mem_filter.mp ht1).1 t₂ (Finset.mem_filter.mp ht2).1 j₁ hj1 j₂ hj2 heq
  · intro t ht
    have htm := Finset.mem_filter.mp ht
    have hk := hk_spec t htm.1
    exact ⟨by dsimp [L_ret]; omega, htm.2, hk.2.2.1, hk.2.2.2⟩

/-! ## 4. `Seam2A` / `Seam2B` Definitions & Principal Declaration `#534` -/

/-- **Seam 2A (`Seam2A_ShortPolynomialPeakExcursions`):**
Rules out non-deep `FrontierCycleWitness` orbits with `< S / 4` exterior steps above `35 * x_min`
and `≥ S / (8 * W_box)` pairwise-disjoint short return excursions (`1 ≤ L_e ≤ 2 * W_box`) bounded by
the explicit polynomial peak `(53 * C_x) * S^(201/100 + 2 * C_box)`. -/
def Seam2A_ShortPolynomialPeakExcursions : Prop :=
  ∀ C_x C_box c_rad : ℝ, 1 ≤ C_x → 0 < C_box → 0 < c_rad →
    ¬ ∃ W : FrontierCycleWitness,
      let m := onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1))
      let W_box := hoverBoxScale W.x_min 35 + 128
      let E_above := (Finset.range W.S).filter (fun t =>
        35 * (W.x_min : ℝ) < (iterShortcut t W.x_min : ℝ))
      let E_exit := hoverExitSet W.S W.x_min 1 35
      2 ≤ W.S ∧
      (W.x_min : ℝ) ≤ C_x * (W.S : ℝ) ^ (201 / 100 : ℝ) ∧
      (W_box : ℝ) ≤ C_box * (Real.log (W.S : ℝ) / Real.log 2) ∧
      c_rad * ((2 : ℝ) ^ W.S) ^ (100 / 101 : ℝ) ≤ (radNat (2 ^ W.S - 3 ^ m) : ℝ) ∧
      (E_above.card : ℝ) < (1 / 4 : ℝ) * (W.S : ℝ) ∧
      ∃ (E_short : Finset ℕ) (L_e : ℕ → ℕ), E_short ⊆ E_exit ∧
        (W.S : ℝ) / (8 * (W_box : ℝ)) ≤ (E_short.card : ℝ) ∧
        (∀ t₁ ∈ E_short, ∀ t₂ ∈ E_short, ∀ j₁ < L_e t₁, ∀ j₂ < L_e t₂,
          (t₁ + 1 + j₁) % W.S = (t₂ + 1 + j₂) % W.S → t₁ = t₂ ∧ j₁ = j₂) ∧
        ∀ t ∈ E_short, 1 ≤ L_e t ∧ L_e t ≤ 2 * W_box ∧
          (∀ j < L_e t, 35 * (W.x_min : ℝ) < (iterShortcut (t + 1 + j) W.x_min : ℝ) ∧
            (iterShortcut (t + 1 + j) W.x_min : ℝ) ≤
              (53 * C_x) * (W.S : ℝ) ^ (201 / 100 + 2 * C_box)) ∧
          (iterShortcut (t + 1 + L_e t) W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ)

/-- **Seam 2B (`Seam2B_MacroscopicHighAltitudeResidence`):**
Rules out `FrontierCycleWitness` orbits spending at least `S / 4` steps strictly above `35 * x_min`
at the Track 80A sharp scales. -/
def Seam2B_MacroscopicHighAltitudeResidence : Prop :=
  ∀ C_x C_box c_rad : ℝ, 1 ≤ C_x → 0 < C_box → 0 < c_rad →
    ¬ ∃ W : FrontierCycleWitness,
      let m := onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1))
      let W_box := hoverBoxScale W.x_min 35 + 128
      let E_above := (Finset.range W.S).filter (fun t =>
        35 * (W.x_min : ℝ) < (iterShortcut t W.x_min : ℝ))
      2 ≤ W.S ∧
      (W.x_min : ℝ) ≤ C_x * (W.S : ℝ) ^ (201 / 100 : ℝ) ∧
      (W_box : ℝ) ≤ C_box * (Real.log (W.S : ℝ) / Real.log 2) ∧
      c_rad * ((2 : ℝ) ^ W.S) ^ (100 / 101 : ℝ) ≤ (radNat (2 ^ W.S - 3 ^ m) : ℝ) ∧
      (1 / 4 : ℝ) * (W.S : ℝ) ≤ (E_above.card : ℝ)

/-- **Principal Declaration `#534` (`Track 82B`: Seam-2 Boundary-Crossing & High-Altitude Split):**
Unconditionally splits `GlobalCycleNonDeepExcursionReturnSeam` into
`Seam2A_ShortPolynomialPeakExcursions` and `Seam2B_MacroscopicHighAltitudeResidence`. -/
theorem seam2_boundary_crossing_short_excursion_and_high_altitude_split :
    Seam2A_ShortPolynomialPeakExcursions →
    Seam2B_MacroscopicHighAltitudeResidence →
    GlobalCycleNonDeepExcursionReturnSeam := by
  intro h2a h2b C_x C_box c_rad hCx1 hCbox_pos hcrad_pos
  rintro ⟨W, hS2, hxmin, hbox, hradW, hlt⟩
  by_cases h_hi : (1 / 4 : ℝ) * (W.S : ℝ) ≤
      (((Finset.range W.S).filter (fun t =>
        35 * (W.x_min : ℝ) < (iterShortcut t W.x_min : ℝ))).card : ℝ)
  · exact h2b C_x C_box c_rad hCx1 hCbox_pos hcrad_pos ⟨W, hS2, hxmin, hbox, hradW, h_hi⟩
  · have h_abv : (((Finset.range W.S).filter (fun t =>
        35 * (W.x_min : ℝ) < (iterShortcut t W.x_min : ℝ))).card : ℝ) < (1 / 4 : ℝ) * (W.S : ℝ) :=
      lt_of_not_ge h_hi
    have hmass := seam2_exterior_or_boundary_exit_mass_lower_bound W hlt
    have h_exit : (1 / 4 : ℝ) * (W.S : ℝ) <
        ((hoverBoxScale W.x_min 35 + 128 : ℕ) : ℝ) * ((hoverExitSet W.S W.x_min 1 35).card : ℝ) := by
      linarith
    obtain ⟨E_short, L_ret, hsub, hcard, hdisj, hret_spec⟩ :=
      seam2a_short_excursion_pigeonhole W h_abv h_exit
    refine h2a C_x C_box c_rad hCx1 hCbox_pos hcrad_pos ⟨W, hS2, hxmin, hbox, hradW, h_abv,
      E_short, L_ret, hsub, hcard, hdisj, fun t ht => ?_⟩
    obtain ⟨hL1, hL2W, hgt, hle⟩ := hret_spec t ht
    refine ⟨hL1, hL2W, fun j hj => ⟨hgt j hj, ?_⟩, hle⟩
    have hx1 : 1 ≤ W.x_min := by have := W.hx_ge3; omega
    have hxt : (iterShortcut t W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (hsub ht)).1).2.2
    exact (short_excursion_above_35_peak_bound hS2 hx1 hCx1 hCbox_pos hxt hxmin hbox
      (hj.le.trans hL2W)).2

end CollatzAnalytic.Seam2BoundaryCrossingShortExcursionAndHighAltitudeSplitCore

-- APAF Bioinformatics | Seam2BoundaryCrossingShortExcursionAndHighAltitudeSplitCore.lean | Approved | 2026-12-17
