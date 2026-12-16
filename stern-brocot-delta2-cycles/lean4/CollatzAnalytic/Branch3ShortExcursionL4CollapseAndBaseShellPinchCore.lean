/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.R545ThreeBandSublinearResidenceAndBranch2UnconditionalCore
import CollatzAnalytic.LowShellBranch3NonMonochromaticSwitchingAndShortExcursionDichotomyCore

/-!
# Branch-3 `L₀ = 4` Short-Excursion Collapse & Base-Shell Pinch (`Track 79B`, `#526`)

Collapses the short branch of `#524`'s non-monochromatic Branch-3 dichotomy at `L₀ = 4`:

1. **Short-Excursion `< 32 X₀ < 35 X₀` Containment (`0` Premises):**
   Any excursion of length `L_e < 4` starting inside `[X₀, 2 * X₀)` stays strictly below `32 * X₀`,
   hence remains inside `[X₀, 35 * X₀]`.
2. **Base-Shell `L₀ = 4` Dichotomy (`#524` Instantiation):**
   For `X₀ = x_min`, either at least `E_shell / 2` excursions are short (`L_e < 4`) and confined to
   `[x_min, 35 * x_min]`, OR `E_shell ≤ 2 * T_long.card * (1 + x_min / 16)`.
3. **Unconditional Short-Excursion Three-Band Collapse (`TwoThreeLogIrrationalityExponentTwo`):**
   Couples a dense `[x_min, 35 * x_min]` base-shell residence set directly into Track 79A (`#525`)
   to force `M_cross` disjoint factor-`2` crossing windows with zero `EffectiveABCHypothesis`.
-/

namespace CollatzAnalytic.Branch3ShortExcursionL4CollapseAndBaseShellPinchCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.LowShellBranch2ThreeBandCoveringAndDownCrossingPinskerCore
open CollatzAnalytic.LowShellBranch3NonMonochromaticSwitchingAndShortExcursionDichotomyCore
open CollatzAnalytic.R545ThreeBandSublinearResidenceAndBranch2UnconditionalCore

/-! ## 1. `L₀ = 4` Short-Excursion `< 32 X₀ < 35 X₀` Containment (`0` Premises) -/

/-- Any trajectory step `j < L_e < 4` starting at `x < 2 * X₀` obeys `iterShortcut j x < 32 * X₀`
and `(iterShortcut j x : ℝ) ≤ 35 * (X₀ : ℝ)`. -/
theorem short_excursion_l4_inside_35_band {x X₀ L_e j : ℕ}
    (hx : x < 2 * X₀) (hL : L_e < 4) (hj : j < L_e) :
    iterShortcut j x < 32 * X₀ ∧ (iterShortcut j x : ℝ) ≤ 35 * (X₀ : ℝ) := by
  have hj4 : j < 4 := hj.trans hL
  have hlt : iterShortcut j x < 2 ^ (4 + 1) * X₀ := short_excursion_peak_band_cap hx hj4
  have h32 : iterShortcut j x < 32 * X₀ := by simpa [show (2 : ℕ) ^ (4 + 1) = 32 by decide] using hlt
  have h35R : (iterShortcut j x : ℝ) ≤ 35 * (X₀ : ℝ) := by
    have h1 : (iterShortcut j x : ℝ) < 32 * (X₀ : ℝ) := by exact_mod_cast h32
    have hX : (0 : ℝ) ≤ (X₀ : ℝ) := Nat.cast_nonneg _
    linarith
  exact ⟨h32, h35R⟩

/-- Instantiates `#524` at `L₀ = 4` and base shell `X₀ = x_min`: either half the excursions are short
(`L_e < 4`, staying `< 32 * x_min`), OR `E_shell ≤ 2 * T_long.card * (1 + x_min / 16)`. -/
theorem branch3_l4_dichotomy_base_shell {E_shell x_min : ℕ} (hx : 1 ≤ x_min)
    (L K C x_start : Fin E_shell → ℕ)
    (hx_bd : ∀ e, x_min ≤ x_start e ∧ x_start e < 2 * x_min)
    (hfib : ∀ t : ℕ × ℕ × ℕ,
      let S_t := (Finset.univ : Finset (Fin E_shell)).filter (fun e => (L e, K e, C e) = t)
      Set.InjOn x_start (S_t : Set (Fin E_shell)) ∧
      ∃ f : ℕ → ℕ, (∀ e ∈ S_t, x_min ≤ f (x_start e) ∧ f (x_start e) < 2 * x_min) ∧
        (∀ e ∈ S_t, 2 ^ t.1 * f (x_start e) = 3 ^ t.2.1 * x_start e + t.2.2)) :
    let E_short := (Finset.univ : Finset (Fin E_shell)).filter (fun e => L e < 4)
    let E_long := (Finset.univ : Finset (Fin E_shell)).filter (fun e => 4 ≤ L e)
    let T_long := E_long.image (fun e => (L e, K e, C e))
    (E_shell ≤ 2 * E_short.card ∧
      ∀ e ∈ E_short, ∀ j < L e, iterShortcut j (x_start e) < 32 * x_min ∧
        (iterShortcut j (x_start e) : ℝ) ≤ 35 * (x_min : ℝ)) ∨
    E_shell ≤ 2 * T_long.card * (1 + x_min / 16) := by
  have hd := branch3_short_excursion_band_or_distinct_type_dichotomy.2.2
    (X₀ := x_min) (L₀ := 4) hx (by decide) L K C x_start hx_bd hfib
  rcases hd with ⟨hsh, hpk⟩ | hlg
  · left
    refine ⟨hsh, fun e he j hj => ?_⟩
    have hlt := hpk e he j hj
    have h32 : iterShortcut j (x_start e) < 32 * x_min := by
      simpa [show (2 : ℕ) ^ (4 + 1) = 32 by decide] using hlt
    refine ⟨h32, ?_⟩
    have h1 : (iterShortcut j (x_start e) : ℝ) < 32 * (x_min : ℝ) := by exact_mod_cast h32
    have hx_nn : (0 : ℝ) ≤ (x_min : ℝ) := Nat.cast_nonneg _
    linarith
  · right
    simpa [show (2 : ℕ) ^ 4 = 16 by decide] using hlg

/-! ## 2. Principal Declaration `#526`: Base-Shell Short-Excursion Collapse & Three-Band Crossing Extraction -/

/-- **Principal Declaration `#526` (`Track 79B`: Branch-3 `L₀ = 4` Collapse & Base-Shell Pinch):**
1. Short excursions (`L_e < 4`) from `[X₀, 2 * X₀)` remain strictly below `32 * X₀` (`≤ 35 * X₀`).
2. Under `#524`'s distinct-point fibre hypothesis at `X₀ = x_min`, either at least `E_shell / 2` excursions
   stay below `32 * x_min`, OR `E_shell ≤ 2 * |T_long| * (1 + x_min / 16)`.
3. Under `TwoThreeLogIrrationalityExponentTwo` alone, any cycle spending `c_deep * S ≤ |I_deep_orbit|`
   steps inside `[x_min, 35 * x_min]` incurs `c_deep * S - 3 * C_band * S^(993/1000) ≤ 2 * W * M_cross + W`
   disjoint factor-`2` jumps. -/
theorem branch3_l4_short_excursion_collapse_and_long_type_dichotomy
    (hmu : TwoThreeLogIrrationalityExponentTwo) :
    (∀ {x X₀ L_e j : ℕ}, x < 2 * X₀ → L_e < 4 → j < L_e →
      iterShortcut j x < 32 * X₀ ∧ (iterShortcut j x : ℝ) ≤ 35 * (X₀ : ℝ)) ∧
    (∀ {E_shell x_min : ℕ}, 1 ≤ x_min →
      ∀ (L K C x_start : Fin E_shell → ℕ),
      (∀ e, x_min ≤ x_start e ∧ x_start e < 2 * x_min) →
      (∀ t : ℕ × ℕ × ℕ,
        let S_t := (Finset.univ : Finset (Fin E_shell)).filter (fun e => (L e, K e, C e) = t)
        Set.InjOn x_start (S_t : Set (Fin E_shell)) ∧
        ∃ f : ℕ → ℕ, (∀ e ∈ S_t, x_min ≤ f (x_start e) ∧ f (x_start e) < 2 * x_min) ∧
          (∀ e ∈ S_t, 2 ^ t.1 * f (x_start e) = 3 ^ t.2.1 * x_start e + t.2.2)) →
      let E_short := (Finset.univ : Finset (Fin E_shell)).filter (fun e => L e < 4)
      let E_long := (Finset.univ : Finset (Fin E_shell)).filter (fun e => 4 ≤ L e)
      let T_long := E_long.image (fun e => (L e, K e, C e))
      (E_shell ≤ 2 * E_short.card ∧
        ∀ e ∈ E_short, ∀ j < L e, iterShortcut j (x_start e) < 32 * x_min ∧
          (iterShortcut j (x_start e) : ℝ) ≤ 35 * (x_min : ℝ)) ∨
      E_shell ≤ 2 * T_long.card * (1 + x_min / 16)) ∧
    (∃ C_band : ℝ, 0 < C_band ∧
      ∀ {S x_min : ℕ}, 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
        let W := hoverBoxScale x_min 35 + 128
        let I_deep_orbit := (Finset.range S).filter (fun t =>
          ∀ j < W, (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
            (iterShortcut (t + j) x_min : ℝ) ≤ 35 * (x_min : ℝ))
        ∀ {c_deep : ℝ}, 0 < c_deep → c_deep * (S : ℝ) ≤ (I_deep_orbit.card : ℝ) →
          ∃ (M_cross : ℕ) (w : Fin M_cross → ℕ),
            (∀ i, w i ∈ I_deep_orbit ∧ w i + W ≤ S) ∧
            (∀ i j : Fin M_cross, i < j → w i + W ≤ w j) ∧
            (∀ i, ∃ u < W, ∃ v < W, u ≠ v ∧
              2 * iterShortcut (w i + v) x_min < iterShortcut (w i + u) x_min) ∧
            c_deep * (S : ℝ) - 3 * C_band * (S : ℝ) ^ (993 / 1000 : ℝ) ≤
              2 * (W : ℝ) * (M_cross : ℝ) + (W : ℝ)) := by
  refine ⟨fun hx hL hj => short_excursion_l4_inside_35_band hx hL hj,
    fun hx L K C x_start hx_bd hfib => branch3_l4_dichotomy_base_shell hx L K C x_start hx_bd hfib, ?_⟩
  obtain ⟨C_band, hCb_pos, hres⟩ := r545_three_band_unconditionally_discharges_branch2_sublinear_residence hmu
  refine ⟨C_band, hCb_pos, fun {S x_min} hS hx3 hcyc hprim hmin c_deep hc_pos hc_lb => ?_⟩
  obtain ⟨_, _, _, hcross⟩ := hres hS hx3 hcyc hprim hmin
  obtain ⟨M_cross, w, hw_mem, hw_disj, hjumps, hineq⟩ := hcross hc_pos hc_lb
  exact ⟨M_cross, w, fun i => ⟨(Finset.mem_sdiff.mp (hw_mem i).1).1, (hw_mem i).2⟩, hw_disj, hjumps, hineq⟩

end CollatzAnalytic.Branch3ShortExcursionL4CollapseAndBaseShellPinchCore

-- APAF Bioinformatics | Branch3ShortExcursionL4CollapseAndBaseShellPinchCore.lean | Approved | 2026-12-17
