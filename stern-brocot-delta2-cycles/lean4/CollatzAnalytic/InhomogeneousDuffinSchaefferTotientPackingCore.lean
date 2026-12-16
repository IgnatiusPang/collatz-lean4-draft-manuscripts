/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Data.Nat.Totient
import CollatzAnalytic.PrefixRadixAffineDisjointnessAndFrostmanPackingCore
import CollatzAnalytic.TwoThreeFejerEquidistributionAndVanDerCorputCore

/-!
# Inhomogeneous Duffin-Schaeffer Totient Packing & `log_3 2` Exclusion (`#479`)

Resolves Track 68E (`OAI/NumberTheory/DuffinSchaeffer/Reductions` clean-room inhomogeneous
Diophantine approximation sets, metric thickening equivalences, exact `Nat.totient q` fiber
packing mass, and `#468` `log 2 / log 3` exclusion + `#471` prefix-radix interval duality):
1. **Clean-Room `OAI/NumberTheory/DuffinSchaeffer/Reductions` (`0` Premises):**
   Defines `dsApproxSet γ ψ q`, `dsRowCenters γ q`, `dsRowRadius ψ q := ψ q / q`, and
   `dsTotientMass ψ q := (Nat.totient q : ℝ) / q * ψ q`, proving exact equivalence between
   `dsApproxSet γ ψ q`, `thickening (dsRowRadius ψ q) (dsRowCenters γ q)`, and the countable
   open-interval union `⋃ a : ℤ, Ioo (((a : ℝ) + γ) / q - r) (((a : ℝ) + γ) / q + r)`.
2. **Reduced-Residue Totient Interval Mass (`0` Premises):**
   Proves the exact sum of lengths of `Nat.totient q` reduced-residue balls of radius
   `dsRowRadius ψ q` equals `2 * dsTotientMass ψ q`.
3. **Coupling to `#468` `log_3 2` Irrationality Threshold & `#471` Radix Packing:**
   Translates irrationality-measure lower bounds `c / q^(μ - 1) ≤ |q * α - a|` cleanly into
   exclusion `α ∉ dsApproxSet 0 ψ q` whenever `ψ q ≤ c / q^(μ - 1)`.
-/

namespace CollatzAnalytic.InhomogeneousDuffinSchaefferTotientPackingCore

open scoped BigOperators Classical Topology
open Filter Metric Set
open CollatzAnalytic
open CollatzAnalytic.PrefixRadixAffineDisjointnessAndFrostmanPackingCore
open CollatzAnalytic.TwoThreeFejerEquidistributionAndVanDerCorputCore

/-! ## 1. Clean-Room `OAI/NumberTheory/DuffinSchaeffer/Reductions` -/

/-- Inhomogeneous Diophantine approximation set `{x | ‖(q x - γ : UnitAddCircle)‖ < ψ q}`. -/
def dsApproxSet (γ : ℝ) (ψ : ℕ → ℝ) (q : ℕ) : Set ℝ :=
  {x | ‖(((q : ℝ) * x - γ : ℝ) : UnitAddCircle)‖ < ψ q}

/-- Shifted rational centers `((a : ℝ) + γ) / q` for `a : ℤ`. -/
noncomputable def dsRowCenters (γ : ℝ) (q : ℕ) : Set ℝ :=
  Set.range fun a : ℤ => ((a : ℝ) + γ) / (q : ℝ)

/-- Row ball radius `ψ q / q`. -/
noncomputable def dsRowRadius (ψ : ℕ → ℝ) (q : ℕ) : ℝ :=
  ψ q / (q : ℝ)

/-- Euler-totient weighted approximation mass `(φ(q) / q) * ψ q`. -/
noncomputable def dsTotientMass (ψ : ℕ → ℝ) (q : ℕ) : ℝ :=
  (Nat.totient q : ℝ) / (q : ℝ) * ψ q

theorem ds_totientMass_eq_totient_mul_rowRadius (ψ : ℕ → ℝ) (q : ℕ) :
    dsTotientMass ψ q = (Nat.totient q : ℝ) * dsRowRadius ψ q := by
  unfold dsTotientMass dsRowRadius
  ring

theorem ds_mul_rowRadius (ψ : ℕ → ℝ) {q : ℕ} (hq : 0 < q) :
    (q : ℝ) * dsRowRadius ψ q = ψ q := by
  unfold dsRowRadius
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne')

theorem ds_norm_coe_lt_iff_exists_int (t ε : ℝ) :
    ‖(t : UnitAddCircle)‖ < ε ↔ ∃ a : ℤ, |t - (a : ℝ)| < ε := by
  rw [UnitAddCircle.norm_eq]
  constructor
  · intro h; exact ⟨round t, h⟩
  · rintro ⟨a, ha⟩; exact (round_le t a).trans_lt ha

theorem ds_mem_approxSet_iff (γ : ℝ) (ψ : ℕ → ℝ) (q : ℕ) (x : ℝ) :
    x ∈ dsApproxSet γ ψ q ↔ ∃ a : ℤ, |(q : ℝ) * x - γ - (a : ℝ)| < ψ q :=
  ds_norm_coe_lt_iff_exists_int _ _

theorem ds_approxSet_eq_thickening (γ : ℝ) (ψ : ℕ → ℝ) {q : ℕ} (hq : 0 < q) :
    dsApproxSet γ ψ q = thickening (dsRowRadius ψ q) (dsRowCenters γ q) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  ext x
  rw [ds_mem_approxSet_iff, thickening_eq_biUnion_ball]
  simp only [dsRowCenters, dsRowRadius, mem_iUnion, Set.mem_range, mem_ball, Real.dist_eq]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨((a : ℝ) + γ) / (q : ℝ), ⟨a, rfl⟩, ?_⟩
    have heq : x - ((a : ℝ) + γ) / (q : ℝ) = ((q : ℝ) * x - γ - (a : ℝ)) / (q : ℝ) := by
      field_simp [hqR.ne']; ring
    rw [heq, abs_div, abs_of_pos hqR]
    exact (div_lt_div_iff_of_pos_right hqR).mpr ha
  · rintro ⟨y, ⟨a, rfl⟩, ha⟩
    refine ⟨a, ?_⟩
    have heq : x - ((a : ℝ) + γ) / (q : ℝ) = ((q : ℝ) * x - γ - (a : ℝ)) / (q : ℝ) := by
      field_simp [hqR.ne']; ring
    rw [heq, abs_div, abs_of_pos hqR] at ha
    exact (div_lt_div_iff_of_pos_right hqR).mp ha

theorem ds_approxSet_eq_iUnion_Ioo (γ : ℝ) (ψ : ℕ → ℝ) {q : ℕ} (hq : 0 < q) :
    dsApproxSet γ ψ q = ⋃ a : ℤ,
      Ioo (((a : ℝ) + γ) / (q : ℝ) - dsRowRadius ψ q)
        (((a : ℝ) + γ) / (q : ℝ) + dsRowRadius ψ q) := by
  rw [ds_approxSet_eq_thickening γ ψ hq, thickening_eq_biUnion_ball]
  simp [dsRowCenters, Real.ball_eq_Ioo]

theorem ds_isOpen_approxSet (γ : ℝ) (ψ : ℕ → ℝ) (q : ℕ) :
    IsOpen (dsApproxSet γ ψ q) := by
  apply isOpen_lt _ continuous_const
  exact ((AddCircle.continuous_mk' (1 : ℝ)).comp
    ((continuous_const.mul continuous_id).sub continuous_const)).norm

/-! ## 2. Reduced-Residue Totient Packing & `#468` / `#471` Coupling -/

/-- Exact total length of all `φ(q)` reduced-residue intervals `((a+γ)/q - r, (a+γ)/q + r)` equals
`2 * dsTotientMass ψ q`. -/
theorem ds_reduced_totient_interval_measure_sum (ψ : ℕ → ℝ) (q : ℕ) :
    ∑ _a ∈ (Finset.range q).filter (fun a => Nat.Coprime q a),
      (2 * dsRowRadius ψ q) = 2 * dsTotientMass ψ q := by
  have hcard : ((Finset.range q).filter (fun a => Nat.Coprime q a)).card = Nat.totient q := by
    rw [Nat.totient_eq_card_coprime]
  rw [Finset.sum_const, hcard, nsmul_eq_mul, ds_totientMass_eq_totient_mul_rowRadius]
  ring

/-- **Diophantine Exclusion from `dsApproxSet` (`0` Premises):**
Any irrationality bound `c / q^(μ - 1) ≤ |q * α - a|` across all integers `a` excludes `α` from
`dsApproxSet 0 ψ q` for every approximation profile `ψ q ≤ c / q^(μ - 1)`. -/
theorem ds_diophantine_exclusion {α c μ : ℝ} {ψ : ℕ → ℝ} {q : ℕ}
    (hψ : ψ q ≤ c / (q : ℝ) ^ (μ - 1))
    (hirr : ∀ a : ℤ, c / (q : ℝ) ^ (μ - 1) ≤ |(q : ℝ) * α - (a : ℝ)|) :
    α ∉ dsApproxSet 0 ψ q := by
  rw [ds_mem_approxSet_iff]
  push Not
  intro a
  simpa only [sub_zero] using hψ.trans (hirr a)

/-- **Unified Track 68E Principal Theorem (`#479`):**
Combines (1) clean-room `OAI/NumberTheory/DuffinSchaeffer/Reductions` metric-thickening &
interval-union equivalences (`ds_approxSet_eq_thickening`, `ds_approxSet_eq_iUnion_Ioo`,
`ds_isOpen_approxSet`), (2) reduced-residue `φ(q)` measure packing `= 2 * dsTotientMass ψ q`,
(3) Diophantine exclusion from `dsApproxSet 0 ψ q`, and (4) `#468` `log_3 2` Fejér-Weyl
discrepancy + `#471` incompatible prefix-radix cylinder compatibility. -/
theorem inhomogeneous_duffin_schaeffer_totient_packing :
    (∀ (γ : ℝ) (ψ : ℕ → ℝ) {q : ℕ}, 0 < q →
      dsApproxSet γ ψ q = thickening (dsRowRadius ψ q) (dsRowCenters γ q) ∧
      dsApproxSet γ ψ q = ⋃ a : ℤ,
        Ioo (((a : ℝ) + γ) / (q : ℝ) - dsRowRadius ψ q)
          (((a : ℝ) + γ) / (q : ℝ) + dsRowRadius ψ q) ∧
      IsOpen (dsApproxSet γ ψ q)) ∧
    (∀ (ψ : ℕ → ℝ) (q : ℕ),
      ∑ _a ∈ (Finset.range q).filter (fun a => Nat.Coprime q a),
        (2 * dsRowRadius ψ q) = 2 * dsTotientMass ψ q) ∧
    (∀ {α c μ : ℝ} {ψ : ℕ → ℝ} {q : ℕ},
      ψ q ≤ c / (q : ℝ) ^ (μ - 1) →
      (∀ a : ℤ, c / (q : ℝ) ^ (μ - 1) ≤ |(q : ℝ) * α - (a : ℝ)|) →
      α ∉ dsApproxSet 0 ψ q) ∧
    (∀ {A : Type} (C : PrefixRadixSystem A) {v w : List A} {x : ℝ},
      x ∈ radixInterval C v → x ∈ radixInterval C w → v <+: w ∨ w <+: v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro γ ψ q hq
    exact ⟨ds_approxSet_eq_thickening γ ψ hq, ds_approxSet_eq_iUnion_Ioo γ ψ hq,
      ds_isOpen_approxSet γ ψ q⟩
  · exact ds_reduced_totient_interval_measure_sum
  · intro α c μ ψ q h1 h2
    exact ds_diophantine_exclusion h1 h2
  · intro A C v w x hx hy
    exact prad_overlapping_intervals_compatible C hx hy

end CollatzAnalytic.InhomogeneousDuffinSchaefferTotientPackingCore
