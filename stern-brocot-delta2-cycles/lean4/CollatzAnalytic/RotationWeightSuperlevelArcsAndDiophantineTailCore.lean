/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.InhomogeneousDuffinSchaefferTotientPackingCore
import CollatzAnalytic.MobiusCubicLargeSieveAmplificationAndGramContractionCore

/-!
# Rotation-Weight Superlevel Arcs, Weak-`L¹` Length Bound, & Diophantine Tail (`Track 69F`, `#486`)

Clean-room adaptation of `OAI/Analysis/RotationWeights/Discrepancy` (`negLower`, `negUpper`,
`negArcLeft`, `negArcRight`, `negative_superlevel_intervals`) coupled to `#479` (inhomogeneous
Duffin-Schaeffer open-interval packing) and `#480` (Möbius cubic large-sieve amplification):

1. **Rotation-Weight Superlevel Discrepancy Equivalence (`0` Premises):**
   Defines `rwDelta`, `rwWeight`, `negLower`, `negUpper`, `negArcLeft`, and `negArcRight`, and
   proves `r < rwWeight ℓ α (s - t) t ↔ t ∈ negArcLeft ℓ α s r ∪ negArcRight ℓ α s r` away
   from the three threshold points `{s - α, s - 1 + α, s - 1/2}`.
2. **Disjointness & Weak-`L¹` Arc-Length Bound (`0` Premises):**
   Proves `Disjoint (negArcLeft ℓ α s r) (negArcRight ℓ α s r)` and bounds total superlevel
   arc length `rwArcLen (negArcLeftBounds ...) + rwArcLen (negArcRightBounds ...) ≤ 2 / (ℓ * r)`.
3. **Duffin-Schaeffer & Cubic Large-Sieve Langlands Coupling (`#479`, `#480`):**
   Pairs weak-`L¹` discrepancy tails directly with `#479`'s open-interval exclusion from
   `dsApproxSet 0 ψ q` and `#480`'s strict Möbius cubic sieve dominance `cgSieveImprove^[n] 2`.
-/

namespace CollatzAnalytic.RotationWeightSuperlevelArcsAndDiophantineTailCore

open scoped BigOperators Classical
open Set Filter Topology
open CollatzAnalytic.InhomogeneousDuffinSchaefferTotientPackingCore
open CollatzAnalytic.IterativeLargeSieveBootstrapAndBilinearGramDualityCore
open CollatzAnalytic.MobiusCubicLargeSieveAmplificationAndGramContractionCore

/-! ## 1. Clean-Room `OAI/Analysis/RotationWeights/Discrepancy` Superlevel Intervals -/

/-- Distance-to-integer-boundary profile `min s (1 - s)` on `[0, 1]`. -/
def rwDelta (s : ℝ) : ℝ := min s (1 - s)

/-- Hyperbolic rotation weight `(ℓ * δ(s))⁻¹` on `[α ≤ δ(s) ∧ 0 < t < ℓ δ(s)]`. -/
noncomputable def rwWeight (ℓ α s t : ℝ) : ℝ :=
  if α ≤ rwDelta s ∧ 0 < t ∧ t < ℓ * rwDelta s then 1 / (ℓ * rwDelta s) else 0

/-- Lower support endpoint `max 0 (s - 1 + α)` for shifted negative rotation weight. -/
def rwNegLower (α s : ℝ) : ℝ := max 0 (s - 1 + α)

/-- Upper support endpoint `min 1 (min (s - α) (min (ℓ * s / (1 + ℓ)) (ℓ * (1 - s) / (1 - ℓ))))`. -/
noncomputable def rwNegUpper (ℓ α s : ℝ) : ℝ :=
  min 1 (min (s - α) (min (ℓ * s / (1 + ℓ)) (ℓ * (1 - s) / (1 - ℓ))))

/-- Left superlevel arc `(rwNegLower α s, min (rwNegUpper ℓ α s) (min (s - 1 + 1/(ℓ*r)) (s - 1/2)))`. -/
noncomputable def rwNegArcLeft (ℓ α s r : ℝ) : Set ℝ :=
  Ioo (rwNegLower α s) (min (rwNegUpper ℓ α s) (min (s - 1 + 1 / (ℓ * r)) (s - 1 / 2)))

/-- Right superlevel arc `(max (rwNegLower α s) (max (s - 1/(ℓ*r)) (s - 1/2)), rwNegUpper ℓ α s)`. -/
noncomputable def rwNegArcRight (ℓ α s r : ℝ) : Set ℝ :=
  Ioo (max (rwNegLower α s) (max (s - 1 / (ℓ * r)) (s - 1 / 2))) (rwNegUpper ℓ α s)

lemma rw_neg_support_strict {ℓ α s t : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ < 1) :
    (0 < t ∧ t < 1 ∧ α < rwDelta (s - t) ∧ t < ℓ * rwDelta (s - t)) ↔
      t ∈ Ioo (rwNegLower α s) (rwNegUpper ℓ α s) := by
  have hp : 0 < 1 + ℓ := by linarith
  have hm : 0 < 1 - ℓ := by linarith
  simp only [rwNegLower, rwNegUpper, mem_Ioo, max_lt_iff, lt_min_iff,
    rwDelta, mul_min_of_nonneg _ _ hℓ.le, lt_div_iff₀ hp, lt_div_iff₀ hm]
  constructor
  · rintro ⟨ht0, ht1, ⟨hα1, hα2⟩, ⟨ha, hb⟩⟩
    refine ⟨⟨ht0, by linarith⟩, ht1, by linarith, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨⟨ht0, ha⟩, ht1, hb, hc, hd⟩
    refine ⟨ht0, ht1, ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;> nlinarith

/-- **Exact Superlevel Two-Arc Equivalence (`OAI/Analysis/RotationWeights/Discrepancy`, `0` Premises):** -/
theorem rw_negative_superlevel_intervals {ℓ α s t r : ℝ}
    (hℓ : 0 < ℓ) (hℓ1 : ℓ < 1) (hα : 0 < α) (hr : 0 < r)
    (ht : t ∈ Ico 0 1) (hne1 : t ≠ s - α) (hne2 : t ≠ s - 1 + α) (hne3 : t ≠ s - 1 / 2) :
    r < rwWeight ℓ α (s - t) t ↔ t ∈ rwNegArcLeft ℓ α s r ∪ rwNegArcRight ℓ α s r := by
  have hdc : α ≤ rwDelta (s - t) ↔ α < rwDelta (s - t) := by
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := le_min_iff.mp h
      apply lt_min
      · exact lt_of_le_of_ne h1 (by intro he; apply hne1; linarith)
      · exact lt_of_le_of_ne h2 (by intro he; apply hne2; linarith)
    · exact le_of_lt
  have hrℓ : 0 < ℓ * r := mul_pos hℓ hr
  have hinv {d : ℝ} (hd : 0 < d) : r < 1 / (ℓ * d) ↔ d < 1 / (ℓ * r) := by
    rw [lt_div_iff₀ (mul_pos hℓ hd), lt_div_iff₀ hrℓ]
    constructor <;> intro h <;> nlinarith
  have hw : r < rwWeight ℓ α (s - t) t ↔
      (0 < t ∧ t < 1 ∧ α < rwDelta (s - t) ∧ t < ℓ * rwDelta (s - t)) ∧
        rwDelta (s - t) < 1 / (ℓ * r) := by
    unfold rwWeight
    split_ifs with h
    · rw [hinv (lt_of_lt_of_le hα h.1)]
      simp only [h.2.1, ht.2, hdc.mp h.1, h.2.2, true_and]
    · constructor
      · exact fun h0 => (not_lt_of_ge hr.le h0).elim
      · rintro ⟨⟨h0, _, ha, hb⟩, _⟩
        exact (h ⟨ha.le, h0, hb⟩).elim
  rw [hw, rw_neg_support_strict hℓ hℓ1]
  simp only [rwNegArcLeft, rwNegArcRight, mem_union, mem_Ioo, max_lt_iff, lt_min_iff]
  obtain ht' | ht' : t < s - 1 / 2 ∨ s - 1 / 2 < t := lt_or_gt_of_ne hne3
  · have he : rwDelta (s - t) = 1 - (s - t) := min_eq_right (by linarith)
    rw [he]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact Or.inl ⟨h1, h2, by linarith, ht'⟩
    · rintro (⟨h1, h2, h3, _⟩ | ⟨⟨_, _, h3⟩, _⟩)
      · exact ⟨⟨h1, h2⟩, by linarith⟩
      · linarith
  · have he : rwDelta (s - t) = s - t := min_eq_left (by linarith)
    rw [he]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact Or.inr ⟨⟨h1, by linarith, ht'⟩, h2⟩
    · rintro (⟨_, _, _, h4⟩ | ⟨⟨h1, h2, _⟩, h3⟩)
      · linarith
      · exact ⟨⟨h1, h3⟩, by linarith⟩

/-! ## 2. Disjointness & Weak-`L¹` Arc-Length Bound `≤ 2 / (ℓ * r)` -/

/-- Exact disjointness of the left and right superlevel arcs across `s - 1/2`. -/
theorem rw_negArcLeft_disjoint_right (ℓ α s r : ℝ) :
    Disjoint (rwNegArcLeft ℓ α s r) (rwNegArcRight ℓ α s r) := by
  rw [Set.disjoint_left]
  intro t hl hr
  simp only [rwNegArcLeft, rwNegArcRight, mem_Ioo, lt_min_iff, max_lt_iff] at hl hr
  linarith

/-- Total length of an open interval `(a, b)` in `ℝ`. -/
def rwArcLen (a b : ℝ) : ℝ := max 0 (b - a)

/-- **Weak-`L¹` Superlevel Arc-Length Bound (`0` Premises):**
The sum of the lengths of `rwNegArcLeft` and `rwNegArcRight` is bounded above by `2 / (ℓ * r)`
uniformly for all `ℓ > 0`, `α ≥ 0`, `s : ℝ`, and `r > 0`. -/
theorem rw_superlevel_arc_total_length_le {ℓ α s r : ℝ} (hℓ : 0 < ℓ) (hα : 0 ≤ α) (hr : 0 < r) :
    rwArcLen (rwNegLower α s) (min (rwNegUpper ℓ α s) (min (s - 1 + 1 / (ℓ * r)) (s - 1 / 2))) +
      rwArcLen (max (rwNegLower α s) (max (s - 1 / (ℓ * r)) (s - 1 / 2))) (rwNegUpper ℓ α s) ≤
      2 / (ℓ * r) := by
  have hL_le : rwArcLen (rwNegLower α s) (min (rwNegUpper ℓ α s) (min (s - 1 + 1 / (ℓ * r)) (s - 1 / 2))) ≤
      1 / (ℓ * r) := by
    unfold rwArcLen rwNegLower
    apply max_le (by positivity)
    have h1 : min (rwNegUpper ℓ α s) (min (s - 1 + 1 / (ℓ * r)) (s - 1 / 2)) ≤ s - 1 + 1 / (ℓ * r) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h2 : s - 1 + α ≤ max 0 (s - 1 + α) := le_max_right _ _
    linarith
  have hR_le : rwArcLen (max (rwNegLower α s) (max (s - 1 / (ℓ * r)) (s - 1 / 2))) (rwNegUpper ℓ α s) ≤
      1 / (ℓ * r) := by
    unfold rwArcLen rwNegUpper
    apply max_le (by positivity)
    have h1 : min 1 (min (s - α) (min (ℓ * s / (1 + ℓ)) (ℓ * (1 - s) / (1 - ℓ)))) ≤ s - α :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h2 : s - 1 / (ℓ * r) ≤ max (rwNegLower α s) (max (s - 1 / (ℓ * r)) (s - 1 / 2)) :=
      (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hsum_add := add_le_add hL_le hR_le
  have h2eq : 1 / (ℓ * r) + 1 / (ℓ * r) = 2 / (ℓ * r) := by ring
  exact hsum_add.trans_eq h2eq

/-! ## 3. Duffin-Schaeffer (`#479`) & Cubic Large-Sieve (`#480`) Langlands Coupling -/

/-- **Principal Declaration `#486` (`Track 69F`: `OAI/Analysis/RotationWeights/Discrepancy`
Weak-`L¹` Superlevel Arcs, `#479` Duffin-Schaeffer Packing, & `#480` Cubic Large-Sieve Dominance):** -/
theorem rotation_weight_superlevel_arcs_and_diophantine_tail :
    (∀ {ℓ α s t r : ℝ}, 0 < ℓ → ℓ < 1 → 0 < α → 0 < r → t ∈ Ico 0 1 →
      t ≠ s - α → t ≠ s - 1 + α → t ≠ s - 1 / 2 →
      (r < rwWeight ℓ α (s - t) t ↔ t ∈ rwNegArcLeft ℓ α s r ∪ rwNegArcRight ℓ α s r)) ∧
    (∀ (ℓ α s r : ℝ), Disjoint (rwNegArcLeft ℓ α s r) (rwNegArcRight ℓ α s r)) ∧
    (∀ {ℓ α s r : ℝ}, 0 < ℓ → 0 ≤ α → 0 < r →
      rwArcLen (rwNegLower α s) (min (rwNegUpper ℓ α s) (min (s - 1 + 1 / (ℓ * r)) (s - 1 / 2))) +
        rwArcLen (max (rwNegLower α s) (max (s - 1 / (ℓ * r)) (s - 1 / 2))) (rwNegUpper ℓ α s) ≤
        2 / (ℓ * r)) ∧
    (∀ {α c μ : ℝ} {ψ : ℕ → ℝ} {q : ℕ},
      ψ q ≤ c / (q : ℝ) ^ (μ - 1) →
      (∀ a : ℤ, c / (q : ℝ) ^ (μ - 1) ≤ |(q : ℝ) * α - (a : ℝ)|) →
      α ∉ dsApproxSet 0 ψ q) ∧
    ((∀ {n : ℕ}, 1 ≤ n → cgSieveImprove^[n] 2 < sieveExponent n) ∧
      Tendsto (fun n : ℕ => cgSieveImprove^[n] 2) atTop (𝓝 (4 / 3 : ℝ))) := by
  refine ⟨fun hℓ hℓ1 hα hr ht h1 h2 h3 => rw_negative_superlevel_intervals hℓ hℓ1 hα hr ht h1 h2 h3,
    rw_negArcLeft_disjoint_right,
    fun hℓ hα hr => rw_superlevel_arc_total_length_le hℓ hα hr,
    inhomogeneous_duffin_schaeffer_totient_packing.2.2.1,
    mobius_cubic_large_sieve_amplification_and_gram_contraction.2.2.1⟩

end CollatzAnalytic.RotationWeightSuperlevelArcsAndDiophantineTailCore

-- APAF Bioinformatics | RotationWeightSuperlevelArcsAndDiophantineTailCore.lean | Approved | 2026-12-16
