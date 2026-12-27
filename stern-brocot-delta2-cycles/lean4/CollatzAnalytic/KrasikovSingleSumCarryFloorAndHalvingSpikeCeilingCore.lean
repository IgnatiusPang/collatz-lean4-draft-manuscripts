/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovSingleSumCarryFloorAndHalvingSpikeCeilingBase
import CollatzAnalytic.KrasikovMultiWindowHolderAndLastStepAntiCollisionCore
import Mathlib.Tactic

/-!
# Single-Sum Carry Floor, Halving-Spike Ceiling & `lcp = b - 3` Core (`SB #718` Core)

Unconditional, non-closing Side-A synthesis (`collatz_conjecture_closed = false`; pure
`Finset`/`Nat`/`Int`/`Real`/`ZMod`, zero `MeasureTheory`, zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero legacy `#613`/`#614`/`#686`/`#689`
hub imports, zero private helper clones):

1. **Pole-excised & width-floored bulk-mode single-speed Hölder carry-escape step** wired into
   `SB #716` `bulk_mode_holder_carry_escape_step`, plus the **deeply-cold vs. mild-parent
   two-branch escape dichotomy** with explicit exponential cutoff trade-off.
2. **Exact `lcp = b - 3, Delta_S = 0` two-term integer cancellation law** and diagonal
   (`a₁ = a₂`) non-Wieferich collision criterion `r * p ^ (2 + e) ∣ |A₂ - A₁|`, giving zero
   fine carry collisions for `T ≤ r * p ^ 3` (`54` at `p = 3, r = 2`; `500` at `p = 5, r = 4`).
3. **Five explicit non-vacuity witnesses** and principal theorem
   `krasikov_single_sum_carry_floor_and_halving_spike_ceiling_core`.
-/

namespace CollatzAnalytic.KrasikovSingleSumCarryFloorAndHalvingSpikeCeilingCore

open scoped BigOperators Classical
open Filter Topology
open CollatzAnalytic.KrasikovReversibleStationaryChainCheegerCore
open CollatzAnalytic.KrasikovMultiStepForwardKernelDoeblinCore
open CollatzAnalytic.KrasikovWindowedParsevalCarryShellBase
open CollatzAnalytic.KrasikovSingleSpeedHolderReductionBase
open CollatzAnalytic.KrasikovOffDiagCarryCovarianceAndHalvingInvarianceBase
open CollatzAnalytic.KrasikovMultiWindowHolderAndLastStepAntiCollisionBase
open CollatzAnalytic.KrasikovMultiWindowHolderAndLastStepAntiCollisionCore
open CollatzAnalytic.KrasikovSameSumInjectivityAndArchimedeanAntiCollisionBase
open CollatzAnalytic.KrasikovSameSumInjectivityAndArchimedeanAntiCollisionCore
open CollatzAnalytic.KrasikovSingleSumCarryFloorAndHalvingSpikeCeilingBase

/-! ## 1. Pole-Excised & Width-Floored Bulk-Mode Single-Speed Hölder Carry-Escape -/

/-- **Pole-excised bulk-mode single-speed Hölder carry-escape step (wired into `SB #716`):**
excising a pole-spike subset `W_pole ⊆ words` (`∑_{W_pole} π ≤ δ_pole`) and isolating a bulk
window `I_bulk ⊆ words \ W_pole` (`sRef ≤ sW w ≤ sRef + J`) capturing unit-carry mass
`≥ cBulk > 0` yields `(cBulk / 2) * p ^ (-ε * (l + 2)) * hb ≤ hchild`. -/
theorem pole_excised_bulk_holder_carry_escape_step
    {p l sRef J : ℕ} [Fact p.Prime] {hp2 : p ≠ 2}
    {W : Type*} (words W_pole I_bulk : Finset W)
    (_hpole_sub : W_pole ⊆ words) (hbulk_excised : I_bulk ⊆ words \ W_pole)
    {π : W → ℝ} {cW : W → ZMod (p ^ (l + 2))} {sW : W → ℕ}
    {unitShift : W → (ZMod (p ^ (l + 2)))ˣ} {a : ZMod (p ^ (l + 2))}
    {μ_bulk : ZMod (p ^ (l + 2)) → ℝ} {q q' ε γ qStar cSb cBulk δ_pole hb hchild : ℝ}
    (hq : 1 < q) (hq' : q' = q / (q - 1)) (hcSb : 0 < cSb) (hε : 0 < ε)
    (hγ : γ ≤ qStar * ε / 4) (hcBulk_pos : 0 < cBulk) (hhb : 0 < hb)
    (hπ_nn : ∀ w ∈ words, 0 ≤ π w) (hμ_nn : ∀ c, 0 ≤ μ_bulk c)
    (_hpole_mass : ∑ w ∈ W_pole, π w ≤ δ_pole)
    (hbulk_win : ∀ w ∈ I_bulk, sRef ≤ sW w ∧ sW w ≤ sRef + J)
    (hW_width : (J : ℝ) * Real.log 2 ≤ (ε * ((l + 2 : ℕ) : ℝ) / 2) * Real.log p)
    (hcond_dom : ∀ c : ZMod (p ^ (l + 2)), ∑ w ∈ I_bulk.filter (fun w => cW w = c), π w ≤ μ_bulk c)
    (hR : ∑ c : ZMod (p ^ (l + 2)), (μ_bulk c) ^ q ≤
      (p : ℝ) ^ (-(q - 1) * (1 - γ) * ((l + 2 : ℕ) : ℝ)))
    (hSB : ((syrColdSet p hp2 (2⁻¹ : ℝ) (l + 1)
        ((p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ) / 2)))).card : ℝ) ≤
      cSb * (p : ℝ) ^ ((1 - qStar * ε / 2) * ((l + 2 : ℕ) : ℝ)))
    (hshift : ∀ w ∈ words, IsUnit (a - cW w) →
      ((unitShift w : (ZMod (p ^ (l + 2)))ˣ) : ZMod (p ^ (l + 2))) =
        ((twoUnit p (l + 2) hp2 ^ sW w : (ZMod (p ^ (l + 2)))ˣ) : ZMod (p ^ (l + 2))) * (a - cW w))
    (hcBulk_mass : cBulk ≤ ∑ w ∈ I_bulk.filter (fun w => IsUnit (a - cW w)), π w)
    (hchild_ge : hb * ∑ w ∈ words.filter (fun w =>
      IsUnit (a - cW w) ∧
        (p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ))) < syrH p hp2 (2⁻¹ : ℝ) (l + 1) (unitShift w)),
      π w * (p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ))) ≤ hchild)
    (hd_large : cSb ^ (1 / q') * (p : ℝ) ^ (-(qStar * ε / (4 * q')) * ((l + 2 : ℕ) : ℝ)) ≤
      cBulk / 2) :
    (cBulk / 2) * (p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ))) * hb ≤ hchild :=
  bulk_mode_holder_carry_escape_step words I_bulk (hbulk_excised.trans Finset.sdiff_subset)
    hq hq' hcSb hε hγ hcBulk_pos hhb hπ_nn hμ_nn hbulk_win hW_width hcond_dom
    hR hSB hshift hcBulk_mass hchild_ge hd_large

/-- Corollary when `I_bulk ⊆ words \ W_pole` captures all non-pole unit-carry mass up to tail
`δ_tail`: yields `cBulk = c0 - δ_pole - δ_tail`. -/
theorem pole_excised_tail_bulk_holder_carry_escape_step
    {p l sRef J : ℕ} [Fact p.Prime] {hp2 : p ≠ 2}
    {W : Type*} (words W_pole I_bulk : Finset W)
    (hpole_sub : W_pole ⊆ words) (hbulk_excised : I_bulk ⊆ words \ W_pole)
    {π : W → ℝ} {cW : W → ZMod (p ^ (l + 2))} {sW : W → ℕ}
    {unitShift : W → (ZMod (p ^ (l + 2)))ˣ} {a : ZMod (p ^ (l + 2))}
    {μ_bulk : ZMod (p ^ (l + 2)) → ℝ} {q q' ε γ qStar cSb c0 δ_pole δ_tail hb hchild : ℝ}
    (hq : 1 < q) (hq' : q' = q / (q - 1)) (hcSb : 0 < cSb) (hε : 0 < ε)
    (hγ : γ ≤ qStar * ε / 4) (hδ_lt : δ_pole + δ_tail < c0) (hhb : 0 < hb)
    (hπ_nn : ∀ w ∈ words, 0 ≤ π w) (hμ_nn : ∀ c, 0 ≤ μ_bulk c)
    (hc0 : c0 ≤ ∑ w ∈ words.filter (fun w => IsUnit (a - cW w)), π w)
    (hpole_mass : ∑ w ∈ W_pole, π w ≤ δ_pole)
    (htail_mass : ∑ w ∈ (words \ W_pole) \ I_bulk, π w ≤ δ_tail)
    (hbulk_win : ∀ w ∈ I_bulk, sRef ≤ sW w ∧ sW w ≤ sRef + J)
    (hW_width : (J : ℝ) * Real.log 2 ≤ (ε * ((l + 2 : ℕ) : ℝ) / 2) * Real.log p)
    (hcond_dom : ∀ c : ZMod (p ^ (l + 2)), ∑ w ∈ I_bulk.filter (fun w => cW w = c), π w ≤ μ_bulk c)
    (hR : ∑ c : ZMod (p ^ (l + 2)), (μ_bulk c) ^ q ≤
      (p : ℝ) ^ (-(q - 1) * (1 - γ) * ((l + 2 : ℕ) : ℝ)))
    (hSB : ((syrColdSet p hp2 (2⁻¹ : ℝ) (l + 1)
        ((p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ) / 2)))).card : ℝ) ≤
      cSb * (p : ℝ) ^ ((1 - qStar * ε / 2) * ((l + 2 : ℕ) : ℝ)))
    (hshift : ∀ w ∈ words, IsUnit (a - cW w) →
      ((unitShift w : (ZMod (p ^ (l + 2)))ˣ) : ZMod (p ^ (l + 2))) =
        ((twoUnit p (l + 2) hp2 ^ sW w : (ZMod (p ^ (l + 2)))ˣ) : ZMod (p ^ (l + 2))) * (a - cW w))
    (hchild_ge : hb * ∑ w ∈ words.filter (fun w =>
      IsUnit (a - cW w) ∧
        (p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ))) < syrH p hp2 (2⁻¹ : ℝ) (l + 1) (unitShift w)),
      π w * (p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ))) ≤ hchild)
    (hd_large : cSb ^ (1 / q') * (p : ℝ) ^ (-(qStar * ε / (4 * q')) * ((l + 2 : ℕ) : ℝ)) ≤
      (c0 - δ_pole - δ_tail) / 2) :
    ((c0 - δ_pole - δ_tail) / 2) * (p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ))) * hb ≤ hchild := by
  have hsub_u : words.filter (fun w => IsUnit (a - cW w)) ⊆
      I_bulk.filter (fun w => IsUnit (a - cW w)) ∪ (W_pole ∪ ((words \ W_pole) \ I_bulk)) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hm, hu⟩
    by_cases hp_m : w ∈ W_pole
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hp_m)
    · by_cases hb_m : w ∈ I_bulk
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb_m, hu⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hm, hp_m⟩, hb_m⟩))
  have hnn_u : ∀ w ∈ I_bulk.filter (fun w => IsUnit (a - cW w)) ∪
      (W_pole ∪ ((words \ W_pole) \ I_bulk)), 0 ≤ π w := fun w hw => by
    rcases Finset.mem_union.mp hw with h1 | h2
    · exact hπ_nn w (Finset.sdiff_subset (hbulk_excised (Finset.mem_filter.mp h1).1))
    · rcases Finset.mem_union.mp h2 with h21 | h22
      · exact hπ_nn w (hpole_sub h21)
      · exact hπ_nn w (Finset.sdiff_subset (Finset.sdiff_subset h22))
  have hcov : ∑ w ∈ words.filter (fun w => IsUnit (a - cW w)), π w ≤
      (∑ w ∈ I_bulk.filter (fun w => IsUnit (a - cW w)), π w) +
      (∑ w ∈ W_pole, π w) + (∑ w ∈ (words \ W_pole) \ I_bulk, π w) := by
    have hsum_union_le : ∀ (s₁ s₂ : Finset W),
        (∀ w ∈ s₁, 0 ≤ π w) → (∀ w ∈ s₂, 0 ≤ π w) →
        ∑ w ∈ s₁ ∪ s₂, π w ≤ ∑ w ∈ s₁, π w + ∑ w ∈ s₂, π w := fun s₁ s₂ hs₁ hs₂ => by
      have hui := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := π)
      have hinter : 0 ≤ ∑ w ∈ s₁ ∩ s₂, π w :=
        Finset.sum_nonneg fun w hw => hs₁ w (Finset.mem_inter.mp hw).1
      linarith
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun w hw _ => hnn_u w hw)
    have h2 := hsum_union_le (I_bulk.filter (fun w => IsUnit (a - cW w)))
      (W_pole ∪ ((words \ W_pole) \ I_bulk))
      (fun w hw => hnn_u w (Finset.mem_union_left _ hw))
      (fun w hw => hnn_u w (Finset.mem_union_right _ hw))
    have h3 := hsum_union_le W_pole ((words \ W_pole) \ I_bulk)
      (fun w hw => hπ_nn w (hpole_sub hw))
      (fun w hw => hπ_nn w (Finset.sdiff_subset (Finset.sdiff_subset hw)))
    linarith
  have hcBulk_mass : c0 - δ_pole - δ_tail ≤ ∑ w ∈ I_bulk.filter (fun w => IsUnit (a - cW w)), π w := by
    linarith
  exact pole_excised_bulk_holder_carry_escape_step words W_pole I_bulk hpole_sub hbulk_excised
    hq hq' hcSb hε hγ (by linarith) hhb hπ_nn hμ_nn hpole_mass hbulk_win hW_width hcond_dom
    hR hSB hshift hcBulk_mass hchild_ge hd_large

/-- **Width-floored bulk-mode Hölder carry-escape step:** explicitly enforces `J_min ≤ J`
alongside `J log 2 ≤ (ε (l + 2) / 2) log p` to rule out narrow `J < J_min` pole spikes. -/
theorem width_floored_bulk_holder_carry_escape_step
    {p l sRef J_min J : ℕ} [Fact p.Prime] {hp2 : p ≠ 2}
    {W : Type*} (words W_pole I_bulk : Finset W)
    (hpole_sub : W_pole ⊆ words) (hbulk_excised : I_bulk ⊆ words \ W_pole)
    {π : W → ℝ} {cW : W → ZMod (p ^ (l + 2))} {sW : W → ℕ}
    {unitShift : W → (ZMod (p ^ (l + 2)))ˣ} {a : ZMod (p ^ (l + 2))}
    {μ_bulk : ZMod (p ^ (l + 2)) → ℝ} {q q' ε γ qStar cSb cBulk δ_pole hb hchild : ℝ}
    (hq : 1 < q) (hq' : q' = q / (q - 1)) (hcSb : 0 < cSb) (hε : 0 < ε)
    (hγ : γ ≤ qStar * ε / 4) (hcBulk_pos : 0 < cBulk) (hhb : 0 < hb)
    (hπ_nn : ∀ w ∈ words, 0 ≤ π w) (hμ_nn : ∀ c, 0 ≤ μ_bulk c)
    (hpole_mass : ∑ w ∈ W_pole, π w ≤ δ_pole)
    (hbulk_win : ∀ w ∈ I_bulk, sRef ≤ sW w ∧ sW w ≤ sRef + J)
    (hJ_floor : J_min ≤ J)
    (hW_width : (J : ℝ) * Real.log 2 ≤ (ε * ((l + 2 : ℕ) : ℝ) / 2) * Real.log p)
    (hcond_dom : ∀ c : ZMod (p ^ (l + 2)), ∑ w ∈ I_bulk.filter (fun w => cW w = c), π w ≤ μ_bulk c)
    (hR : ∑ c : ZMod (p ^ (l + 2)), (μ_bulk c) ^ q ≤
      (p : ℝ) ^ (-(q - 1) * (1 - γ) * ((l + 2 : ℕ) : ℝ)))
    (hSB : ((syrColdSet p hp2 (2⁻¹ : ℝ) (l + 1)
        ((p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ) / 2)))).card : ℝ) ≤
      cSb * (p : ℝ) ^ ((1 - qStar * ε / 2) * ((l + 2 : ℕ) : ℝ)))
    (hshift : ∀ w ∈ words, IsUnit (a - cW w) →
      ((unitShift w : (ZMod (p ^ (l + 2)))ˣ) : ZMod (p ^ (l + 2))) =
        ((twoUnit p (l + 2) hp2 ^ sW w : (ZMod (p ^ (l + 2)))ˣ) : ZMod (p ^ (l + 2))) * (a - cW w))
    (hcBulk_mass : cBulk ≤ ∑ w ∈ I_bulk.filter (fun w => IsUnit (a - cW w)), π w)
    (hchild_ge : hb * ∑ w ∈ words.filter (fun w =>
      IsUnit (a - cW w) ∧
        (p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ))) < syrH p hp2 (2⁻¹ : ℝ) (l + 1) (unitShift w)),
      π w * (p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ))) ≤ hchild)
    (hd_large : cSb ^ (1 / q') * (p : ℝ) ^ (-(qStar * ε / (4 * q')) * ((l + 2 : ℕ) : ℝ)) ≤
      cBulk / 2) :
    (J_min : ℝ) * Real.log 2 ≤ (ε * ((l + 2 : ℕ) : ℝ) / 2) * Real.log p ∧
    (cBulk / 2) * (p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ))) * hb ≤ hchild := by
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hJmin_le : (J_min : ℝ) * Real.log 2 ≤ (ε * ((l + 2 : ℕ) : ℝ) / 2) * Real.log p :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hJ_floor) hlog2_nn).trans hW_width
  exact ⟨hJmin_le, pole_excised_bulk_holder_carry_escape_step words W_pole I_bulk
    hpole_sub hbulk_excised hq hq' hcSb hε hγ hcBulk_pos hhb hπ_nn hμ_nn hpole_mass hbulk_win
    hW_width hcond_dom hR hSB hshift hcBulk_mass hchild_ge hd_large⟩

/-- **Deeply-cold vs. mild-parent two-branch escape dichotomy:**
for any cutoff `δ_cold > 0`, either `δ_cold ≤ hb` (Tree-Doubling mild-parent floor
`η ^ d * δ_cold ≤ hchild`) or `hb < δ_cold` (discharged by pole-excised bulk Hölder escape). -/
theorem deeply_cold_vs_mild_parent_dichotomy
    {p d : ℕ} {η δ_cold cBulk ε hb hchild : ℝ} (hη : 0 ≤ η)
    (hmild : δ_cold ≤ hb → η ^ d * hb ≤ hchild)
    (hcold : hb < δ_cold → (cBulk / 2) * (p : ℝ) ^ (-(ε * (d : ℝ))) * hb ≤ hchild) :
    η ^ d * δ_cold ≤ hchild ∨ (cBulk / 2) * (p : ℝ) ^ (-(ε * (d : ℝ))) * hb ≤ hchild := by
  rcases le_or_gt δ_cold hb with h | h
  · exact Or.inl ((mul_le_mul_of_nonneg_left h (pow_nonneg hη d)).trans (hmild h))
  · exact Or.inr (hcold h)

/-- Exponential cutoff specialisation (`δ_cold = p ^ (-η₀ * b)`, `η = p ^ (-ε_td)`), explicitly
exhibiting the exact exponent trade-off between mild-parent Tree-Doubling and cold-parent escape. -/
theorem deeply_cold_vs_mild_parent_exp_tradeoff
    {p b d : ℕ} (hp : 1 ≤ p) {ε_td η0 cBulk ε hb hchild : ℝ}
    (hmild : (p : ℝ) ^ (-η0 * (b : ℝ)) ≤ hb →
      ((p : ℝ) ^ (-ε_td)) ^ d * hb ≤ hchild)
    (hcold : hb < (p : ℝ) ^ (-η0 * (b : ℝ)) →
      (cBulk / 2) * (p : ℝ) ^ (-(ε * (d : ℝ))) * hb ≤ hchild) :
    (p : ℝ) ^ (-(ε_td * (d : ℝ) + η0 * (b : ℝ))) ≤ hchild ∨
      (cBulk / 2) * (p : ℝ) ^ (-(ε * (d : ℝ))) * hb ≤ hchild := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdich := deeply_cold_vs_mild_parent_dichotomy
    (η := (p : ℝ) ^ (-ε_td)) (δ_cold := (p : ℝ) ^ (-η0 * (b : ℝ)))
    (Real.rpow_nonneg hp_pos.le _) hmild hcold
  rcases hdich with h1 | h2
  · left
    have heq : ((p : ℝ) ^ (-ε_td)) ^ d * (p : ℝ) ^ (-η0 * (b : ℝ)) =
        (p : ℝ) ^ (-(ε_td * (d : ℝ) + η0 * (b : ℝ))) := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ (-ε_td)) d, ← Real.rpow_mul hp_pos.le,
        ← Real.rpow_add hp_pos]
      congr 1; ring
    rwa [heq] at h1
  · exact Or.inr h2

/-! ## 2. Exact `lcp = b - 3, Delta_S = 0` Two-Term Cancellation & Diagonal Zero-Collision -/

/-- Same-sum last-3-digit word update setting index `b - 3` to `T - A`, `b - 2` to `A - a`,
and `b - 1` to `a`. -/
def sameSumLast3Word {b : ℕ} (hb : 3 ≤ b) (u₀ : Fin b → ℕ) (T A a : ℕ) : Fin b → ℕ :=
  Function.update
    (Function.update
      (Function.update u₀ ⟨b - 3, by omega⟩ (T - A))
      ⟨b - 2, by omega⟩ (A - a))
    ⟨b - 1, by omega⟩ a

/-- Total sum of `sameSumLast3Word` is independent of `(A, a)` whenever `a ≤ A ≤ T`. -/
theorem sameSumLast3Word_sum_eq {b : ℕ} (hb : 3 ≤ b) (u₀ : Fin b → ℕ)
    {T A₁ a₁ A₂ a₂ : ℕ} (h1 : a₁ ≤ A₁) (h1T : A₁ ≤ T) (h2 : a₂ ≤ A₂) (h2T : A₂ ≤ T) :
    ∑ j : Fin b, sameSumLast3Word hb u₀ T A₁ a₁ j =
      ∑ j : Fin b, sameSumLast3Word hb u₀ T A₂ a₂ j := by
  let j0 : Fin b := ⟨b - 3, by omega⟩
  let j1 : Fin b := ⟨b - 2, by omega⟩
  let j2 : Fin b := ⟨b - 1, by omega⟩
  have h01 : j0 ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp only [j0, j1] at this; omega
  have h02 : j0 ≠ j2 := fun h => by have := congrArg Fin.val h; dsimp only [j0, j2] at this; omega
  have h12 : j1 ≠ j2 := fun h => by have := congrArg Fin.val h; dsimp only [j1, j2] at this; omega
  have heval : ∀ A a, a ≤ A → A ≤ T →
      ∑ j : Fin b, sameSumLast3Word hb u₀ T A a j =
        T + ∑ j ∈ ((Finset.univ.erase j2).erase j1).erase j0, u₀ j := fun A a ha hAT => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j2),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12, Finset.mem_univ j1⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01, Finset.mem_erase.mpr ⟨h02, Finset.mem_univ j0⟩⟩)]
    have hrest : ∑ j ∈ ((Finset.univ.erase j2).erase j1).erase j0, sameSumLast3Word hb u₀ T A a j =
        ∑ j ∈ ((Finset.univ.erase j2).erase j1).erase j0, u₀ j :=
      Finset.sum_congr rfl fun j hj => by
        simp [sameSumLast3Word, j0, j1, j2, (Finset.mem_erase.mp hj).1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1]
    rw [hrest]
    simp only [sameSumLast3Word, j0, j1, j2, Function.update_self, Function.update_of_ne h12,
      Function.update_of_ne h02, Function.update_of_ne h01]
    omega
  rw [heval A₁ a₁ h1 h1T, heval A₂ a₂ h2 h2T]

/-- **Exact `lcp = b - 3, Delta_S = 0` two-term integer cancellation law:**
for any `p : ℕ`, `b ≥ 3`, and `a₁ ≤ A₁ ≤ T`, `a₂ ≤ A₂ ≤ T`,
`M(u) - M(v) = p^(b - 3) * ((2^A₁ - 2^A₂) + p * (2^a₁ - 2^a₂))` in `ℤ`. -/
theorem syrWordInt_sameSumLast3Word_sub_eq (p : ℕ) {b : ℕ} (hb : 3 ≤ b) (u₀ : Fin b → ℕ)
    {T A₁ a₁ A₂ a₂ : ℕ} (h1 : a₁ ≤ A₁) (h1T : A₁ ≤ T) (h2 : a₂ ≤ A₂) (h2T : A₂ ≤ T) :
    (syrWordInt p (sameSumLast3Word hb u₀ T A₁ a₁) : ℤ) -
      (syrWordInt p (sameSumLast3Word hb u₀ T A₂ a₂) : ℤ) =
    (p : ℤ) ^ (b - 3) * (((2 : ℤ) ^ A₁ - (2 : ℤ) ^ A₂) + (p : ℤ) * ((2 : ℤ) ^ a₁ - (2 : ℤ) ^ a₂)) := by
  let j0 : Fin b := ⟨b - 3, by omega⟩
  let j1 : Fin b := ⟨b - 2, by omega⟩
  let j2 : Fin b := ⟨b - 1, by omega⟩
  have h01 : j0 ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp only [j0, j1] at this; omega
  have h02 : j0 ≠ j2 := fun h => by have := congrArg Fin.val h; dsimp only [j0, j2] at this; omega
  have h12 : j1 ≠ j2 := fun h => by have := congrArg Fin.val h; dsimp only [j1, j2] at this; omega
  let u := sameSumLast3Word hb u₀ T A₁ a₁
  let v := sameSumLast3Word hb u₀ T A₂ a₂
  have hsuf_eq : ∀ j : Fin b, j ≠ j0 → j ≠ j1 → suffixSum u j = suffixSum v j := fun j hj0 hj1 => by
    by_cases hj2 : j = j2
    · subst hj2
      unfold suffixSum
      have hf : Finset.univ.filter (fun i : Fin b => j2 < i) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt, Fin.le_def, j2]; omega
      simp [hf]
    · have hpart_u := prefixPartialSum_add_suffixSum u j
      have hpart_v := prefixPartialSum_add_suffixSum v j
      have hsum_eq := sameSumLast3Word_sum_eq hb u₀ h1 h1T h2 h2T
      have hj_lt : j.val < b - 3 := by
        have : j.val ≠ b - 3 := fun h => hj0 (Fin.ext h)
        have : j.val ≠ b - 2 := fun h => hj1 (Fin.ext h)
        have : j.val ≠ b - 1 := fun h => hj2 (Fin.ext h)
        omega
      have hpre : prefixPartialSum u j = prefixPartialSum v j :=
        Finset.sum_congr rfl fun i hi => by
          have hi_le : i.val ≤ j.val := (Finset.mem_filter.mp hi).2
          simp [u, v, sameSumLast3Word,
            show i ≠ ⟨b - 3, by omega⟩ from fun h => by have := congrArg Fin.val h; dsimp at this; omega,
            show i ≠ ⟨b - 2, by omega⟩ from fun h => by have := congrArg Fin.val h; dsimp at this; omega,
            show i ≠ ⟨b - 1, by omega⟩ from fun h => by have := congrArg Fin.val h; dsimp at this; omega]
      rw [hpre] at hpart_u
      have hsum_uv : ∑ i : Fin b, u i = ∑ i : Fin b, v i := hsum_eq
      omega
  have hsuf_j0 : ∀ A a, a ≤ A → suffixSum (sameSumLast3Word hb u₀ T A a) j0 = A := fun A a ha => by
    unfold suffixSum
    have hf : Finset.univ.filter (fun i : Fin b => j0 < i) = {j1, j2} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.lt_def, Fin.ext_iff, j0, j1, j2]; omega
    rw [hf, Finset.sum_pair h12]
    simp only [sameSumLast3Word, j1, j2, Function.update_self, Function.update_of_ne h12]; omega
  have hsuf_j1 : ∀ A a, suffixSum (sameSumLast3Word hb u₀ T A a) j1 = a := fun A a => by
    unfold suffixSum
    have hf : Finset.univ.filter (fun i : Fin b => j1 < i) = {j2} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.lt_def, Fin.ext_iff, j1, j2]; omega
    rw [hf, Finset.sum_singleton]
    simp only [sameSumLast3Word, j2, Function.update_self]
  unfold syrWordInt
  rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ j1⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase j0).erase j1,
      (((p ^ j.val * 2 ^ suffixSum u j : ℕ) : ℤ) - ((p ^ j.val * 2 ^ suffixSum v j : ℕ) : ℤ)) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [hsuf_eq j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1,
        sub_self]
  rw [hrest, add_zero, hsuf_j0 A₁ a₁ h1, hsuf_j0 A₂ a₂ h2, hsuf_j1 A₁ a₁, hsuf_j1 A₂ a₂]
  have hp_pow : (p : ℤ) ^ (b - 2) = (p : ℤ) ^ (b - 3) * (p : ℤ) := by
    rw [← pow_succ]; congr 1; omega
  change ((p ^ (b - 3) * 2 ^ A₁ : ℕ) : ℤ) - ((p ^ (b - 3) * 2 ^ A₂ : ℕ) : ℤ) +
    (((p ^ (b - 2) * 2 ^ a₁ : ℕ) : ℤ) - ((p ^ (b - 2) * 2 ^ a₂ : ℕ) : ℤ)) = _
  push_cast
  rw [hp_pow]
  ring

/-- **Exact `a₁ = a₂` diagonal non-Wieferich criterion (`lcp = b - 3, Delta_S = 0`):**
for any odd prime `p` with `orderOf (2 : ZMod p) = r` and `¬ (p ^ 2 ∣ 2 ^ r - 1)`,
`syrPrefixRes p hp2 b (b + e) (sameSumLast3Word hb u₀ T A₁ a) = syrPrefixRes p hp2 b (b + e) (sameSumLast3Word hb u₀ T A₂ a)`
if and only if `r * p ^ (2 + e) ∣ |A₂ - A₁|`. -/
theorem syrPrefixRes_sameSumLast3_diag_eq_iff {p : ℕ} [hp_fact : Fact p.Prime] (hp2 : p ≠ 2)
    {b r e T A₁ A₂ a : ℕ} (hb : 3 ≤ b) (_hr : 1 ≤ r)
    (hord : orderOf (2 : ZMod p) = r) (hnd2 : ¬ (p ^ 2 ∣ 2 ^ r - 1))
    (u₀ : Fin b → ℕ) (h1 : a ≤ A₁) (h1T : A₁ ≤ T) (h2 : a ≤ A₂) (h2T : A₂ ≤ T) :
    syrPrefixRes p hp2 b (b + e) (sameSumLast3Word hb u₀ T A₁ a) =
      syrPrefixRes p hp2 b (b + e) (sameSumLast3Word hb u₀ T A₂ a) ↔
      r * p ^ (2 + e) ∣ ((A₂ : ℤ) - (A₁ : ℤ)).natAbs := by
  have hp : p.Prime := hp_fact.out
  have hd1 : p ∣ 2 ^ r - 1 := by
    have hpow : (2 : ZMod p) ^ r = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow, sub_self])
  have hsum := sameSumLast3Word_sum_eq hb u₀ h1 h1T h2 h2T
  rw [syrPrefixRes_sameSum_eq_iff_dvd hp2 b (b + e) hsum,
    syrWordInt_sameSumLast3Word_sub_eq p hb u₀ h1 h1T h2 h2T, sub_self, mul_zero, add_zero]
  have hM_eq : (p ^ (b + e) : ℤ) = (p : ℤ) ^ (b - 3) * (p : ℤ) ^ (3 + e) := by
    rw [← pow_add]; congr 1; omega
  rw [hM_eq, mul_dvd_mul_iff_left (pow_ne_zero (b - 3) (by exact_mod_cast hp.ne_zero))]
  by_cases hAeq : A₁ = A₂
  · subst hAeq; simp
  have hiff_nat : ∀ {x y : ℕ}, x < y →
      ((p : ℤ) ^ (3 + e) ∣ (2 : ℤ) ^ y - (2 : ℤ) ^ x ↔ r * p ^ (2 + e) ∣ y - x) := fun {x y} hxy => by
    have hfac : (2 : ℤ) ^ y - (2 : ℤ) ^ x = (2 : ℤ) ^ x * ((2 ^ (y - x) - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hxy.le]
    rw [hfac]
    have hcop : IsCoprime ((p : ℤ) ^ (3 + e)) ((2 : ℤ) ^ x) := by
      have hp_cop : Nat.Coprime p 2 := (hp.coprime_iff_not_dvd).mpr (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
      exact_mod_cast (hp_cop.pow (3 + e) x).isCoprime
    have hcop_iff : ((p : ℤ) ^ (3 + e) ∣ (2 : ℤ) ^ x * ((2 ^ (y - x) - 1 : ℕ) : ℤ)) ↔
        ((p : ℤ) ^ (3 + e) ∣ ((2 ^ (y - x) - 1 : ℕ) : ℤ)) :=
      ⟨hcop.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
    rw [hcop_iff, show (p : ℤ) ^ (3 + e) = ((p ^ (3 + e) : ℕ) : ℤ) by push_cast; rfl,
      Int.natCast_dvd_natCast, show 3 + e = 1 + (2 + e) by omega]
    constructor
    · intro hdvd
      have hr_dvd : r ∣ y - x := by
        rw [← hord, orderOf_dvd_iff_pow_eq_one]
        have h0 : ((2 ^ (y - x) - 1 : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr ((dvd_pow_self p (by omega : 1 + (2 + e) ≠ 0)).trans hdvd)
        rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
        exact sub_eq_zero.mp h0
      obtain ⟨t, ht⟩ := hr_dvd
      have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero fun h0 => by simp [h0] at ht; omega
      obtain ⟨s, hs⟩ := (odd_prime_nonwieferich_lte (e := 2 + e) hp hp2 (Nat.one_le_two_pow (n := r))
        hd1 hnd2 ht_pos).mp (by rw [← pow_mul, ← ht]; exact hdvd)
      exact ⟨s, by rw [ht, hs]; ring⟩
    · intro ⟨s, hs⟩
      have hpos_yx : 1 ≤ y - x := by omega
      have ht_pos : 1 ≤ p ^ (2 + e) * s := Nat.pos_of_ne_zero fun h0 => by
        rw [show y - x = r * (p ^ (2 + e) * s) by rw [hs]; ring, h0, mul_zero] at hpos_yx; omega
      rw [show 2 ^ (y - x) = (2 ^ r) ^ (p ^ (2 + e) * s) by rw [← pow_mul]; congr 1; rw [hs]; ring]
      exact (odd_prime_nonwieferich_lte hp hp2 (Nat.one_le_two_pow (n := r)) hd1 hnd2 ht_pos).mpr
        (dvd_mul_right _ _)
  rcases lt_or_gt_of_ne hAeq with hlt | hgt
  · have habs : ((A₂ : ℤ) - (A₁ : ℤ)).natAbs = A₂ - A₁ := by omega
    rw [habs, ← dvd_neg, neg_sub]
    exact hiff_nat hlt
  · have habs : ((A₂ : ℤ) - (A₁ : ℤ)).natAbs = A₁ - A₂ := by omega
    rw [habs]
    exact hiff_nat hgt

/-- **Exact zero fine carry collisions on the `a₁ = a₂` diagonal for `T ≤ r * p ^ 3`.** -/
theorem sameSumLast3_diag_zero_carry_collision_of_le_rp3 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {b r e T A₁ A₂ a : ℕ} (hb : 3 ≤ b) (hr : 1 ≤ r) (he : 1 ≤ e)
    (hord : orderOf (2 : ZMod p) = r) (hnd2 : ¬ (p ^ 2 ∣ 2 ^ r - 1)) (hT : T ≤ r * p ^ 3)
    (u₀ : Fin b → ℕ) (h1 : a ≤ A₁) (h1T : A₁ < T) (h2 : a ≤ A₂) (h2T : A₂ < T) (hne : A₁ ≠ A₂) :
    syrPrefixRes p hp2 b (b + e) (sameSumLast3Word hb u₀ T A₁ a) ≠
      syrPrefixRes p hp2 b (b + e) (sameSumLast3Word hb u₀ T A₂ a) := by
  intro heq
  have hdvd := (syrPrefixRes_sameSumLast3_diag_eq_iff hp2 (e := e) hb hr hord hnd2 u₀ h1 h1T.le h2 h2T.le).mp heq
  have hpos : 0 < ((A₂ : ℤ) - (A₁ : ℤ)).natAbs := by omega
  have hle : r * p ^ 3 ≤ r * p ^ (2 + e) :=
    Nat.mul_le_mul_left r (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega))
  have := Nat.le_of_dvd hpos hdvd
  omega

/-- Unconditional `p = 3, r = 2` instantiation: zero diagonal carry collisions for `T ≤ 54`. -/
theorem sameSumLast3_diag_zero_collision_p3 {b e T A₁ A₂ a : ℕ} (hb : 3 ≤ b) (he : 1 ≤ e)
    (hT : T ≤ 54) (u₀ : Fin b → ℕ) (h1 : a ≤ A₁) (h1T : A₁ < T) (h2 : a ≤ A₂) (h2T : A₂ < T)
    (hne : A₁ ≠ A₂) :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    syrPrefixRes 3 (by norm_num) b (b + e) (sameSumLast3Word hb u₀ T A₁ a) ≠
      syrPrefixRes 3 (by norm_num) b (b + e) (sameSumLast3Word hb u₀ T A₂ a) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord : orderOf (2 : ZMod 3) = 2 := by
    rw [orderOf_eq_iff (by norm_num : 0 < 2)]
    exact ⟨by decide, fun m hm hm0 => by interval_cases m; decide⟩
  exact sameSumLast3_diag_zero_carry_collision_of_le_rp3 (by norm_num) hb (by norm_num) he hord
    (by norm_num) (by omega) u₀ h1 h1T h2 h2T hne

/-- Unconditional `p = 5, r = 4` instantiation: zero diagonal carry collisions for `T ≤ 500`. -/
theorem sameSumLast3_diag_zero_collision_p5 {b e T A₁ A₂ a : ℕ} (hb : 3 ≤ b) (he : 1 ≤ e)
    (hT : T ≤ 500) (u₀ : Fin b → ℕ) (h1 : a ≤ A₁) (h1T : A₁ < T) (h2 : a ≤ A₂) (h2T : A₂ < T)
    (hne : A₁ ≠ A₂) :
    let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    syrPrefixRes 5 (by norm_num) b (b + e) (sameSumLast3Word hb u₀ T A₁ a) ≠
      syrPrefixRes 5 (by norm_num) b (b + e) (sameSumLast3Word hb u₀ T A₂ a) := by
  let _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hord : orderOf (2 : ZMod 5) = 4 := by
    rw [orderOf_eq_iff (by norm_num : 0 < 4)]
    exact ⟨by decide, fun m hm hm0 => by interval_cases m <;> decide⟩
  exact sameSumLast3_diag_zero_carry_collision_of_le_rp3 (by norm_num) hb (by norm_num) he hord
    (by norm_num) (by omega) u₀ h1 h1T h2 h2T hne

/-! ## 3. Five Explicit Non-Vacuity Witnesses -/

/-- Witness 1: Exact `α`-invariance and Parseval carry-energy floor `-1 ≤ carryCovRatio` on
a concrete fixed-sum slice in `ZMod 9`. -/
example :
    let W_S : Finset (Fin 2 → ℕ) := {![1, 2], ![2, 1]}
    let τ : (Fin 2 → ℕ) → ZMod (3 ^ (1 + 1)) := fun w => ((w 0 : ℕ) : ZMod 9)
    carryCovRatio 3 1 W_S (fun u => ((2 : ℝ) ^ (-(1 : ℝ))) ^ (∑ j : Fin 2, u j)) τ (addProj 3 1 1) =
      carryCovRatio 3 1 W_S (fun u => ((2 : ℝ) ^ (-(2 : ℝ))) ^ (∑ j : Fin 2, u j)) τ (addProj 3 1 1) ∧
    -1 ≤ carryCovRatio 3 1 W_S (fun _ => (1 : ℝ)) τ (addProj 3 1 1) := by
  intro W_S τ
  have hsum : ∀ u ∈ W_S, ∑ j : Fin 2, u j = 3 := fun u hu => by
    simp only [W_S, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> rw [Fin.sum_univ_two] <;> decide
  have hα := carryCovRatio_geom_alpha_invariant (p := 3) (d := 1) (S := 3) W_S hsum
    (c₁ := 1) (c₂ := 1) (α₁ := 1) (α₂ := 2) (by norm_num) (by norm_num) τ (addProj 3 1 1)
  simp only [one_mul] at hα
  have hdiag : 0 < diagEnergy W_S (fun _ => (1 : ℝ)) := by
    unfold diagEnergy
    have hcard : W_S.card = 2 := by
      rw [Finset.card_pair]; intro h; have := congrFun h 0; norm_num at this
    simp [hcard]
  exact ⟨hα, addProj_neg_one_le_carryCovRatio (p := 3) (b := 1) (d := 1) (by norm_num) (by norm_num)
    W_S (fun _ => (1 : ℝ)) τ hdiag⟩

/-- Witness 2: Exact `q = 2` `(4/7, 2/7, 1/7)` collision sum `3/7 > 1/3` and excess exponent. -/
example :
    (∑ k : Fin 3, (halvingThreePMF k) ^ (2 : ℝ) = 3 / 7) ∧
    (1 / 3 : ℝ) < 3 / 7 ∧
    renyiExcessExp 3 2 2 halvingThreePMF = 1 - Real.log (7 / 3) / (2 * Real.log 3) :=
  ⟨halvingThreePMF_renyi2_sum_eq.1, halvingThreePMF_renyi2_sum_eq.2,
    by simpa using halvingThreePMF_renyiExcessExp_two 3 2⟩

/-- Witness 3: Exact `q = 3/2` `DE-0549` curve `1 - 0.82 / d < renyiExcessExp 3 d (3/2) μ`. -/
example : ∀ d : ℕ, 1 ≤ d → 1 - (0.82 : ℝ) / (d : ℝ) < renyiExcessExp 3 d (3 / 2) halvingThreePMF :=
  fun _ hd => halvingThreePMF_renyiExcessExp_32_gt hd

/-- Witness 4: Concrete `p = 3, T = 54` and `p = 5, T = 500` `lcp = b - 3` diagonal
zero-collision witnesses. -/
example :
    (let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
     syrPrefixRes 3 (by norm_num) 3 4 (sameSumLast3Word (by norm_num) ![1, 1, 1] 54 2 1) ≠
       syrPrefixRes 3 (by norm_num) 3 4 (sameSumLast3Word (by norm_num) ![1, 1, 1] 54 53 1)) ∧
    (let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
     syrPrefixRes 5 (by norm_num) 3 4 (sameSumLast3Word (by norm_num) ![1, 1, 1] 500 2 1) ≠
       syrPrefixRes 5 (by norm_num) 3 4 (sameSumLast3Word (by norm_num) ![1, 1, 1] 500 499 1)) :=
  ⟨sameSumLast3_diag_zero_collision_p3 (b := 3) (e := 1) (T := 54) (A₁ := 2) (A₂ := 53) (a := 1)
      (by norm_num) (by norm_num) (by norm_num) ![1, 1, 1] (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    sameSumLast3_diag_zero_collision_p5 (b := 3) (e := 1) (T := 500) (A₁ := 2) (A₂ := 499) (a := 1)
      (by norm_num) (by norm_num) (by norm_num) ![1, 1, 1] (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)⟩

/-- Witness 5: Concrete two-branch dichotomy with exponential cutoff `δ_cold = 3 ^ (-b / 2)`. -/
example :
    ∃ (p b d : ℕ) (ε_td η0 cBulk ε hb hchild : ℝ),
      1 ≤ p ∧ 0 < hb ∧
      ((p : ℝ) ^ (-(ε_td * (d : ℝ) + η0 * (b : ℝ))) ≤ hchild ∨
        (cBulk / 2) * (p : ℝ) ^ (-(ε * (d : ℝ))) * hb ≤ hchild) := by
  refine ⟨3, 2, 2, 1 / 2, 1 / 2, 1 / 4, 1 / 4, 1, 1, by norm_num, by norm_num, ?_⟩
  exact deeply_cold_vs_mild_parent_exp_tradeoff (p := 3) (b := 2) (d := 2) (by norm_num)
    (fun _ => by
      have h : (3 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
      have hp := pow_le_one₀ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _) h (n := 2)
      linarith)
    (fun h => by
      have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (-(1 / 2 : ℝ) * (2 : ℝ)) := by
        linarith
      have h2 : (3 : ℝ) ^ (-(1 / 2 : ℝ) * (2 : ℝ)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
      linarith)

/-! ## 4. Principal Theorem (`SB #718`) -/

/-- **Principal Theorem (`SB #718`, `KrasikovSingleSumCarryFloorAndHalvingSpikeCeilingCore`):**
Unconditional, non-closing Side-A synthesis (`collatz_conjecture_closed = false`). -/
theorem krasikov_single_sum_carry_floor_and_halving_spike_ceiling_core :
    (∀ {b p d S : ℕ} {G H : Type*} (W_S : Finset (Fin b → ℕ)),
      (∀ u ∈ W_S, ∑ j : Fin b, u j = S) →
      ∀ {c₁ c₂ α₁ α₂ : ℝ}, c₁ ≠ 0 → c₂ ≠ 0 →
      ∀ (τ : (Fin b → ℕ) → G) (π : G → H),
      carryCovRatio p d W_S (fun u => c₁ * ((2 : ℝ) ^ (-α₁)) ^ (∑ j : Fin b, u j)) τ π =
        carryCovRatio p d W_S (fun u => c₂ * ((2 : ℝ) ^ (-α₂)) ^ (∑ j : Fin b, u j)) τ π) ∧
    (∀ {W : Type*} {p b d : ℕ} (_hp : 2 ≤ p) (_hd : 1 ≤ d)
      [NeZero (p ^ (b + d))] [NeZero (p ^ b)]
      (W_I : Finset W) (w : W → ℝ) (τ : W → ZMod (p ^ (b + d))),
      0 < diagEnergy W_I w → -1 ≤ carryCovRatio p d W_I w τ (addProj p b d)) ∧
    (∀ {ι : Type*} [Fintype ι] {p d : ℕ}, 2 ≤ p → 1 ≤ d → ∀ {q : ℝ}, 1 < q →
      ∀ {μ : ι → ℝ}, (∀ i, 0 ≤ μ i) → (∑ i : ι, μ i = 1) →
      ∀ (S : Finset ι), (∀ i, i ∉ S → μ i = 0) → 1 ≤ S.card →
      1 - Real.log (S.card : ℝ) / ((d : ℝ) * Real.log p) ≤ renyiExcessExp p d q μ) ∧
    (∀ {ι : Type*} [Fintype ι] {p : ℕ}, 2 ≤ p → ∀ {q γ d : ℝ}, 1 < q →
      ∀ {μ : ι → ℝ}, (∀ i, 0 ≤ μ i) → (∑ i : ι, μ i = 1) →
      ∀ (S : Finset ι), (∀ i, i ∉ S → μ i = 0) → 1 ≤ S.card →
      (∑ i : ι, (μ i) ^ q ≤ (p : ℝ) ^ (-(q - 1) * (1 - γ) * d)) →
      (p : ℝ) ^ ((1 - γ) * d) ≤ (S.card : ℝ)) ∧
    ((∑ k : Fin 3, (halvingThreePMF k) ^ (2 : ℝ) = 3 / 7) ∧
      (∑ k : Fin 3, (halvingThreePMF k) ^ (3 / 2 : ℝ) =
        (9 + 2 * Real.sqrt 2) / (7 * Real.sqrt 7)) ∧
      (∀ d : ℕ, 1 ≤ d → 1 - (0.82 : ℝ) / (d : ℝ) < renyiExcessExp 3 d (3 / 2) halvingThreePMF)) ∧
    (∀ (p : ℕ) {b : ℕ} (hb : 3 ≤ b) (u₀ : Fin b → ℕ) {T A₁ a₁ A₂ a₂ : ℕ},
      a₁ ≤ A₁ → A₁ ≤ T → a₂ ≤ A₂ → A₂ ≤ T →
      (syrWordInt p (sameSumLast3Word hb u₀ T A₁ a₁) : ℤ) -
        (syrWordInt p (sameSumLast3Word hb u₀ T A₂ a₂) : ℤ) =
      (p : ℤ) ^ (b - 3) * (((2 : ℤ) ^ A₁ - (2 : ℤ) ^ A₂) + (p : ℤ) * ((2 : ℤ) ^ a₁ - (2 : ℤ) ^ a₂))) ∧
    (∀ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {b r e T A₁ A₂ a : ℕ} (hb : 3 ≤ b),
      1 ≤ r → orderOf (2 : ZMod p) = r → ¬ (p ^ 2 ∣ 2 ^ r - 1) →
      ∀ (u₀ : Fin b → ℕ), a ≤ A₁ → A₁ ≤ T → a ≤ A₂ → A₂ ≤ T →
      (syrPrefixRes p hp2 b (b + e) (sameSumLast3Word hb u₀ T A₁ a) =
        syrPrefixRes p hp2 b (b + e) (sameSumLast3Word hb u₀ T A₂ a) ↔
        r * p ^ (2 + e) ∣ ((A₂ : ℤ) - (A₁ : ℤ)).natAbs)) :=
  ⟨fun W_S hsum _ _ _ _ hc₁ hc₂ τ π =>
      carryCovRatio_geom_alpha_invariant W_S hsum hc₁ hc₂ τ π,
    fun hp hd _ _ W_I w τ hdiag =>
      addProj_neg_one_le_carryCovRatio hp hd W_I w τ hdiag,
    fun hp hd _ hq _ hμ hsum S hsupp hK =>
      k_atom_renyiExcessExp_lower hp hd hq hμ hsum S hsupp hK,
    fun hp _ _ _ hq _ hμ hsum S hsupp hK hR =>
      exp_support_size_necessity hp hq hμ hsum S hsupp hK hR,
    ⟨halvingThreePMF_renyi2_sum_eq.1, halvingThreePMF_renyi32_sum_eq,
      fun _ hd => halvingThreePMF_renyiExcessExp_32_gt hd⟩,
    fun p _ hb u₀ _ _ _ _ _ h1 h1T h2 h2T =>
      syrWordInt_sameSumLast3Word_sub_eq p hb u₀ h1 h1T h2 h2T,
    fun {_} _ hp2 {_ _ _ _ _ _ _} hb hr hord hnd2 u₀ h1 h1T h2 h2T =>
      syrPrefixRes_sameSumLast3_diag_eq_iff hp2 hb hr hord hnd2 u₀ h1 h1T h2 h2T⟩

end CollatzAnalytic.KrasikovSingleSumCarryFloorAndHalvingSpikeCeilingCore

/- APAF Bioinformatics | KrasikovSingleSumCarryFloorAndHalvingSpikeCeilingCore.lean | Approved | 2026-12-28 -/
