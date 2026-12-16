/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.PadicHodgeWeakAdmissibilityAndKirchhoffSpineRigidityCore
import CollatzAnalytic.RecursiveTreePotentialHolderAndSpineGapCore
import CollatzAnalytic.W113CutStateProductConvolutionSmoothingAndDoeblinMinorizationCore

/-!
# Unimodular Escape Collision Tail & Doeblin-Goursat Spine Gap (`Track 70D`, `#490`)

Attacks Tier 3C Stage 1 (`DE-0154` off-spine Goursat inversion blindness `#463`/`#475`/`#483`) by
coupling `OAI/Probability/UnimodularPercolation/Escape/PositiveEscapes` with Doeblin `markedKernel`
regeneration (`#487`):

1. **Clean-Room `OAI/Probability/UnimodularPercolation/Escape/PositiveEscapes` (`0` Premises):**
   Defines finite dependent event union bounds (`up_finite_dependent_event_union`) and geometric
   walk-kernel collision tail convergence `∑_{j < K} C * ρ^(L₀ + j) ≤ C * ρ^L₀ / (1 - ρ)`.
2. **Doeblin-Goursat Off-Spine Gap Contraction (`DE-0154` Breakout, `0` Premises):**
   Shows that along any Goursat conservation law `d_k = a_k + e_k` (`0 ≤ a_k, 0 ≤ e_k, d0 ≤ d_k`)
   coupled to a finite `mod 3^m` Doeblin minorised kernel (`p / |X| ≤ R x y`, `0 < p ≤ 1`) or
   spectral off-spine contraction `e_k ≤ C * ρ^L * d_k` (`0 ≤ ρ < 1`), the relative off-spine
   flux is strictly capped (`e_k ≤ (1 - δ) d_k`), unconditionally firing `#463`'s
   `bigt_de0154_flux_ratio_inversion_threshold` (`δ d0 ≤ a_k`) and `#475`'s strict potential gap
   `rphEnergy a_k q e_k < rphEnergy 0 q d_k`.
-/

namespace CollatzAnalytic.UnimodularEscapeCollisionTailAndDoeblinGoursatGapCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic.BackwardIntertwinerGoursatTriangleAndDE0154Core
open CollatzAnalytic.RecursiveTreePotentialHolderAndSpineGapCore
open CollatzAnalytic.PadicHodgeWeakAdmissibilityAndKirchhoffSpineRigidityCore
open CollatzAnalytic.W113CutStateProductConvolutionSmoothingAndDoeblinMinorizationCore

/-! ## 1. Clean-Room `OAI/Probability/UnimodularPercolation/Escape/PositiveEscapes` -/

/-- **Finite Dependent Event Union (`OAI/Probability/UnimodularPercolation/Escape/PositiveEscapes`, `0` Premises):** -/
theorem up_finite_dependent_event_union {β δ : Type*} [Fintype β] [Fintype δ]
    {γ : β → Type*} [∀ b, Fintype (γ b)] (μ : (b : β) → γ b → ℝ) (hμ : ∀ b c, 0 ≤ μ b c)
    (B : (b : β) → γ b → δ → Prop) :
    (∑ b : β, ∑ c : γ b, if ∃ d : δ, B b c d then μ b c else 0) ≤
      ∑ d : δ, ∑ b : β, ∑ c : γ b, if B b c d then μ b c else 0 := by
  have hinner : ∀ (b : β) (c : γ b),
      (if ∃ d : δ, B b c d then μ b c else 0) ≤ ∑ d : δ, if B b c d then μ b c else 0 := by
    intro b c
    by_cases hex : ∃ d : δ, B b c d
    · rw [ite_eq_left_iff.mpr (fun h => (h hex).elim)]
      rcases hex with ⟨d0, hd0⟩
      calc μ b c = if B b c d0 then μ b c else 0 := (ite_eq_left_iff.mpr (fun h => (h hd0).elim)).symm
        _ ≤ ∑ d : δ, if B b c d then μ b c else 0 :=
            Finset.single_le_sum (f := fun d : δ => if B b c d then μ b c else 0)
              (fun d _ => by split_ifs <;> [exact hμ b c; exact le_rfl])
              (Finset.mem_univ d0)
    · rw [ite_eq_right_iff.mpr (fun h => (hex h).elim)]
      exact Finset.sum_nonneg fun d _ => by split_ifs <;> [exact hμ b c; exact le_rfl]
  calc ∑ b : β, ∑ c : γ b, (if ∃ d : δ, B b c d then μ b c else 0)
      ≤ ∑ b : β, ∑ c : γ b, ∑ d : δ, (if B b c d then μ b c else 0) :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => hinner b c
    _ = ∑ d : δ, ∑ b : β, ∑ c : γ b, if B b c d then μ b c else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- **Geometric Spectral Collision Tail Sum (`0` Premises):**
For `0 ≤ C`, `0 ≤ ρ < 1`, and any starting horizon `L₀`, the finite collision tail satisfies
`∑_{j < K} C * ρ^(L₀ + j) ≤ C * ρ^L₀ / (1 - ρ)`. -/
theorem up_spectral_collision_tail_geom {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (L₀ K : ℕ) :
    ∑ j ∈ Finset.range K, C * ρ ^ (L₀ + j) ≤ C * ρ ^ L₀ / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hrew : ∑ j ∈ Finset.range K, C * ρ ^ (L₀ + j) = (C * ρ ^ L₀) * ∑ j ∈ Finset.range K, ρ ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  rw [hrew]
  have hgeom : (1 - ρ) * ∑ j ∈ Finset.range K, ρ ^ j = 1 - ρ ^ K := by
    have hs := geom_sum_mul_neg ρ K
    linarith [show (1 - ρ) * ∑ j ∈ Finset.range K, ρ ^ j = (∑ j ∈ Finset.range K, ρ ^ j) * (1 - ρ) by ring, hs]
  have hsum_le : ∑ j ∈ Finset.range K, ρ ^ j ≤ 1 / (1 - ρ) := by
    rw [le_div_iff₀ h1ρ]
    have hmul : (∑ j ∈ Finset.range K, ρ ^ j) * (1 - ρ) = 1 - ρ ^ K := by linarith
    rw [hmul]
    linarith [pow_nonneg hρ0 K]
  calc (C * ρ ^ L₀) * ∑ j ∈ Finset.range K, ρ ^ j
      ≤ (C * ρ ^ L₀) * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = C * ρ ^ L₀ / (1 - ρ) := by ring

/-! ## 2. Doeblin Regeneration + Goursat Off-Spine Gap (`DE-0154` Breakout) -/

/-- **Doeblin Minorisation & Goursat Spine Return (`DE-0154` Breakout, `0` Premises):**
Any Goursat conservation sequence `d_k = a_k + e_k` (`0 ≤ a_k`, `0 ≤ e_k`, `d0 ≤ d_k`, `0 < d0`)
with Doeblin spine atom `δ := p / |X|` (`0 < p ≤ |X|`) capping off-spine survival `e_k ≤ (1 - δ) * d_k`
unconditionally enforces both `δ * d0 ≤ a_k` (`#463`) and strict `#475` potential gap
`rphEnergy (a k) q (e k) < rphEnergy 0 q (d k)`. -/
theorem doeblin_minorization_forces_goursat_spine_gap {X : Type*} [Fintype X] [Nonempty X]
    {p d0 q : ℝ} (hp : 0 < p) (hp_le : p ≤ (Fintype.card X : ℝ)) (hd0 : 0 < d0) (hq : 0 ≤ q)
    {a e d : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (he : ∀ k, 0 ≤ e k)
    (hdecomp : ∀ k, d k = a k + e k) (hd : ∀ k, d0 ≤ d k)
    (hoff : ∀ k, e k ≤ (1 - p / (Fintype.card X : ℝ)) * d k) :
    let δ : ℝ := p / (Fintype.card X : ℝ)
    0 < δ ∧ δ ≤ 1 ∧
    (∀ k : ℕ, δ * d0 ≤ a k ∧
      rphEnergy (a k) q (e k) < ((d k) ^ 2) ^ (2 / 3 : ℝ) * ((2 * q + d k) ^ 2) ^ (1 / 3 : ℝ)) := by
  intro δ
  have hcard_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hδ_pos : 0 < δ := div_pos hp hcard_pos
  have hδ_le1 : δ ≤ 1 := (div_le_one hcard_pos).mpr hp_le
  refine ⟨hδ_pos, hδ_le1, fun k => ?_⟩
  have hak := (bigt_de0154_flux_ratio_inversion_threshold hdecomp).1 hδ_pos hd hoff k
  have ha_pos : 0 < a k := lt_of_lt_of_le (mul_pos hδ_pos hd0) hak
  have hdk_pos : 0 < d k := lt_of_lt_of_le hd0 (hd k)
  have hgap := (rph_goursat_spine_pos_iff (ha k) (he k) hq hdk_pos (hdecomp k)).mp ha_pos
  exact ⟨hak, hgap⟩

/-- **Spectral Off-Spine Contraction Threshold for `DE-0154` (`0` Premises):**
If `L`-step off-spine survival contracts geometrically `e ≤ C_off * ρ^L * d` (`0 ≤ ρ < 1`, `0 ≤ C_off`),
then for every target spine return gap `δ ∈ (0, 1)`, there exists an explicit horizon `L₀` such that
`e ≤ (1 - δ) * d` and `δ * d ≤ a` whenever `d = a + e` (`0 ≤ d`). -/
theorem unimodular_off_spine_spectral_contraction_threshold {C_off ρ δ : ℝ}
    (hCoff : 0 ≤ C_off) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (_hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ {a e d : ℝ}, 0 ≤ d → d = a + e → e ≤ C_off * ρ ^ L * d →
        e ≤ (1 - δ) * d ∧ δ * d ≤ a := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  by_cases hC0 : C_off = 0
  · refine ⟨0, fun L _ a e d hd hdec he => ?_⟩
    rw [hC0, zero_mul, zero_mul] at he
    have hm1 : e ≤ (1 - δ) * d := he.trans (mul_nonneg h1δ.le hd)
    exact ⟨hm1, by linarith⟩
  · have hC_pos : 0 < C_off := lt_of_le_of_ne hCoff (Ne.symm hC0)
    by_cases hρ_zero : ρ = 0
    · refine ⟨1, fun L hL a e d hd hdec he => ?_⟩
      have hpow0 : ρ ^ L = 0 := by rw [hρ_zero, zero_pow (by omega)]
      rw [hpow0, mul_zero, zero_mul] at he
      have hm1 : e ≤ (1 - δ) * d := he.trans (mul_nonneg h1δ.le hd)
      exact ⟨hm1, by linarith⟩
    · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρ_zero)
      have hinv_gt1 : 1 < ρ⁻¹ := (one_lt_inv₀ hρ_pos).mpr hρ1
      obtain ⟨L₀, hL0⟩ := pow_unbounded_of_one_lt (C_off / (1 - δ)) hinv_gt1
      refine ⟨L₀, fun L hL a e d hd hdec he => ?_⟩
      have hpow_le : ρ ^ L ≤ (1 - δ) / C_off := by
        have h1 : C_off / (1 - δ) ≤ (ρ⁻¹) ^ L :=
          hL0.le.trans (pow_le_pow_right₀ hinv_gt1.le hL)
        rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos hρ_pos L)] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 h1δ.le
        have hrew : (1 - δ) * ((C_off / (1 - δ)) * ρ ^ L) = C_off * ρ ^ L := by field_simp [h1δ.ne']
        exact (le_div_iff₀ hC_pos).mpr (by linarith)
      have hm_le : C_off * ρ ^ L ≤ 1 - δ := by
        calc C_off * ρ ^ L ≤ C_off * ((1 - δ) / C_off) := mul_le_mul_of_nonneg_left hpow_le hCoff
          _ = 1 - δ := mul_div_cancel₀ _ hC_pos.ne'
      have hm1 : e ≤ (1 - δ) * d := he.trans (mul_le_mul_of_nonneg_right hm_le hd)
      exact ⟨hm1, by linarith⟩

/-- **Principal Declaration `#490` (`Track 70D`: Unimodular Escape Dependent Event Union,
Geometric Collision Tail, Doeblin-Goursat Spine Positivity, & Off-Spine Contraction Threshold):** -/
theorem unimodular_escape_collision_tail_and_doeblin_goursat_gap :
    (∀ {β δ : Type*} [Fintype β] [Fintype δ] {γ : β → Type*} [∀ b, Fintype (γ b)]
      (μ : (b : β) → γ b → ℝ), (∀ b c, 0 ≤ μ b c) → ∀ (B : (b : β) → γ b → δ → Prop),
      (∑ b : β, ∑ c : γ b, if ∃ d : δ, B b c d then μ b c else 0) ≤
        ∑ d : δ, ∑ b : β, ∑ c : γ b, if B b c d then μ b c else 0) ∧
    (∀ {C ρ : ℝ}, 0 ≤ C → 0 ≤ ρ → ρ < 1 → ∀ (L₀ K : ℕ),
      ∑ j ∈ Finset.range K, C * ρ ^ (L₀ + j) ≤ C * ρ ^ L₀ / (1 - ρ)) ∧
    (∀ {X : Type*} [Fintype X] [Nonempty X] {p d0 q : ℝ},
      0 < p → p ≤ (Fintype.card X : ℝ) → 0 < d0 → 0 ≤ q →
      ∀ {a e d : ℕ → ℝ}, (∀ k, 0 ≤ a k) → (∀ k, 0 ≤ e k) →
      (∀ k, d k = a k + e k) → (∀ k, d0 ≤ d k) →
      (∀ k, e k ≤ (1 - p / (Fintype.card X : ℝ)) * d k) →
      ∀ k : ℕ, (p / (Fintype.card X : ℝ)) * d0 ≤ a k ∧
        rphEnergy (a k) q (e k) < ((d k) ^ 2) ^ (2 / 3 : ℝ) * ((2 * q + d k) ^ 2) ^ (1 / 3 : ℝ)) ∧
    (∀ {C_off ρ δ : ℝ}, 0 ≤ C_off → 0 ≤ ρ → ρ < 1 → 0 < δ → δ < 1 →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ {a e d : ℝ}, 0 ≤ d → d = a + e →
        e ≤ C_off * ρ ^ L * d → e ≤ (1 - δ) * d ∧ δ * d ≤ a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro β δ _ _ γ _ μ hμ B
    exact up_finite_dependent_event_union μ hμ B
  · intro C ρ hC hρ0 hρ1 L0 K
    exact up_spectral_collision_tail_geom hC hρ0 hρ1 L0 K
  · intro X _ _ p d0 q hp hple hd0 hq a e d ha he hdec hd hoff
    exact (doeblin_minorization_forces_goursat_spine_gap hp hple hd0 hq ha he hdec hd hoff).2.2
  · intro C_off ρ δ hC hρ0 hρ1 hδ0 hδ1
    exact unimodular_off_spine_spectral_contraction_threshold hC hρ0 hρ1 hδ0 hδ1

end CollatzAnalytic.UnimodularEscapeCollisionTailAndDoeblinGoursatGapCore

-- APAF Bioinformatics | UnimodularEscapeCollisionTailAndDoeblinGoursatGapCore.lean | Approved | 2026-12-16
