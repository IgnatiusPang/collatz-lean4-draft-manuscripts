/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.VerticalRecurrenceAndBaseThreeZeroBlockBase
import CollatzAnalytic.LogConcavityKRootAndCorridorEscapeBase
import CollatzAnalytic.VertexLoudSupermartingaleAndAllFreqThinningCore

/-!
# 2-Step Vertical Supermartingale & Left-of-Mode Log-Concave Corridor Closure (`#588`)

Principal Declaration `#588` (`vertical_recurrence_base3_zero_block_two_step_and_corridor_closure_core`):
1. Re-exports `VerticalRecurrenceAndBaseThreeZeroBlockBase` (exact 2D vertical recurrence,
   exact `2`-adic window identity, and `k`-independent base-`3` zero-block expansion on `Z_V`).
2. **2-Step Vertical Loud-Child Dichotomy & 2-Step Supermartingales:**
   Proves `two_step_vertical_loud_child_dichotomy` (`‖γ_r‖ ≥ 4/C ∧ ‖2γ_r‖ ≥ 4/C`),
   and proves concrete 2-step backward-induction supermartingales on both unconditioned Cramér-tilted
   walks and conditioned ballot corridors (`s → s + 2`).
3. Re-exports `LogConcavityKRootAndCorridorEscapeBase` (`log_concave_ratio_pow_le`,
   `left_of_mode_k_root_p1_floor`, and `ballot_corridor_escape_union_bound`).
-/

namespace CollatzAnalytic.TwoStepVerticalSupermartingaleAndLeftModeCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.FareyLiftingQuietSlabAndLogConcavityBase
open CollatzAnalytic.VertexLoudSupermartingaleAndAllFreqThinningCore
open CollatzAnalytic.VerticalRecurrenceAndBaseThreeZeroBlockBase
open CollatzAnalytic.LogConcavityKRootAndCorridorEscapeBase

/-! ## 1. 2-Step Vertical Loud-Child Dichotomy & 2-Step Supermartingales -/

/-- **2-Step Vertical Loud-Child Dichotomy:**
If `3 * θ₁ - θ₀ + t₀ * γ = m₀` and `3 * θ₂ - θ₁ + t₁ * γ = m₁` with `t₀, t₁ ∈ {0, 1, 2}`,
`(t₀ ≠ 0 ∨ t₁ ≠ 0)`, and `∀ t ∈ {1, 2}, ∀ m : ℤ, 4 / C ≤ |t * γ - m|`, then at least one of
`θ₀, θ₁, θ₂` satisfies `1 / C ≤ |θ|`. -/
theorem two_step_vertical_loud_child_dichotomy {θ₀ θ₁ θ₂ γ C : ℝ} (_hC : 0 < C)
    {t₀ t₁ m₀ m₁ : ℤ} (ht0 : t₀ ∈ ({0, 1, 2} : Finset ℤ)) (ht1 : t₁ ∈ ({0, 1, 2} : Finset ℤ))
    (hne : t₀ ≠ 0 ∨ t₁ ≠ 0)
    (h0 : 3 * θ₁ - θ₀ + (t₀ : ℝ) * γ = (m₀ : ℝ))
    (h1 : 3 * θ₂ - θ₁ + (t₁ : ℝ) * γ = (m₁ : ℝ))
    (hγ : ∀ t ∈ ({1, 2} : Finset ℤ), ∀ m : ℤ, 4 / C ≤ |(t : ℝ) * γ - (m : ℝ)|) :
    1 / C ≤ |θ₀| ∨ 1 / C ≤ |θ₁| ∨ 1 / C ≤ |θ₂| := by
  by_contra hlt
  have hlt0 : |θ₀| < 1 / C := not_le.mp fun h => hlt (Or.inl h)
  have hlt1 : |θ₁| < 1 / C := not_le.mp fun h => hlt (Or.inr (Or.inl h))
  have hlt2 : |θ₂| < 1 / C := not_le.mp fun h => hlt (Or.inr (Or.inr h))
  have habs_bd : ∀ a b : ℝ, |a| < 1 / C → |b| < 1 / C → |a - 3 * b| < 4 / C := fun a b ha hb => by
    calc |a - 3 * b| ≤ |a| + |3 * b| := abs_sub a (3 * b)
      _ = |a| + 3 * |b| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ < 1 / C + 3 * (1 / C) := by linarith
      _ = 4 / C := by ring
  by_cases ht0z : t₀ = 0
  · have ht1_ne : t₁ ≠ 0 := hne.resolve_left (not_not.mpr ht0z)
    have ht1_12 : t₁ ∈ ({1, 2} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ⊢; omega
    have hlow := hγ t₁ ht1_12 m₁
    have heq : (t₁ : ℝ) * γ - (m₁ : ℝ) = θ₁ - 3 * θ₂ := by linarith
    have hupp := habs_bd θ₁ θ₂ hlt1 hlt2
    rw [heq] at hlow
    linarith
  · have ht0_12 : t₀ ∈ ({1, 2} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht0 ⊢; omega
    have hlow := hγ t₀ ht0_12 m₀
    have heq : (t₀ : ℝ) * γ - (m₀ : ℝ) = θ₀ - 3 * θ₁ := by linarith
    have hupp := habs_bd θ₀ θ₁ hlt0 hlt1
    rw [heq] at hlow
    linarith

private lemma twoStep_convex_bound {q₀ q₁ q₂ q_min q_loud η u₀ u₁ u₂ : ℝ}
    (hq0 : 0 ≤ q₀) (hq1 : 0 ≤ q₁) (hq2 : 0 ≤ q₂) (hsum : q₀ + q₁ + q₂ = 1)
    (hmin : q_min ≤ q₀ ∧ q_min ≤ q₁ ∧ q_min ≤ q₂)
    (hη_nn : 0 ≤ q_loud * η)
    (hu0 : u₀ ≤ 1) (hu1 : u₁ ≤ 1) (hu2 : u₂ ≤ 1)
    (hloud : u₀ ≤ 1 - q_loud * η ∨ u₁ ≤ 1 - q_loud * η ∨ u₂ ≤ 1 - q_loud * η) :
    q₀ * u₀ + q₁ * u₁ + q₂ * u₂ ≤ 1 - q_min * q_loud * η := by
  rcases hloud with h0 | h1 | h2
  · have hq0u : q₀ * u₀ ≤ q₀ - q₀ * (q_loud * η) := by nlinarith
    have hq1u : q₁ * u₁ ≤ q₁ := mul_le_of_le_one_right hq1 hu1
    have hq2u : q₂ * u₂ ≤ q₂ := mul_le_of_le_one_right hq2 hu2
    nlinarith [hmin.1]
  · have hq0u : q₀ * u₀ ≤ q₀ := mul_le_of_le_one_right hq0 hu0
    have hq1u : q₁ * u₁ ≤ q₁ - q₁ * (q_loud * η) := by nlinarith
    have hq2u : q₂ * u₂ ≤ q₂ := mul_le_of_le_one_right hq2 hu2
    nlinarith [hmin.2.1]
  · have hq0u : q₀ * u₀ ≤ q₀ := mul_le_of_le_one_right hq0 hu0
    have hq1u : q₁ * u₁ ≤ q₁ := mul_le_of_le_one_right hq1 hu1
    have hq2u : q₂ * u₂ ≤ q₂ - q₂ * (q_loud * η) := by nlinarith
    nlinarith [hmin.2.2]

private lemma twoStep_tilted_one_layer {q₀ q₁ q₂ c g0 g1 g2 B : ℝ}
    (hq0 : 0 ≤ q₀) (hq1 : 0 ≤ q₁) (hq2 : 0 ≤ q₂)
    (hc0 : 0 ≤ c) (_hB : 0 ≤ B)
    (hg0 : g0 ≤ B) (hg1 : g1 ≤ B) (hg2 : g2 ≤ B) :
    q₀ * g0 + q₁ * c * g1 + q₂ * g2 ≤ (q₀ + q₁ * c + q₂) * B := by
  have h0 : q₀ * g0 ≤ q₀ * B := mul_le_mul_of_nonneg_left hg0 hq0
  have h1 : q₁ * c * g1 ≤ q₁ * c * B := mul_le_mul_of_nonneg_left hg1 (mul_nonneg hq1 hc0)
  have h2 : q₂ * g2 ≤ q₂ * B := mul_le_mul_of_nonneg_left hg2 hq2
  linarith [show q₀ * B + q₁ * c * B + q₂ * B = (q₀ + q₁ * c + q₂) * B by ring]

/-- **2-Step Unconditioned Tilted Supermartingale:**
Contracts by `(1 - q_min * q₁ * η)` across two steps (`s → s + 2`) at every `good2` even step
where at least one child `(s + 1, j + δ)` (`δ ∈ {0, 1, 2}`) satisfies `c ≤ 1 - η`, even if `(s, j)`
itself has `c = 1`. -/
theorem two_step_tilted_vertex_loud_le (P_half : ℕ) (q₀ q₁ q₂ η : ℝ)
    (hq0 : 0 ≤ q₀) (hq1 : 0 ≤ q₁) (hq2 : 0 ≤ q₂) (hsum : q₀ + q₁ + q₂ = 1)
    (hη0 : 0 ≤ η) (hη_q1 : q₁ * η ≤ 1)
    (c g : ℕ → ℤ → ℝ) (good2 : ℕ → ℤ → Prop) (R2 : ℕ → ℤ → ℕ)
    (hc : ∀ s j, s < 2 * P_half → 0 ≤ c s j ∧ c s j ≤ 1)
    (hgood2 : ∀ s j, s + 2 ≤ 2 * P_half → good2 s j →
      ∃ δ ∈ ({0, 1, 2} : Finset ℤ), c (s + 1) (j + δ) ≤ 1 - η)
    (hg_base : ∀ j, g (2 * P_half) j ≤ 1) (hR_base : ∀ j, R2 (2 * P_half) j = 0)
    (hg_step : ∀ s j, s < 2 * P_half →
      g s j ≤ q₀ * g (s + 1) j + q₁ * c s j * g (s + 1) (j + 1) + q₂ * g (s + 1) (j + 2))
    (hR_step : ∀ s j, s + 2 ≤ 2 * P_half → ∀ δ₂ ∈ ({0, 1, 2, 3, 4} : Finset ℤ),
      R2 s j ≤ R2 (s + 2) (j + δ₂) + (if good2 s j then 1 else 0)) :
    let q_min := min q₀ (min q₁ q₂)
    ∀ m ≤ P_half, ∀ j : ℤ, g (2 * m) j ≤ (1 - q_min * q₁ * η) ^ (R2 (2 * m) j) := by
  dsimp only
  set q_min : ℝ := min q₀ (min q₁ q₂)
  set γ₂ : ℝ := 1 - q_min * q₁ * η
  have hmin_le : q_min ≤ q₀ ∧ q_min ≤ q₁ ∧ q_min ≤ q₂ :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hqmin_nn : 0 ≤ q_min := le_min hq0 (le_min hq1 hq2)
  have hqmin_le1 : q_min ≤ 1 := by linarith [hmin_le.1]
  have hq1η_nn : 0 ≤ q₁ * η := mul_nonneg hq1 hη0
  have hγ0 : 0 ≤ γ₂ := by dsimp [γ₂]; nlinarith
  have hγ1 : γ₂ ≤ 1 := by dsimp [γ₂]; nlinarith
  have hg_le1 : ∀ r s : ℕ, s + r = 2 * P_half → ∀ j : ℤ, g s j ≤ 1 := by
    intro r
    induction r with
    | zero => intro s hs j; rw [show s = 2 * P_half by omega]; exact hg_base j
    | succ r ih =>
        intro s hs j
        have hsP : s < 2 * P_half := by omega
        have hcm := hc s j hsP
        have hlay := (hg_step s j hsP).trans (twoStep_tilted_one_layer hq0 hq1 hq2 hcm.1 zero_le_one
          (ih (s + 1) (by omega) j) (ih (s + 1) (by omega) (j + 1)) (ih (s + 1) (by omega) (j + 2)))
        have hcoeff : q₀ + q₁ * c s j + q₂ ≤ 1 := by linarith [mul_le_of_le_one_right hq1 hcm.2]
        linarith
  have hind : ∀ k m : ℕ, m + k = P_half → ∀ j : ℤ, g (2 * m) j ≤ γ₂ ^ (R2 (2 * m) j) := by
    intro k
    induction k with
    | zero =>
        intro m hm j
        rw [show 2 * m = 2 * P_half by omega, hR_base j, pow_zero]
        exact hg_base j
    | succ k ih =>
        intro m hm j
        set s : ℕ := 2 * m
        have hs2 : s + 2 ≤ 2 * P_half := by dsimp [s]; omega
        have hs0 : s < 2 * P_half := by omega
        have hs1 : s + 1 < 2 * P_half := by omega
        by_cases hR0 : R2 s j = 0
        · rw [hR0, pow_zero]; exact hg_le1 (2 * P_half - s) s (by omega) j
        · have hR_pos : 1 ≤ R2 s j := Nat.pos_of_ne_zero hR0
          let R' : ℕ := if good2 s j then R2 s j - 1 else R2 s j
          have hR_le : ∀ δ₂ ∈ ({0, 1, 2, 3, 4} : Finset ℤ),
              R' ≤ R2 (2 * (m + 1)) (j + δ₂) := fun δ₂ hδ₂ => by
            have hst := hR_step s j hs2 δ₂ hδ₂
            rw [show s + 2 = 2 * (m + 1) by dsimp [s]; omega] at hst
            dsimp [R']; by_cases hg : good2 s j <;> simp [hg] at hst ⊢ <;> omega
          have h2step : ∀ δ₂ ∈ ({0, 1, 2, 3, 4} : Finset ℤ), g (s + 2) (j + δ₂) ≤ γ₂ ^ R' :=
            fun δ₂ hδ₂ => by
              have hi := ih (m + 1) (by omega) (j + δ₂)
              rw [show 2 * (m + 1) = s + 2 by dsimp [s]; omega] at hi
              exact hi.trans (pow_le_pow_of_le_one hγ0 hγ1 (hR_le δ₂ hδ₂))
          have hg20 : g (s + 2) j ≤ γ₂ ^ R' := by simpa using h2step 0 (by simp)
          have hg21 := h2step 1 (by simp)
          have hg22 := h2step 2 (by simp)
          have hg23 := h2step 3 (by simp)
          have hg24 := h2step 4 (by simp)
          have hpow_nn : 0 ≤ γ₂ ^ R' := pow_nonneg hγ0 R'
          have h10 : g (s + 1) j ≤ (q₀ + q₁ * c (s + 1) j + q₂) * γ₂ ^ R' :=
            (hg_step (s + 1) j hs1).trans (twoStep_tilted_one_layer hq0 hq1 hq2
              (hc (s + 1) j hs1).1 hpow_nn hg20 hg21 hg22)
          have h11 : g (s + 1) (j + 1) ≤ (q₀ + q₁ * c (s + 1) (j + 1) + q₂) * γ₂ ^ R' :=
            (hg_step (s + 1) (j + 1) hs1).trans (twoStep_tilted_one_layer hq0 hq1 hq2
              (hc (s + 1) (j + 1) hs1).1 hpow_nn hg21
              (by simpa [show j + 1 + 1 = j + 2 by omega] using hg22)
              (by simpa [show j + 1 + 2 = j + 3 by omega] using hg23))
          have h12 : g (s + 1) (j + 2) ≤ (q₀ + q₁ * c (s + 1) (j + 2) + q₂) * γ₂ ^ R' :=
            (hg_step (s + 1) (j + 2) hs1).trans (twoStep_tilted_one_layer hq0 hq1 hq2
              (hc (s + 1) (j + 2) hs1).1 hpow_nn hg22
              (by simpa [show j + 2 + 1 = j + 3 by omega] using hg23)
              (by simpa [show j + 2 + 2 = j + 4 by omega] using hg24))
          set u₀ := q₀ + q₁ * c (s + 1) j + q₂
          set u₁ := q₀ + q₁ * c (s + 1) (j + 1) + q₂
          set u₂ := q₀ + q₁ * c (s + 1) (j + 2) + q₂
          have hu_le : ∀ j' : ℤ, q₀ + q₁ * c (s + 1) j' + q₂ ≤ 1 := fun j' => by
            linarith [mul_le_of_le_one_right hq1 (hc (s + 1) j' hs1).2]
          have hu_nn : ∀ j' : ℤ, 0 ≤ q₀ + q₁ * c (s + 1) j' + q₂ := fun j' => by
            have := mul_nonneg hq1 (hc (s + 1) j' hs1).1; linarith
          have hg_top : g s j ≤ (q₀ * u₀ + q₁ * u₁ + q₂ * u₂) * γ₂ ^ R' := by
            have h0_m := mul_le_mul_of_nonneg_left h10 hq0
            have h1_m : q₁ * c s j * g (s + 1) (j + 1) ≤ q₁ * (u₁ * γ₂ ^ R') := by
              have hc0 := hc s j hs0
              have hle1 := mul_le_mul_of_nonneg_left h11 (mul_nonneg hq1 hc0.1)
              have hu1_p : 0 ≤ u₁ * γ₂ ^ R' := mul_nonneg (hu_nn (j + 1)) hpow_nn
              have hc_m : q₁ * c s j * (u₁ * γ₂ ^ R') ≤ q₁ * (u₁ * γ₂ ^ R') :=
                mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hq1 hc0.2) hu1_p
              exact hle1.trans hc_m
            have h2_m := mul_le_mul_of_nonneg_left h12 hq2
            have hst0 := hg_step s j hs0
            linarith [show q₀ * (u₀ * γ₂ ^ R') + q₁ * (u₁ * γ₂ ^ R') + q₂ * (u₂ * γ₂ ^ R') =
              (q₀ * u₀ + q₁ * u₁ + q₂ * u₂) * γ₂ ^ R' by ring]
          by_cases hg2 : good2 s j
          · have hR'_eq : R2 s j = R' + 1 := by dsimp [R']; simp [hg2]; omega
            obtain ⟨δ, hδ_mem, hc_loud⟩ := hgood2 s j hs2 hg2
            have hloud_u : u₀ ≤ 1 - q₁ * η ∨ u₁ ≤ 1 - q₁ * η ∨ u₂ ≤ 1 - q₁ * η := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hδ_mem
              rcases hδ_mem with rfl | rfl | rfl
              · left; dsimp [u₀]; rw [add_zero] at hc_loud
                linarith [mul_le_mul_of_nonneg_left hc_loud hq1]
              · right; left; dsimp [u₁]; linarith [mul_le_mul_of_nonneg_left hc_loud hq1]
              · right; right; dsimp [u₂]; linarith [mul_le_mul_of_nonneg_left hc_loud hq1]
            have hcoeff := twoStep_convex_bound hq0 hq1 hq2 hsum hmin_le hq1η_nn
              (hu_le j) (hu_le (j + 1)) (hu_le (j + 2)) hloud_u
            calc g s j ≤ (q₀ * u₀ + q₁ * u₁ + q₂ * u₂) * γ₂ ^ R' := hg_top
              _ ≤ γ₂ * γ₂ ^ R' := mul_le_mul_of_nonneg_right hcoeff hpow_nn
              _ = γ₂ ^ (R' + 1) := (pow_succ' γ₂ R').symm
              _ = γ₂ ^ (R2 s j) := by rw [← hR'_eq]
          · have hR'_eq : R2 s j = R' := by dsimp [R']; simp [hg2]
            have hcoeff : q₀ * u₀ + q₁ * u₁ + q₂ * u₂ ≤ 1 := by
              have h0 := mul_le_of_le_one_right hq0 (hu_le j)
              have h1 := mul_le_of_le_one_right hq1 (hu_le (j + 1))
              have h2 := mul_le_of_le_one_right hq2 (hu_le (j + 2))
              linarith
            calc g s j ≤ (q₀ * u₀ + q₁ * u₁ + q₂ * u₂) * γ₂ ^ R' := hg_top
              _ ≤ 1 * γ₂ ^ R' := mul_le_mul_of_nonneg_right hcoeff hpow_nn
              _ = γ₂ ^ (R2 s j) := by rw [one_mul, ← hR'_eq]
  intro m hm j
  exact hind (P_half - m) m (by omega) j

private lemma twoStep_corr_child_le {p0 p1 p2 c e0 e1 e2 f0 f1 f2 pEsc1 D G : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (_he0 : 0 ≤ e0) (he1 : 0 ≤ e1) (_he2 : 0 ≤ e2)
    (hpe : p0 * e0 + p1 * e1 + p2 * e2 ≤ pEsc1)
    (hf0 : f0 ≤ e0 + G) (hf1 : f1 ≤ e1 + G) (hf2 : f2 ≤ e2 + G)
    (hG : 0 ≤ G) (hD : p0 + p1 * c + p2 ≤ D) :
    p0 * f0 + p1 * c * f1 + p2 * f2 ≤ pEsc1 + D * G := by
  have h1 : p0 * f0 ≤ p0 * e0 + p0 * G := by nlinarith [mul_le_mul_of_nonneg_left hf0 hp0]
  have h2 : p1 * c * f1 ≤ p1 * e1 + p1 * c * G := by
    have ha := mul_le_mul_of_nonneg_left hf1 (mul_nonneg hp1 hc0)
    have hb := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp1 hc1) he1
    linarith [show p1 * c * (e1 + G) = p1 * c * e1 + p1 * c * G by ring]
  have h3 : p2 * f2 ≤ p2 * e2 + p2 * G := by nlinarith [mul_le_mul_of_nonneg_left hf2 hp2]
  have hDG := mul_le_mul_of_nonneg_right hD hG
  linarith [show p0 * G + p1 * c * G + p2 * G = (p0 + p1 * c + p2) * G by ring]

/-- **2-Step Conditioned Ballot-Corridor Supermartingale:**
Contracts by `(1 - p_min * p_star * η)` across two steps (`s → s + 2`) on every `inG ∧ good2`
even step where either an odd child escapes `inG` or has swap weight `≥ p_star` and `c ≤ 1 - η`. -/
theorem two_step_conditioned_corridor_le (P_half : ℕ) (p₀ p₁ p₂ : ℕ → ℤ → ℝ)
    (p_min p_star η : ℝ) (hp_min0 : 0 ≤ p_min) (hp_star0 : 0 ≤ p_star) (hη0 : 0 ≤ η)
    (hp_η : p_star * η ≤ 1)
    (hp_nn : ∀ s j, s < 2 * P_half → 0 ≤ p₀ s j ∧ 0 ≤ p₁ s j ∧ 0 ≤ p₂ s j)
    (hp_sum : ∀ s j, s < 2 * P_half → p₀ s j + p₁ s j + p₂ s j = 1)
    (hp_min : ∀ s j, s < 2 * P_half → p_min ≤ p₀ s j ∧ p_min ≤ p₁ s j ∧ p_min ≤ p₂ s j)
    (c f pEsc : ℕ → ℤ → ℝ) (inG good2 : ℕ → ℤ → Prop) (R2G : ℕ → ℤ → ℕ)
    (hc : ∀ s j, s < 2 * P_half → 0 ≤ c s j ∧ c s j ≤ 1)
    (hf_base : ∀ j, f (2 * P_half) j ≤ 1)
    (hf_step : ∀ s j, s < 2 * P_half →
      f s j ≤ p₀ s j * f (s + 1) j + p₁ s j * c s j * f (s + 1) (j + 1) + p₂ s j * f (s + 1) (j + 2))
    (hpEsc_nn : ∀ s j, s ≤ 2 * P_half → 0 ≤ pEsc s j)
    (hpEsc_out : ∀ s j, s < 2 * P_half → ¬ inG s j → 1 ≤ pEsc s j)
    (hpEsc_in : ∀ s j, s < 2 * P_half → inG s j →
      p₀ s j * pEsc (s + 1) j + p₁ s j * pEsc (s + 1) (j + 1) + p₂ s j * pEsc (s + 1) (j + 2) ≤ pEsc s j)
    (hgood2G : ∀ s j, s + 2 ≤ 2 * P_half → inG s j → good2 s j →
      ∃ δ ∈ ({0, 1, 2} : Finset ℤ),
        ¬ inG (s + 1) (j + δ) ∨ (p_star ≤ p₁ (s + 1) (j + δ) ∧ c (s + 1) (j + δ) ≤ 1 - η))
    (hRG_base : ∀ j, R2G (2 * P_half) j = 0)
    (hRG_step : ∀ s j, s + 2 ≤ 2 * P_half → inG s j → ∀ δ₂ ∈ ({0, 1, 2, 3, 4} : Finset ℤ),
      R2G s j ≤ R2G (s + 2) (j + δ₂) + (if good2 s j then 1 else 0)) :
    ∀ m ≤ P_half, ∀ j : ℤ,
      f (2 * m) j ≤ pEsc (2 * m) j + (1 - p_min * p_star * η) ^ (R2G (2 * m) j) := by
  rcases Nat.eq_zero_or_pos P_half with rfl | hPh_pos
  · intro m hm j
    rw [show m = 0 by omega]; simp only [mul_zero]
    have hR00 : R2G 0 j = 0 := by simpa using hRG_base j
    have hf00 : f 0 j ≤ 1 := by simpa using hf_base j
    rw [hR00, pow_zero]
    linarith [hpEsc_nn 0 j le_rfl]
  · set γ₂ : ℝ := 1 - p_min * p_star * η
    have hp_min_le1 : p_min ≤ 1 := by
      have h00 := hp_min 0 0 (by omega)
      have hn0 := hp_nn 0 0 (by omega)
      have hs0 := hp_sum 0 0 (by omega)
      linarith
    have hpη_nn : 0 ≤ p_star * η := mul_nonneg hp_star0 hη0
    have hγ0 : 0 ≤ γ₂ := by dsimp [γ₂]; nlinarith
    have hγ1 : γ₂ ≤ 1 := by dsimp [γ₂]; nlinarith
    have hf_le1 : ∀ r s : ℕ, s + r = 2 * P_half → ∀ j : ℤ, f s j ≤ 1 := by
      intro r
      induction r with
      | zero => intro s hs j; rw [show s = 2 * P_half by omega]; exact hf_base j
      | succ r ih =>
          intro s hs j
          have hsP : s < 2 * P_half := by omega
          have hp := hp_nn s j hsP
          have hcm := hc s j hsP
          have hlay := (hf_step s j hsP).trans (twoStep_tilted_one_layer hp.1 hp.2.1 hp.2.2 hcm.1
            zero_le_one (ih (s + 1) (by omega) j) (ih (s + 1) (by omega) (j + 1))
            (ih (s + 1) (by omega) (j + 2)))
          have hps := hp_sum s j hsP
          have hcoeff : p₀ s j + p₁ s j * c s j + p₂ s j ≤ 1 := by
            linarith [mul_le_of_le_one_right hp.2.1 hcm.2]
          linarith
    have hind : ∀ k m : ℕ, m + k = P_half → ∀ j : ℤ,
        f (2 * m) j ≤ pEsc (2 * m) j + γ₂ ^ (R2G (2 * m) j) := by
      intro k
      induction k with
      | zero =>
          intro m hm j
          rw [show 2 * m = 2 * P_half by omega, hRG_base j, pow_zero]
          linarith [hf_base j, hpEsc_nn (2 * P_half) j le_rfl]
      | succ k ih =>
          intro m hm j
          set s : ℕ := 2 * m
          have hs2 : s + 2 ≤ 2 * P_half := by dsimp [s]; omega
          have hs0 : s < 2 * P_half := by omega
          have hs1 : s + 1 < 2 * P_half := by omega
          by_cases hG : inG s j
          · let R' : ℕ := if good2 s j ∧ 1 ≤ R2G s j then R2G s j - 1 else R2G s j
            have hR_le : ∀ δ₂ ∈ ({0, 1, 2, 3, 4} : Finset ℤ),
                R' ≤ R2G (2 * (m + 1)) (j + δ₂) := fun δ₂ hδ₂ => by
              have hst := hRG_step s j hs2 hG δ₂ hδ₂
              rw [show s + 2 = 2 * (m + 1) by dsimp [s]; omega] at hst
              dsimp [R']
              by_cases hg : good2 s j <;> by_cases hr1 : 1 ≤ R2G s j <;>
                simp [hg, hr1] at hst ⊢ <;> omega
            have h2step : ∀ δ₂ ∈ ({0, 1, 2, 3, 4} : Finset ℤ),
                f (s + 2) (j + δ₂) ≤ pEsc (s + 2) (j + δ₂) + γ₂ ^ R' := fun δ₂ hδ₂ => by
              have hi := ih (m + 1) (by omega) (j + δ₂)
              rw [show 2 * (m + 1) = s + 2 by dsimp [s]; omega] at hi
              exact hi.trans (add_le_add_right (pow_le_pow_of_le_one hγ0 hγ1 (hR_le δ₂ hδ₂)) _)
            have hf20 : f (s + 2) j ≤ pEsc (s + 2) j + γ₂ ^ R' := by simpa using h2step 0 (by simp)
            have hf21 := h2step 1 (by simp)
            have hf22 := h2step 2 (by simp)
            have hf23 := h2step 3 (by simp)
            have hf24 := h2step 4 (by simp)
            have hpow_nn : 0 ≤ γ₂ ^ R' := pow_nonneg hγ0 R'
            have hchild_step : ∀ j' : ℤ,
                f (s + 2) j' ≤ pEsc (s + 2) j' + γ₂ ^ R' →
                f (s + 2) (j' + 1) ≤ pEsc (s + 2) (j' + 1) + γ₂ ^ R' →
                f (s + 2) (j' + 2) ≤ pEsc (s + 2) (j' + 2) + γ₂ ^ R' →
                ∀ u : ℝ,
                  (inG (s + 1) j' →
                    p₀ (s + 1) j' + p₁ (s + 1) j' * c (s + 1) j' + p₂ (s + 1) j' ≤ u) →
                  (¬ inG (s + 1) j' → 0 ≤ u) →
                  f (s + 1) j' ≤ pEsc (s + 1) j' + u * γ₂ ^ R' := by
              intro j' h0 h1 h2 u hu_in hu_out
              by_cases hG1 : inG (s + 1) j'
              · have hp1' := hp_nn (s + 1) j' hs1
                have hc1' := hc (s + 1) j' hs1
                have hcb := twoStep_corr_child_le hp1'.1 hp1'.2.1 hp1'.2.2 hc1'.1 hc1'.2
                  (hpEsc_nn (s + 2) j' (by omega)) (hpEsc_nn (s + 2) (j' + 1) (by omega))
                  (hpEsc_nn (s + 2) (j' + 2) (by omega)) (hpEsc_in (s + 1) j' hs1 hG1)
                  h0 h1 h2 hpow_nn (hu_in hG1)
                exact (hf_step (s + 1) j' hs1).trans hcb
              · have hfl := hf_le1 (2 * P_half - (s + 1)) (s + 1) (by omega) j'
                have hpe := hpEsc_out (s + 1) j' hs1 hG1
                have hu_pow : 0 ≤ u * γ₂ ^ R' := mul_nonneg (hu_out hG1) hpow_nn
                linarith
            set u₀ : ℝ := if inG (s + 1) j then
              p₀ (s + 1) j + p₁ (s + 1) j * c (s + 1) j + p₂ (s + 1) j else 0
            set u₁ : ℝ := if inG (s + 1) (j + 1) then
              p₀ (s + 1) (j + 1) + p₁ (s + 1) (j + 1) * c (s + 1) (j + 1) + p₂ (s + 1) (j + 1) else 0
            set u₂ : ℝ := if inG (s + 1) (j + 2) then
              p₀ (s + 1) (j + 2) + p₁ (s + 1) (j + 2) * c (s + 1) (j + 2) + p₂ (s + 1) (j + 2) else 0
            have hf10 : f (s + 1) j ≤ pEsc (s + 1) j + u₀ * γ₂ ^ R' :=
              hchild_step j hf20 hf21 hf22 u₀ (fun h => by simp [u₀, h]) (fun h => by simp [u₀, h])
            have hf11 : f (s + 1) (j + 1) ≤ pEsc (s + 1) (j + 1) + u₁ * γ₂ ^ R' :=
              hchild_step (j + 1) hf21 (by simpa [show j + 1 + 1 = j + 2 by omega] using hf22)
                (by simpa [show j + 1 + 2 = j + 3 by omega] using hf23)
                u₁ (fun h => by simp [u₁, h]) (fun h => by simp [u₁, h])
            have hf12 : f (s + 1) (j + 2) ≤ pEsc (s + 1) (j + 2) + u₂ * γ₂ ^ R' :=
              hchild_step (j + 2) hf22 (by simpa [show j + 2 + 1 = j + 3 by omega] using hf23)
                (by simpa [show j + 2 + 2 = j + 4 by omega] using hf24)
                u₂ (fun h => by simp [u₂, h]) (fun h => by simp [u₂, h])
            have hu_bounds : ∀ (j' : ℤ) (u : ℝ),
                u = (if inG (s + 1) j' then p₀ (s + 1) j' + p₁ (s + 1) j' * c (s + 1) j' + p₂ (s + 1) j' else 0) →
                0 ≤ u ∧ u ≤ 1 := by
              intro j' u hu; subst hu
              split_ifs
              · have hp1' := hp_nn (s + 1) j' hs1
                have hps1' := hp_sum (s + 1) j' hs1
                have hc1' := hc (s + 1) j' hs1
                exact ⟨by nlinarith [mul_nonneg hp1'.2.1 hc1'.1],
                  by linarith [mul_le_of_le_one_right hp1'.2.1 hc1'.2]⟩
              · exact ⟨le_rfl, zero_le_one⟩
            obtain ⟨hu0_nn, hu0_le⟩ := hu_bounds j u₀ rfl
            obtain ⟨hu1_nn, hu1_le⟩ := hu_bounds (j + 1) u₁ rfl
            obtain ⟨hu2_nn, hu2_le⟩ := hu_bounds (j + 2) u₂ rfl
            have hp0_row := hp_nn s j hs0
            have hps_row := hp_sum s j hs0
            have hc0_row := hc s j hs0
            have htop : f s j ≤ pEsc s j + (p₀ s j * u₀ + p₁ s j * u₁ + p₂ s j * u₂) * γ₂ ^ R' := by
              have hpe := hpEsc_in s j hs0 hG
              have h1' := mul_le_mul_of_nonneg_left hf10 hp0_row.1
              have h2' : p₁ s j * c s j * f (s + 1) (j + 1) ≤
                  p₁ s j * pEsc (s + 1) (j + 1) + p₁ s j * u₁ * γ₂ ^ R' := by
                have hmul := mul_le_mul_of_nonneg_left hf11 (mul_nonneg hp0_row.2.1 hc0_row.1)
                have h1a := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp0_row.2.1 hc0_row.2)
                  (hpEsc_nn (s + 1) (j + 1) (by omega))
                have h1b := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp0_row.2.1 hc0_row.2)
                  (mul_nonneg hu1_nn hpow_nn)
                linarith [show p₁ s j * c s j * (pEsc (s + 1) (j + 1) + u₁ * γ₂ ^ R') =
                  p₁ s j * c s j * pEsc (s + 1) (j + 1) + p₁ s j * c s j * (u₁ * γ₂ ^ R') by ring,
                  show p₁ s j * (u₁ * γ₂ ^ R') = p₁ s j * u₁ * γ₂ ^ R' by ring]
              have h3' := mul_le_mul_of_nonneg_left hf12 hp0_row.2.2
              have hfs := hf_step s j hs0
              linarith [show p₀ s j * (pEsc (s + 1) j + u₀ * γ₂ ^ R') + p₂ s j * (pEsc (s + 1) (j + 2) + u₂ * γ₂ ^ R') =
                p₀ s j * pEsc (s + 1) j + p₂ s j * pEsc (s + 1) (j + 2) + (p₀ s j * u₀ + p₂ s j * u₂) * γ₂ ^ R' by ring]
            by_cases hl : good2 s j ∧ 1 ≤ R2G s j
            · have hR'_eq : R2G s j = R' + 1 := by dsimp [R']; simp [hl]
              obtain ⟨δ, hδ_mem, hc_loud⟩ := hgood2G s j hs2 hG hl.1
              have hu_loud_1 : ∀ j' u,
                  u = (if inG (s + 1) j' then p₀ (s + 1) j' + p₁ (s + 1) j' * c (s + 1) j' + p₂ (s + 1) j' else 0) →
                  (¬ inG (s + 1) j' ∨ (p_star ≤ p₁ (s + 1) j' ∧ c (s + 1) j' ≤ 1 - η)) →
                  u ≤ 1 - p_star * η := by
                intro j' u hu hdisj; subst hu
                rcases hdisj with hnot | ⟨hp_l, hc_l⟩
                · simp [hnot]; linarith
                · split_ifs
                  · have hp1' := hp_nn (s + 1) j' hs1
                    have hps1' := hp_sum (s + 1) j' hs1
                    have hc_m : p_star * η ≤ p₁ (s + 1) j' * (1 - c (s + 1) j') :=
                      mul_le_mul hp_l (by linarith) hη0 hp1'.2.1
                    linarith
                  · linarith
              have hloud_u : u₀ ≤ 1 - p_star * η ∨ u₁ ≤ 1 - p_star * η ∨ u₂ ≤ 1 - p_star * η := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hδ_mem
                rcases hδ_mem with rfl | rfl | rfl
                · left; rw [add_zero] at hc_loud; exact hu_loud_1 j u₀ rfl hc_loud
                · right; left; exact hu_loud_1 (j + 1) u₁ rfl hc_loud
                · right; right; exact hu_loud_1 (j + 2) u₂ rfl hc_loud
              have hcoeff := twoStep_convex_bound hp0_row.1 hp0_row.2.1 hp0_row.2.2 hps_row
                (hp_min s j hs0) hpη_nn hu0_le hu1_le hu2_le hloud_u
              calc f s j ≤ pEsc s j + (p₀ s j * u₀ + p₁ s j * u₁ + p₂ s j * u₂) * γ₂ ^ R' := htop
                _ ≤ pEsc s j + γ₂ * γ₂ ^ R' := by linarith [mul_le_mul_of_nonneg_right hcoeff hpow_nn]
                _ = pEsc s j + γ₂ ^ (R' + 1) := by rw [← pow_succ' γ₂ R']
                _ = pEsc s j + γ₂ ^ (R2G s j) := by rw [← hR'_eq]
            · have hcoeff : p₀ s j * u₀ + p₁ s j * u₁ + p₂ s j * u₂ ≤ 1 := by
                have h0 := mul_le_of_le_one_right hp0_row.1 hu0_le
                have h1 := mul_le_of_le_one_right hp0_row.2.1 hu1_le
                have h2 := mul_le_of_le_one_right hp0_row.2.2 hu2_le
                linarith
              by_cases hR0 : R2G s j = 0
              · have hR'_eq : R' = 0 := by dsimp [R']; simp [hR0]
                calc f s j ≤ pEsc s j + (p₀ s j * u₀ + p₁ s j * u₁ + p₂ s j * u₂) * γ₂ ^ R' := htop
                  _ ≤ pEsc s j + 1 * γ₂ ^ R' := by linarith [mul_le_mul_of_nonneg_right hcoeff hpow_nn]
                  _ = pEsc s j + γ₂ ^ (R2G s j) := by rw [one_mul, hR'_eq, hR0]
              · have hnotg : ¬ good2 s j := fun h => hl ⟨h, Nat.pos_of_ne_zero hR0⟩
                have hR'_eq : R2G s j = R' := by dsimp [R']; simp [hnotg]
                calc f s j ≤ pEsc s j + (p₀ s j * u₀ + p₁ s j * u₁ + p₂ s j * u₂) * γ₂ ^ R' := htop
                  _ ≤ pEsc s j + 1 * γ₂ ^ R' := by linarith [mul_le_mul_of_nonneg_right hcoeff hpow_nn]
                  _ = pEsc s j + γ₂ ^ (R2G s j) := by rw [one_mul, ← hR'_eq]
          · have h1 := hf_le1 (2 * P_half - s) s (by omega) j
            have h2 := hpEsc_out s j hs0 hG
            have h3 : 0 ≤ γ₂ ^ (R2G s j) := pow_nonneg hγ0 _
            linarith
    intro m hm j
    exact hind (P_half - m) m (by omega) j

/-! ## 3. Packaged Principal Declaration (`#588`) -/

/-- **Principal Declaration `#588`:** Unconditional (`0`-premise) 2D Vertical Recurrence,
Base-`3` Zero-Block Expansion (`DE-0212` `k`-Independence Bypass), 2-Step Vertical Supermartingale,
& Left-of-Mode Log-Concave Corridor Closure Core. -/
theorem vertical_recurrence_base3_zero_block_two_step_and_corridor_closure_core :
    ((∀ {inv2B M s j : ℕ}, j + 1 < M →
        let t_V : ℕ := ((2 ^ (2 * s) * inv2B) / 3 ^ (j + 1)) % 3
        t_V ≤ 2 ∧
          gridSwapInvA inv2B s (j + 1) = gridSwapInvA inv2B s j + t_V * 3 ^ (j + 1) ∧
          3 * gridSwapGen inv2B M s (j + 1) = gridSwapGen inv2B M s j + t_V * 3 ^ M) ∧
      (∀ {inv2B M P s j k negInv3m : ℕ}, s ≤ P → j + 1 ≤ M →
        (2 ^ (2 * P) * inv2B) % 3 ^ (j + 1) = 1 →
        (3 ^ (j + 1) * negInv3m + 1) % 2 ^ (2 * (P - s) + k) = 0 →
        (gridSwapGen inv2B M s j + 3 ^ M * (negInv3m / 2 ^ (2 * (P - s)))) % 2 ^ k = 0) ∧
      (∀ {w k A₀ B₀ c : ℕ}, 1 ≤ c → c ≤ 3 → k + 2 ≤ w → A₀ < 3 ^ k →
        ¬ (3 ^ w ∣ 4 * (A₀ + 9 * 3 ^ k * B₀) + c)) ∧
      (∀ {a b : ℕ}, a ≤ b → ∀ (j x : ℕ → ℕ), 1 ≤ j a → b - a ≤ j a →
        (∀ s : ℕ, a ≤ s → s < b → j s ≤ j (s + 1) ∧ j (s + 1) ≤ j s + 2) →
        (∀ s : ℕ, a ≤ s → s < b → 4 * x s ≡ x (s + 1) [MOD 3 ^ (j b + 3)]) →
        (∀ s : ℕ, a ≤ s → s ≤ b → (x s / 3 ^ (j s + 1)) % 9 = 0) →
        ∃ L_a : ℕ, 1 ≤ L_a ∧ L_a ≤ j a + 1 ∧ L_a + (b - a) ≤ j b + 1 ∧
          x a % 3 ^ (j b + 3) < 3 ^ L_a ∧
          ∀ u : ℕ, 2 ^ u * x a ≡ 1 [MOD 3 ^ (j b + 3)] →
            2 ^ u * (x a % 3 ^ L_a) ≡ 1 [MOD 3 ^ (j b + 3)])) ∧
    ((∀ {θ₀ θ₁ θ₂ γ C : ℝ}, 0 < C → ∀ {t₀ t₁ m₀ m₁ : ℤ},
        t₀ ∈ ({0, 1, 2} : Finset ℤ) → t₁ ∈ ({0, 1, 2} : Finset ℤ) →
        (t₀ ≠ 0 ∨ t₁ ≠ 0) →
        3 * θ₁ - θ₀ + (t₀ : ℝ) * γ = (m₀ : ℝ) →
        3 * θ₂ - θ₁ + (t₁ : ℝ) * γ = (m₁ : ℝ) →
        (∀ t ∈ ({1, 2} : Finset ℤ), ∀ m : ℤ, 4 / C ≤ |(t : ℝ) * γ - (m : ℝ)|) →
        1 / C ≤ |θ₀| ∨ 1 / C ≤ |θ₁| ∨ 1 / C ≤ |θ₂|) ∧
      (∀ (P_half : ℕ) (q₀ q₁ q₂ η : ℝ), 0 ≤ q₀ → 0 ≤ q₁ → 0 ≤ q₂ → q₀ + q₁ + q₂ = 1 →
        0 ≤ η → q₁ * η ≤ 1 →
        ∀ (c g : ℕ → ℤ → ℝ) (good2 : ℕ → ℤ → Prop) (R2 : ℕ → ℤ → ℕ),
        (∀ s j, s < 2 * P_half → 0 ≤ c s j ∧ c s j ≤ 1) →
        (∀ s j, s + 2 ≤ 2 * P_half → good2 s j →
          ∃ δ ∈ ({0, 1, 2} : Finset ℤ), c (s + 1) (j + δ) ≤ 1 - η) →
        (∀ j, g (2 * P_half) j ≤ 1) → (∀ j, R2 (2 * P_half) j = 0) →
        (∀ s j, s < 2 * P_half →
          g s j ≤ q₀ * g (s + 1) j + q₁ * c s j * g (s + 1) (j + 1) + q₂ * g (s + 1) (j + 2)) →
        (∀ s j, s + 2 ≤ 2 * P_half → ∀ δ₂ ∈ ({0, 1, 2, 3, 4} : Finset ℤ),
          R2 s j ≤ R2 (s + 2) (j + δ₂) + (if good2 s j then 1 else 0)) →
        ∀ m ≤ P_half, ∀ j : ℤ, g (2 * m) j ≤ (1 - min q₀ (min q₁ q₂) * q₁ * η) ^ (R2 (2 * m) j)) ∧
      (∀ (P_half : ℕ) (p₀ p₁ p₂ : ℕ → ℤ → ℝ) (p_min p_star η : ℝ),
        0 ≤ p_min → 0 ≤ p_star → 0 ≤ η → p_star * η ≤ 1 →
        (∀ s j, s < 2 * P_half → 0 ≤ p₀ s j ∧ 0 ≤ p₁ s j ∧ 0 ≤ p₂ s j) →
        (∀ s j, s < 2 * P_half → p₀ s j + p₁ s j + p₂ s j = 1) →
        (∀ s j, s < 2 * P_half → p_min ≤ p₀ s j ∧ p_min ≤ p₁ s j ∧ p_min ≤ p₂ s j) →
        ∀ (c f pEsc : ℕ → ℤ → ℝ) (inG good2 : ℕ → ℤ → Prop) (R2G : ℕ → ℤ → ℕ),
        (∀ s j, s < 2 * P_half → 0 ≤ c s j ∧ c s j ≤ 1) →
        (∀ j, f (2 * P_half) j ≤ 1) →
        (∀ s j, s < 2 * P_half →
          f s j ≤ p₀ s j * f (s + 1) j + p₁ s j * c s j * f (s + 1) (j + 1) + p₂ s j * f (s + 1) (j + 2)) →
        (∀ s j, s ≤ 2 * P_half → 0 ≤ pEsc s j) →
        (∀ s j, s < 2 * P_half → ¬ inG s j → 1 ≤ pEsc s j) →
        (∀ s j, s < 2 * P_half → inG s j →
          p₀ s j * pEsc (s + 1) j + p₁ s j * pEsc (s + 1) (j + 1) + p₂ s j * pEsc (s + 1) (j + 2) ≤ pEsc s j) →
        (∀ s j, s + 2 ≤ 2 * P_half → inG s j → good2 s j →
          ∃ δ ∈ ({0, 1, 2} : Finset ℤ),
            ¬ inG (s + 1) (j + δ) ∨ (p_star ≤ p₁ (s + 1) (j + δ) ∧ c (s + 1) (j + δ) ≤ 1 - η)) →
        (∀ j, R2G (2 * P_half) j = 0) →
        (∀ s j, s + 2 ≤ 2 * P_half → inG s j → ∀ δ₂ ∈ ({0, 1, 2, 3, 4} : Finset ℤ),
          R2G s j ≤ R2G (s + 2) (j + δ₂) + (if good2 s j then 1 else 0)) →
        ∀ m ≤ P_half, ∀ j : ℤ,
          f (2 * m) j ≤ pEsc (2 * m) j + (1 - p_min * p_star * η) ^ (R2G (2 * m) j))) ∧
    ((∀ {f : ℤ → ℕ}, IsLogConcaveInterval f → ∀ (j₀ : ℤ) (k : ℕ), 1 ≤ k →
        (f (j₀ + (k : ℤ) + 1) : ℝ) ^ k * (f j₀ : ℝ) ≤ (f (j₀ + (k : ℤ)) : ℝ) ^ (k + 1)) ∧
      (∀ {M r s j k : ℕ}, 1 ≤ k → 4 ^ (s + 1 + r) < 3 ^ M → j + 1 ≤ M → M - j ≤ 2 * r →
        4 ^ (s + 1) < 3 ^ j → ∀ (j₀ : ℤ), j₀ + (k : ℤ) = ((j + 1 : ℕ) : ℤ) →
        ∀ (B_ratio : ℝ), 0 ≤ B_ratio →
        0 < ballotDPCount M r (s + 1) j₀ → 0 < ballotDPCount M r (s + 1) (j + 1) →
        (ballotDPCount M r (s + 1) (j + 1) : ℝ) ≤
          B_ratio ^ k * (ballotDPCount M r (s + 1) j₀ : ℝ) →
        let d0 := (ballotDPCount M r (s + 1) j : ℝ)
        let d1 := (ballotDPCount M r (s + 1) (j + 1) : ℝ)
        let d2 := (ballotDPCount M r (s + 1) (j + 2) : ℝ)
        let m : ℝ := ((M - (j + 1) : ℕ) : ℝ)
        2 / (2 + ((2 * r : ℝ) - m) / (m + 1) + B_ratio) ≤ (2 * d1) / (d0 + 2 * d1 + d2)) ∧
      (∀ (M P : ℕ) (inG : ℕ → ℤ → Prop) (prefWt : ℕ → ℤ → ℕ),
        prefWt 0 0 = 1 → (∀ j : ℤ, j ≠ 0 → prefWt 0 j = 0) →
        (∀ s : ℕ, ∀ j : ℤ, prefWt s j + 2 * prefWt s (j - 1) + prefWt s (j - 2) ≤ prefWt (s + 1) j) →
        let p₀ : ℕ → ℤ → ℝ := fun s j => (ballotStepWeights M P s j).1
        let p₁ : ℕ → ℤ → ℝ := fun s j => (ballotStepWeights M P s j).2.1
        let p₂ : ℕ → ℤ → ℝ := fun s j => (ballotStepWeights M P s j).2.2
        let pEsc := pEscBallot M P inG
        (∀ s j, s < P → 0 ≤ p₀ s j ∧ 0 ≤ p₁ s j ∧ 0 ≤ p₂ s j) ∧
        (∀ s j, s < P → p₀ s j + p₁ s j + p₂ s j = 1) ∧
        (∀ s j, s ≤ P → 0 ≤ pEsc s j ∧ pEsc s j ≤ 1) ∧
        (∀ s j, s < P → ¬ inG s j → 1 ≤ pEsc s j) ∧
        (∀ s j, s < P → inG s j →
          p₀ s j * pEsc (s + 1) j + p₁ s j * pEsc (s + 1) (j + 1) + p₂ s j * pEsc (s + 1) (j + 2) ≤
            pEsc s j) ∧
        (ballotEscapeDP M inG P 0 0 ≤
          ∑ s ∈ Finset.range P,
            ∑ j ∈ (Finset.Icc (0 : ℤ) (M : ℤ)).filter (fun j => ¬ inG s j),
              prefWt s j * ballotDPCount M (P - s) s j) ∧
        (0 < ballotDPCount M P 0 0 →
          pEsc 0 0 ≤
            (∑ s ∈ Finset.range P,
              ∑ j ∈ (Finset.Icc (0 : ℤ) (M : ℤ)).filter (fun j => ¬ inG s j),
                (prefWt s j * ballotDPCount M (P - s) s j : ℝ)) /
              (ballotDPCount M P 0 0 : ℝ)))) :=
  ⟨⟨fun hj => gridSwapGen_vertical_recurrence hj,
    fun hs hjM hinv hneg => gridSwapGen_two_adic_window_mod_pow_two hs hjM hinv hneg,
    fun hc1 hc3 hkw hA => four_mul_mod_pow3_no_double_zero hc1 hc3 hkw hA,
    fun hab j x hja hba hj hx hz => base3_zero_pair_path_forces_three_adic_congruence hab j x hja hba hj hx hz⟩,
   ⟨fun {_ _ _ _ _} hC {_ _ _ _} ht0 ht1 hne h0 h1 hγ =>
      two_step_vertical_loud_child_dichotomy hC ht0 ht1 hne h0 h1 hγ,
    two_step_tilted_vertex_loud_le,
    two_step_conditioned_corridor_le⟩,
   ⟨fun hf j₀ k hk => log_concave_ratio_pow_le hf j₀ k hk,
    fun hk hsr hj1 hrm hsj0 j₀ hj0_eq B hB hj0p hj1p hbr =>
      left_of_mode_k_root_p1_floor hk hsr hj1 hrm hsj0 j₀ hj0_eq B hB hj0p hj1p hbr,
    ballot_corridor_escape_union_bound⟩⟩

end

end CollatzAnalytic.TwoStepVerticalSupermartingaleAndLeftModeCore

-- APAF Bioinformatics | TwoStepVerticalSupermartingaleAndLeftModeCore.lean | Approved | 2026-12-18
