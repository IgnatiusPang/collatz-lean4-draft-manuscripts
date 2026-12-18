/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoStepVerticalSupermartingaleAndLeftModeCore
import CollatzAnalytic.SmallGammaKInvariantAndLatticeCollinearityBase

/-!
# All-Frequency 3-Regime Supermartingale & Principal Declaration (`#589`)

Principal Declaration `#589` (`all_frequency_three_regime_k_invariant_and_lattice_collinearity_core`):
1. **Unified Self-or-Child 2-Step Unconditioned Tilted Supermartingale:** Generalises `#588` to fire
   whenever **either** `(s, j)` itself **or** one of its three children `(s + 1, j + δ)` (`δ ∈ {0, 1, 2}`)
   satisfies `c ≤ 1 - η`, unifying Regime I (`non-Z_V`) and Regime II (`non-Z_half`) under a single
   contraction law.
2. **Unified Self-or-Child 2-Step Conditioned Ballot-Corridor Supermartingale:** Proves
   `f (2 * m) j ≤ pEsc (2 * m) j + (1 - p_min * p_star * η) ^ (R2G (2 * m) j)` whenever self or a
   child escapes `inG` or is loud with swap weight `≥ p_star`.
3. **Bundled `#589` Core:** Re-exports `NearHalfParityAndExactFourPowZeroBlockBase` (exact `4^L`
   zero-block equality, horizontal parity lock, Regime II closure) and
   `SmallGammaKInvariantAndLatticeCollinearityBase` (`K(s, j)` integrality/bound/`4`-scaling, horizontal
   `4x` trap escape, `2 x 2` lattice collinearity, and primitive-line cardinality dichotomy).
-/

namespace CollatzAnalytic.AllFrequencyThreeRegimeSupermartingaleCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.VerticalRecurrenceAndBaseThreeZeroBlockBase
open CollatzAnalytic.TwoStepVerticalSupermartingaleAndLeftModeCore
open CollatzAnalytic.NearHalfParityAndExactFourPowZeroBlockBase
open CollatzAnalytic.SmallGammaKInvariantAndLatticeCollinearityBase

/-! ## 1. Unified Self-or-Child 2-Step Tilted & Corridor Supermartingales -/

private lemma threeRegime_corr_layer {p0 p1 p2 c e0 e1 e2 f0 f1 f2 pEsc0 G u : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (_he0 : 0 ≤ e0) (he1 : 0 ≤ e1) (_he2 : 0 ≤ e2)
    (hpe : p0 * e0 + p1 * e1 + p2 * e2 ≤ pEsc0)
    (hf0 : f0 ≤ e0 + G) (hf1 : f1 ≤ e1 + G) (hf2 : f2 ≤ e2 + G)
    (hG : 0 ≤ G) (hu : p0 + p1 * c + p2 ≤ u) :
    p0 * f0 + p1 * c * f1 + p2 * f2 ≤ pEsc0 + u * G := by
  have h1 := mul_le_mul_of_nonneg_left hf0 hp0
  have h2 : p1 * c * f1 ≤ p1 * e1 + p1 * c * G := by
    have ha := mul_le_mul_of_nonneg_left hf1 (mul_nonneg hp1 hc0)
    have hb := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp1 hc1) he1
    linarith [show p1 * c * (e1 + G) = p1 * c * e1 + p1 * c * G by ring]
  have h3 := mul_le_mul_of_nonneg_left hf2 hp2
  have huG := mul_le_mul_of_nonneg_right hu hG
  linarith [show p0 * (e0 + G) + p2 * (e2 + G) = p0 * e0 + p2 * e2 + (p0 + p2) * G by ring,
    show (p0 + p2) * G + p1 * c * G = (p0 + p1 * c + p2) * G by ring]

private lemma threeRegime_corr_top {p0 p1 p2 c e0 e1 e2 f0 f1 f2 pEsc0 G u0 u1 u2 : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (_hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (he1 : 0 ≤ e1) (hpe : p0 * e0 + p1 * e1 + p2 * e2 ≤ pEsc0)
    (hf0 : f0 ≤ e0 + u0 * G) (hf1 : f1 ≤ e1 + u1 * G) (hf2 : f2 ≤ e2 + u2 * G)
    (_hu1 : 0 ≤ u1) (_hG : 0 ≤ G) :
    p0 * f0 + p1 * c * f1 + p2 * f2 ≤ pEsc0 + (p0 * u0 + p1 * c * u1 + p2 * u2) * G := by
  have h1 := mul_le_mul_of_nonneg_left hf0 hp0
  have h2 : p1 * c * f1 ≤ p1 * e1 + p1 * c * u1 * G := by
    have ha := mul_le_mul_of_nonneg_left hf1 (mul_nonneg hp1 _hc0)
    have hb := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp1 hc1) he1
    linarith [show p1 * c * (e1 + u1 * G) = p1 * c * e1 + p1 * c * u1 * G by ring]
  have h3 := mul_le_mul_of_nonneg_left hf2 hp2
  linarith [show p0 * (e0 + u0 * G) + p2 * (e2 + u2 * G) =
    p0 * e0 + p2 * e2 + (p0 * u0 + p2 * u2) * G by ring,
    show (p0 * u0 + p2 * u2) * G + p1 * c * u1 * G =
    (p0 * u0 + p1 * c * u1 + p2 * u2) * G by ring]

private lemma threeRegime_corr_child_loud {p0 p1 p2 c p_min p_star η u0 u1 u2 : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hsum : p0 + p1 + p2 = 1)
    (hmin : p_min ≤ p0 ∧ p_min ≤ p1 ∧ p_min ≤ p2)
    (_hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hpη_nn : 0 ≤ p_star * η)
    (hu0_le : u0 ≤ 1) (hu1_nn : 0 ≤ u1) (hu1_le : u1 ≤ 1) (hu2_le : u2 ≤ 1)
    (hloud : u0 ≤ 1 - p_star * η ∨ u1 ≤ 1 - p_star * η ∨ u2 ≤ 1 - p_star * η) :
    p0 * u0 + p1 * c * u1 + p2 * u2 ≤ 1 - p_min * p_star * η := by
  have hc_m : p1 * c * u1 ≤ p1 * u1 :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp1 hc1) hu1_nn
  have h0_nn : 0 ≤ p0 * (p_star * η) := mul_nonneg hp0 hpη_nn
  have h1_nn : 0 ≤ p1 * (p_star * η) := mul_nonneg hp1 hpη_nn
  have h2_nn : 0 ≤ p2 * (p_star * η) := mul_nonneg hp2 hpη_nn
  rcases hloud with h0 | h1 | h2
  · have hp0u : p0 * u0 ≤ p0 - p0 * (p_star * η) := by nlinarith
    have hp1u := mul_le_of_le_one_right hp1 hu1_le
    have hp2u := mul_le_of_le_one_right hp2 hu2_le
    nlinarith [hmin.1]
  · have hp0u := mul_le_of_le_one_right hp0 hu0_le
    have hp1u : p1 * u1 ≤ p1 - p1 * (p_star * η) := by nlinarith
    have hp2u := mul_le_of_le_one_right hp2 hu2_le
    nlinarith [hmin.2.1]
  · have hp0u := mul_le_of_le_one_right hp0 hu0_le
    have hp1u := mul_le_of_le_one_right hp1 hu1_le
    have hp2u : p2 * u2 ≤ p2 - p2 * (p_star * η) := by nlinarith
    nlinarith [hmin.2.2]

/-- **Unified Self-or-Child 2-Step Tilted Supermartingale:**
Contracts by `(1 - min q₀ (min q₁ q₂) * q₁ * η)` across two steps (`s → s + 2`) at every
`good2` even step where either `(s, j)` itself or one of `(s + 1, j + δ)` (`δ ∈ {0, 1, 2}`)
satisfies `c ≤ 1 - η`. -/
theorem two_step_tilted_self_or_child_loud_le (P_half : ℕ) (q₀ q₁ q₂ η : ℝ)
    (hq0 : 0 ≤ q₀) (hq1 : 0 ≤ q₁) (hq2 : 0 ≤ q₂) (hsum : q₀ + q₁ + q₂ = 1)
    (hη0 : 0 ≤ η) (hη_q1 : q₁ * η ≤ 1)
    (c g : ℕ → ℤ → ℝ) (good2 : ℕ → ℤ → Prop) (R2 : ℕ → ℤ → ℕ)
    (hc : ∀ s j, s < 2 * P_half → 0 ≤ c s j ∧ c s j ≤ 1)
    (hgood2 : ∀ s j, s + 2 ≤ 2 * P_half → good2 s j →
      c s j ≤ 1 - η ∨ ∃ δ ∈ ({0, 1, 2} : Finset ℤ), c (s + 1) (j + δ) ≤ 1 - η)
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
  have hone_lay : ∀ s : ℕ, ∀ j : ℤ, ∀ B : ℝ, s < 2 * P_half →
      g (s + 1) j ≤ B → g (s + 1) (j + 1) ≤ B → g (s + 1) (j + 2) ≤ B →
      g s j ≤ (q₀ + q₁ * c s j + q₂) * B := fun s j B hs h0 h1 h2 => by
    have hst := hg_step s j hs
    have h0m := mul_le_mul_of_nonneg_left h0 hq0
    have h1m := mul_le_mul_of_nonneg_left h1 (mul_nonneg hq1 (hc s j hs).1)
    have h2m := mul_le_mul_of_nonneg_left h2 hq2
    linarith [show q₀ * B + q₁ * c s j * B + q₂ * B = (q₀ + q₁ * c s j + q₂) * B by ring]
  have hg_le1 : ∀ r s : ℕ, s + r = 2 * P_half → ∀ j : ℤ, g s j ≤ 1 := by
    intro r
    induction r with
    | zero => intro s hs j; rw [show s = 2 * P_half by omega]; exact hg_base j
    | succ r ih =>
        intro s hs j
        have hsP : s < 2 * P_half := by omega
        have hlay := hone_lay s j 1 hsP (ih (s + 1) (by omega) j)
          (ih (s + 1) (by omega) (j + 1)) (ih (s + 1) (by omega) (j + 2))
        have hcoeff : q₀ + q₁ * c s j + q₂ ≤ 1 := by
          linarith [mul_le_of_le_one_right hq1 (hc s j hsP).2]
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
        · have _hR_pos : 1 ≤ R2 s j := Nat.pos_of_ne_zero hR0
          obtain ⟨R', hR'_def⟩ : ∃ R' : ℕ, R' = (if good2 s j then R2 s j - 1 else R2 s j) := ⟨_, rfl⟩
          have hR_le : ∀ δ₂ ∈ ({0, 1, 2, 3, 4} : Finset ℤ),
              R' ≤ R2 (2 * (m + 1)) (j + δ₂) := fun δ₂ hδ₂ => by
            have hst := hR_step s j hs2 δ₂ hδ₂
            rw [show s + 2 = 2 * (m + 1) by dsimp [s]; omega] at hst
            rw [hR'_def]; by_cases hg : good2 s j <;> simp [hg] at hst ⊢ <;> omega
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
          have h10 := hone_lay (s + 1) j (γ₂ ^ R') hs1 hg20 hg21 hg22
          have h11 := hone_lay (s + 1) (j + 1) (γ₂ ^ R') hs1 hg21
            (by simpa [show j + 1 + 1 = j + 2 by omega] using hg22)
            (by simpa [show j + 1 + 2 = j + 3 by omega] using hg23)
          have h12 := hone_lay (s + 1) (j + 2) (γ₂ ^ R') hs1 hg22
            (by simpa [show j + 2 + 1 = j + 3 by omega] using hg23)
            (by simpa [show j + 2 + 2 = j + 4 by omega] using hg24)
          obtain ⟨u₀, hu₀_def⟩ : ∃ u : ℝ, u = q₀ + q₁ * c (s + 1) j + q₂ := ⟨_, rfl⟩
          obtain ⟨u₁, hu₁_def⟩ : ∃ u : ℝ, u = q₀ + q₁ * c (s + 1) (j + 1) + q₂ := ⟨_, rfl⟩
          obtain ⟨u₂, hu₂_def⟩ : ∃ u : ℝ, u = q₀ + q₁ * c (s + 1) (j + 2) + q₂ := ⟨_, rfl⟩
          have hu_le : ∀ j' : ℤ, q₀ + q₁ * c (s + 1) j' + q₂ ≤ 1 := fun j' => by
            linarith [mul_le_of_le_one_right hq1 (hc (s + 1) j' hs1).2]
          have hu_nn : ∀ j' : ℤ, 0 ≤ q₀ + q₁ * c (s + 1) j' + q₂ := fun j' => by
            have := mul_nonneg hq1 (hc (s + 1) j' hs1).1; linarith
          have hu0_le : u₀ ≤ 1 := hu₀_def ▸ hu_le j
          have hu1_le : u₁ ≤ 1 := hu₁_def ▸ hu_le (j + 1)
          have hu2_le : u₂ ≤ 1 := hu₂_def ▸ hu_le (j + 2)
          have hu1_nn : 0 ≤ u₁ := hu₁_def ▸ hu_nn (j + 1)
          have hg_top : g s j ≤ (q₀ * u₀ + q₁ * c s j * u₁ + q₂ * u₂) * γ₂ ^ R' := by
            have h10' : g (s + 1) j ≤ u₀ * γ₂ ^ R' := by rw [hu₀_def]; exact h10
            have h11' : g (s + 1) (j + 1) ≤ u₁ * γ₂ ^ R' := by rw [hu₁_def]; exact h11
            have h12' : g (s + 1) (j + 2) ≤ u₂ * γ₂ ^ R' := by rw [hu₂_def]; exact h12
            have h0_m := mul_le_mul_of_nonneg_left h10' hq0
            have h1_m := mul_le_mul_of_nonneg_left h11' (mul_nonneg hq1 (hc s j hs0).1)
            have h2_m := mul_le_mul_of_nonneg_left h12' hq2
            have hst0 := hg_step s j hs0
            linarith [show q₀ * (u₀ * γ₂ ^ R') + q₁ * c s j * (u₁ * γ₂ ^ R') + q₂ * (u₂ * γ₂ ^ R') =
              (q₀ * u₀ + q₁ * c s j * u₁ + q₂ * u₂) * γ₂ ^ R' by ring]
          by_cases hg2 : good2 s j
          · have hR'_eq : R2 s j = R' + 1 := by rw [hR'_def]; simp [hg2]; omega
            have hcoeff : q₀ * u₀ + q₁ * c s j * u₁ + q₂ * u₂ ≤ γ₂ := by
              rcases hgood2 s j hs2 hg2 with hself | ⟨δ, hδ_mem, hc_loud⟩
              · have h0 := mul_le_of_le_one_right hq0 hu0_le
                have h1 : q₁ * c s j * u₁ ≤ q₁ * (1 - η) := by
                  have hc1_nn := mul_nonneg hq1 (hc s j hs0).1
                  have h_u := mul_le_of_le_one_right hc1_nn hu1_le
                  have h_c := mul_le_mul_of_nonneg_left hself hq1
                  linarith
                have h2 := mul_le_of_le_one_right hq2 hu2_le
                have hqmin_eta : q_min * (q₁ * η) ≤ q₁ * η :=
                  mul_le_of_le_one_left hq1η_nn hqmin_le1
                dsimp [γ₂]; linarith
              · have hloud_u : u₀ ≤ 1 - q₁ * η ∨ u₁ ≤ 1 - q₁ * η ∨ u₂ ≤ 1 - q₁ * η := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hδ_mem
                  rcases hδ_mem with rfl | rfl | rfl
                  · left; rw [add_zero] at hc_loud; rw [hu₀_def]
                    linarith [mul_le_mul_of_nonneg_left hc_loud hq1]
                  · right; left; rw [hu₁_def]; linarith [mul_le_mul_of_nonneg_left hc_loud hq1]
                  · right; right; rw [hu₂_def]; linarith [mul_le_mul_of_nonneg_left hc_loud hq1]
                exact threeRegime_corr_child_loud hq0 hq1 hq2 hsum hmin_le
                  (hc s j hs0).1 (hc s j hs0).2 hq1η_nn hu0_le hu1_nn hu1_le hu2_le hloud_u
            calc g s j ≤ (q₀ * u₀ + q₁ * c s j * u₁ + q₂ * u₂) * γ₂ ^ R' := hg_top
              _ ≤ γ₂ * γ₂ ^ R' := mul_le_mul_of_nonneg_right hcoeff hpow_nn
              _ = γ₂ ^ (R' + 1) := (pow_succ' γ₂ R').symm
              _ = γ₂ ^ (R2 s j) := by rw [← hR'_eq]
          · have hR'_eq : R2 s j = R' := by rw [hR'_def]; simp [hg2]
            have hcoeff : q₀ * u₀ + q₁ * c s j * u₁ + q₂ * u₂ ≤ 1 := by
              have h0 := mul_le_of_le_one_right hq0 hu0_le
              have h1 := mul_le_of_le_one_right (mul_nonneg hq1 (hc s j hs0).1) hu1_le
              have h2 := mul_le_of_le_one_right hq2 hu2_le
              have hc1 := mul_le_of_le_one_right hq1 (hc s j hs0).2
              linarith
            calc g s j ≤ (q₀ * u₀ + q₁ * c s j * u₁ + q₂ * u₂) * γ₂ ^ R' := hg_top
              _ ≤ 1 * γ₂ ^ R' := mul_le_mul_of_nonneg_right hcoeff hpow_nn
              _ = γ₂ ^ (R2 s j) := by rw [one_mul, ← hR'_eq]
  intro m hm j
  exact hind (P_half - m) m (by omega) j

/-- **Unified Self-or-Child 2-Step Conditioned Ballot-Corridor Supermartingale:**
Contracts by `(1 - p_min * p_star * η)` across two steps (`s → s + 2`) on every `inG ∧ good2`
even step where **either** `(s, j)` itself has `(p_star ≤ p₁ s j ∧ c s j ≤ 1 - η)` **or** one of
its children `(s + 1, j + δ)` (`δ ∈ {0, 1, 2}`) escapes `inG` or has `(p_star ≤ p₁ ∧ c ≤ 1 - η)`. -/
theorem two_step_conditioned_corridor_self_or_child_le (P_half : ℕ) (p₀ p₁ p₂ : ℕ → ℤ → ℝ)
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
      (p_star ≤ p₁ s j ∧ c s j ≤ 1 - η) ∨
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
          have h0 := mul_le_of_le_one_right hp.1 (ih (s + 1) (by omega) j)
          have h1 := mul_le_of_le_one_right (mul_nonneg hp.2.1 hcm.1) (ih (s + 1) (by omega) (j + 1))
          have h2 := mul_le_of_le_one_right hp.2.2 (ih (s + 1) (by omega) (j + 2))
          have hps := hp_sum s j hsP
          have hc1 := mul_le_of_le_one_right hp.2.1 hcm.2
          linarith [hf_step s j hsP]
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
          · obtain ⟨R', hR'_def⟩ :
                ∃ R' : ℕ, R' = (if good2 s j ∧ 1 ≤ R2G s j then R2G s j - 1 else R2G s j) := ⟨_, rfl⟩
            have hR_le : ∀ δ₂ ∈ ({0, 1, 2, 3, 4} : Finset ℤ),
                R' ≤ R2G (2 * (m + 1)) (j + δ₂) := fun δ₂ hδ₂ => by
              have hst := hRG_step s j hs2 hG δ₂ hδ₂
              rw [show s + 2 = 2 * (m + 1) by dsimp [s]; omega] at hst
              rw [hR'_def]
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
                exact (hf_step (s + 1) j' hs1).trans (threeRegime_corr_layer hp1'.1 hp1'.2.1 hp1'.2.2
                  hc1'.1 hc1'.2 (hpEsc_nn (s + 2) j' (by omega))
                  (hpEsc_nn (s + 2) (j' + 1) (by omega)) (hpEsc_nn (s + 2) (j' + 2) (by omega))
                  (hpEsc_in (s + 1) j' hs1 hG1) h0 h1 h2 hpow_nn (hu_in hG1))
              · have hfl := hf_le1 (2 * P_half - (s + 1)) (s + 1) (by omega) j'
                have hpe := hpEsc_out (s + 1) j' hs1 hG1
                have hu_pow : 0 ≤ u * γ₂ ^ R' := mul_nonneg (hu_out hG1) hpow_nn
                linarith
            obtain ⟨u₀, hu₀_def⟩ : ∃ u : ℝ, u = (if inG (s + 1) j then
                p₀ (s + 1) j + p₁ (s + 1) j * c (s + 1) j + p₂ (s + 1) j else 0) := ⟨_, rfl⟩
            obtain ⟨u₁, hu₁_def⟩ : ∃ u : ℝ, u = (if inG (s + 1) (j + 1) then
                p₀ (s + 1) (j + 1) + p₁ (s + 1) (j + 1) * c (s + 1) (j + 1) + p₂ (s + 1) (j + 1) else 0) := ⟨_, rfl⟩
            obtain ⟨u₂, hu₂_def⟩ : ∃ u : ℝ, u = (if inG (s + 1) (j + 2) then
                p₀ (s + 1) (j + 2) + p₁ (s + 1) (j + 2) * c (s + 1) (j + 2) + p₂ (s + 1) (j + 2) else 0) := ⟨_, rfl⟩
            have hf10 := hchild_step j hf20 hf21 hf22 u₀ (fun h => by simp [hu₀_def, h]) (fun h => by simp [hu₀_def, h])
            have hf11 := hchild_step (j + 1) hf21 (by simpa [show j + 1 + 1 = j + 2 by omega] using hf22)
              (by simpa [show j + 1 + 2 = j + 3 by omega] using hf23)
              u₁ (fun h => by simp [hu₁_def, h]) (fun h => by simp [hu₁_def, h])
            have hf12 := hchild_step (j + 2) hf22 (by simpa [show j + 2 + 1 = j + 3 by omega] using hf23)
              (by simpa [show j + 2 + 2 = j + 4 by omega] using hf24)
              u₂ (fun h => by simp [hu₂_def, h]) (fun h => by simp [hu₂_def, h])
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
            obtain ⟨hu0_nn, hu0_le⟩ := hu_bounds j u₀ hu₀_def
            obtain ⟨hu1_nn, hu1_le⟩ := hu_bounds (j + 1) u₁ hu₁_def
            obtain ⟨hu2_nn, hu2_le⟩ := hu_bounds (j + 2) u₂ hu₂_def
            have hp0_row := hp_nn s j hs0
            have hps_row := hp_sum s j hs0
            have hc0_row := hc s j hs0
            have hpmin_row := hp_min s j hs0
            have htop : f s j ≤ pEsc s j + (p₀ s j * u₀ + p₁ s j * c s j * u₁ + p₂ s j * u₂) * γ₂ ^ R' :=
              (hf_step s j hs0).trans (threeRegime_corr_top hp0_row.1 hp0_row.2.1 hp0_row.2.2
                hc0_row.1 hc0_row.2 (hpEsc_nn (s + 1) (j + 1) (by omega))
                (hpEsc_in s j hs0 hG) hf10 hf11 hf12 hu1_nn hpow_nn)
            by_cases hl : good2 s j ∧ 1 ≤ R2G s j
            · have hR'_eq : R2G s j = R' + 1 := by rw [hR'_def]; simp [hl]
              have hcoeff : p₀ s j * u₀ + p₁ s j * c s j * u₁ + p₂ s j * u₂ ≤ γ₂ := by
                rcases hgood2G s j hs2 hG hl.1 with ⟨hp_s, hc_s⟩ | ⟨δ, hδ_mem, hc_loud⟩
                · have h0 := mul_le_of_le_one_right hp0_row.1 hu0_le
                  have h1 : p₁ s j * c s j * u₁ ≤ p₁ s j * (1 - η) := by
                    have h_u := mul_le_of_le_one_right (mul_nonneg hp0_row.2.1 hc0_row.1) hu1_le
                    have h_c := mul_le_mul_of_nonneg_left hc_s hp0_row.2.1
                    linarith
                  have h2 := mul_le_of_le_one_right hp0_row.2.2 hu2_le
                  have hp_eta : p_star * η ≤ p₁ s j * η := mul_le_mul_of_nonneg_right hp_s hη0
                  have hmin_eta : p_min * (p_star * η) ≤ p_star * η :=
                    mul_le_of_le_one_left hpη_nn hp_min_le1
                  dsimp [γ₂]; linarith
                · have hu_loud_1 : ∀ j' u,
                      u = (if inG (s + 1) j' then
                        p₀ (s + 1) j' + p₁ (s + 1) j' * c (s + 1) j' + p₂ (s + 1) j' else 0) →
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
                    · left; rw [add_zero] at hc_loud; exact hu_loud_1 j u₀ hu₀_def hc_loud
                    · right; left; exact hu_loud_1 (j + 1) u₁ hu₁_def hc_loud
                    · right; right; exact hu_loud_1 (j + 2) u₂ hu₂_def hc_loud
                  exact threeRegime_corr_child_loud hp0_row.1 hp0_row.2.1 hp0_row.2.2 hps_row
                    hpmin_row hc0_row.1 hc0_row.2 hpη_nn hu0_le hu1_nn hu1_le hu2_le hloud_u
              calc f s j ≤ pEsc s j + (p₀ s j * u₀ + p₁ s j * c s j * u₁ + p₂ s j * u₂) * γ₂ ^ R' := htop
                _ ≤ pEsc s j + γ₂ * γ₂ ^ R' := by linarith [mul_le_mul_of_nonneg_right hcoeff hpow_nn]
                _ = pEsc s j + γ₂ ^ (R' + 1) := by rw [← pow_succ' γ₂ R']
                _ = pEsc s j + γ₂ ^ (R2G s j) := by rw [← hR'_eq]
            · have hcoeff : p₀ s j * u₀ + p₁ s j * c s j * u₁ + p₂ s j * u₂ ≤ 1 := by
                have h0 := mul_le_of_le_one_right hp0_row.1 hu0_le
                have h1 := mul_le_of_le_one_right (mul_nonneg hp0_row.2.1 hc0_row.1) hu1_le
                have h2 := mul_le_of_le_one_right hp0_row.2.2 hu2_le
                have hc1 := mul_le_of_le_one_right hp0_row.2.1 hc0_row.2
                linarith
              by_cases hR0 : R2G s j = 0
              · have hR'_eq : R' = 0 := by rw [hR'_def]; simp [hR0]
                calc f s j ≤ pEsc s j + (p₀ s j * u₀ + p₁ s j * c s j * u₁ + p₂ s j * u₂) * γ₂ ^ R' := htop
                  _ ≤ pEsc s j + 1 * γ₂ ^ R' := by linarith [mul_le_mul_of_nonneg_right hcoeff hpow_nn]
                  _ = pEsc s j + γ₂ ^ (R2G s j) := by rw [one_mul, hR'_eq, hR0]
              · have hnotg : ¬ good2 s j := fun h => hl ⟨h, Nat.pos_of_ne_zero hR0⟩
                have hR'_eq : R2G s j = R' := by rw [hR'_def]; simp [hnotg]
                calc f s j ≤ pEsc s j + (p₀ s j * u₀ + p₁ s j * c s j * u₁ + p₂ s j * u₂) * γ₂ ^ R' := htop
                  _ ≤ pEsc s j + 1 * γ₂ ^ R' := by linarith [mul_le_mul_of_nonneg_right hcoeff hpow_nn]
                  _ = pEsc s j + γ₂ ^ (R2G s j) := by rw [one_mul, ← hR'_eq]
          · have h1 := hf_le1 (2 * P_half - s) s (by omega) j
            have h2 := hpEsc_out s j hs0 hG
            have h3 : 0 ≤ γ₂ ^ (R2G s j) := pow_nonneg hγ0 _
            linarith
    intro m hm j
    exact hind (P_half - m) m (by omega) j

/-! ## 2. Packaged Principal Declaration (`#589`) -/

/-- **Principal Declaration `#589`:** Complete `100%`-Frequency 3-Regime 2D Partition,
Near-`1/2` Parity Collapse, Exact `4^L` Zero-Block Equality, Small-`γ` `K(s, j)` Conservation Law,
`2 x 2` Lattice Collinearity & Primitive-Line Dichotomy, and Unified Self-or-Child 2-Step
Supermartingales. -/
theorem all_frequency_three_regime_k_invariant_and_lattice_collinearity_core :
    ((∀ {a b : ℕ}, a ≤ b → ∀ (j x : ℕ → ℕ), 1 ≤ j a → b - a ≤ j a →
        (∀ s : ℕ, a ≤ s → s < b → j s ≤ j (s + 1) ∧ j (s + 1) ≤ j s + 2) →
        (∀ s : ℕ, a ≤ s → s < b → 4 * x s ≡ x (s + 1) [MOD 3 ^ (j b + 3)]) →
        (∀ s : ℕ, a ≤ s → s ≤ b → (x s / 3 ^ (j s + 1)) % 9 = 0) →
        4 ^ (b - a) * (x a % 3 ^ (j b + 3)) = x b % 3 ^ (j b + 3) ∧
          x b % 3 ^ (j b + 3) < 3 ^ (j b + 1)) ∧
      (∀ {inv2B M s j : ℕ}, j + 1 ≤ M →
        let q_H : ℕ := (4 * gridSwapInvA inv2B s j) / 3 ^ (j + 1)
        q_H ≤ 3 ∧
          gridSwapInvA inv2B (s + 1) j = (4 * gridSwapInvA inv2B s j) % 3 ^ (j + 1) ∧
          4 * gridSwapInvA inv2B s j = gridSwapInvA inv2B (s + 1) j + q_H * 3 ^ (j + 1) ∧
          4 * gridSwapGen inv2B M s j = gridSwapGen inv2B M (s + 1) j + q_H * 3 ^ M ∧
          q_H % 2 = gridSwapInvA inv2B (s + 1) j % 2) ∧
      (∀ {a j W k : ℕ}, 1 ≤ k → (a + 3 ^ (j + 1) * W) % 2 ^ k = 0 →
        a % 2 = W % 2 ∧ (a % 2 = 0 → (2 ^ (k - 1) * W) % 2 ^ k = 0)) ∧
      (∀ {γ C_shell : ℝ}, 2 ≤ C_shell →
        (∀ m : ℤ, 1 / C_shell ≤ |γ - (m : ℝ)|) →
        ∀ {m₂ : ℤ}, |2 * γ - (m₂ : ℝ)| < 1 / C_shell →
        ∃ m_half : ℤ, m₂ = 2 * m_half + 1 ∧ |γ - ((m_half : ℝ) + 1 / 2)| < 1 / (2 * C_shell)) ∧
      (∀ {θ_self θ₀ θ₁ θ₂ γ C_shell : ℝ}, 6 ≤ C_shell → ∀ {m_half t₀ t₁ q_H m₀ m₁ m_H : ℤ},
        |γ - ((m_half : ℝ) + 1 / 2)| < 1 / (2 * C_shell) →
        3 * θ₁ - θ₀ + (t₀ : ℝ) * γ = (m₀ : ℝ) →
        3 * θ₂ - θ₁ + (t₁ : ℝ) * γ = (m₁ : ℝ) →
        4 * θ_self - θ₀ + (q_H : ℝ) * γ = (m_H : ℝ) →
        (t₀ = 1 ∨ t₁ = 1 ∨ q_H = 1 ∨ q_H = 3) →
        1 / (4 * C_shell) ≤ |θ_self| ∨ 1 / (4 * C_shell) ≤ |θ₀| ∨
          1 / (4 * C_shell) ≤ |θ₁| ∨ 1 / (4 * C_shell) ≤ |θ₂|) ∧
      (∀ {θ_self θ₀ θ₁ θ₂ : ℝ} {ns n0 n1 n2 t₀ t₁ q_H m₀ m₁ m_H : ℤ},
        2 * θ_self = (ns : ℝ) → 2 * θ₀ = (n0 : ℝ) → 2 * θ₁ = (n1 : ℝ) → 2 * θ₂ = (n2 : ℝ) →
        3 * θ₁ - θ₀ + (t₀ : ℝ) * (1 / 2) = (m₀ : ℝ) →
        3 * θ₂ - θ₁ + (t₁ : ℝ) * (1 / 2) = (m₁ : ℝ) →
        4 * θ_self - θ₀ + (q_H : ℝ) * (1 / 2) = (m_H : ℝ) →
        (t₀ = 1 ∨ t₁ = 1 ∨ q_H = 1 ∨ q_H = 3) →
        (1 : ℝ) / 2 ≤ |θ_self| ∨ (1 : ℝ) / 2 ≤ |θ₀| ∨ (1 : ℝ) / 2 ≤ |θ₁| ∨ (1 : ℝ) / 2 ≤ |θ₂|)) ∧
    ((∀ {j k u a : ℕ} {eps xi W C : ℤ}, 0 ≤ C → a < 3 ^ (j + 1) →
        (2 : ℤ) ^ k ∣ (a : ℤ) + (3 : ℤ) ^ (j + 1) * W →
        (2 : ℤ) ^ k ∣ eps - xi * W →
        |eps| * C < (2 : ℤ) ^ k → |xi| * C < (2 : ℤ) ^ k →
        0 < |xi| → |xi| < (3 : ℤ) ^ (j + 1) →
        (3 : ℤ) ^ (j + 1) ∣ (2 : ℤ) ^ u * (a : ℤ) - 1 →
        let K := smallGammaK j k eps xi a
        (2 : ℤ) ^ k ∣ (3 : ℤ) ^ (j + 1) * eps + xi * (a : ℤ) ∧
          (2 : ℤ) ^ k * K = (3 : ℤ) ^ (j + 1) * eps + xi * (a : ℤ) ∧
          |K| * C < 2 * (3 : ℤ) ^ (j + 1) ∧
          (3 : ℤ) ^ (j + 1) ∣ (2 : ℤ) ^ (u + k) * K - xi ∧
          K ≠ 0) ∧
      (∀ {j0 d k : ℕ} {K0 K1 eps0 eps1 xi c_step C : ℤ} {a0 a1 : ℕ},
        d ≤ 2 → 3 ^ d + 4 + |c_step| ≤ C →
        (2 : ℤ) ^ k * K0 = (3 : ℤ) ^ (j0 + 1) * eps0 + xi * (a0 : ℤ) →
        (2 : ℤ) ^ k * K1 = (3 : ℤ) ^ (j0 + d + 1) * eps1 + xi * (a1 : ℤ) →
        (a1 : ℤ) - 4 * (a0 : ℤ) = c_step * (3 : ℤ) ^ (j0 + 1) →
        |eps0| * C < (2 : ℤ) ^ k → |eps1| * C < (2 : ℤ) ^ k → |xi| * C < (2 : ℤ) ^ k →
        K1 = 4 * K0) ∧
      (∀ {a b u k : ℕ}, a ≤ b → ∀ (j : ℕ → ℕ) (K : ℕ → ℤ) {xi C : ℤ},
        (∀ s : ℕ, a ≤ s → s < b → K (s + 1) = 4 * K s) →
        (∀ s : ℕ, a ≤ s → s ≤ b → |K s| * C < 2 * (3 : ℤ) ^ (j s + 1)) →
        (3 : ℤ) ^ (j b + 1) ∣ (2 : ℤ) ^ (u + k) * K b - xi →
        K b = (4 : ℤ) ^ (b - a) * K a ∧
          (3 : ℤ) ^ (j b + 1) ∣ (2 : ℤ) ^ (u + 2 * (b - a) + k) * K a - xi ∧
          ∀ s : ℕ, a ≤ s → s ≤ b → |K a| * (4 : ℤ) ^ (s - a) * C < 2 * (3 : ℤ) ^ (j s + 1)) ∧
      (∀ {eps eps_next xi q_H : ℤ}, 0 ≤ q_H → q_H ≤ 3 → eps_next = 4 * eps + q_H * xi →
        (0 < xi → 0 < eps → 4 * eps ≤ eps_next) ∧
          (0 < xi → eps < -xi → 4 * (-(eps + xi)) ≤ -(eps_next + xi)) ∧
          (xi < 0 → eps < 0 → 4 * (-eps) ≤ -eps_next) ∧
          (xi < 0 → -xi < eps → 4 * (eps + xi) ≤ eps_next + xi)) ∧
      (∀ {e0 e1 : ℤ}, -1 ≤ e0 ∧ e0 ≤ 0 → -1 ≤ e1 ∧ e1 ≤ 0 → 3 * e1 ≠ e0 - 1) ∧
      (∀ {U j_b : ℕ} {K1 xi1 K2 xi2 : ℤ},
        (3 : ℤ) ^ (j_b + 1) ∣ (2 : ℤ) ^ U * K1 - xi1 →
        (3 : ℤ) ^ (j_b + 1) ∣ (2 : ℤ) ^ U * K2 - xi2 →
        |K1 * xi2 - K2 * xi1| < (3 : ℤ) ^ (j_b + 1) →
        K1 * xi2 = K2 * xi1) ∧
      (∀ (S : Finset (ℤ × ℤ)), S.Nonempty → ∀ {B_K B_xi : ℤ},
        (∀ p ∈ S, p.1 ≠ 0) → (∀ p ∈ S, p.2 ≠ 0) →
        (∀ p ∈ S, |p.1| ≤ B_K) → (∀ p ∈ S, |p.2| ≤ B_xi) →
        (∀ p ∈ S, ∀ q ∈ S, p.1 * q.2 = q.1 * p.2) →
        (∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p = q) →
        ∃ K0 xi0 : ℤ, K0 ≠ 0 ∧ 0 < xi0 ∧ Int.gcd K0 xi0 = 1 ∧
          (∀ p ∈ S, ∃ m : ℤ, m ≠ 0 ∧ p.1 = m * K0 ∧ p.2 = m * xi0 ∧
            |m| * |K0| ≤ B_K ∧ |m| * xi0 ≤ B_xi) ∧
          S.card ≤ 2 * min (B_K / |K0|).toNat (B_xi / xi0).toNat)) ∧
    ((∀ (P_half : ℕ) (q₀ q₁ q₂ η : ℝ), 0 ≤ q₀ → 0 ≤ q₁ → 0 ≤ q₂ → q₀ + q₁ + q₂ = 1 →
        0 ≤ η → q₁ * η ≤ 1 →
        ∀ (c g : ℕ → ℤ → ℝ) (good2 : ℕ → ℤ → Prop) (R2 : ℕ → ℤ → ℕ),
        (∀ s j, s < 2 * P_half → 0 ≤ c s j ∧ c s j ≤ 1) →
        (∀ s j, s + 2 ≤ 2 * P_half → good2 s j →
          c s j ≤ 1 - η ∨ ∃ δ ∈ ({0, 1, 2} : Finset ℤ), c (s + 1) (j + δ) ≤ 1 - η) →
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
          (p_star ≤ p₁ s j ∧ c s j ≤ 1 - η) ∨
            ∃ δ ∈ ({0, 1, 2} : Finset ℤ),
              ¬ inG (s + 1) (j + δ) ∨ (p_star ≤ p₁ (s + 1) (j + δ) ∧ c (s + 1) (j + δ) ≤ 1 - η)) →
        (∀ j, R2G (2 * P_half) j = 0) →
        (∀ s j, s + 2 ≤ 2 * P_half → inG s j → ∀ δ₂ ∈ ({0, 1, 2, 3, 4} : Finset ℤ),
          R2G s j ≤ R2G (s + 2) (j + δ₂) + (if good2 s j then 1 else 0)) →
        ∀ m ≤ P_half, ∀ j : ℤ,
          f (2 * m) j ≤ pEsc (2 * m) j + (1 - p_min * p_star * η) ^ (R2G (2 * m) j))) :=
  ⟨⟨fun hab j x hja hba hj hx hz => base3_zero_pair_path_exact_four_pow hab j x hja hba hj hx hz,
    fun hjM => gridSwapGen_horizontal_recurrence_and_parity hjM,
    fun hk hwin => gridSwapInvA_parity_eq_window_parity hk hwin,
    fun {_ _} hC hnr {_} hm2 => near_half_odd_midpoint hC hnr hm2,
    fun {_ _ _ _ _ _} hC {_ _ _ _ _ _ _} hhalf hv0 hv1 hh hne =>
      near_half_vertical_horizontal_loud_dichotomy hC hhalf hv0 hv1 hh hne,
    fun hs h0 h1 h2 hv0 hv1 hh hne => exact_half_order_two_annihilation_outside_zhalf hs h0 h1 h2 hv0 hv1 hh hne⟩,
   ⟨fun hC ha hw he hqe hqx hxp hxl hi => smallGammaK_exact_dvd_and_bound hC ha hw he hqe hqx hxp hxl hi,
    fun hd hCs hm0 hm1 has hq0 hq1 hqx => smallGammaK_step_four_mul hd hCs hm0 hm1 has hq0 hq1 hqx,
    fun {_ _ _ _} hab j K {_ _} hst hbd hcb => smallGammaK_quiet_path_congruence hab j K hst hbd hcb,
    fun hq0 hq3 heq => smallGamma_horizontal_trap_escape hq0 hq3 heq,
    fun he0 he1 => smallGamma_xi_one_vertical_trap_break he0 he1,
    fun h1 h2 hsm => two_by_two_three_adic_lattice_collinearity h1 h2 hsm,
    fun S hS {_ _} hKn hxn hBK hBxi hcol hinj =>
      collinear_box_primitive_line_card_le S hS hKn hxn hBK hBxi hcol hinj⟩,
   ⟨two_step_tilted_self_or_child_loud_le,
    two_step_conditioned_corridor_self_or_child_le⟩⟩

end

end CollatzAnalytic.AllFrequencyThreeRegimeSupermartingaleCore

-- APAF Bioinformatics | AllFrequencyThreeRegimeSupermartingaleCore.lean | Approved | 2026-12-18
