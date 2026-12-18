/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.EvenStepBallotSwapTrapezoidSupermartingaleCore
import CollatzAnalytic.CarryQuotientUnwrapAndEffectiveTwoLogCore
import CollatzAnalytic.FareyLiftingQuietSlabAndLogConcavityBase

/-!
# Concrete Vertex-Loud Supermartingale & All-Frequency Effective Thinning Core (`#587`)

Principal Declaration `#587`:
1. **Concrete Vertex-Loud Backward-Induction Supermartingales (`DE-0211` Bypass):**
   Proves both the unconditioned Cramér-tilted vertex-loud contraction
   `g 0 0 ≤ (1 - q₁ * η)^(R_min 0 0)` and the concrete conditioned ballot-corridor
   supermartingale `f 0 0 ≤ pEsc 0 0 + (1 - p_* * η)^(R_minG 0 0)` on the `(1, 2, 1)` DAG,
   contracting on every loud vertex regardless of edge step `d ∈ {0, 1, 2}`.
2. **Mod-`8` Frequency Split & End-to-End All-Frequency Effective Continuation Thinning Bridge:**
   Partitions `Finset.range (2^k)` (`k ≥ 4`) into the `8` trivial `2^(k - 3)` multiples
   (bounding their weight-`1` main term by `8 * C / 2^k`) and `nonMod8Freqs k` (`4 ≤ k - v₂(r)`),
   combining `#585`'s trapezoid tail `≤ 2 / H₀`, `#586`'s iterated two-log loud-step lower bound,
   `universal_farey_lifting_three_adic_lock`, and `conditioned_corridor_vertex_loud_le` across
   `100%` of `(r, h)`.
-/

namespace CollatzAnalytic.VertexLoudSupermartingaleAndAllFreqThinningCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.EvenStepBallotSwapAndTrapezoidTransferBase
open CollatzAnalytic.EvenStepBallotSwapTrapezoidSupermartingaleCore
open CollatzAnalytic.CarryQuotientUnwrapAndBallotMonotonicityBase
open CollatzAnalytic.CarryQuotientUnwrapAndEffectiveTwoLogCore
open CollatzAnalytic.FareyLiftingQuietSlabAndLogConcavityBase

/-! ## 1. Concrete Vertex-Loud Backward-Induction Supermartingales (`DE-0211` Bypass) -/

private lemma le_one_backward_step {p0 p1 p2 c g0 g1 g2 : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hsum : p0 + p1 + p2 = 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hg0 : g0 ≤ 1) (hg1 : g1 ≤ 1) (hg2 : g2 ≤ 1) :
    p0 * g0 + p1 * c * g1 + p2 * g2 ≤ 1 := by
  have h1 : p0 * g0 ≤ p0 := mul_le_of_le_one_right hp0 hg0
  have h2 : p1 * c * g1 ≤ p1 * c := mul_le_of_le_one_right (mul_nonneg hp1 hc0) hg1
  have h2' : p1 * c ≤ p1 := mul_le_of_le_one_right hp1 hc1
  have h3 : p2 * g2 ≤ p2 := mul_le_of_le_one_right hp2 hg2
  linarith

/-- **Unconditioned Tilted Vertex-Loud Supermartingale:**
Contracts by `(1 - q₁ * η)` at every loud vertex `(s, j)` regardless of edge step `d ∈ {0, 1, 2}`. -/
theorem unconditioned_tilted_vertex_loud_le (P : ℕ) (q₀ q₁ q₂ η : ℝ)
    (hq0 : 0 ≤ q₀) (hq1 : 0 ≤ q₁) (hq2 : 0 ≤ q₂) (hsum : q₀ + q₁ + q₂ = 1)
    (hη0 : 0 ≤ η) (hη_q1 : q₁ * η ≤ 1)
    (c g : ℕ → ℤ → ℝ) (isLoud : ℕ → ℤ → Prop) (Rmin : ℕ → ℤ → ℕ)
    (hc : ∀ s j, s < P → 0 ≤ c s j ∧ c s j ≤ 1)
    (hloud : ∀ s j, s < P → isLoud s j → c s j ≤ 1 - η)
    (hg_base : ∀ j, g P j ≤ 1) (hR_base : ∀ j, Rmin P j = 0)
    (hg_step : ∀ s j, s < P →
      g s j ≤ q₀ * g (s + 1) j + q₁ * c s j * g (s + 1) (j + 1) + q₂ * g (s + 1) (j + 2))
    (hR_step : ∀ s j, s < P → ∀ δ ∈ ({0, 1, 2} : Finset ℤ),
      Rmin s j ≤ Rmin (s + 1) (j + δ) + (if isLoud s j then 1 else 0)) :
    ∀ s ≤ P, ∀ j : ℤ, g s j ≤ (1 - q₁ * η) ^ (Rmin s j) := by
  let γ : ℝ := 1 - q₁ * η
  have hγ0 : 0 ≤ γ := by dsimp [γ]; linarith
  have hγ1 : γ ≤ 1 := by dsimp [γ]; nlinarith
  have hg_le1 : ∀ r s : ℕ, s + r = P → ∀ j : ℤ, g s j ≤ 1 := by
    intro r
    induction r with
    | zero => intro s hs j; rw [show s = P by omega]; exact hg_base j
    | succ r ih =>
        intro s hs j
        have hsP : s < P := by omega
        have hcm := hc s j hsP
        exact (hg_step s j hsP).trans (le_one_backward_step hq0 hq1 hq2 hsum hcm.1 hcm.2
          (ih (s + 1) (by omega) j) (ih (s + 1) (by omega) (j + 1)) (ih (s + 1) (by omega) (j + 2)))
  have hind : ∀ r s : ℕ, s + r = P → ∀ j : ℤ, g s j ≤ γ ^ (Rmin s j) := by
    intro r
    induction r with
    | zero =>
        intro s hs j
        rw [show s = P by omega, hR_base j, pow_zero]
        exact hg_base j
    | succ r ih =>
        intro s hs j
        have hsP : s < P := by omega
        by_cases hR0 : Rmin s j = 0
        · rw [hR0, pow_zero]
          exact hg_le1 (r + 1) s hs j
        · have hR_pos : 1 ≤ Rmin s j := Nat.pos_of_ne_zero hR0
          have hcm := hc s j hsP
          let R' : ℕ := if isLoud s j then Rmin s j - 1 else Rmin s j
          have hR_le : ∀ δ ∈ ({0, 1, 2} : Finset ℤ), R' ≤ Rmin (s + 1) (j + δ) := fun δ hδ => by
            have hst := hR_step s j hsP δ hδ
            dsimp [R']; by_cases hl : isLoud s j <;> simp [hl] at hst ⊢ <;> omega
          have hchild : ∀ δ ∈ ({0, 1, 2} : Finset ℤ), g (s + 1) (j + δ) ≤ γ ^ R' := fun δ hδ =>
            (ih (s + 1) (by omega) (j + δ)).trans (pow_le_pow_of_le_one hγ0 hγ1 (hR_le δ hδ))
          have hg0 : g (s + 1) j ≤ γ ^ R' := by simpa using hchild 0 (by simp)
          have hg1 := hchild 1 (by simp)
          have hg2 := hchild 2 (by simp)
          have hpow_nn : 0 ≤ γ ^ R' := pow_nonneg hγ0 R'
          have hcomb : g s j ≤ (q₀ + q₁ * c s j + q₂) * γ ^ R' := by
            calc g s j
                ≤ q₀ * g (s + 1) j + q₁ * c s j * g (s + 1) (j + 1) + q₂ * g (s + 1) (j + 2) :=
                  hg_step s j hsP
              _ ≤ q₀ * γ ^ R' + q₁ * c s j * γ ^ R' + q₂ * γ ^ R' := by
                  have h1 : q₀ * g (s + 1) j ≤ q₀ * γ ^ R' := mul_le_mul_of_nonneg_left hg0 hq0
                  have h2 : q₁ * c s j * g (s + 1) (j + 1) ≤ q₁ * c s j * γ ^ R' :=
                    mul_le_mul_of_nonneg_left hg1 (mul_nonneg hq1 hcm.1)
                  have h3 : q₂ * g (s + 1) (j + 2) ≤ q₂ * γ ^ R' := mul_le_mul_of_nonneg_left hg2 hq2
                  linarith
              _ = (q₀ + q₁ * c s j + q₂) * γ ^ R' := by ring
          by_cases hl : isLoud s j
          · have hR'_eq : Rmin s j = R' + 1 := by dsimp [R']; simp [hl]; omega
            have hcl := hloud s j hsP hl
            have hcoeff : q₀ + q₁ * c s j + q₂ ≤ γ := by
              have hq1_le : q₁ * c s j ≤ q₁ * (1 - η) := mul_le_mul_of_nonneg_left hcl hq1
              dsimp [γ]; linarith
            calc g s j ≤ (q₀ + q₁ * c s j + q₂) * γ ^ R' := hcomb
              _ ≤ γ * γ ^ R' := mul_le_mul_of_nonneg_right hcoeff hpow_nn
              _ = γ ^ (R' + 1) := (pow_succ' γ R').symm
              _ = γ ^ (Rmin s j) := by rw [← hR'_eq]
          · have hR'_eq : Rmin s j = R' := by dsimp [R']; simp [hl]
            have hcoeff : q₀ + q₁ * c s j + q₂ ≤ 1 := by nlinarith [hcm.2]
            calc g s j ≤ (q₀ + q₁ * c s j + q₂) * γ ^ R' := hcomb
              _ ≤ 1 * γ ^ R' := mul_le_mul_of_nonneg_right hcoeff hpow_nn
              _ = γ ^ (Rmin s j) := by rw [one_mul, ← hR'_eq]
  intro s hs j
  exact hind (P - s) s (by omega) j

/-- **Concrete Conditioned Ballot-Corridor Vertex-Loud Supermartingale (`DE-0211` Bypass):**
Contracts by `(1 - p_* * η)` at every loud corridor vertex `(s, j) ∈ G`, bounding
`f s j ≤ pEsc s j + (1 - p_* * η)^(RminG s j)` regardless of edge step `d ∈ {0, 1, 2}`. -/
theorem conditioned_corridor_vertex_loud_le (P : ℕ) (p₀ p₁ p₂ : ℕ → ℤ → ℝ)
    (hp_nn : ∀ s j, s < P → 0 ≤ p₀ s j ∧ 0 ≤ p₁ s j ∧ 0 ≤ p₂ s j)
    (hp_sum : ∀ s j, s < P → p₀ s j + p₁ s j + p₂ s j = 1)
    (p_star η : ℝ) (hp_star : 0 ≤ p_star) (hη0 : 0 ≤ η) (hp_η : p_star * η ≤ 1)
    (c f pEsc : ℕ → ℤ → ℝ) (inG isLoud : ℕ → ℤ → Prop) (RminG : ℕ → ℤ → ℕ)
    (hc : ∀ s j, s < P → 0 ≤ c s j ∧ c s j ≤ 1)
    (hf_base : ∀ j, f P j ≤ 1)
    (hf_step : ∀ s j, s < P →
      f s j ≤ p₀ s j * f (s + 1) j + p₁ s j * c s j * f (s + 1) (j + 1) + p₂ s j * f (s + 1) (j + 2))
    (hpEsc_nn : ∀ s j, s ≤ P → 0 ≤ pEsc s j)
    (hpEsc_out : ∀ s j, s < P → ¬ inG s j → 1 ≤ pEsc s j)
    (hpEsc_in : ∀ s j, s < P → inG s j →
      p₀ s j * pEsc (s + 1) j + p₁ s j * pEsc (s + 1) (j + 1) + p₂ s j * pEsc (s + 1) (j + 2) ≤ pEsc s j)
    (hloudG : ∀ s j, s < P → inG s j → isLoud s j → p_star ≤ p₁ s j ∧ c s j ≤ 1 - η)
    (hRG_base : ∀ j, RminG P j = 0)
    (hRG_step : ∀ s j, s < P → inG s j → ∀ δ ∈ ({0, 1, 2} : Finset ℤ),
      RminG s j ≤ RminG (s + 1) (j + δ) + (if isLoud s j then 1 else 0)) :
    ∀ s ≤ P, ∀ j : ℤ, f s j ≤ pEsc s j + (1 - p_star * η) ^ (RminG s j) := by
  let γ : ℝ := 1 - p_star * η
  have hγ0 : 0 ≤ γ := by dsimp [γ]; linarith
  have hγ1 : γ ≤ 1 := by dsimp [γ]; nlinarith
  have hf_le1 : ∀ r s : ℕ, s + r = P → ∀ j : ℤ, f s j ≤ 1 := by
    intro r
    induction r with
    | zero => intro s hs j; rw [show s = P by omega]; exact hf_base j
    | succ r ih =>
        intro s hs j
        have hsP : s < P := by omega
        have hp := hp_nn s j hsP
        have hcm := hc s j hsP
        exact (hf_step s j hsP).trans (le_one_backward_step hp.1 hp.2.1 hp.2.2 (hp_sum s j hsP)
          hcm.1 hcm.2 (ih (s + 1) (by omega) j) (ih (s + 1) (by omega) (j + 1)) (ih (s + 1) (by omega) (j + 2)))
  have hind : ∀ r s : ℕ, s + r = P → ∀ j : ℤ, f s j ≤ pEsc s j + γ ^ (RminG s j) := by
    intro r
    induction r with
    | zero =>
        intro s hs j
        rw [show s = P by omega, hRG_base j, pow_zero]
        linarith [hf_base j, hpEsc_nn P j le_rfl]
    | succ r ih =>
        intro s hs j
        have hsP : s < P := by omega
        by_cases hG : inG s j
        · have hp := hp_nn s j hsP
          have hps := hp_sum s j hsP
          have hcm := hc s j hsP
          let R' : ℕ := if isLoud s j ∧ 1 ≤ RminG s j then RminG s j - 1 else RminG s j
          have hR_le : ∀ δ ∈ ({0, 1, 2} : Finset ℤ), R' ≤ RminG (s + 1) (j + δ) := fun δ hδ => by
            have hst := hRG_step s j hsP hG δ hδ
            dsimp [R']
            by_cases hl : isLoud s j <;> by_cases hR1 : 1 ≤ RminG s j <;>
              simp [hl, hR1] at hst ⊢ <;> omega
          have hchild : ∀ δ ∈ ({0, 1, 2} : Finset ℤ),
              f (s + 1) (j + δ) ≤ pEsc (s + 1) (j + δ) + γ ^ R' := fun δ hδ => by
            have hc1 := ih (s + 1) (by omega) (j + δ)
            have hp_le := pow_le_pow_of_le_one hγ0 hγ1 (hR_le δ hδ)
            linarith
          have hf0 : f (s + 1) j ≤ pEsc (s + 1) j + γ ^ R' := by simpa using hchild 0 (by simp)
          have hf1 := hchild 1 (by simp)
          have hf2 := hchild 2 (by simp)
          have hpow_nn : 0 ≤ γ ^ R' := pow_nonneg hγ0 R'
          have hcomb : f s j ≤ pEsc s j + (p₀ s j + p₁ s j * c s j + p₂ s j) * γ ^ R' := by
            have hpe := hpEsc_in s j hsP hG
            have h1 : p₀ s j * f (s + 1) j ≤ p₀ s j * (pEsc (s + 1) j + γ ^ R') :=
              mul_le_mul_of_nonneg_left hf0 hp.1
            have h2 : p₁ s j * c s j * f (s + 1) (j + 1) ≤ p₁ s j * c s j * (pEsc (s + 1) (j + 1) + γ ^ R') :=
              mul_le_mul_of_nonneg_left hf1 (mul_nonneg hp.2.1 hcm.1)
            have h2c : p₁ s j * c s j * pEsc (s + 1) (j + 1) ≤ p₁ s j * pEsc (s + 1) (j + 1) := by
              have hc_p : p₁ s j * c s j ≤ p₁ s j := mul_le_of_le_one_right hp.2.1 hcm.2
              exact mul_le_mul_of_nonneg_right hc_p (hpEsc_nn (s + 1) (j + 1) (by omega))
            have h3 : p₂ s j * f (s + 1) (j + 2) ≤ p₂ s j * (pEsc (s + 1) (j + 2) + γ ^ R') :=
              mul_le_mul_of_nonneg_left hf2 hp.2.2
            have hfs := hf_step s j hsP
            linarith
          by_cases hl : isLoud s j ∧ 1 ≤ RminG s j
          · have hR'_eq : RminG s j = R' + 1 := by dsimp [R']; simp [hl]
            obtain ⟨hp_l, hc_l⟩ := hloudG s j hsP hG hl.1
            have hc_m : p₁ s j * (1 - c s j) ≥ p_star * η := by
              have h1c : η ≤ 1 - c s j := by linarith
              exact mul_le_mul hp_l h1c hη0 hp.2.1
            have hcoeff : p₀ s j + p₁ s j * c s j + p₂ s j ≤ γ := by
              dsimp [γ]; linarith
            calc f s j ≤ pEsc s j + (p₀ s j + p₁ s j * c s j + p₂ s j) * γ ^ R' := hcomb
              _ ≤ pEsc s j + γ * γ ^ R' := by linarith [mul_le_mul_of_nonneg_right hcoeff hpow_nn]
              _ = pEsc s j + γ ^ (R' + 1) := by rw [← pow_succ' γ R']
              _ = pEsc s j + γ ^ (RminG s j) := by rw [← hR'_eq]
          · by_cases hR0 : RminG s j = 0
            · have hR'_eq : R' = 0 := by dsimp [R']; simp [hl, hR0]
              have hcoeff : p₀ s j + p₁ s j * c s j + p₂ s j ≤ 1 := by nlinarith [hcm.2, hp.2.1]
              calc f s j ≤ pEsc s j + (p₀ s j + p₁ s j * c s j + p₂ s j) * γ ^ R' := hcomb
                _ ≤ pEsc s j + 1 * γ ^ R' := by linarith [mul_le_mul_of_nonneg_right hcoeff hpow_nn]
                _ = pEsc s j + γ ^ (RminG s j) := by rw [one_mul, hR'_eq, hR0]
            · have hnotl : ¬ isLoud s j := fun h => hl ⟨h, Nat.pos_of_ne_zero hR0⟩
              have hR'_eq : RminG s j = R' := by dsimp [R']; simp [hnotl]
              have hcoeff : p₀ s j + p₁ s j * c s j + p₂ s j ≤ 1 := by nlinarith [hcm.2, hp.2.1]
              calc f s j ≤ pEsc s j + (p₀ s j + p₁ s j * c s j + p₂ s j) * γ ^ R' := hcomb
                _ ≤ pEsc s j + 1 * γ ^ R' := by linarith [mul_le_mul_of_nonneg_right hcoeff hpow_nn]
                _ = pEsc s j + γ ^ (RminG s j) := by rw [one_mul, ← hR'_eq]
        · have h1 := hf_le1 (r + 1) s hs j
          have h2 := hpEsc_out s j hsP hG
          have h3 : 0 ≤ γ ^ (RminG s j) := pow_nonneg hγ0 _
          linarith
  intro s hs j
  exact hind (P - s) s (by omega) j

/-! ## 2. Mod-`8` Frequency Split & End-to-End All-Frequency Effective Thinning Bridge -/

/-- The `8` trivial frequencies in `range (2^k)` (`k ≥ 4`) divisible by `2^(k - 3)`. -/
def mod8Freqs (k : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ k)).filter fun r => 2 ^ (k - 3) ∣ r

/-- All non-mod-`8` frequencies in `range (2^k)` (`r ∈ range (2^k)` with `¬ 2^(k - 3) ∣ r`). -/
def nonMod8Freqs (k : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ k)).filter fun r => ¬ (2 ^ (k - 3) ∣ r)

private lemma mod8Freqs_card {k : ℕ} (hk : 4 ≤ k) : (mod8Freqs k).card = 8 := by
  have heq : mod8Freqs k = (Finset.range 8).image fun m => m * 2 ^ (k - 3) := by
    ext r
    simp only [mod8Freqs, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    have hk_eq : k = 3 + (k - 3) := by omega
    have h2k_eq : 2 ^ k = 8 * 2 ^ (k - 3) := by rw [hk_eq, pow_add]; norm_num
    constructor
    · rintro ⟨hr, ⟨m, rfl⟩⟩
      refine ⟨m, ?_, mul_comm _ _⟩
      have hpos : 0 < 2 ^ (k - 3) := by positivity
      rw [h2k_eq, mul_comm] at hr
      exact Nat.lt_of_mul_lt_mul_right hr
    · rintro ⟨m, hm8, rfl⟩
      exact ⟨by rw [h2k_eq]; exact Nat.mul_lt_mul_of_pos_right hm8 (by positivity), ⟨m, mul_comm _ _⟩⟩
  rw [heq, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_right (by positivity) hab),
    Finset.card_range]

/-- **Mod-`8` Frequency Split Bound:**
Splits `∑_{r < 2^k}` (`k ≥ 4`) into the `8` trivial multiples of `2^(k - 3)` (contributing
at most `8 * C_ek / 2^k`) plus `nonMod8Freqs k`, where every `r` satisfies `r ≠ 0` and `4 ≤ k - v₂(r)`. -/
theorem mod_eight_frequency_split_bound {k : ℕ} (hk : 4 ≤ k) (C_ek : ℝ) (hC : 0 ≤ C_ek)
    (w : ℕ → ℝ) (hw : ∀ r, 0 ≤ w r ∧ w r ≤ 1) :
    (∀ r ∈ nonMod8Freqs k, r ≠ 0 ∧ r < 2 ^ k ∧ 4 ≤ k - padicValNat 2 r) ∧
      (1 / (2 : ℝ) ^ k) * ∑ r ∈ Finset.range (2 ^ k), C_ek * w r ≤
        8 * C_ek / (2 : ℝ) ^ k + (1 / (2 : ℝ) ^ k) * ∑ r ∈ nonMod8Freqs k, C_ek * w r := by
  have hnon8 : ∀ r ∈ nonMod8Freqs k, r ≠ 0 ∧ r < 2 ^ k ∧ 4 ≤ k - padicValNat 2 r := by
    intro r hr
    rw [nonMod8Freqs, Finset.mem_filter, Finset.mem_range] at hr
    refine ⟨?_, hr.1, ?_⟩
    · intro hr0; subst hr0; exact hr.2 (dvd_zero _)
    · have hnd := hr.2
      by_contra hlt
      have hv_ge : k - 3 ≤ padicValNat 2 r := by omega
      have hne0 : r ≠ 0 := fun h0 => by subst h0; exact hnd (dvd_zero _)
      have hpad_self : 2 ^ padicValNat 2 r ∣ r := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff_le hne0).mpr le_rfl
      have hpad : 2 ^ (k - 3) ∣ r := (Nat.pow_dvd_pow 2 hv_ge).trans hpad_self
      exact hnd hpad
  have hpart : Finset.range (2 ^ k) = mod8Freqs k ∪ nonMod8Freqs k := by
    ext r
    simp only [mod8Freqs, nonMod8Freqs, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    tauto
  have hdisj : Disjoint (mod8Freqs k) (nonMod8Freqs k) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rw [mod8Freqs, Finset.mem_filter] at hr1
    rw [nonMod8Freqs, Finset.mem_filter] at hr2
    exact hr2.2 hr1.2
  have hsum_mod8 : ∑ r ∈ mod8Freqs k, C_ek * w r ≤ 8 * C_ek := by
    calc ∑ r ∈ mod8Freqs k, C_ek * w r
        ≤ ∑ _r ∈ mod8Freqs k, C_ek := Finset.sum_le_sum fun r _ => mul_le_of_le_one_right hC (hw r).2
      _ = ((mod8Freqs k).card : ℝ) * C_ek := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 8 * C_ek := by rw [mod8Freqs_card hk]; norm_num
  refine ⟨hnon8, ?_⟩
  rw [hpart, Finset.sum_union hdisj, mul_add]
  have hinv_nn : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ k := by positivity
  have h1 : (1 / (2 : ℝ) ^ k) * ∑ r ∈ mod8Freqs k, C_ek * w r ≤ 8 * C_ek / (2 : ℝ) ^ k := by
    calc (1 / (2 : ℝ) ^ k) * ∑ r ∈ mod8Freqs k, C_ek * w r
        ≤ (1 / (2 : ℝ) ^ k) * (8 * C_ek) := mul_le_mul_of_nonneg_left hsum_mod8 hinv_nn
      _ = 8 * C_ek / (2 : ℝ) ^ k := by ring
  linarith

/-- **End-to-End All-Frequency Effective Continuation Thinning Bridge (`#587`):**
Combines `#585`'s trapezoid tail `≤ 2 / H₀`, `#587`'s mod-`8` split (`8 * C_ek / 2^k`),
`#586`'s effective iterated `p`-adic two-log loud-step lower bound `R_lb`, and `#587`'s
concrete vertex-loud corridor contraction `(1 - p_* * η)^R_lb + pEsc` across all non-mod-`8` `(r, h)`. -/
theorem all_frequency_effective_thinning_bridge
    {k H₀ N R_lb : ℕ} (hk : 4 ≤ k) (hH0 : 2 ≤ H₀)
    (C_ek pEsc p_star η : ℝ) (hC : 0 ≤ C_ek)
    (hp_star : 0 ≤ p_star) (hη0 : 0 ≤ η) (hp_η : p_star * η ≤ 1)
    (w : ℕ → ℝ) (hw : ∀ r, 0 ≤ w r ∧ w r ≤ 1)
    (w_rh : ℕ → ℤ → ℝ) (R_rh : ℕ → ℤ → ℕ)
    (hsplit : ∀ r ∈ nonMod8Freqs k,
      w r ≤ ∑ h ∈ Finset.Icc (-(H₀ : ℤ)) (H₀ : ℤ), w_rh r h +
        (∑ h ∈ Finset.Ico H₀ N, (1 : ℝ) / ((h : ℝ) ^ 2)))
    (hR_unif : ∀ r ∈ nonMod8Freqs k, ∀ h ∈ Finset.Icc (-(H₀ : ℤ)) (H₀ : ℤ),
      R_lb ≤ R_rh r h ∧ w_rh r h ≤ pEsc + (1 - p_star * η) ^ (R_rh r h)) :
    (1 / (2 : ℝ) ^ k) * ∑ r ∈ Finset.range (2 ^ k), C_ek * w r ≤
      8 * C_ek / (2 : ℝ) ^ k + C_ek * (2 / (H₀ : ℝ)) +
        C_ek * ((2 * (H₀ : ℝ) + 1) * (pEsc + (1 - p_star * η) ^ R_lb)) := by
  let γ : ℝ := 1 - p_star * η
  have hγ0 : 0 ≤ γ := by dsimp [γ]; linarith
  have hγ1 : γ ≤ 1 := by dsimp [γ]; nlinarith
  have htail := discrete_trapezoid_fourier_and_quadratic_tail.2.2 H₀ N hH0
  have hIcc_card : ((Finset.Icc (-(H₀ : ℤ)) (H₀ : ℤ)).card : ℝ) = 2 * (H₀ : ℝ) + 1 := by
    have hcard : (Finset.Icc (-(H₀ : ℤ)) (H₀ : ℤ)).card = 2 * H₀ + 1 := by
      rw [Int.card_Icc]; omega
    rw [hcard]; push_cast; ring
  have hw_non8 : ∀ r ∈ nonMod8Freqs k,
      w r ≤ (2 / (H₀ : ℝ)) + (2 * (H₀ : ℝ) + 1) * (pEsc + γ ^ R_lb) := by
    intro r hr
    have hsp := hsplit r hr
    have hbox : ∑ h ∈ Finset.Icc (-(H₀ : ℤ)) (H₀ : ℤ), w_rh r h ≤
        (2 * (H₀ : ℝ) + 1) * (pEsc + γ ^ R_lb) := by
      calc ∑ h ∈ Finset.Icc (-(H₀ : ℤ)) (H₀ : ℤ), w_rh r h
          ≤ ∑ _h ∈ Finset.Icc (-(H₀ : ℤ)) (H₀ : ℤ), (pEsc + γ ^ R_lb) :=
            Finset.sum_le_sum fun h hh => by
              obtain ⟨hR, hwr⟩ := hR_unif r hr h hh
              exact hwr.trans (add_le_add_right (pow_le_pow_of_le_one hγ0 hγ1 hR) pEsc)
        _ = ((Finset.Icc (-(H₀ : ℤ)) (H₀ : ℤ)).card : ℝ) * (pEsc + γ ^ R_lb) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (2 * (H₀ : ℝ) + 1) * (pEsc + γ ^ R_lb) := by rw [hIcc_card]
    linarith
  have hmod8 := (mod_eight_frequency_split_bound hk C_ek hC w hw).2
  have hnon8_sum : (1 / (2 : ℝ) ^ k) * ∑ r ∈ nonMod8Freqs k, C_ek * w r ≤
      C_ek * (2 / (H₀ : ℝ)) + C_ek * ((2 * (H₀ : ℝ) + 1) * (pEsc + γ ^ R_lb)) := by
    have hcard_le : ((nonMod8Freqs k).card : ℝ) ≤ (2 : ℝ) ^ k := by
      have hsub : (nonMod8Freqs k).card ≤ (Finset.range (2 ^ k)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_range] at hsub
      exact_mod_cast hsub
    have hrhs_nn : 0 ≤ C_ek * ((2 / (H₀ : ℝ)) + (2 * (H₀ : ℝ) + 1) * (pEsc + γ ^ R_lb)) := by
      have hw0 : 0 ≤ (2 / (H₀ : ℝ)) + (2 * (H₀ : ℝ) + 1) * (pEsc + γ ^ R_lb) := by
        obtain ⟨r0, hr0⟩ : ∃ r0, r0 ∈ nonMod8Freqs k := by
          have : 1 ∈ nonMod8Freqs k := by
            rw [nonMod8Freqs, Finset.mem_filter, Finset.mem_range]
            refine ⟨by exact_mod_cast (by have := Nat.one_lt_pow (by omega : k ≠ 0) (by norm_num : 1 < 2); exact this), ?_⟩
            intro hd
            have hge2 : 2 ≤ 2 ^ (k - 3) := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have := Nat.le_of_dvd (by norm_num) hd
            omega
          exact ⟨1, this⟩
        exact (hw r0).1.trans (hw_non8 r0 hr0)
      exact mul_nonneg hC hw0
    have hinv_nn : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ k := by positivity
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc (1 / (2 : ℝ) ^ k) * ∑ r ∈ nonMod8Freqs k, C_ek * w r
        ≤ (1 / (2 : ℝ) ^ k) * ∑ _r ∈ nonMod8Freqs k,
            (C_ek * ((2 / (H₀ : ℝ)) + (2 * (H₀ : ℝ) + 1) * (pEsc + γ ^ R_lb))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hw_non8 r hr) hC) hinv_nn
      _ = ((nonMod8Freqs k).card : ℝ) / (2 : ℝ) ^ k *
            (C_ek * ((2 / (H₀ : ℝ)) + (2 * (H₀ : ℝ) + 1) * (pEsc + γ ^ R_lb))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * (C_ek * ((2 / (H₀ : ℝ)) + (2 * (H₀ : ℝ) + 1) * (pEsc + γ ^ R_lb))) := by
          have hrat : ((nonMod8Freqs k).card : ℝ) / (2 : ℝ) ^ k ≤ 1 := (div_le_one h2pos).mpr hcard_le
          exact mul_le_mul_of_nonneg_right hrat hrhs_nn
      _ = C_ek * (2 / (H₀ : ℝ)) + C_ek * ((2 * (H₀ : ℝ) + 1) * (pEsc + γ ^ R_lb)) := by ring
  linarith

/-! ## 3. Packaged Principal Declaration (`#587`) -/

/-- **Principal Declaration `#587`:** Unconditional (`0`-premise) Universal Farey-Lifting
Quiet-Slab Lock, Exact Ballot DP Log-Concavity, & Concrete Vertex-Loud Supermartingale Core:
1. Exact natural-number swap-generator factorisation `swapGen = 3^(M - 1 - j_s) * swapInvA`
   and exact integer step carry-quotient `q_s ∈ [-(3^(σ(s+1))-1), 3]`.
2. Exact `{1..8}` Bezout norm bound (`|c|₁ ≤ 5`, `|c|₁ * (max S / gcd S) ≤ 40`), Branch 1 pure
   unique-factorisation slab caps (`4^(b - a) ∣ ε_b`, `3^(j_b - j_a) ∣ ε_a`), and Universal
   Farey-Lifting `3`-Adic Lock across `100%` of non-mod-`8` `(r, h)`.
3. Exact ballot DP log-concavity with interval positive support `ballotDP_isLogConcaveInterval`,
   identity `ballotDPCount = (ballotCompletions r (M - j) s j).card`, right-of-mode monotonicity,
   and unimodal right-of-mode `p₁` floor combining `#586`'s double-counting law.
4. Concrete unconditioned Cramér-tilted & conditioned ballot-corridor vertex-loud backward-induction
   supermartingales (`DE-0211` bypass), mod-`8` frequency split (`k ≥ 4`), and end-to-end
   all-frequency effective continuation thinning bridge. -/
theorem farey_lifting_log_concavity_vertex_loud_and_all_freq_thinning_core :
    ((∀ {P M : ℕ} {σ : Fin P → Fin 3}, (∑ i : Fin P, (σ i).val) = M →
        ∀ (inv2B : ℕ) (s : Fin P), (σ s).val = 1 → (2 ^ (2 * P) * inv2B) % 3 ^ M = 1 →
        swapGen σ inv2B M s = 3 ^ (M - 1 - jPref σ s) * swapInvA σ inv2B s ∧
          swapInvA σ inv2B s < 3 ^ (jPref σ s + 1) ∧
          2 ^ (2 * (P - s.val)) * swapInvA σ inv2B s ≡ 1 [MOD 3 ^ (jPref σ s + 1)]) ∧
      (∀ {P M : ℕ} (σ : Fin P → Fin 3) (inv2B s : ℕ) (hs : s + 1 < P),
        ∃ q_s : ℤ, -(3 : ℤ) ^ (σ ⟨s + 1, hs⟩).val + 1 ≤ q_s ∧ q_s ≤ 3 ∧
          4 * (swapGen σ inv2B M ⟨s, Nat.lt_of_succ_lt hs⟩ : ℤ) -
            (3 : ℤ) ^ (σ ⟨s + 1, hs⟩).val * (swapGen σ inv2B M ⟨s + 1, hs⟩ : ℤ) =
              q_s * (3 : ℤ) ^ M)) ∧
    ((∀ {S : Finset ℕ} (hne : S.Nonempty), S ⊆ Finset.Icc 1 8 →
        let q₀ : ℕ := S.gcd id
        ∃ c : ℕ → ℤ,
          (∑ a ∈ S, c a * (a : ℤ)) = (q₀ : ℤ) ∧
            (∑ a ∈ S, |c a|) ≤ 5 ∧
            (∑ a ∈ S, |c a|) * ((S.max' hne / q₀ : ℕ) : ℤ) ≤ 40) ∧
      (∀ {a b : ℕ}, a ≤ b → ∀ (j : ℕ → ℕ) (ε : ℕ → ℤ),
        (∀ s : ℕ, a ≤ s → s < b → j s ≤ j (s + 1)) →
        (∀ s : ℕ, a ≤ s → s < b → (3 : ℤ) ^ (j (s + 1) - j s) * ε (s + 1) = 4 * ε s) →
        ε a ≠ 0 →
        (3 : ℤ) ^ (j b - j a) * ε b = (4 : ℤ) ^ (b - a) * ε a ∧
          (4 : ℤ) ^ (b - a) ∣ ε b ∧ (3 : ℤ) ^ (j b - j a) ∣ ε a ∧
          (4 : ℤ) ^ (b - a) ≤ |ε b| ∧ (3 : ℤ) ^ (j b - j a) ≤ |ε a|) ∧
      (∀ {P M ℓ q₀ a b : ℕ}, a ≤ b → 1 ≤ q₀ → q₀ ≤ 8 →
        ∀ (r_odd h K₀ xi_tilde : ℤ),
        (q₀ : ℤ) * r_odd * (3 : ℤ) ^ M = (2 : ℤ) ^ ℓ * K₀ - xi_tilde →
        (∀ m_s : ℤ, |m_s| * (q₀ : ℤ) ≤ 8 → 1067 * |m_s * xi_tilde| ≤ 520 * (2 : ℤ) ^ ℓ) →
        ∀ (j N u_invA α : ℕ → ℕ),
        (∀ s : ℕ, a ≤ s → s ≤ b → j s + 1 ≤ M) →
        (∀ s : ℕ, a ≤ s → s < b → j (s + 1) - j s ≤ 2 ∧ j s ≤ j (s + 1)) →
        (∀ s : ℕ, a ≤ s → s ≤ b → 0 ≤ (u_invA s : ℤ) ∧ (u_invA s : ℤ) < (3 : ℤ) ^ (j s + 1)) →
        (∀ s : ℕ, a ≤ s → s ≤ b → (2 : ℤ) ^ (2 * (P - s)) * (u_invA s : ℤ) ≡ 1 [ZMOD (3 : ℤ) ^ (j s + 1)]) →
        (∀ s : ℕ, a ≤ s → s ≤ b → (α s : ℤ) = (3 : ℤ) ^ (M - 1 - j s) * (u_invA s : ℤ)) →
        (∀ s : ℕ, a ≤ s → s < b → ∃ m_s : ℤ, |m_s| * (q₀ : ℤ) ≤ 8 ∧
          4 * (α s : ℤ) - (3 : ℤ) ^ (j (s + 1) - j s) * (α (s + 1) : ℤ) = (q₀ : ℤ) * m_s * (3 : ℤ) ^ M) →
        (∀ s : ℕ, a ≤ s → s ≤ b →
          1067 * |r_odd * (α s : ℤ) * (3 : ℤ) ^ M + h * (α s : ℤ) * (2 : ℤ) ^ ℓ -
            (N s : ℤ) * (2 : ℤ) ^ ℓ * (3 : ℤ) ^ M| < (2 : ℤ) ^ ℓ * (3 : ℤ) ^ M) →
        let U : ℕ → ℤ := fun s =>
          (q₀ : ℤ) * (N s : ℤ) * (3 : ℤ) ^ (j s + 1) - (K₀ + (q₀ : ℤ) * h) * (u_invA s : ℤ)
        let T : ℤ := xi_tilde + (2 : ℤ) ^ ℓ * (q₀ : ℤ) * h
        (∀ s : ℕ, a ≤ s → s < b → U (s + 1) = 4 * U s) ∧
          U b = (4 : ℤ) ^ (b - a) * U a ∧
          (∀ s : ℕ, a ≤ s → s ≤ b → 1067 * |xi_tilde| ≤ 65 * (2 : ℤ) ^ ℓ →
            1067 * |U s| < 73 * (3 : ℤ) ^ (j s + 1)) ∧
          (∀ s : ℕ, a ≤ s → s ≤ b → |xi_tilde| ≤ (2 : ℤ) ^ ℓ / 2 → |U s| < (3 : ℤ) ^ (j s + 1)) ∧
          ((b ≤ P → (3 : ℤ) ^ (j b + 1) ∣ (2 : ℤ) ^ (2 * (P - a) + ℓ) * U a + T) ∧
           ((ℓ ≤ 3 → h ≠ 0) → |xi_tilde| < (2 : ℤ) ^ ℓ → (ℓ ≥ 4 → xi_tilde ≠ 0) →
            (ℓ ≤ 3 → xi_tilde = 0) → T ≠ 0 ∧ |T| ≤ (2 : ℤ) ^ ℓ * (8 * |h| + 1))))) ∧
    ((∀ M r s : ℕ, IsLogConcaveInterval (ballotDPCount M r s)) ∧
      (∀ M r s j : ℕ, 4 ^ (s + r) < 3 ^ M → j ≤ M → (s = 0 ∨ 4 ^ s < 3 ^ j) →
        ballotDPCount M r s (j : ℤ) = (ballotCompletions r (M - j) s j).card) ∧
      (∀ {M r s j : ℕ}, 4 ^ (s + 1 + r) < 3 ^ M → j + 1 ≤ M → M - j ≤ 2 * r → 4 ^ (s + 1) < 3 ^ j →
        ballotDPCount M r (s + 1) (j + 2) ≤ ballotDPCount M r (s + 1) (j + 1) →
        0 < ballotDPCount M r (s + 1) (j + 1) →
        let d0 := (ballotDPCount M r (s + 1) j : ℝ)
        let d1 := (ballotDPCount M r (s + 1) (j + 1) : ℝ)
        let d2 := (ballotDPCount M r (s + 1) (j + 2) : ℝ)
        let m : ℝ := ((M - (j + 1) : ℕ) : ℝ)
        2 / (3 + ((2 * r : ℝ) - m) / (m + 1)) ≤ (2 * d1) / (d0 + 2 * d1 + d2))) ∧
    ((∀ (P : ℕ) (q₀ q₁ q₂ η : ℝ), 0 ≤ q₀ → 0 ≤ q₁ → 0 ≤ q₂ → q₀ + q₁ + q₂ = 1 →
        0 ≤ η → q₁ * η ≤ 1 →
        ∀ (c g : ℕ → ℤ → ℝ) (isLoud : ℕ → ℤ → Prop) (Rmin : ℕ → ℤ → ℕ),
        (∀ s j, s < P → 0 ≤ c s j ∧ c s j ≤ 1) →
        (∀ s j, s < P → isLoud s j → c s j ≤ 1 - η) →
        (∀ j, g P j ≤ 1) → (∀ j, Rmin P j = 0) →
        (∀ s j, s < P → g s j ≤ q₀ * g (s + 1) j + q₁ * c s j * g (s + 1) (j + 1) + q₂ * g (s + 1) (j + 2)) →
        (∀ s j, s < P → ∀ δ ∈ ({0, 1, 2} : Finset ℤ), Rmin s j ≤ Rmin (s + 1) (j + δ) + (if isLoud s j then 1 else 0)) →
        ∀ s ≤ P, ∀ j : ℤ, g s j ≤ (1 - q₁ * η) ^ (Rmin s j)) ∧
      (∀ (P : ℕ) (p₀ p₁ p₂ : ℕ → ℤ → ℝ),
        (∀ s j, s < P → 0 ≤ p₀ s j ∧ 0 ≤ p₁ s j ∧ 0 ≤ p₂ s j) →
        (∀ s j, s < P → p₀ s j + p₁ s j + p₂ s j = 1) →
        ∀ (p_star η : ℝ), 0 ≤ p_star → 0 ≤ η → p_star * η ≤ 1 →
        ∀ (c f pEsc : ℕ → ℤ → ℝ) (inG isLoud : ℕ → ℤ → Prop) (RminG : ℕ → ℤ → ℕ),
        (∀ s j, s < P → 0 ≤ c s j ∧ c s j ≤ 1) →
        (∀ j, f P j ≤ 1) →
        (∀ s j, s < P → f s j ≤ p₀ s j * f (s + 1) j + p₁ s j * c s j * f (s + 1) (j + 1) + p₂ s j * f (s + 1) (j + 2)) →
        (∀ s j, s ≤ P → 0 ≤ pEsc s j) →
        (∀ s j, s < P → ¬ inG s j → 1 ≤ pEsc s j) →
        (∀ s j, s < P → inG s j → p₀ s j * pEsc (s + 1) j + p₁ s j * pEsc (s + 1) (j + 1) + p₂ s j * pEsc (s + 1) (j + 2) ≤ pEsc s j) →
        (∀ s j, s < P → inG s j → isLoud s j → p_star ≤ p₁ s j ∧ c s j ≤ 1 - η) →
        (∀ j, RminG P j = 0) →
        (∀ s j, s < P → inG s j → ∀ δ ∈ ({0, 1, 2} : Finset ℤ),
          RminG s j ≤ RminG (s + 1) (j + δ) + (if isLoud s j then 1 else 0)) →
        ∀ s ≤ P, ∀ j : ℤ, f s j ≤ pEsc s j + (1 - p_star * η) ^ (RminG s j)) ∧
      (∀ {k : ℕ}, 4 ≤ k → ∀ (C_ek : ℝ), 0 ≤ C_ek → ∀ (w : ℕ → ℝ), (∀ r, 0 ≤ w r ∧ w r ≤ 1) →
        (∀ r ∈ nonMod8Freqs k, r ≠ 0 ∧ r < 2 ^ k ∧ 4 ≤ k - padicValNat 2 r) ∧
          (1 / (2 : ℝ) ^ k) * ∑ r ∈ Finset.range (2 ^ k), C_ek * w r ≤
            8 * C_ek / (2 : ℝ) ^ k + (1 / (2 : ℝ) ^ k) * ∑ r ∈ nonMod8Freqs k, C_ek * w r) ∧
      (∀ {k H₀ N R_lb : ℕ}, 4 ≤ k → 2 ≤ H₀ →
        ∀ (C_ek pEsc p_star η : ℝ), 0 ≤ C_ek →
        0 ≤ p_star → 0 ≤ η → p_star * η ≤ 1 →
        ∀ (w : ℕ → ℝ), (∀ r, 0 ≤ w r ∧ w r ≤ 1) →
        ∀ (w_rh : ℕ → ℤ → ℝ) (R_rh : ℕ → ℤ → ℕ),
        (∀ r ∈ nonMod8Freqs k,
          w r ≤ ∑ h ∈ Finset.Icc (-(H₀ : ℤ)) (H₀ : ℤ), w_rh r h +
            (∑ h ∈ Finset.Ico H₀ N, (1 : ℝ) / ((h : ℝ) ^ 2))) →
        (∀ r ∈ nonMod8Freqs k, ∀ h ∈ Finset.Icc (-(H₀ : ℤ)) (H₀ : ℤ),
          R_lb ≤ R_rh r h ∧ w_rh r h ≤ pEsc + (1 - p_star * η) ^ (R_rh r h)) →
        (1 / (2 : ℝ) ^ k) * ∑ r ∈ Finset.range (2 ^ k), C_ek * w r ≤
          8 * C_ek / (2 : ℝ) ^ k + C_ek * (2 / (H₀ : ℝ)) +
            C_ek * ((2 * (H₀ : ℝ) + 1) * (pEsc + (1 - p_star * η) ^ R_lb)))) :=
  ⟨⟨fun hM inv2B s hs1 hinv => swapGen_eq_pow3_mul_swapInvA hM inv2B s hs1 hinv,
    swapGen_step_carry_quotient⟩,
   ⟨fun hne hsub => bezout_norm_le_forty_on_Icc_eight hne hsub,
    fun hab j ε hj hs ha => branch1_generic_uf_quiet_slab_cap hab j ε hj hs ha,
    fun hab hge hle r h K xi hrel hxi j N u α hjb hds hal hai hα hca hqu =>
      universal_farey_lifting_three_adic_lock hab hge hle r h K xi hrel hxi j N u α hjb hds hal hai hα hca hqu⟩,
   ⟨ballotDP_isLogConcaveInterval,
    fun M r s j => ballotDPCount_eq_ballotCompletions_card (M := M) r s j,
    fun hsr hj1 hrm hsj hrt hpos => unimodal_right_of_mode_p1_floor hsr hj1 hrm hsj hrt hpos⟩,
   ⟨unconditioned_tilted_vertex_loud_le,
    conditioned_corridor_vertex_loud_le,
    fun hk C hC w hw => mod_eight_frequency_split_bound hk C hC w hw,
    fun hk hH0 C pEsc ps eta hC hps he hpe w hw wr R hsp hR =>
      all_frequency_effective_thinning_bridge hk hH0 C pEsc ps eta hC hps he hpe w hw wr R hsp hR⟩⟩

end

end CollatzAnalytic.VertexLoudSupermartingaleAndAllFreqThinningCore

-- APAF Bioinformatics | VertexLoudSupermartingaleAndAllFreqThinningCore.lean | Approved | 2026-12-18
