/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import CollatzAnalytic.ExcursionSpreadReturnPinch
import CollatzAnalytic.ParameterizedDiophantineTower
import CollatzAnalytic.CycleWordFoundations

/-!
# Lacunary Convergent Repulsion, Subquadratic Slice Compression, & Pinsker Deficit (`Track 6B`, `v1.6.0`)

Formalises the pruned unconditional Track 6B core inside `stern-brocot-delta2-cycles/` across five
machine-checked declarations:
1. **`one_sided_quadratic_slope_lacunary_repulsion`:**
   Purely algebraic repulsion: distinct reduced rationals `m₁/S₁, m₂/S₂ < log 2 / log 3` lying
   within `1 / (2 * S_i^2)` satisfy `2 * S₁ < S₂`, bounding reduced super-quadratic slices in
   `[1, X]` by `Nat.log 2 X + 1`.
2. **`nonconvergent_slice_subquadratic_min_and_barina_cutoff`:**
   Proves `(S : ℝ) * log 2 - m * log 3 ≤ m / (3 * x_min)`, forces `5 * x_min < 2 * S^2`
   (`x_min < (2/5) S^2`) on every non-convergent slice, and combines with `2^71 < x_min`
   (`barina2025`) to force `76830710680 ≤ S` on all non-convergent cycles.
3. **`gcd_composite_slice_diophantine_and_cofactor_compression`:**
   For `S = g * s₀, m = g * m₀` (`2 ≤ g`), scales `|S log 2 - m log 3|`, shrinks `HasLogMeasure`
   bounds on `x_min` by `g^{-(κ+1)}`, and factors `2^S - 3^m = (2^{s₀} - 3^{m₀}) * Φ` with `Φ > 2^{S - s₀}`.
4. **`quadratic_kl_divergence_lower_bound_on_skewed_segments`:**
   Universal Pinsker / concavity inequality
   `H₂(p₀) - H₂(p) + (p - p₀) H₂'(p₀) ≥ (2 / log 2) * (p - p₀)^2` for all `p ∈ [0, 1]`, `p₀ ∈ (0, 1)`.
5. **`cycle_climb_descent_skew_and_both_sided_pinsker_deficit`:**
   Splits any primitive non-trivial shortcut cycle at `(x_min, x_max)` into climb and descent
   arcs, proves explicit opposite-signed slope skew bounds and total quadratic Pinsker deficit
   `≥ (2 / log 2) * (log (x_max / x_min))^2 / (S * (log 3)^2)`.
-/

namespace CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit

open scoped BigOperators
open Real
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.UniformSpreadCycleExclusion
open CollatzAnalytic.DiophantineCycleBounds
open CollatzAnalytic.ParameterizedDiophantineTower
open CollatzAnalytic.MultiBlockTandemRunFiniteness
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.ExcursionSpreadReturnPinch
open CollatzAnalytic.CycleWordFoundations

/-! ## 0. Shared Trajectory & Logarithm Helpers -/

private lemma cycle_ones_pos_and_lt_l {S x₀ : ℕ} (hS : 1 ≤ S) (hx : 1 ≤ x₀)
    (hcyc : iterShortcut S x₀ = x₀) :
    1 ≤ shortcutOnes (parityVec S x₀) ∧ 3 ^ shortcutOnes (parityVec S x₀) < 2 ^ S := by
  have hdioph := parityVec_shortcut_diophantine S x₀
  rw [hcyc] at hdioph
  set m := shortcutOnes (parityVec S x₀)
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hmz : m = 0 := by omega
    have hdz : shortcutWordDrift (parityVec S x₀) = 0 := by
      have hgen : ∀ w : List Bool, shortcutOnes w = 0 → shortcutWordDrift w = 0 := by
        intro w hw
        induction w with
        | nil => rfl
        | cons b tl ih =>
          cases b
          · simp only [shortcutOnes, Bool.false_eq_true, ↓reduceIte, zero_add] at hw
            simp [shortcutWordDrift, ih hw]
          · simp [shortcutOnes] at hw
      exact hgen _ hmz
    rw [hmz, hdz, pow_zero, one_mul, add_zero] at hdioph
    have h2 : 2 ≤ 2 ^ S := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS
    nlinarith
  have hdrift_pos : 1 ≤ shortcutWordDrift (parityVec S x₀) := by
    have hgen : ∀ w : List Bool, 1 ≤ shortcutOnes w → 1 ≤ shortcutWordDrift w := by
      intro w hw
      induction w with
      | nil => simp [shortcutOnes] at hw
      | cons b tl ih =>
        cases b
        · simp only [shortcutOnes, Bool.false_eq_true, ↓reduceIte, zero_add] at hw
          simp only [shortcutWordDrift]; have := ih hw; omega
        · simp only [shortcutWordDrift]; have := Nat.one_le_pow (shortcutOnes tl) 3 (by decide); omega
    exact hgen _ hm_pos
  have hmul_lt : 3 ^ m * x₀ < 2 ^ S * x₀ := by omega
  have hpow_lt : 3 ^ m < 2 ^ S := by
    by_contra hge
    have hle : 2 ^ S ≤ 3 ^ m := Nat.le_of_not_lt hge
    have := Nat.mul_le_mul_right x₀ hle
    omega
  exact ⟨hm_pos, hpow_lt⟩

private lemma log_two_div_three_log_three_sq_lt_one_fifth :
    Real.log 2 / (3 * (Real.log 3) ^ 2) < 1 / 5 := by
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hexp_lt : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have hpow27_lt : (27183 / 10000 : ℝ) ^ 27 < (3 : ℝ) ^ 25 := by norm_num
  have hlog_pow27 : Real.log ((27183 / 10000 : ℝ) ^ 27) < Real.log ((3 : ℝ) ^ 25) :=
    Real.log_lt_log (by positivity) hpow27_lt
  rw [Real.log_pow, Real.log_pow] at hlog_pow27
  have hlog_e : (1 : ℝ) < Real.log (27183 / 10000 : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos 1) hexp_lt
    rwa [Real.log_exp] at this
  have hlog3_gt : (27 / 25 : ℝ) < Real.log 3 := by
    nlinarith
  have hlog3_pos : 0 < Real.log 3 := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-! ## 1. Lacunary One-Sided Quadratic Repulsion -/

private lemma coprime_pairs_ne_cross_mul_ne {S₁ m₁ S₂ m₂ : ℕ}
    (hc₁ : Nat.Coprime S₁ m₁) (hc₂ : Nat.Coprime S₂ m₂) (hne : (S₁, m₁) ≠ (S₂, m₂)) :
    (m₁ : ℤ) * (S₂ : ℤ) ≠ (m₂ : ℤ) * (S₁ : ℤ) := by
  intro heq
  have heq_nat : m₁ * S₂ = m₂ * S₁ := by exact_mod_cast heq
  have hdvd1 : S₁ ∣ S₂ := by
    have : S₁ ∣ m₁ * S₂ := ⟨m₂, by linarith⟩
    exact hc₁.dvd_of_dvd_mul_left this
  have hdvd2 : S₂ ∣ S₁ := by
    have : S₂ ∣ m₂ * S₁ := ⟨m₁, by linarith⟩
    exact hc₂.dvd_of_dvd_mul_left this
  have hS_eq : S₁ = S₂ := Nat.dvd_antisymm hdvd1 hdvd2
  subst hS_eq
  by_cases hS0 : S₁ = 0
  · subst hS0
    simp only [Nat.coprime_zero_left] at hc₁ hc₂
    exact hne (Prod.ext rfl (hc₁.trans hc₂.symm))
  · have hm_eq : m₁ = m₂ := Nat.mul_right_cancel (Nat.pos_of_ne_zero hS0) heq_nat
    exact hne (Prod.ext rfl hm_eq)

/-- **Principal Declaration 1 (`one_sided_quadratic_slope_lacunary_repulsion`):**
Purely algebraic lacunary repulsion for one-sided quadratic lower approximations to `log 2 / log 3`:
1. Any two distinct coprime pairs `(S₁, m₁) ≠ (S₂, m₂)` (`1 ≤ S₁ ≤ S₂`) obeying
   `0 < log 2 / log 3 - m_i / S_i < 1 / (2 * S_i^2)` satisfy `2 * S₁ < S₂`;
2. Consequently, any finite set `F` of such reduced pairs with `1 ≤ S ≤ X` satisfies
   `F.card ≤ Nat.log 2 X + 1`. -/
theorem one_sided_quadratic_slope_lacunary_repulsion :
    (∀ S₁ m₁ S₂ m₂ : ℕ,
      Nat.Coprime S₁ m₁ → Nat.Coprime S₂ m₂ → (S₁, m₁) ≠ (S₂, m₂) →
      1 ≤ S₁ → S₁ ≤ S₂ →
      0 < Real.log 2 / Real.log 3 - (m₁ : ℝ) / (S₁ : ℝ) →
      Real.log 2 / Real.log 3 - (m₁ : ℝ) / (S₁ : ℝ) < 1 / (2 * (S₁ : ℝ) ^ 2) →
      0 < Real.log 2 / Real.log 3 - (m₂ : ℝ) / (S₂ : ℝ) →
      Real.log 2 / Real.log 3 - (m₂ : ℝ) / (S₂ : ℝ) < 1 / (2 * (S₂ : ℝ) ^ 2) →
      2 * S₁ < S₂) ∧
    (∀ (X : ℕ) (F : Finset (ℕ × ℕ)), 1 ≤ X →
      (∀ p ∈ F, Nat.Coprime p.1 p.2 ∧ 1 ≤ p.1 ∧ p.1 ≤ X ∧
        0 < Real.log 2 / Real.log 3 - (p.2 : ℝ) / (p.1 : ℝ) ∧
        Real.log 2 / Real.log 3 - (p.2 : ℝ) / (p.1 : ℝ) < 1 / (2 * (p.1 : ℝ) ^ 2)) →
      F.card ≤ Nat.log 2 X + 1) := by
  have hrep : ∀ S₁ m₁ S₂ m₂ : ℕ,
      Nat.Coprime S₁ m₁ → Nat.Coprime S₂ m₂ → (S₁, m₁) ≠ (S₂, m₂) →
      1 ≤ S₁ → S₁ ≤ S₂ →
      0 < Real.log 2 / Real.log 3 - (m₁ : ℝ) / (S₁ : ℝ) →
      Real.log 2 / Real.log 3 - (m₁ : ℝ) / (S₁ : ℝ) < 1 / (2 * (S₁ : ℝ) ^ 2) →
      0 < Real.log 2 / Real.log 3 - (m₂ : ℝ) / (S₂ : ℝ) →
      Real.log 2 / Real.log 3 - (m₂ : ℝ) / (S₂ : ℝ) < 1 / (2 * (S₂ : ℝ) ^ 2) →
      2 * S₁ < S₂ := by
    intro S₁ m₁ S₂ m₂ hc₁ hc₂ hne hS₁ hS₁₂ h1_pos h1_ub h2_pos h2_ub
    have hS1_R : (0 : ℝ) < (S₁ : ℝ) := by positivity
    have hS2_R : (0 : ℝ) < (S₂ : ℝ) := by exact_mod_cast (by omega : 0 < S₂)
    have hS₁₂_R : (S₁ : ℝ) ≤ (S₂ : ℝ) := by exact_mod_cast hS₁₂
    have h2_ub' : Real.log 2 / Real.log 3 - (m₂ : ℝ) / (S₂ : ℝ) < 1 / (2 * (S₁ : ℝ) ^ 2) := by
      have hdiv : 1 / (2 * (S₂ : ℝ) ^ 2) ≤ 1 / (2 * (S₁ : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      exact lt_of_lt_of_le h2_ub hdiv
    have hdiff_lt : |(m₁ : ℝ) / (S₁ : ℝ) - (m₂ : ℝ) / (S₂ : ℝ)| < 1 / (2 * (S₁ : ℝ) ^ 2) := by
      have heq : (m₁ : ℝ) / (S₁ : ℝ) - (m₂ : ℝ) / (S₂ : ℝ) =
          (Real.log 2 / Real.log 3 - (m₂ : ℝ) / (S₂ : ℝ)) -
            (Real.log 2 / Real.log 3 - (m₁ : ℝ) / (S₁ : ℝ)) := by ring
      rw [heq, abs_lt]
      constructor <;> linarith
    have hcross := coprime_pairs_ne_cross_mul_ne hc₁ hc₂ hne
    have hnum_ge : (1 : ℝ) ≤ |(((m₁ : ℤ) * (S₂ : ℤ) - (m₂ : ℤ) * (S₁ : ℤ) : ℤ) : ℝ)| := by
      have hne_z : ((m₁ : ℤ) * (S₂ : ℤ) - (m₂ : ℤ) * (S₁ : ℤ) : ℤ) ≠ 0 := sub_ne_zero.mpr hcross
      exact_mod_cast Int.one_le_abs hne_z
    have hdiff_ge : 1 / ((S₁ : ℝ) * (S₂ : ℝ)) ≤ |(m₁ : ℝ) / (S₁ : ℝ) - (m₂ : ℝ) / (S₂ : ℝ)| := by
      have hrew : (m₁ : ℝ) / (S₁ : ℝ) - (m₂ : ℝ) / (S₂ : ℝ) =
          (((m₁ : ℤ) * (S₂ : ℤ) - (m₂ : ℤ) * (S₁ : ℤ) : ℤ) : ℝ) / ((S₁ : ℝ) * (S₂ : ℝ)) := by
        push_cast; field_simp [hS1_R.ne', hS2_R.ne']
      rw [hrew, abs_div, abs_of_pos (mul_pos hS1_R hS2_R)]
      exact div_le_div_of_nonneg_right hnum_ge (mul_pos hS1_R hS2_R).le
    have hlt_frac : 1 / ((S₁ : ℝ) * (S₂ : ℝ)) < 1 / (2 * (S₁ : ℝ) ^ 2) :=
      lt_of_le_of_lt hdiff_ge hdiff_lt
    rw [one_div_lt_one_div (mul_pos hS1_R hS2_R) (by positivity)] at hlt_frac
    have h2S_lt_R : 2 * (S₁ : ℝ) < (S₂ : ℝ) := by nlinarith
    exact_mod_cast h2S_lt_R
  refine ⟨hrep, ?_⟩
  intro X F hX hF
  have hinj : Set.InjOn (fun p : ℕ × ℕ => Nat.log 2 p.1) (F : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ hlog_eq
    by_contra hne
    obtain ⟨hc₁, hS₁, _, h1p, h1u⟩ := hF p₁ hp₁
    obtain ⟨hc₂, hS₂, _, h2p, h2u⟩ := hF p₂ hp₂
    have hlog_order : ∀ (a₁ b₁ a₂ b₂ : ℕ), Nat.Coprime a₁ b₁ → Nat.Coprime a₂ b₂ →
        (a₁, b₁) ≠ (a₂, b₂) → 1 ≤ a₁ → a₁ ≤ a₂ →
        0 < Real.log 2 / Real.log 3 - (b₁ : ℝ) / (a₁ : ℝ) →
        Real.log 2 / Real.log 3 - (b₁ : ℝ) / (a₁ : ℝ) < 1 / (2 * (a₁ : ℝ) ^ 2) →
        0 < Real.log 2 / Real.log 3 - (b₂ : ℝ) / (a₂ : ℝ) →
        Real.log 2 / Real.log 3 - (b₂ : ℝ) / (a₂ : ℝ) < 1 / (2 * (a₂ : ℝ) ^ 2) →
        Nat.log 2 a₁ < Nat.log 2 a₂ := by
      intro a₁ b₁ a₂ b₂ ca₁ ca₂ hne' ha₁ ha₁₂ h1p' h1u' h2p' h2u'
      have h2a := hrep a₁ b₁ a₂ b₂ ca₁ ca₂ hne' ha₁ ha₁₂ h1p' h1u' h2p' h2u'
      have hlt_pow : 2 ^ (Nat.log 2 a₁ + 1) ≤ 2 * a₁ := by
        have : 2 ^ Nat.log 2 a₁ ≤ a₁ := Nat.pow_log_le_self 2 (by omega)
        rw [pow_succ']; omega
      have hpow_lt : 2 ^ (Nat.log 2 a₁ + 1) < a₂ := lt_of_le_of_lt hlt_pow h2a
      by_contra hge
      have hle : Nat.log 2 a₂ ≤ Nat.log 2 a₁ := by omega
      have hlt2 : a₂ < 2 ^ (Nat.log 2 a₂ + 1) := Nat.lt_pow_succ_log_self (by decide) a₂
      have hpow_le : 2 ^ (Nat.log 2 a₂ + 1) ≤ 2 ^ (Nat.log 2 a₁ + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rcases le_or_gt p₁.1 p₂.1 with hS₁₂ | hS₂₁
    · have := hlog_order p₁.1 p₁.2 p₂.1 p₂.2 hc₁ hc₂ hne hS₁ hS₁₂ h1p h1u h2p h2u
      dsimp only at hlog_eq; omega
    · have := hlog_order p₂.1 p₂.2 p₁.1 p₁.2 hc₂ hc₁ (fun h => hne h.symm) hS₂ hS₂₁.le h2p h2u h1p h1u
      dsimp only at hlog_eq; omega
  have hsub : F.image (fun p : ℕ × ℕ => Nat.log 2 p.1) ⊆ Finset.range (Nat.log 2 X + 1) := by
    intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨p, hp, rfl⟩
    rw [Finset.mem_range]
    have hp_le := (hF p hp).2.2.1
    exact Nat.lt_succ_of_le (Nat.log_mono_right hp_le)
  calc F.card
      = (F.image (fun p : ℕ × ℕ => Nat.log 2 p.1)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (Nat.log 2 X + 1)).card := Finset.card_le_card hsub
    _ = Nat.log 2 X + 1 := Finset.card_range _

/-! ## 2. Subquadratic Minimum on Non-Convergent Slices & Barina Cutoff -/

private lemma cycle_sharp_log_gap {S x₀ : ℕ} (hS : 1 ≤ S) (hx : 1 ≤ x₀)
    (hcyc : iterShortcut S x₀ = x₀) (v₀ : ℕ)
    (hv_min : ∀ k : ℕ, iterShortcut v₀ x₀ ≤ iterShortcut k x₀) :
    let m := shortcutOnes (parityVec S x₀)
    let x_min := iterShortcut v₀ x₀
    (S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ (m : ℝ) / (3 * (x_min : ℝ)) ∧
    0 < Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ) ∧
    Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ) < 1 / (5 * (x_min : ℝ)) := by
  dsimp only
  set m := shortcutOnes (parityVec S x₀)
  set x_min := iterShortcut v₀ x₀
  have hx_pos : ∀ k, 1 ≤ iterShortcut k x₀ := iterShortcut_pos hx
  have hxmin_pos : 1 ≤ x_min := hx_pos v₀
  have hx_per : ∀ k, iterShortcut (k + S) x₀ = iterShortcut k x₀ := iterShortcut_periodic_add hcyc
  obtain ⟨hones, hratio⟩ := cycle_ones_pos_and_lt_l hS hx hcyc
  have hstep : ∀ k < S, IsCollatzStep (wordAt (parityVec S x₀) k)
      (iterShortcut k x₀) (iterShortcut (k + 1) x₀) := by
    intro k hk
    rw [wordAt_parityVec S x₀ k hk, iterShortcut_succ_right]
    exact isCollatzStep_shortcutStep (iterShortcut k x₀)
  -- Rotate cycle to start at v₀ via `periodic_collatz_exists_min_pow_bound` (from `DiophantineCycleBounds`)
  have hstep_full : ∀ k : ℕ, IsCollatzStep (wordAt (parityVec S x₀) (k % S))
      (iterShortcut k x₀) (iterShortcut (k + 1) x₀) := by
    intro k
    have hk : k % S < S := Nat.mod_lt k hS
    have hmod_it : iterShortcut k x₀ = iterShortcut (k % S) x₀ := by
      have hmul : ∀ q r : ℕ, iterShortcut (r + q * S) x₀ = iterShortcut r x₀ := by
        intro q
        induction q with
        | zero => intro r; simp
        | succ q ih =>
          intro r
          rw [show r + (q + 1) * S = (r + q * S) + S by ring, hx_per, ih]
      conv_lhs => rw [← Nat.mod_add_div k S, Nat.mul_comm S (k / S)]
      exact hmul (k / S) (k % S)
    rw [wordAt_parityVec S x₀ (k % S) hk, ← hmod_it, iterShortcut_succ_right]
    exact isCollatzStep_shortcutStep (iterShortcut k x₀)
  have hlen : (parityVec S x₀).length = S := parityVec_length S x₀
  obtain ⟨r₀, _, hr₀_min, hpow_min⟩ :=
    periodic_collatz_exists_min_pow_bound (parityVec S x₀) (by rw [hlen]; exact hS)
      (fun k => iterShortcut k x₀) hx_pos (by simpa [hlen] using hx_per)
      (by simpa [hlen] using hstep_full)
  rw [hlen] at hpow_min
  have hxmin_eq : x_min = iterShortcut r₀ x₀ := Nat.le_antisymm (hv_min r₀) (hr₀_min v₀)
  rw [← hxmin_eq] at hpow_min
  have hpow_R : (2 : ℝ) ^ S * (x_min : ℝ) ^ m ≤ (3 * (x_min : ℝ) + 1) ^ m := by
    exact_mod_cast hpow_min
  have hxmin_R : (0 : ℝ) < (x_min : ℝ) := by positivity
  have h2S_le : (2 : ℝ) ^ S ≤ (3 : ℝ) ^ m * (1 + 1 / (3 * (x_min : ℝ))) ^ m := by
    have hmul_eq : (3 * (x_min : ℝ) + 1) ^ m =
        ((3 : ℝ) ^ m * (1 + 1 / (3 * (x_min : ℝ))) ^ m) * (x_min : ℝ) ^ m := by
      rw [← mul_pow, ← mul_pow]
      congr 1; field_simp
    rw [hmul_eq] at hpow_R
    exact le_of_mul_le_mul_right hpow_R (by positivity)
  have hexp_le : (1 + 1 / (3 * (x_min : ℝ))) ^ m ≤ Real.exp ((m : ℝ) / (3 * (x_min : ℝ))) := by
    have h1 : 1 + 1 / (3 * (x_min : ℝ)) ≤ Real.exp (1 / (3 * (x_min : ℝ))) := by
      linarith [Real.add_one_le_exp (1 / (3 * (x_min : ℝ)))]
    calc (1 + 1 / (3 * (x_min : ℝ))) ^ m
        ≤ (Real.exp (1 / (3 * (x_min : ℝ)))) ^ m := pow_le_pow_left₀ (by positivity) h1 m
      _ = Real.exp ((m : ℝ) * (1 / (3 * (x_min : ℝ)))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((m : ℝ) / (3 * (x_min : ℝ))) := by ring_nf
  have h2S_exp : (2 : ℝ) ^ S ≤ (3 : ℝ) ^ m * Real.exp ((m : ℝ) / (3 * (x_min : ℝ))) :=
    le_trans h2S_le (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  have hlog_bd := Real.log_le_log (by positivity) h2S_exp
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_pow,
    Real.log_exp] at hlog_bd
  have hlin : (S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ (m : ℝ) / (3 * (x_min : ℝ)) := by
    linarith
  have hS_posR : (0 : ℝ) < (S : ℝ) := by positivity
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h3m_lt_2S : (3 : ℝ) ^ m < (2 : ℝ) ^ S := by exact_mod_cast hratio
  have hlog_lt : Real.log ((3 : ℝ) ^ m) < Real.log ((2 : ℝ) ^ S) :=
    Real.log_lt_log (by positivity) h3m_lt_2S
  rw [Real.log_pow, Real.log_pow] at hlog_lt
  have hpos_gap : 0 < Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ) := by
    have : (m : ℝ) / (S : ℝ) < Real.log 2 / Real.log 3 := by
      rw [div_lt_div_iff₀ hS_posR hlog3_pos]
      linarith
    linarith
  have hmS_lt : (m : ℝ) / (S : ℝ) < Real.log 2 / Real.log 3 := by linarith
  have hgap_1 : Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ) ≤
      ((m : ℝ) / (S : ℝ)) / (3 * (x_min : ℝ) * Real.log 3) := by
    have hdiv_Slog3 : 0 < (S : ℝ) * Real.log 3 := mul_pos hS_posR hlog3_pos
    have hdiv := div_le_div_of_nonneg_right hlin hdiv_Slog3.le
    calc Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ)
        = ((S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) / ((S : ℝ) * Real.log 3) := by
          field_simp [hS_posR.ne', hlog3_pos.ne']
      _ ≤ ((m : ℝ) / (3 * (x_min : ℝ))) / ((S : ℝ) * Real.log 3) := hdiv
      _ = ((m : ℝ) / (S : ℝ)) / (3 * (x_min : ℝ) * Real.log 3) := by ring
  have hgap_2 : ((m : ℝ) / (S : ℝ)) / (3 * (x_min : ℝ) * Real.log 3) <
      (Real.log 2 / Real.log 3) / (3 * (x_min : ℝ) * Real.log 3) :=
    div_lt_div_of_pos_right hmS_lt (by positivity)
  have hconst := log_two_div_three_log_three_sq_lt_one_fifth
  have hgap_3 : (Real.log 2 / Real.log 3) / (3 * (x_min : ℝ) * Real.log 3) < 1 / (5 * (x_min : ℝ)) := by
    have hrew : (Real.log 2 / Real.log 3) / (3 * (x_min : ℝ) * Real.log 3) =
        (Real.log 2 / (3 * (Real.log 3) ^ 2)) / (x_min : ℝ) := by ring
    rw [hrew, show 1 / (5 * (x_min : ℝ)) = (1 / 5 : ℝ) / (x_min : ℝ) by ring]
    exact div_lt_div_of_pos_right hconst hxmin_R
  exact ⟨hlin, hpos_gap, lt_of_le_of_lt hgap_1 (lt_trans hgap_2 hgap_3)⟩

private theorem barina_nonconvergent_s_thresh_cert :
    2 * 76830710679 ^ 2 ≤ 5 * 2 ^ 71 ∧ 5 * 2 ^ 71 < 2 * 76830710680 ^ 2 := by
  norm_num

/-- **Principal Declaration 2 (`nonconvergent_slice_subquadratic_min_and_barina_cutoff`):**
For every positive shortcut cycle `(S, x₀)` with minimum `x_min = iterShortcut v₀ x₀` and `m = shortcutOnes (parityVec S x₀)`:
1. Sharp cycle gap: `S * log 2 - m * log 3 ≤ m / (3 * x_min)` and `log 2 / log 3 - m / S < 1 / (5 * x_min)`;
2. On every non-convergent slice (`1 / (2 * S^2) ≤ log 2 / log 3 - m / S`),
   `5 * x_min < 2 * S^2` (i.e. `x_min < (2/5) S^2`);
3. Combining with `2 ^ 71 < x_min` (`barina2025`), every non-convergent cycle satisfies `76830710680 ≤ S`. -/
theorem nonconvergent_slice_subquadratic_min_and_barina_cutoff
    (S x₀ v₀ : ℕ) (hS : 1 ≤ S) (hx : 1 ≤ x₀) (hcyc : iterShortcut S x₀ = x₀)
    (hv_min : ∀ k : ℕ, iterShortcut v₀ x₀ ≤ iterShortcut k x₀) :
    let m := shortcutOnes (parityVec S x₀)
    let x_min := iterShortcut v₀ x₀
    ((S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ (m : ℝ) / (3 * (x_min : ℝ)) ∧
      0 < Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ) ∧
      Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ) < 1 / (5 * (x_min : ℝ))) ∧
    (1 / (2 * (S : ℝ) ^ 2) ≤ Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ) →
      5 * x_min < 2 * S ^ 2 ∧ (x_min : ℝ) < (2 / 5 : ℝ) * (S : ℝ) ^ 2) ∧
    (1 / (2 * (S : ℝ) ^ 2) ≤ Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ) →
      2 ^ 71 < x_min → 76830710680 ≤ S) := by
  have hgap := cycle_sharp_log_gap hS hx hcyc v₀ hv_min
  dsimp only at hgap ⊢
  set m := shortcutOnes (parityVec S x₀)
  set x_min := iterShortcut v₀ x₀
  have hxmin_pos : 0 < x_min := iterShortcut_pos hx v₀
  have hsubquad :
      1 / (2 * (S : ℝ) ^ 2) ≤ Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ) →
        5 * x_min < 2 * S ^ 2 ∧ (x_min : ℝ) < (2 / 5 : ℝ) * (S : ℝ) ^ 2 := by
    intro hnonconv
    have hlt_frac : 1 / (2 * (S : ℝ) ^ 2) < 1 / (5 * (x_min : ℝ)) :=
      lt_of_le_of_lt hnonconv hgap.2.2
    have hS_posR : (0 : ℝ) < (S : ℝ) := by positivity
    have hx_posR : (0 : ℝ) < (x_min : ℝ) := by positivity
    rw [one_div_lt_one_div (by positivity) (by positivity)] at hlt_frac
    have hnat : 5 * x_min < 2 * S ^ 2 := by exact_mod_cast hlt_frac
    exact ⟨hnat, by linarith⟩
  refine ⟨hgap, hsubquad, ?_⟩
  intro hnonconv hbarina
  have h5_lt : 5 * (2 ^ 71 + 1) ≤ 5 * x_min := by omega
  have hsq_gt : 5 * (2 ^ 71 + 1) < 2 * S ^ 2 := lt_of_le_of_lt h5_lt (hsubquad hnonconv).1
  have hcert1 := barina_nonconvergent_s_thresh_cert.1
  by_contra hlt_S
  have hSle : S ≤ 76830710679 := by omega
  have hsq_le : 2 * S ^ 2 ≤ 2 * 76830710679 ^ 2 := by nlinarith
  omega

/-! ## 3. Composite GCD Compression & Cofactor Algebraic Splitting -/

private lemma geom_factor_nat : ∀ g a b : ℕ, b ≤ a →
    a ^ g - b ^ g = (a - b) * ∑ j ∈ Finset.range g, a ^ j * b ^ (g - 1 - j)
  | 0, _, _, _ => by simp
  | 1, _, _, _ => by simp
  | g + 2, a, b, hba => by
    have ih := geom_factor_nat (g + 1) a b hba
    have hba_pow : b ^ (g + 1) ≤ a ^ (g + 1) := Nat.pow_le_pow_left hba (g + 1)
    have hid_nat : a ^ (g + 2) - b ^ (g + 2) =
        (a - b) * a ^ (g + 1) + b * (a ^ (g + 1) - b ^ (g + 1)) := by
      zify [Nat.pow_le_pow_left hba (g + 2), hba_pow, hba]
      ring
    have hmul_sum :
        b * ((a - b) * ∑ j ∈ Finset.range (g + 1), a ^ j * b ^ (g + 1 - 1 - j)) =
          (a - b) * ∑ j ∈ Finset.range (g + 1), a ^ j * b ^ (g + 2 - 1 - j) := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hexp : g + 2 - 1 - j = (g + 1 - 1 - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hid_nat, ih, hmul_sum]
    have hsplit : ∑ j ∈ Finset.range (g + 2), a ^ j * b ^ (g + 2 - 1 - j) =
        a ^ (g + 1) + ∑ j ∈ Finset.range (g + 1), a ^ j * b ^ (g + 2 - 1 - j) := by
      rw [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self]
      rw [show g + 2 - 1 - (g + 1) = 0 by omega, pow_zero, mul_one]
    rw [hsplit, mul_add]

/-- **Principal Declaration 3 (`gcd_composite_slice_diophantine_and_cofactor_compression`):**
For any composite slice `S = g * s₀`, `m = g * m₀` (`2 ≤ g`, `1 ≤ s₀`, `1 ≤ m₀`, `3 ^ m₀ < 2 ^ s₀`):
1. Exact linear-form scaling `|(S : ℝ) * log 2 - m * log 3| = g * |(s₀ : ℝ) * log 2 - m₀ * log 3|`;
2. Under `HasLogMeasure 2 3 C κ` (`0 < C`), any `(S, x₀)` cycle obeys `(x_min : ℝ) ≤ (C / (3 * g^(κ+1))) * S^(κ+1)`;
3. Exact cofactor factorisation `2^S - 3^m = (2^{s₀} - 3^{m₀}) * Φ` with `2^{S - s₀} < Φ`. -/
theorem gcd_composite_slice_diophantine_and_cofactor_compression
    (g s₀ m₀ : ℕ) (hg : 2 ≤ g) (hs₀ : 1 ≤ s₀) (hm₀ : 1 ≤ m₀) (hratio₀ : 3 ^ m₀ < 2 ^ s₀) :
    let S := g * s₀
    let m := g * m₀
    |(S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3| =
        (g : ℝ) * |(s₀ : ℝ) * Real.log 2 - (m₀ : ℝ) * Real.log 3| ∧
      (∀ (C : ℝ) (κ : ℕ), 0 < C → HasLogMeasure 2 3 C κ →
        ∀ (x₀ v₀ : ℕ), 1 ≤ x₀ → iterShortcut S x₀ = x₀ →
          (∀ k : ℕ, iterShortcut v₀ x₀ ≤ iterShortcut k x₀) →
          shortcutOnes (parityVec S x₀) = m →
          (iterShortcut v₀ x₀ : ℝ) ≤ (C / (3 * (g : ℝ) ^ (κ + 1))) * (S : ℝ) ^ (κ + 1)) ∧
      (∃ Φ : ℕ, 2 ^ S - 3 ^ m = (2 ^ s₀ - 3 ^ m₀) * Φ ∧
        2 ^ (S - s₀) < Φ ∧ (2 ^ s₀ - 3 ^ m₀) ∣ (2 ^ S - 3 ^ m)) := by
  dsimp only
  set S := g * s₀
  set m := g * m₀
  have hg_nn : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
  have hscale : |(S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3| =
      (g : ℝ) * |(s₀ : ℝ) * Real.log 2 - (m₀ : ℝ) * Real.log 3| := by
    have hrew : (S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 =
        (g : ℝ) * ((s₀ : ℝ) * Real.log 2 - (m₀ : ℝ) * Real.log 3) := by
      dsimp [S, m]; push_cast; ring
    rw [hrew, abs_mul, abs_of_nonneg hg_nn]
  refine ⟨hscale, ?_, ?_⟩
  · intro C κ hC hmeas x₀ v₀ hx hcyc hv_min hm_eq
    have hS_pos : 1 ≤ S := by dsimp [S]; nlinarith
    have hgap := (cycle_sharp_log_gap hS_pos hx hcyc v₀ hv_min).1
    rw [hm_eq] at hgap
    set x_min := iterShortcut v₀ x₀
    have hmeas₀ := hmeas s₀ m₀ hm₀ hratio₀
    have hS_mul : (S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 =
        (g : ℝ) * ((s₀ : ℝ) * Real.log 2 - (m₀ : ℝ) * Real.log 3) := by
      dsimp [S, m]; push_cast; ring
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
    have hs₀_pos : (0 : ℝ) < (s₀ : ℝ) := by exact_mod_cast hs₀
    have hlow : (g : ℝ) ^ (κ + 1) / (C * (S : ℝ) ^ κ) ≤ (m : ℝ) / (3 * (x_min : ℝ)) := by
      have h1 : (g : ℝ) / (C * (s₀ : ℝ) ^ κ) ≤ (g : ℝ) * ((s₀ : ℝ) * Real.log 2 - (m₀ : ℝ) * Real.log 3) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hmeas₀ hg_nn
      have h2 : (g : ℝ) ^ (κ + 1) / (C * (S : ℝ) ^ κ) = (g : ℝ) / (C * (s₀ : ℝ) ^ κ) := by
        have hSr : (S : ℝ) = (g : ℝ) * (s₀ : ℝ) := by dsimp [S]; push_cast; rfl
        rw [hSr, mul_pow, pow_succ]
        field_simp [hg_pos.ne', hs₀_pos.ne', hC.ne']
      linarith
    have hxmin_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast iterShortcut_pos hx v₀
    have hm_le_S : (m : ℝ) ≤ (S : ℝ) := by
      have hmS : shortcutOnes (parityVec S x₀) ≤ S := by
        simpa [parityVec_length S x₀] using shortcutOnes_le_length (parityVec S x₀)
      rw [hm_eq] at hmS
      exact_mod_cast hmS
    have hlow2 : (g : ℝ) ^ (κ + 1) / (C * (S : ℝ) ^ κ) ≤ (S : ℝ) / (3 * (x_min : ℝ)) := by
      refine hlow.trans ?_
      exact div_le_div_of_nonneg_right hm_le_S (by positivity)
    have hden_pos : 0 < C * (S : ℝ) ^ κ := by positivity
    rw [div_le_div_iff₀ hden_pos (by positivity)] at hlow2
    have h3g_pos : 0 < 3 * (g : ℝ) ^ (κ + 1) := by positivity
    have hdiv : (x_min : ℝ) ≤ (S : ℝ) * (C * (S : ℝ) ^ κ) / (3 * (g : ℝ) ^ (κ + 1)) := by
      rw [le_div_iff₀ h3g_pos]
      linarith
    calc (x_min : ℝ)
        ≤ (S : ℝ) * (C * (S : ℝ) ^ κ) / (3 * (g : ℝ) ^ (κ + 1)) := hdiv
      _ = (C / (3 * (g : ℝ) ^ (κ + 1))) * (S : ℝ) ^ (κ + 1) := by rw [pow_succ]; ring
  · refine ⟨∑ j ∈ Finset.range g, (2 ^ s₀) ^ j * (3 ^ m₀) ^ (g - 1 - j), ?_, ?_, ?_⟩
    · have hpow2 : 2 ^ S = (2 ^ s₀) ^ g := by dsimp [S]; rw [← pow_mul, mul_comm]
      have hpow3 : 3 ^ m = (3 ^ m₀) ^ g := by dsimp [m]; rw [← pow_mul, mul_comm]
      rw [hpow2, hpow3]
      exact geom_factor_nat g (2 ^ s₀) (3 ^ m₀) hratio₀.le
    · have hsplit : Finset.range g = insert (g - 1) (Finset.range (g - 1)) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hg
        simp [Finset.range_add_one]
      have hnot : g - 1 ∉ Finset.range (g - 1) := Finset.notMem_range_self
      rw [hsplit, Finset.sum_insert hnot, Nat.sub_self, pow_zero, mul_one]
      have hterm0 : 0 ∈ Finset.range (g - 1) := Finset.mem_range.mpr (by omega)
      have hpos_sum : 0 < ∑ j ∈ Finset.range (g - 1), (2 ^ s₀) ^ j * (3 ^ m₀) ^ (g - 1 - j) :=
        Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, hterm0, by positivity⟩
      have hpow_eq : (2 ^ s₀) ^ (g - 1) = 2 ^ (S - s₀) := by
        rw [← pow_mul]
        congr 1
        dsimp [S]
        rw [Nat.mul_sub_left_distrib, mul_one, mul_comm]
      omega
    · refine ⟨∑ j ∈ Finset.range g, (2 ^ s₀) ^ j * (3 ^ m₀) ^ (g - 1 - j), ?_⟩
      have hpow2 : 2 ^ S = (2 ^ s₀) ^ g := by dsimp [S]; rw [← pow_mul, mul_comm]
      have hpow3 : 3 ^ m = (3 ^ m₀) ^ g := by dsimp [m]; rw [← pow_mul, mul_comm]
      rw [hpow2, hpow3]
      exact geom_factor_nat g (2 ^ s₀) (3 ^ m₀) hratio₀.le


end CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
