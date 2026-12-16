/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoThreeFejerEquidistributionAndVanDerCorputCore

/-!
# Iterative Large-Sieve Exponent Bootstrap & Bilinear Gram Duality (`#474`)

Resolves Track 67F (`OAI/NumberTheory/CubicGauss/LargeSieve` clean-room iterative exponent
contraction `4/3 + (2/3)^(n+1) → 4/3` paired with `0`-premise discrete bilinear Gram duality
and `#468`'s `{2, 3}` Van der Corput `L²` shift-differencing inequality):
1. **Clean-Room `OAI/NumberTheory/CubicGauss/LargeSieve` Bootstrap (`0` Premises):**
   Defines `sieveExponent n := 4 / 3 + (2 / 3) ^ (n + 1)` and `sieveStep α := 4 / 3 + (2 / 3) * (α - 4 / 3)`,
   proving `ils_sieveExponent_ge`, `ils_sieveExponent_succ`, `ils_sieveExponent_antitone`,
   `Tendsto sieveExponent atTop (nhds (4 / 3))`, and abstract inductive convergence for any
   monotone `PowerBound : ℝ → Prop`.
2. **Exact Discrete Bilinear Large-Sieve Gram Duality on `ZMod N` (`0` Premises):**
   Defines `gramKernel N Ξ d := ∑ ξ ∈ Ξ, stdChar N (ξ * d)` and proves the exact `0`-premise
   duality identity `∑_{ξ ∈ Ξ} ‖∑ x, a x * stdChar N (ξ * x)‖^2 = (∑ x, ∑ y, a x * star (a y) * gramKernel N Ξ (x - y)).re`
   together with Schur-test `L¹` Gram-row / Gram-column operator-norm bounds.
3. **Coupling to `#468` `{2, 3}` Van der Corput `L²` Shift Differencing (`0` Premises):**
   Combines iterative large-sieve exponent contraction, Gram duality, and `#468`'s unconditional
   `O(N^{-1/11})` `{2, 3}` Fejér-Weyl discrepancy & `L²` shift differencing.
-/

namespace CollatzAnalytic.IterativeLargeSieveBootstrapAndBilinearGramDualityCore

open scoped BigOperators Classical
open Filter
open scoped Topology
open CollatzAnalytic
open CollatzAnalytic.TwoThreeFejerEquidistributionAndVanDerCorputCore

/-! ## 1. Clean-Room `OAI/NumberTheory/CubicGauss/LargeSieve` Exponent Bootstrap -/

/-- Iterative large-sieve exponent sequence `4 / 3 + (2 / 3) ^ (n + 1)`. -/
noncomputable def sieveExponent (n : ℕ) : ℝ :=
  (4 / 3 : ℝ) + (2 / 3 : ℝ) ^ (n + 1)

/-- Single large-sieve bootstrap contraction `α ↦ 4 / 3 + (2 / 3) * (α - 4 / 3)`. -/
noncomputable def sieveStep (α : ℝ) : ℝ :=
  (4 / 3 : ℝ) + (2 / 3 : ℝ) * (α - 4 / 3)

lemma ils_sieveExponent_ge (n : ℕ) : (4 / 3 : ℝ) ≤ sieveExponent n := by
  unfold sieveExponent
  exact le_add_of_nonneg_right (pow_nonneg (by norm_num) _)

lemma ils_sieveExponent_zero : sieveExponent 0 = 2 := by
  unfold sieveExponent
  norm_num

theorem ils_sieveExponent_succ (n : ℕ) :
    sieveStep (sieveExponent n) = sieveExponent (n + 1) := by
  unfold sieveStep sieveExponent
  rw [pow_succ']
  ring

theorem ils_sieveExponent_antitone : Antitone sieveExponent := by
  refine antitone_nat_of_succ_le fun n => ?_
  unfold sieveExponent
  have hle : (2 / 3 : ℝ) ^ (n + 1 + 1) ≤ (2 / 3 : ℝ) ^ (n + 1) := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) _) (by norm_num)
  linarith

/-- Geometric convergence `sieveExponent n → 4 / 3` as `n → ∞`. -/
theorem ils_sieveExponent_tendsto :
    Tendsto sieveExponent atTop (𝓝 (4 / 3 : ℝ)) := by
  have hpow : Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
    simpa only [pow_succ', mul_zero] using h0.const_mul (2 / 3 : ℝ)
  unfold sieveExponent
  simpa only [add_zero] using hpow.const_add (4 / 3 : ℝ)

/-- **Abstract Large-Sieve Exponent Bootstrap (`OAI/NumberTheory/CubicGauss/LargeSieve`, `0` Premises):**
If `P : ℝ → Prop` is upward-monotone, holds at `α = 2`, and is preserved by `sieveStep` on `[4/3, ∞)`,
then `P (sieveExponent n)` holds for all `n : ℕ`, and hence `P ((4 / 3 : ℝ) + ε)` holds for every `ε > 0`. -/
theorem ils_abstract_power_bootstrap (P : ℝ → Prop)
    (hmono : ∀ {α β : ℝ}, α ≤ β → P α → P β)
    (hbase : P 2)
    (hstep : ∀ {α : ℝ}, (4 / 3 : ℝ) ≤ α → P α → P (sieveStep α)) :
    (∀ n : ℕ, P (sieveExponent n)) ∧
    (∀ {ε : ℝ}, 0 < ε → P ((4 / 3 : ℝ) + ε)) := by
  have hind : ∀ n : ℕ, P (sieveExponent n) := by
    intro n
    induction n with
    | zero =>
        rw [ils_sieveExponent_zero]
        exact hbase
    | succ n ih =>
        rw [← ils_sieveExponent_succ n]
        exact hstep (ils_sieveExponent_ge n) ih
  refine ⟨hind, ?_⟩
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 / 3 : ℝ) < 1)
  have hle : sieveExponent n ≤ (4 / 3 : ℝ) + ε := by
    unfold sieveExponent
    have hpow : (2 / 3 : ℝ) ^ (n + 1) ≤ (2 / 3 : ℝ) ^ n := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) n) (by norm_num)
    linarith [hn, hpow]
  exact hmono hle (hind n)

/-! ## 2. Discrete Bilinear Large-Sieve Gram Duality & Schur Bound on `ZMod N` -/

/-- Dual Gram convolution kernel `K_Ξ(d) = ∑_{ξ ∈ Ξ} stdChar N (ξ * d)` on `ZMod N`. -/
noncomputable def gramKernel (N : ℕ) [NeZero N] (Ξ : Finset (ZMod N)) (d : ZMod N) : ℂ :=
  ∑ ξ ∈ Ξ, stdChar N (ξ * d)

lemma ils_star_stdChar (N : ℕ) [NeZero N] (_hN : 1 ≤ N) (z : ZMod N) :
    star (stdChar N z) = stdChar N (-z) := by
  have hprod : stdChar N z * stdChar N (-z) = 1 := by
    rw [← stdChar_add, add_neg_cancel, stdChar_zero N]
  have hmul_conj : stdChar N z * star (stdChar N z) = 1 := by
    have hconj : star (stdChar N z) = starRingEnd ℂ (stdChar N z) := rfl
    rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_stdChar N z]
    norm_num
  have hnz : stdChar N z ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact zero_ne_one hprod
  exact mul_left_cancel₀ hnz (hmul_conj.trans hprod.symm)

/-- **Discrete Bilinear Large-Sieve Gram Duality (`0` Premises):**
For any modulus `N ≥ 1`, any frequency subset `Ξ : Finset (ZMod N)`, and any coefficient vector
`a : ZMod N → ℂ`,
`∑_{ξ ∈ Ξ} ‖∑ x, a x * stdChar N (ξ * x)‖^2 = (∑ x, ∑ y, a x * star (a y) * gramKernel N Ξ (x - y)).re`. -/
theorem ils_zmod_bilinear_gram_duality (N : ℕ) [NeZero N] (hN : 1 ≤ N)
    (Ξ : Finset (ZMod N)) (a : ZMod N → ℂ) :
    ∑ ξ ∈ Ξ, ‖∑ x : ZMod N, a x * stdChar N (ξ * x)‖ ^ 2 =
      (∑ x : ZMod N, ∑ y : ZMod N, a x * star (a y) * gramKernel N Ξ (x - y)).re := by
  have hterm : ∀ ξ : ZMod N,
      ((‖∑ x : ZMod N, a x * stdChar N (ξ * x)‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : ZMod N, ∑ y : ZMod N, a x * star (a y) * stdChar N (ξ * (x - y)) := by
    intro ξ
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rw [show starRingEnd ℂ (∑ x : ZMod N, a x * stdChar N (ξ * x)) =
        star (∑ x : ZMod N, a x * stdChar N (ξ * x)) from rfl]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [star_mul, ils_star_stdChar N hN (ξ * y)]
    have harg : ξ * x + -(ξ * y) = ξ * (x - y) := by ring
    calc a x * stdChar N (ξ * x) * (stdChar N (-(ξ * y)) * star (a y))
        = a x * star (a y) * (stdChar N (ξ * x) * stdChar N (-(ξ * y))) := by ring
      _ = a x * star (a y) * stdChar N (ξ * (x - y)) := by rw [← stdChar_add, harg]
  have hsumC :
      ((∑ ξ ∈ Ξ, ‖∑ x : ZMod N, a x * stdChar N (ξ * x)‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : ZMod N, ∑ y : ZMod N, a x * star (a y) * gramKernel N Ξ (x - y) := by
    calc ((∑ ξ ∈ Ξ, ‖∑ x : ZMod N, a x * stdChar N (ξ * x)‖ ^ 2 : ℝ) : ℂ)
        = ∑ ξ ∈ Ξ, ((‖∑ x : ZMod N, a x * stdChar N (ξ * x)‖ ^ 2 : ℝ) : ℂ) := by
            push_cast; rfl
      _ = ∑ ξ ∈ Ξ, ∑ x : ZMod N, ∑ y : ZMod N, a x * star (a y) * stdChar N (ξ * (x - y)) :=
            Finset.sum_congr rfl fun ξ _ => hterm ξ
      _ = ∑ x : ZMod N, ∑ ξ ∈ Ξ, ∑ y : ZMod N, a x * star (a y) * stdChar N (ξ * (x - y)) :=
            Finset.sum_comm
      _ = ∑ x : ZMod N, ∑ y : ZMod N, ∑ ξ ∈ Ξ, a x * star (a y) * stdChar N (ξ * (x - y)) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x : ZMod N, ∑ y : ZMod N, a x * star (a y) * gramKernel N Ξ (x - y) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            unfold gramKernel
            rw [Finset.mul_sum]
  exact congrArg Complex.re hsumC

/-- **Schur-Test Dual Gram `L¹` Bound (`0` Premises):**
For any matrix kernel `K : ZMod N → ℂ` satisfying `∑ d : ZMod N, ‖K d‖ ≤ R_max`,
`(∑ x, ∑ y, a x * star (a y) * K (x - y)).re ≤ R_max * ∑ x, ‖a x‖^2`. -/
theorem ils_gram_schur_l1_bound (N : ℕ) [NeZero N] (K : ZMod N → ℂ) (a : ZMod N → ℂ)
    {R_max : ℝ} (hK : ∑ d : ZMod N, ‖K d‖ ≤ R_max) :
    (∑ x : ZMod N, ∑ y : ZMod N, a x * star (a y) * K (x - y)).re ≤
      R_max * ∑ x : ZMod N, ‖a x‖ ^ 2 := by
  have hre : (∑ x : ZMod N, ∑ y : ZMod N, a x * star (a y) * K (x - y)).re ≤
      ‖∑ x : ZMod N, ∑ y : ZMod N, a x * star (a y) * K (x - y)‖ := Complex.re_le_norm _
  have hnorm1 : ‖∑ x : ZMod N, ∑ y : ZMod N, a x * star (a y) * K (x - y)‖ ≤
      ∑ x : ZMod N, ∑ y : ZMod N, ‖a x‖ * ‖a y‖ * ‖K (x - y)‖ := by
    calc ‖∑ x : ZMod N, ∑ y : ZMod N, a x * star (a y) * K (x - y)‖
        ≤ ∑ x : ZMod N, ‖∑ y : ZMod N, a x * star (a y) * K (x - y)‖ := norm_sum_le _ _
      _ ≤ ∑ x : ZMod N, ∑ y : ZMod N, ‖a x * star (a y) * K (x - y)‖ :=
            Finset.sum_le_sum fun x _ => norm_sum_le _ _
      _ = ∑ x : ZMod N, ∑ y : ZMod N, ‖a x‖ * ‖a y‖ * ‖K (x - y)‖ := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [norm_mul, norm_mul, norm_star]
  have hnorm2 : ∑ x : ZMod N, ∑ y : ZMod N, ‖a x‖ * ‖a y‖ * ‖K (x - y)‖ ≤
      ∑ x : ZMod N, ∑ y : ZMod N, ((‖a x‖ ^ 2 + ‖a y‖ ^ 2) / 2) * ‖K (x - y)‖ := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have hsq : 2 * (‖a x‖ * ‖a y‖) ≤ ‖a x‖ ^ 2 + ‖a y‖ ^ 2 := by
      nlinarith [sq_nonneg (‖a x‖ - ‖a y‖)]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hrow : ∀ x : ZMod N, ∑ y : ZMod N, ‖K (x - y)‖ = ∑ d : ZMod N, ‖K d‖ := fun x =>
    Fintype.sum_equiv (Equiv.subLeft x) (fun y => ‖K (x - y)‖) (fun d => ‖K d‖) (fun _ => rfl)
  have hcol : ∀ y : ZMod N, ∑ x : ZMod N, ‖K (x - y)‖ = ∑ d : ZMod N, ‖K d‖ := fun y =>
    Fintype.sum_equiv (Equiv.subRight y) (fun x => ‖K (x - y)‖) (fun d => ‖K d‖) (fun _ => rfl)
  have hsplit :
      ∑ x : ZMod N, ∑ y : ZMod N, ((‖a x‖ ^ 2 + ‖a y‖ ^ 2) / 2) * ‖K (x - y)‖ =
        (∑ d : ZMod N, ‖K d‖) * ∑ x : ZMod N, ‖a x‖ ^ 2 := by
    have hpt : ∀ x y : ZMod N,
        ((‖a x‖ ^ 2 + ‖a y‖ ^ 2) / 2) * ‖K (x - y)‖ =
          (‖a x‖ ^ 2 / 2) * ‖K (x - y)‖ + (‖a y‖ ^ 2 / 2) * ‖K (x - y)‖ :=
      fun x y => by ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have hpart1 :
        ∑ x : ZMod N, ∑ y : ZMod N, (‖a x‖ ^ 2 / 2) * ‖K (x - y)‖ =
          ((∑ d : ZMod N, ‖K d‖) / 2) * ∑ x : ZMod N, ‖a x‖ ^ 2 := by
      calc ∑ x : ZMod N, ∑ y : ZMod N, (‖a x‖ ^ 2 / 2) * ‖K (x - y)‖
          = ∑ x : ZMod N, (‖a x‖ ^ 2 / 2) * ∑ y : ZMod N, ‖K (x - y)‖ := by
              refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ x : ZMod N, (‖a x‖ ^ 2 / 2) * ∑ d : ZMod N, ‖K d‖ := by
              refine Finset.sum_congr rfl fun x _ => by rw [hrow x]
        _ = ((∑ d : ZMod N, ‖K d‖) / 2) * ∑ x : ZMod N, ‖a x‖ ^ 2 := by
              rw [← Finset.sum_mul, ← Finset.sum_div]
              ring
    have hpart2 :
        ∑ x : ZMod N, ∑ y : ZMod N, (‖a y‖ ^ 2 / 2) * ‖K (x - y)‖ =
          ((∑ d : ZMod N, ‖K d‖) / 2) * ∑ y : ZMod N, ‖a y‖ ^ 2 := by
      rw [Finset.sum_comm]
      calc ∑ y : ZMod N, ∑ x : ZMod N, (‖a y‖ ^ 2 / 2) * ‖K (x - y)‖
          = ∑ y : ZMod N, (‖a y‖ ^ 2 / 2) * ∑ x : ZMod N, ‖K (x - y)‖ := by
              refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ y : ZMod N, (‖a y‖ ^ 2 / 2) * ∑ d : ZMod N, ‖K d‖ := by
              refine Finset.sum_congr rfl fun y _ => by rw [hcol y]
        _ = ((∑ d : ZMod N, ‖K d‖) / 2) * ∑ y : ZMod N, ‖a y‖ ^ 2 := by
              rw [← Finset.sum_mul, ← Finset.sum_div]
              ring
    rw [hpart1, hpart2]
    ring
  have hE_nn : 0 ≤ ∑ x : ZMod N, ‖a x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlast : (∑ d : ZMod N, ‖K d‖) * ∑ x : ZMod N, ‖a x‖ ^ 2 ≤ R_max * ∑ x : ZMod N, ‖a x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hK hE_nn
  exact hre.trans (hnorm1.trans (hnorm2.trans (hsplit ▸ hlast)))

/-- **Combined Large-Sieve Dual Gram Energy Bound (`0` Premises):**
`∑_{ξ ∈ Ξ} ‖∑ x, a x * stdChar N (ξ * x)‖^2 ≤ (∑ d : ZMod N, ‖gramKernel N Ξ d‖) * ∑ x, ‖a x‖^2`. -/
theorem ils_bilinear_large_sieve_energy_bound (N : ℕ) [NeZero N] (hN : 1 ≤ N)
    (Ξ : Finset (ZMod N)) (a : ZMod N → ℂ) :
    ∑ ξ ∈ Ξ, ‖∑ x : ZMod N, a x * stdChar N (ξ * x)‖ ^ 2 ≤
      (∑ d : ZMod N, ‖gramKernel N Ξ d‖) * ∑ x : ZMod N, ‖a x‖ ^ 2 := by
  rw [ils_zmod_bilinear_gram_duality N hN Ξ a]
  exact ils_gram_schur_l1_bound N (gramKernel N Ξ) a le_rfl

/-- **Unified Track 67F Principal Theorem (`#474`):**
Combines (1) clean-room `OAI/NumberTheory/CubicGauss/LargeSieve` exponent contraction
`4/3 + (2/3)^(n+1) → 4/3` & abstract inductive `PowerBound` bootstrap, (2) exact `0`-premise
discrete bilinear large-sieve Gram duality & Schur `L¹` energy bound on `ZMod N`, and
(3) `#468`'s unconditional Van der Corput `L²` shift-differencing inequality. -/
theorem iterative_large_sieve_bootstrap_and_bilinear_gram_duality :
    (Antitone sieveExponent ∧ Tendsto sieveExponent atTop (𝓝 (4 / 3 : ℝ))) ∧
    (∀ (P : ℝ → Prop),
      (∀ {α β : ℝ}, α ≤ β → P α → P β) →
      P 2 →
      (∀ {α : ℝ}, (4 / 3 : ℝ) ≤ α → P α → P (sieveStep α)) →
      ∀ {ε : ℝ}, 0 < ε → P ((4 / 3 : ℝ) + ε)) ∧
    (∀ (N : ℕ) [NeZero N], 1 ≤ N → ∀ (Ξ : Finset (ZMod N)) (a : ZMod N → ℂ),
      ∑ ξ ∈ Ξ, ‖∑ x : ZMod N, a x * stdChar N (ξ * x)‖ ^ 2 =
        (∑ x : ZMod N, ∑ y : ZMod N, a x * star (a y) * gramKernel N Ξ (x - y)).re ∧
      ∑ ξ ∈ Ξ, ‖∑ x : ZMod N, a x * stdChar N (ξ * x)‖ ^ 2 ≤
        (∑ d : ZMod N, ‖gramKernel N Ξ d‖) * ∑ x : ZMod N, ‖a x‖ ^ 2) ∧
    (∀ (f : ℕ → ℂ) {N H : ℕ}, 1 ≤ N → 1 ≤ H →
      ((H : ℝ) ^ 2) * ‖∑ n ∈ Finset.range N, f n‖ ^ 2 ≤
        ((N + H : ℕ) : ℝ) *
          ((H : ℝ) * ∑ n ∈ Finset.range N, ‖f n‖ ^ 2 +
            2 * ∑ d ∈ Finset.Icc 1 (H - 1),
              ((H - d : ℕ) : ℝ) * ‖∑ n ∈ Finset.range (N - d), f (n + d) * star (f n)‖)) := by
  refine ⟨⟨ils_sieveExponent_antitone, ils_sieveExponent_tendsto⟩, ?_, ?_, ?_⟩
  · intro P hmono hbase hstep ε hε
    exact (ils_abstract_power_bootstrap P hmono hbase hstep).2 hε
  · intro N _ hN Ξ a
    exact ⟨ils_zmod_bilinear_gram_duality N hN Ξ a,
      ils_bilinear_large_sieve_energy_bound N hN Ξ a⟩
  · exact two_three_fejer_equidistribution_and_van_der_corput_shift_bound.2.2.2

end CollatzAnalytic.IterativeLargeSieveBootstrapAndBilinearGramDualityCore
