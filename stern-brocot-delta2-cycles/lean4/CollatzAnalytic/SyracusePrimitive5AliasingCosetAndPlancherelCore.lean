/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracusePrimitive5AliasingAndCosetBase
import CollatzAnalytic.SyracusePrimitive5CosetExtremalBase
import CollatzAnalytic.SyracusePrimitive5PlancherelBase
import CollatzAnalytic.P5TwinFourChainAndFeketeCertBase
import CollatzAnalytic.SyracusePrimitiveAliasingAndCosetBase
import CollatzAnalytic.SyracusePlancherelAutocorrelationBase
import Mathlib.Tactic

/-!
# 5-Adic Syracuse Aliasing, 20-Mode Coset Operator Norm, and Plancherel Core (`SB #756`)

Unconditional, zero-axiom umbrella bundle uniting Wave 133 (`SB #756`):
1. **5-Adic Primitive Parseval Aliasing and 20-Mode Coset Toeplitz Bounds**
   (`SyracusePrimitive5AliasingAndCosetBase`):
   exact primitive Parseval aliasing identity, strict negative bias, asymptotic limit
   `cTwoP 5 α`, diagonal-times-Hadamard flat output, 4-point quarter-circle average
   `coset20_avg_a_r_eq`, Toeplitz dominance at `θ₀ = 0`, universal bounds
   `1 < sigmaPlus5 α < √5`, and `1 < cTwoP 5 (twinRootS 5) < sigmaPlus5Sq (twinRootS 5) < 5`.
2. **20-Mode Coset Extremality, `ℓ²` Operator Norm, and Asymptotic Sharpness**
   (`SyracusePrimitive5CosetExtremalBase`):
   bijective 20-mode coset partition, zero-sum range decomposition of `G_{M, c}^{(5)}`,
   4×4 Hermitian Toeplitz quadratic form, sharp coset bound `≤ sigmaPlus5Sq α`,
   global `ℓ²` operator norm bound `≤ sigmaPlus5 α`, and asymptotic sharpness as `M → ∞`.
3. **5-Adic Zero-Leakage Plancherel and Real-Cone Pullback Blowup**
   (`SyracusePrimitive5PlancherelBase`):
   `subH5Pow` (`|H_{M+1}^{(5)}| = 5^M`), zero non-primitive leakage (`5 ∣ m'`), fourfold
   quartic-character symmetry `u(m' + 5^M) = u(m')`, coupling-action equivalence, exact
   Parseval `L^2` and Plancherel `L^4`, fibre-coset autocorrelation symmetry/sum/kurtosis
   formulas, and real-cone pullback blowup (`L^2 = 5/2`, `L^4 = 65/128`, kurtosis
   `(13/10) * 5^(M - 1)` for all `M ≥ 2`).
4. **Multi-foil separation and concrete non-vacuity witnesses**:
   contrasting `p = 5` (super-`L^2` at `s_*(5)` and `α = 1`, 4-fold symmetry, kurtosis
   `(13/10) * 5^(M - 1)`) against `p = 3` (sub-`L^2` at `s_*(5)`, exact critical `L^2`
   boundary `cTwoP 3 1 = 1` with `sigmaPlusSq 1 = 85/63 < 3`, 2-fold symmetry, kurtosis
   `(1/2) * 3^(M - 1)`) and `p = 7` (dead coset `ord_7(2) = 3 < 6`, Fekete floor `0`),
   plus explicit `M = 2`, `α ∈ {twinRootS 5, 1}`, `c ∈ {1, 2, -1}`, and literal integer cycle
   witnesses (`5x + 1`, `5x + 3`, `5x - 1`, `3x + 1`, `3x + 5`, `3x - 1`).

Attribution: explicitly credits `rStation` `collatz_489` and `collatz_491` by `cassian_mahler`
for the prose `5x + 1` Kontorovich-Lagarias lower exponent `≥ s_*(5)` (explicitly leaving open
`p5_twin Q1` and the forward upper exponent `< 1`).
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
Zero `sorry`, zero `native_decide`, zero `maxHeartbeats`, zero `MeasureTheory`, zero `Padic`.
-/

namespace CollatzAnalytic

open Finset Filter Topology
open scoped BigOperators
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.TwinRootElementaryBoundsBase

/-! ## Section 1: Multi-Foil Separation & Concrete Non-Vacuity Witnesses -/

/-- Foil theorem separating `p = 5`, `p = 3`, and `p = 7` across variance constants,
asymptotic coset operator norms, symmetry orders, real-cone kurtosis blowup, and dead cosets:
- At `α = twinRootS 5`: `cTwoP 3 (twinRootS 5) < 1 < cTwoP 5 (twinRootS 5) < sigmaPlus5Sq (twinRootS 5) < 5`.
- At `α = 1`: exact `p = 3` critical `L^2` boundary `cTwoP 3 1 = 1 < 5/3 = cTwoP 5 1`,
  `sigmaPlusSq 1 = 85/63 < 3`, and `sigmaPlus5Sq 1 < 5`.
- Symmetry and kurtosis: 4-fold vs 2-fold symmetry, and `(1/2) * 3^(M-1) < (13/10) * 5^(M-1)`
  for all `M ≥ 2`.
- `p = 7` dead coset: `orderOf (2 : ZMod (7 ^ 1)) = 3`, zero minimum density, zero Fekete floor. -/
theorem sb756_foil_p5_vs_p3_spectral_and_kurtosis :
    -- p = 5 vs p = 3 at α = twinRootS 5 (super-L^2 vs sub-L^2)
    (cTwoP 3 (twinRootS 5) < 1 ∧
      1 < cTwoP 5 (twinRootS 5) ∧
      cTwoP 5 (twinRootS 5) < sigmaPlus5Sq (twinRootS 5) ∧
      sigmaPlus5Sq (twinRootS 5) < 5 ∧
      1 < sigmaPlus5 (twinRootS 5) ∧ sigmaPlus5 (twinRootS 5) < Real.sqrt 5 ∧
      1 < sigmaPlus (twinRootS 5) ∧ sigmaPlus (twinRootS 5) < Real.sqrt 3) ∧
    -- p = 5 vs p = 3 at α = 1 (cTwoP 3 1 = 1 critical boundary vs cTwoP 5 1 = 5/3)
    (cTwoP 3 1 = 1 ∧ cTwoP 5 1 = 5 / 3 ∧ cTwoP 3 1 < cTwoP 5 1 ∧
      sigmaPlusSq 1 = 85 / 63 ∧ 1 < sigmaPlusSq 1 ∧ sigmaPlusSq 1 < 3 ∧
      1 < sigmaPlus5 (1 : ℝ) ∧ sigmaPlus5 (1 : ℝ) < Real.sqrt 5 ∧
      sigmaPlus5Sq (1 : ℝ) < 5) ∧
    -- 4-fold vs 2-fold symmetry
    ((∀ M : ℕ, 2 ≤ M → ∀ δ : ℕ → ℝ, ∀ m' : ℕ,
        syracusePreSpectrum5 M δ (m' + 5 ^ M) = syracusePreSpectrum5 M δ m') ∧
      (∀ M : ℕ, 2 ≤ M → ∀ δ : ℕ → ℝ, ∀ m' : ℕ,
        syracusePreSpectrum M δ (m' + 3 ^ M) = syracusePreSpectrum M δ m')) ∧
    -- Real-cone pullback kurtosis blowup: (13/10) * 5^(M - 1) vs (1/2) * 3^(M - 1)
    (∀ M : ℕ, 2 ≤ M →
      kurtosisPre2_5 M (fun w => (chi5Pow (M + 1) 1 ((5 * w + 1) % 5 ^ (M + 1))).re) =
        (13 / 10 : ℝ) * (5 : ℝ) ^ (M - 1) ∧
      kurtosisPre2 M (fun w => (chi3Pow (M + 1) 1 ((3 * w + 1) % 3 ^ (M + 1))).re) =
        (1 / 2 : ℝ) * (3 : ℝ) ^ (M - 1) ∧
      (1 / 2 : ℝ) * (3 : ℝ) ^ (M - 1) < (13 / 10 : ℝ) * (5 : ℝ) ^ (M - 1)) ∧
    -- p = 7 dead coset foil
    (let _ : NeZero (7 ^ 1) := ⟨by decide⟩;
      orderOf (2 : ZMod (7 ^ 1)) = 3 ∧
      minSyracuseDensity 7 1 (twinRootS 5) 1 = 0 ∧
      feketeKrasikovFloor 7 (twinRootS 5) = 0) := by
  have hs_pos : 0 < twinRootS 5 := (twinRoot_spec (p := 5) (by decide)).1
  have hz_br : (6368 / 10000 : ℝ) < (2 : ℝ) ^ (-twinRootS 5) ∧
      (2 : ℝ) ^ (-twinRootS 5) < (6370 / 10000 : ℝ) := p5_twin_z_star_bracket
  have hc2_3_twin : cTwoP 3 (twinRootS 5) < 1 := by
    unfold cTwoP
    rw [div_lt_one (by linarith [hz_br.1])]
    linarith [hz_br.1]
  have hp5_twin := p5_twin_c2_lt_sigma_plus5_sq_lt_five
  have hsp5_twin := syracuse_sigma_plus5_strict_bounds hs_pos
  have hsp3_twin := syracuse_sigma_plus_strict_bounds hs_pos
  have h2m1 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one]; norm_num
  have hc2_3_1 : cTwoP 3 1 = 1 := by unfold cTwoP; rw [h2m1]; norm_num
  have hc2_5_1 : cTwoP 5 1 = 5 / 3 := by unfold cTwoP; rw [h2m1]; norm_num
  have hsq3_1 : sigmaPlusSq 1 = 85 / 63 := by unfold sigmaPlusSq; dsimp only; rw [h2m1]; norm_num
  have hsp5_1 := syracuse_sigma_plus5_strict_bounds (by norm_num : (0 : ℝ) < 1)
  have hsq5_1_lt : sigmaPlus5Sq (1 : ℝ) < 5 := by
    have hlt := hsp5_1.2; have h1 := hsp5_1.1
    unfold sigmaPlus5 at hlt h1
    have hnn : 0 ≤ sigmaPlus5Sq (1 : ℝ) := by
      by_contra hneg; push Not at hneg
      have h0 : Real.sqrt (sigmaPlus5Sq (1 : ℝ)) = 0 := Real.sqrt_eq_zero'.mpr hneg.le
      linarith
    nlinarith [Real.sq_sqrt hnn, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have h7_ord : let _ : NeZero (7 ^ 1) := ⟨by decide⟩; orderOf (2 : ZMod (7 ^ 1)) = 3 := by
    let _ : NeZero (7 ^ 1) := ⟨by decide⟩
    have hpow3 : (2 : ZMod (7 ^ 1)) ^ 3 = 1 := by decide
    have hne1 : (2 : ZMod (7 ^ 1)) ^ 1 ≠ 1 := by decide
    have hne2 : (2 : ZMod (7 ^ 1)) ^ 2 ≠ 1 := by decide
    have hdvd : orderOf (2 : ZMod (7 ^ 1)) ∣ 3 := orderOf_dvd_of_pow_eq_one hpow3
    have hle : orderOf (2 : ZMod (7 ^ 1)) ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < orderOf (2 : ZMod (7 ^ 1)) := Nat.pos_of_dvd_of_pos hdvd (by decide)
    interval_cases h : orderOf (2 : ZMod (7 ^ 1))
    · exact absurd (by simpa [h] using pow_orderOf_eq_one (2 : ZMod (7 ^ 1))) hne1
    · exact absurd (by simpa [h] using pow_orderOf_eq_one (2 : ZMod (7 ^ 1))) hne2
    · rfl
  have hsep := p5_four_regime_and_p7_separation
  refine ⟨⟨hc2_3_twin, hp5_twin.1, hp5_twin.2.1, hp5_twin.2.2,
      hsp5_twin.1, hsp5_twin.2, hsp3_twin.1, hsp3_twin.2⟩,
    ⟨hc2_3_1, hc2_5_1, by linarith, hsq3_1, by linarith, by linarith,
      hsp5_1.1, hsp5_1.2, hsq5_1_lt⟩,
    ⟨fun M hM δ m' => fourfold_symmetry5 M hM δ m',
      fun M hM δ m' => quadratic_symmetry M hM δ m'⟩,
    fun M hM => ⟨(real_cone_pullback_blowup5 M hM).2.2.2.2.2,
      (real_cone_pullback_blowup M hM).2.2.2,
      by have hpow : (3 : ℝ) ^ (M - 1) ≤ (5 : ℝ) ^ (M - 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
         have hpos : (0 : ℝ) < (5 : ℝ) ^ (M - 1) := by positivity
         linarith⟩,
    ⟨h7_ord, hsep.2.2.2.1, hsep.2.2.2.2⟩⟩

/-- Concrete non-vacuity witnesses for `M = 2`, `α ∈ {twinRootS 5, 1}`, `c ∈ {1, 2, -1}`,
a nonzero extremal test vector in `primModes5Pow 2`, real-cone kurtosis at `M = 2, 3, 4`,
and literal integer cycle foils (`5x + 1`, `5x + 3`, `5x - 1`, `3x + 1`, `3x + 5`, `3x - 1`). -/
theorem sb756_nonvacuity_witnesses :
    -- Concrete M = 2 membership and subgroup cardinality
    (1 ∈ unitMod5Pow 1 ∧ 1 ∈ primModes5Pow 2 ∧ 1 ∈ primModes5Pow 3 ∧
      1 ∈ subH5Pow 2 ∧ (subH5Pow 2).card = 25) ∧
    -- α = twinRootS 5 and α = 1 negative aliasing bias at M = 2
    ((0 < twinRootS 5 ∧ twinRootS 5 < 1) ∧
      (∀ M : ℕ, M = 2 →
        5 * ((16 * (5 : ℝ) ^ (M - 1))⁻¹ *
          ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' (twinRootS 5)‖ ^ 2) -
          cTwoP 5 (twinRootS 5) < 0) ∧
      (∀ M : ℕ, M = 2 →
        5 * ((16 * (5 : ℝ) ^ (M - 1))⁻¹ *
          ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' 1‖ ^ 2) - cTwoP 5 1 < 0)) ∧
    -- Nonzero test vector e_1 evaluated at c = 1, 2, -1 and α = twinRootS 5, 1
    (let f1 : ℕ → ℂ := fun m => if m = 1 then 1 else 0;
      0 < ∑ m ∈ primModes5Pow 2, ‖f1 m‖ ^ 2 ∧
      ∀ c ∈ ({1, 2, -1} : Finset ℤ), ¬ ((5 : ℤ) ∣ c) ∧
        (∑ m' ∈ primModes5Pow 3,
          ‖∑ m ∈ primModes5Pow 2, syracuseStepOperatorMatrix5 2 c (twinRootS 5) m' m * f1 m‖ ^ 2 ≤
          sigmaPlus5Sq (twinRootS 5) * ∑ m ∈ primModes5Pow 2, ‖f1 m‖ ^ 2) ∧
        (∑ m' ∈ primModes5Pow 3,
          ‖∑ m ∈ primModes5Pow 2, syracuseStepOperatorMatrix5 2 c 1 m' m * f1 m‖ ^ 2 ≤
          sigmaPlus5Sq 1 * ∑ m ∈ primModes5Pow 2, ‖f1 m‖ ^ 2)) ∧
    -- Real-cone pullback concrete values at M = 2, 3, 4
    ((∑ m' ∈ primModes5Pow 3,
        ‖syracusePreSpectrum5 2 (fun w => (chi5Pow 3 1 ((5 * w + 1) % 5 ^ 3)).re) m'‖ ^ 2 = 5 / 2) ∧
      (∑ m' ∈ primModes5Pow 3,
        ‖syracusePreSpectrum5 2 (fun w => (chi5Pow 3 1 ((5 * w + 1) % 5 ^ 3)).re) m'‖ ^ 4 = 65 / 128) ∧
      kurtosisPre2_5 2 (fun w => (chi5Pow 3 1 ((5 * w + 1) % 5 ^ 3)).re) = 13 / 2 ∧
      kurtosisPre2_5 3 (fun w => (chi5Pow 4 1 ((5 * w + 1) % 5 ^ 4)).re) = 65 / 2 ∧
      kurtosisPre2_5 4 (fun w => (chi5Pow 5 1 ((5 * w + 1) % 5 ^ 5)).re) = 325 / 2) ∧
    -- Literal integer cycle foils
    ((¬ ((5 : ℤ) ∣ 1) ∧
        5 * (1 : ℤ) + 1 = 2 ^ 1 * 3 ∧ 5 * (3 : ℤ) + 1 = 2 ^ 4 * 1 ∧
        5 * (13 : ℤ) + 1 = 2 ^ 1 * 33 ∧ 5 * (33 : ℤ) + 1 = 2 ^ 1 * 83 ∧
        5 * (83 : ℤ) + 1 = 2 ^ 5 * 13 ∧
        5 * (17 : ℤ) + 1 = 2 ^ 1 * 43 ∧ 5 * (43 : ℤ) + 1 = 2 ^ 3 * 27 ∧
        5 * (27 : ℤ) + 1 = 2 ^ 3 * 17) ∧
      (¬ ((5 : ℤ) ∣ 3) ∧
        5 * (1 : ℤ) + 3 = 2 ^ 3 * 1 ∧
        5 * (3 : ℤ) + 3 = 2 ^ 1 * 9 ∧ 5 * (9 : ℤ) + 3 = 2 ^ 4 * 3) ∧
      (¬ ((5 : ℤ) ∣ -1) ∧ 5 * (1 : ℤ) - 1 = 2 ^ 2 * 1) ∧
      (¬ ((3 : ℤ) ∣ 1) ∧ 3 * (1 : ℤ) + 1 = 2 ^ 2 * 1) ∧
      (¬ ((3 : ℤ) ∣ 5) ∧
        3 * (1 : ℤ) + 5 = 2 ^ 3 * 1 ∧ 3 * (5 : ℤ) + 5 = 2 ^ 2 * 5 ∧
        3 * (19 : ℤ) + 5 = 2 ^ 1 * 31 ∧ 3 * (31 : ℤ) + 5 = 2 ^ 1 * 49 ∧
        3 * (49 : ℤ) + 5 = 2 ^ 3 * 19) ∧
      (¬ ((3 : ℤ) ∣ -1) ∧
        3 * (1 : ℤ) - 1 = 2 ^ 1 * 1 ∧
        3 * (5 : ℤ) - 1 = 2 ^ 1 * 7 ∧ 3 * (7 : ℤ) - 1 = 2 ^ 2 * 5 ∧
        3 * (17 : ℤ) - 1 = 2 ^ 1 * 25 ∧ 3 * (25 : ℤ) - 1 = 2 ^ 1 * 37 ∧
        3 * (37 : ℤ) - 1 = 2 ^ 1 * 55 ∧ 3 * (55 : ℤ) - 1 = 2 ^ 2 * 41 ∧
        3 * (41 : ℤ) - 1 = 2 ^ 1 * 61 ∧ 3 * (61 : ℤ) - 1 = 2 ^ 1 * 91 ∧
        3 * (91 : ℤ) - 1 = 2 ^ 4 * 17)) := by
  have hs := twinRoot_spec (p := 5) (by decide)
  have hu1 : 1 ∈ unitMod5Pow 1 := mem_unitMod5Pow_iff.mpr ⟨by norm_num, by decide⟩
  have hm2 : 1 ∈ primModes5Pow 2 := mem_primModes5Pow_iff.mpr ⟨by norm_num, by decide⟩
  have hm3 : 1 ∈ primModes5Pow 3 := mem_primModes5Pow_iff.mpr ⟨by norm_num, by decide⟩
  have hh2 : 1 ∈ subH5Pow 2 := by simp [subH5Pow]
  have hf1_pos : 0 < ∑ m ∈ primModes5Pow 2, ‖(if m = 1 then (1 : ℂ) else 0)‖ ^ 2 := by
    have hsum : ∑ m ∈ primModes5Pow 2, ‖(if m = 1 then (1 : ℂ) else 0)‖ ^ 2 = 1 := by
      rw [Finset.sum_congr rfl fun m _ =>
        (by split_ifs <;> simp : ‖(if m = 1 then (1 : ℂ) else 0)‖ ^ 2 = if m = 1 then (1 : ℝ) else 0)]
      simp [hm2]
    linarith
  have hpb2 := real_cone_pullback_blowup5 2 (by norm_num)
  have hpb3 := real_cone_pullback_blowup5 3 (by norm_num)
  have hpb4 := real_cone_pullback_blowup5 4 (by norm_num)
  have hal_twin : ∀ M : ℕ, M = 2 →
      5 * ((16 * (5 : ℝ) ^ (M - 1))⁻¹ *
        ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' (twinRootS 5)‖ ^ 2) -
        cTwoP 5 (twinRootS 5) < 0 :=
    fun M hM => (syracuse_primitive_aliasing5_negative_bias M (by omega) hs.1).2
  have hal_one : ∀ M : ℕ, M = 2 →
      5 * ((16 * (5 : ℝ) ^ (M - 1))⁻¹ *
        ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' 1‖ ^ 2) - cTwoP 5 1 < 0 :=
    fun M hM => (syracuse_primitive_aliasing5_negative_bias M (by omega) (by norm_num : (0 : ℝ) < 1)).2
  refine ⟨⟨hu1, hm2, hm3, hh2, (card_subH5Pow 2).trans (by norm_num)⟩,
    ⟨⟨hs.1, hs.2.1⟩, hal_twin, hal_one⟩,
    ⟨hf1_pos, fun c hc => by
      have hnd : ¬ ((5 : ℤ) ∣ c) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl <;> decide
      exact ⟨hnd,
        syracuse_step_operator5_l2_norm_le_sigma_plus5 2 le_rfl c hnd hs.1 _,
        syracuse_step_operator5_l2_norm_le_sigma_plus5 2 le_rfl c hnd (by norm_num : (0 : ℝ) < 1) _⟩⟩,
    ⟨hpb2.2.2.2.1, hpb2.2.2.2.2.1,
      hpb2.2.2.2.2.2.trans (by norm_num),
      hpb3.2.2.2.2.2.trans (by norm_num),
      hpb4.2.2.2.2.2.trans (by norm_num)⟩,
    ⟨⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num, by norm_num⟩,
      ⟨by decide, by norm_num, by norm_num, by norm_num⟩,
      ⟨by decide, by norm_num⟩,
      ⟨by decide, by norm_num⟩,
      ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
      ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩⟩

/-! ## Section 2: Principal Bundle Theorem (`SB #756`) -/

/-- Principal `SB #756` bundle theorem uniting:
1. 5-adic primitive Parseval aliasing identity, negative bias, asymptotic limit, flat
   transfer output, 4-point quarter-circle average, Toeplitz dominance at `θ₀ = 0`,
   universal bounds `1 < sigmaPlus5 α < √5`, and `1 < cTwoP 5 (twinRootS 5) < sigmaPlus5Sq (twinRootS 5) < 5`;
2. 20-mode coset bijective decomposition, zero-sum range decomposition of `G_{M, c}^{(5)}`,
   4×4 Hermitian Toeplitz quadratic form, coset ceiling `≤ sigmaPlus5Sq α`, global `ℓ²`
   operator norm bound `≤ sigmaPlus5 α`, and asymptotic sharpness as `M → ∞`;
3. 5-adic Plancherel identity (`|H_{M+1}^{(5)}| = 5^M`), zero non-primitive leakage,
   fourfold quartic-character symmetry, coupling action equivalence, Parseval `L^2` and
   Plancherel `L^4`, fibre-coset autocorrelation symmetry/sum/kurtosis formulas, and
   real-cone pullback blowup (`L^2 = 5/2`, `L^4 = 65/128`, kurtosis `(13/10) * 5^(M - 1)`);
4. Multi-foil separation (`p = 5` vs `p = 3` vs `p = 7`) and concrete non-vacuity witnesses.

Attribution: explicitly credits `rStation` `collatz_489` and `collatz_491` by `cassian_mahler`
for the prose `5x + 1` Kontorovich-Lagarias lower exponent `≥ s_*(5)` (explicitly leaving open
`p5_twin Q1` and the forward upper exponent `< 1`).
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`. -/
theorem sb756_p5_aliasing_coset_norm_and_plancherel_core :
    -- Pillar 1: Aliasing, quarter-circle average, Toeplitz dominance, and sigmaPlus5 bounds
    (∀ M : ℕ, 1 ≤ M → ∀ {α : ℝ}, 0 < α →
      5 * ((16 * (5 : ℝ) ^ (M - 1))⁻¹ *
        ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' α‖ ^ 2) =
        cTwoP 5 α * ((2 + qM5 M α - (qM5 M α) ^ 3 - 2 * (qM5 M α) ^ 4) /
          (2 * (1 + qM5 M α + (qM5 M α) ^ 2 + (qM5 M α) ^ 3 + (qM5 M α) ^ 4))) ∧
      5 * ((16 * (5 : ℝ) ^ (M - 1))⁻¹ *
        ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' α‖ ^ 2) - cTwoP 5 α < 0) ∧
    (∀ {α : ℝ}, 0 < α →
      Tendsto (fun M : ℕ => 5 * ((16 * (5 : ℝ) ^ (M - 1))⁻¹ *
        ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' α‖ ^ 2)) atTop (nhds (cTwoP 5 α)) ∧
      1 < sigmaPlus5 α ∧ sigmaPlus5 α < Real.sqrt 5) ∧
    (∀ M : ℕ, 2 ≤ M → ∀ c : ℤ, ¬ ((5 : ℤ) ∣ c) → ∀ {α : ℝ}, 0 < α →
      ∀ m ∈ primModes5Pow M,
        ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseStepOperatorMatrix5 M c α m' m‖ ^ 2 =
          5 * ((16 * (5 : ℝ) ^ (M - 1))⁻¹ *
            ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' α‖ ^ 2) ∧
        ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseStepOperatorMatrix5 M c α m' m‖ ^ 2 < cTwoP 5 α) ∧
    (∀ M m0 r : ℕ, 2 ≤ M → ∀ {α : ℝ}, 0 < α →
      (1 / 4 : ℝ) * ∑ j : Fin 4,
        ‖syracuseDiagLambda5 M ((m0 + 4 * r * 5 ^ (M - 1) + j.1 * 5 ^ M) % (4 * 5 ^ M)) α‖ ^ 2 =
        cosetAvg5 (Real.pi * (m0 : ℝ) / ((2 * 5 ^ M : ℕ) : ℝ)) ((2 : ℝ) ^ (-α)) r) ∧
    (∀ θ₀ : ℝ, ∀ {z : ℝ}, 0 < z → z < 1 → ∀ d : ℕ,
      ‖toeplitzCoeff5 θ₀ z d‖ ≤ (toeplitzCoeff5 0 z d).re ∧
      0 < (toeplitzCoeff5 0 z d).re) ∧
    (1 < cTwoP 5 (twinRootS 5) ∧
      cTwoP 5 (twinRootS 5) < sigmaPlus5Sq (twinRootS 5) ∧
      sigmaPlus5Sq (twinRootS 5) < 5) ∧
    -- Pillar 2: 20-mode coset extremality, operator norm, and asymptotic sharpness
    (∀ M : ℕ, 2 ≤ M → ∀ c : ℤ, ¬ ((5 : ℤ) ∣ c) → ∀ {α : ℝ}, 0 < α → ∀ f : ℕ → ℂ,
      ∑ m' ∈ primModes5Pow (M + 1),
        ‖∑ m ∈ primModes5Pow M, syracuseStepOperatorMatrix5 M c α m' m * f m‖ ^ 2 ≤
        sigmaPlus5Sq α * ∑ m ∈ primModes5Pow M, ‖f m‖ ^ 2) ∧
    (∀ c : ℤ, ¬ ((5 : ℤ) ∣ c) → ∀ {α : ℝ}, 0 < α →
      ∃ f : ℕ → ℕ → ℂ, (∀ M : ℕ, 2 ≤ M → 0 < ∑ m ∈ primModes5Pow M, ‖f M m‖ ^ 2) ∧
        Tendsto (fun M : ℕ =>
          (∑ m' ∈ primModes5Pow (M + 1),
            ‖∑ m ∈ primModes5Pow M, syracuseStepOperatorMatrix5 M c α m' m * f M m‖ ^ 2) /
          (∑ m ∈ primModes5Pow M, ‖f M m‖ ^ 2)) atTop (nhds (sigmaPlus5Sq α))) ∧
    -- Pillar 3: 5-adic Plancherel, fourfold symmetry, kurtosis, and real-cone pullback
    (∀ M : ℕ, (subH5Pow M).card = 5 ^ M) ∧
    (∀ M : ℕ, 2 ≤ M → ∀ δ : ℕ → ℝ, ZeroFibreSum5 M δ →
      (∀ m' : ℕ, 5 ∣ m' → syracusePreSpectrum5 M δ m' = 0) ∧
      (∀ m' : ℕ, syracusePreSpectrum5 M δ (m' + 5 ^ M) = syracusePreSpectrum5 M δ m') ∧
      (∑ m' ∈ primModes5Pow (M + 1), ‖syracusePreSpectrum5 M δ m'‖ ^ 2 =
        (25 / ((4 * 5 ^ M : ℕ) : ℝ)) * affineAutocorr5 M δ 1) ∧
      (∑ m' ∈ primModes5Pow (M + 1), ‖syracusePreSpectrum5 M δ m'‖ ^ 4 =
        (625 / ((4 * 5 ^ M : ℕ) : ℝ) ^ 3) * ∑ t ∈ subH5Pow M, (affineAutocorr5 M δ t) ^ 2) ∧
      affineAutocorr5 M δ (1 + 4 * 5 ^ M) = affineAutocorr5 M δ (1 + 5 ^ M) ∧
      affineAutocorr5 M δ (1 + 3 * 5 ^ M) = affineAutocorr5 M δ (1 + 2 * 5 ^ M) ∧
      affineAutocorr5 M δ (1 + 5 ^ M) + affineAutocorr5 M δ (1 + 2 * 5 ^ M) +
        affineAutocorr5 M δ (1 + 3 * 5 ^ M) + affineAutocorr5 M δ (1 + 4 * 5 ^ M) =
        -affineAutocorr5 M δ 1) ∧
    (∀ M : ℕ, 2 ≤ M →
      let δ_pull5 : ℕ → ℝ := fun w => (chi5Pow (M + 1) 1 ((5 * w + 1) % 5 ^ (M + 1))).re
      (∀ w, -1 ≤ δ_pull5 w ∧ δ_pull5 w ≤ 1) ∧ ZeroFibreSum5 M δ_pull5 ∧
      0 < affineAutocorr5 M δ_pull5 1 ∧
      (∑ m' ∈ primModes5Pow (M + 1), ‖syracusePreSpectrum5 M δ_pull5 m'‖ ^ 2 = 5 / 2) ∧
      (∑ m' ∈ primModes5Pow (M + 1), ‖syracusePreSpectrum5 M δ_pull5 m'‖ ^ 4 = 65 / 128) ∧
      kurtosisPre2_5 M δ_pull5 = (13 / 10 : ℝ) * (5 : ℝ) ^ (M - 1)) ∧
    -- Multi-foil separation (p = 5 vs p = 3 vs p = 7) and non-vacuity
    (cTwoP 3 (twinRootS 5) < 1 ∧ cTwoP 3 1 = 1 ∧ sigmaPlusSq 1 = 85 / 63 ∧
      feketeKrasikovFloor 7 (twinRootS 5) = 0 ∧
      (subH5Pow 2).card = 25 ∧
      kurtosisPre2_5 2 (fun w => (chi5Pow 3 1 ((5 * w + 1) % 5 ^ 3)).re) = 13 / 2) :=
  ⟨fun M hM _ hα =>
      ⟨syracuse_primitive_parseval_aliasing5_exact M hM hα,
        (syracuse_primitive_aliasing5_negative_bias M hM hα).2⟩,
    fun {_α} hα =>
      ⟨syracuse_primitive_aliasing5_tendsto hα,
        (syracuse_sigma_plus5_strict_bounds hα).1,
        (syracuse_sigma_plus5_strict_bounds hα).2⟩,
    fun M hM c hc _ hα m hm =>
      let ht := syracuse_transfer5_factorisation_and_flat_output M hM c hc hα m hm
      ⟨ht.2.1, ht.2.2⟩,
    fun M m0 r hM _ hα => coset20_avg_a_r_eq M m0 r hM hα,
    fun θ₀ _ hz0 hz1 d =>
      let ht := coset20_toeplitz_entry_abs_le_zero θ₀ hz0 hz1 d
      ⟨ht.1, ht.2.1⟩,
    p5_twin_c2_lt_sigma_plus5_sq_lt_five,
    fun M hM c hc _ hα f => syracuse_step_operator5_l2_norm_le_sigma_plus5 M hM c hc hα f,
    fun c hc _ hα => syracuse_step_operator5_norm_asymptotic_sharpness c hc hα,
    card_subH5Pow,
    fun M hM δ hδ =>
      let hp := parseval_l2_and_plancherel_l4_5 M hM δ hδ
      let hc := fibre_coset_autocorr_and_kurtosis5 M hM δ hδ
      ⟨fun m' hm' => zero_non_primitive_leakage5 M hM δ hδ m' hm',
        fun m' => fourfold_symmetry5 M hM δ m',
        hp.1, hp.2, hc.1, hc.2.1, hc.2.2.1⟩,
    fun M hM => real_cone_pullback_blowup5 M hM,
    ⟨sb756_foil_p5_vs_p3_spectral_and_kurtosis.1.1,
      sb756_foil_p5_vs_p3_spectral_and_kurtosis.2.1.1,
      sb756_foil_p5_vs_p3_spectral_and_kurtosis.2.1.2.2.2.1,
      sb756_foil_p5_vs_p3_spectral_and_kurtosis.2.2.2.2.2.2,
      sb756_nonvacuity_witnesses.1.2.2.2.2,
      sb756_nonvacuity_witnesses.2.2.2.1.2.2.1⟩⟩

end CollatzAnalytic

/- APAF Bioinformatics | SyracusePrimitive5AliasingCosetAndPlancherelCore.lean | Approved | 2026-12-31 -/
