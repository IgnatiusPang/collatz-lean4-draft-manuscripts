/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracusePrimitive5CharactersBase
import CollatzAnalytic.SyracusePrimitive5HadamardAndPostnikovBase
import CollatzAnalytic.P5TwinFourChainAndFeketeCertBase
import Mathlib.Tactic

/-!
# `p = 5` Hadamard, Postnikov, Four-Chain Partition, & Fekete Certificates Core (`SB #755`)

Unconditional, zero-axiom umbrella bundle uniting:
1. **5-Adic Primitive Characters & Uniform LTE** (`SyracusePrimitive5CharactersBase`):
   uniform all-`r ≥ 0` congruence `uCoeff5 (r + 1) ≡ uCoeff5 r + 3 * 5^(r + 1) [MOD 5^(r + 2)]`,
   `order_two_mod_five_pow`, character/point/primitive orthogonality, exact `C`-covariance,
   and unique Postnikov critical point.
2. **Exact Real Postnikov Phase & Complex-Hadamard Flatness**
   (`SyracusePrimitive5HadamardAndPostnikovBase`):
   mod-5 quadratic Gauss sum `odd_gauss5_eval`, purely real `postnikovEps5 = ±1` (no `M = 3`
   anomaly), exact Postnikov closed forms for `syracuseKStepKernel5` and `syracuseCouplingG5`,
   Complex-Hadamard flatness `1 / (4 * 5^((M - 2) / 2))`, column isometry `G_M^* G_M = 5 I`,
   and unit row `ℓ^2`-norm squared.
3. **Mod-25 Four-Chain Partition, Pure-Kernel Fekete Bounds, & Threshold Separation**
   (`P5TwinFourChainAndFeketeCertBase`):
   exact 4-chain disjoint partition of `coprimeModP 5 2`, exact halving multipliers `2^(3α)`,
   `2^(6α)`, `2^(7α)`, lightweight Fekete lower bound, exact mod-25 ratio collapse `P_0..P_5`,
   `6368/10000 < twinWeightW 5 < 6370/10000`, `316/1000 ≤ feketeKrasikovFloor 5 (twinRootS 5)`,
   `1 - log_5(feketeKrasikovFloor 5 (twinRootS 5)) < 7/4 < 2`, three-threshold separation
   `log_2(5/4) < log_2(3/2) < twinRootS 5 < 1`, super-`L^2` divergence
   `1 < cTwoConst 5 (twinWeightW 5)`, and four-regime / `p = 7` dead-coset separation.
4. **Multi-foil separation** (`p = 5` vs `p = 3` vs `p = 7`; literal integer cycle foils
   `5x + 1`, `5x + 3`, `5x - 1`, `3x + 1`, `3x + 5`, `3x - 1`) and concrete non-vacuity witnesses.

Attribution: explicitly credits `rStation` `collatz_489` and `collatz_491` by `cassian_mahler`
for the prose `5x + 1` Kontorovich-Lagarias lower exponent `≥ s_*(5)` (explicitly leaving open
`p5_twin Q1` and the forward upper exponent `< 1`).
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
Zero `sorry`, zero `native_decide`, zero `maxHeartbeats`, zero `MeasureTheory`, zero `Padic`,
zero `KrasikovBellmanMartingaleQuotientBase` or `KrasikovMultistepTreeDoublingAndWarmGibbsBase`.
-/

namespace CollatzAnalytic

open scoped BigOperators
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.PadicMellinFactorisationBase
open CollatzAnalytic.TwinRootElementaryBoundsBase
open CollatzAnalytic.OddPrimeLqCollisionTrichotomyBase

/-! ## Section 1: Multi-Foil Separation & Concrete Non-Vacuity Witnesses -/

/-- Foil 1: Structural separation across `p = 5` (uniform LTE, real `postnikovEps5 = ±1` with
no `M = 3` exception, super-`L^2` divergence at `s_*(5)`, unfrozen `α_max < 7/4 < 2`,
`ord_5(2) = 4`) versus `p = 3` (frozen `p3_a2` mod-9 ratio `4/91 < 1/9` with `α_max > 2`)
versus `p = 7` (`ord_7(2) = 3 < 6`, dead-coset collapse `feketeKrasikovFloor 7 (twinRootS 5) = 0`). -/
theorem sb755_foil_p5_vs_p3_vs_p7 :
    let _ : NeZero (5 ^ 1) := ⟨by decide⟩
    let _ : NeZero (7 ^ 1) := ⟨by decide⟩
    -- p = 5: uniform LTE, real M = 3 phase, super-L^2, unfrozen alpha_max < 7/4 < 2, ord_5(2) = 4
    ((∀ r : ℕ, uCoeff5 (r + 1) ≡ uCoeff5 r + 3 * 5 ^ (r + 1) [MOD 5 ^ (r + 2)]) ∧
      postnikovEps5 3 1 = 1 ∧ postnikovEps5 3 2 = -1 ∧
      (∀ m : ℕ, ‖postnikovEps5 3 m‖ = 1) ∧
      1 < cTwoConst 5 (twinWeightW 5) ∧
      (316 / 1000 : ℝ) ≤ feketeKrasikovFloor 5 (twinRootS 5) ∧
      1 - Real.log (feketeKrasikovFloor 5 (twinRootS 5)) / Real.log 5 < (7 / 4 : ℝ) ∧
      orderOf (2 : ZMod (5 ^ 1)) = 4) ∧
    -- p = 3: frozen p3_a2 mod-9 ratio 4/91 < 1/9 (alpha_max > 2)
    (hStatIter 3 1 2 1 5 / h1Stat 3 2 (5 % 3) = (4 / 91 : ℝ) ∧
      (4 / 91 : ℝ) < 1 / 9 ∧
      2 < 1 - Real.log (4 / 91 : ℝ) / Real.log 3) ∧
    -- p = 5 frozen p5_a1 mod-25 ratio 2206/13981 < 1/5 (alpha_max > 2)
    (hStatIter 5 1 1 1 11 / h1Stat 5 1 (11 % 5) = (2206 / 13981 : ℝ) ∧
      (2206 / 13981 : ℝ) < 1 / 5 ∧
      2 < 1 - Real.log (2206 / 13981 : ℝ) / Real.log 5) ∧
    -- p = 7: dead coset collapse (ord_7(2) = 3 < 6, fekete = 0)
    (orderOf (2 : ZMod (7 ^ 1)) = 3 ∧
      minSyracuseDensity 7 1 (twinRootS 5) 1 = 0 ∧
      feketeKrasikovFloor 7 (twinRootS 5) = 0) := by
  have h5_ord := (orderOf_two_zmod_five_pow 1 le_rfl).1
  have h7_ord : orderOf (2 : ZMod (7 ^ 1)) = 3 := by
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
  exact ⟨⟨uCoeff5_succ_mod_all,
      by simp [postnikovEps5, leg5],
      by simp [postnikovEps5, leg5],
      fun m => norm_postnikovEps5 3 m,
      p5_c2_twin_gt_one,
      hsep.1.1,
      hsep.1.2.1,
      by simpa using h5_ord⟩,
    hsep.2.2.1,
    hsep.2.1,
    ⟨h7_ord, hsep.2.2.2.1, hsep.2.2.2.2⟩⟩

/-- Foil 2: Literal integer cycle witnesses separating `5x + 1` (`[1, 3]`, `[13, 33, 83]`,
`[17, 43, 27]`), `5x + 3` (`5 ∤ 3`, `[1]`, `[3, 9]`), `5x - 1` (`5 ∤ -1`, `[1]`),
`3x + 1` (`3 ∤ 1`, `[1]`), `3x + 5` (`3 ∤ 5`, `[1]`, `[5]`, `[19, 31, 49]`), and
`3x - 1` (`3 ∤ -1`, `[1]`, `[5, 7]`, `[17, 25, 37, 55, 41, 61, 91]`). -/
theorem sb755_foil_literal_integer_cycles :
    -- 5x + 1
    (¬ ((5 : ℤ) ∣ 1) ∧
      5 * (1 : ℤ) + 1 = 2 ^ 1 * 3 ∧ 5 * (3 : ℤ) + 1 = 2 ^ 4 * 1 ∧
      5 * (13 : ℤ) + 1 = 2 ^ 1 * 33 ∧ 5 * (33 : ℤ) + 1 = 2 ^ 1 * 83 ∧
      5 * (83 : ℤ) + 1 = 2 ^ 5 * 13 ∧
      5 * (17 : ℤ) + 1 = 2 ^ 1 * 43 ∧ 5 * (43 : ℤ) + 1 = 2 ^ 3 * 27 ∧
      5 * (27 : ℤ) + 1 = 2 ^ 3 * 17) ∧
    -- 5x + 3
    (¬ ((5 : ℤ) ∣ 3) ∧
      5 * (1 : ℤ) + 3 = 2 ^ 3 * 1 ∧
      5 * (3 : ℤ) + 3 = 2 ^ 1 * 9 ∧ 5 * (9 : ℤ) + 3 = 2 ^ 4 * 3) ∧
    -- 5x - 1
    (¬ ((5 : ℤ) ∣ -1) ∧ 5 * (1 : ℤ) - 1 = 2 ^ 2 * 1) ∧
    -- 3x + 1
    (¬ ((3 : ℤ) ∣ 1) ∧ 3 * (1 : ℤ) + 1 = 2 ^ 2 * 1) ∧
    -- 3x + 5
    (¬ ((3 : ℤ) ∣ 5) ∧
      3 * (1 : ℤ) + 5 = 2 ^ 3 * 1 ∧ 3 * (5 : ℤ) + 5 = 2 ^ 2 * 5 ∧
      3 * (19 : ℤ) + 5 = 2 ^ 1 * 31 ∧ 3 * (31 : ℤ) + 5 = 2 ^ 1 * 49 ∧
      3 * (49 : ℤ) + 5 = 2 ^ 3 * 19) ∧
    -- 3x - 1
    (¬ ((3 : ℤ) ∣ -1) ∧
      3 * (1 : ℤ) - 1 = 2 ^ 1 * 1 ∧
      3 * (5 : ℤ) - 1 = 2 ^ 1 * 7 ∧ 3 * (7 : ℤ) - 1 = 2 ^ 2 * 5 ∧
      3 * (17 : ℤ) - 1 = 2 ^ 1 * 25 ∧ 3 * (25 : ℤ) - 1 = 2 ^ 1 * 37 ∧
      3 * (37 : ℤ) - 1 = 2 ^ 1 * 55 ∧ 3 * (55 : ℤ) - 1 = 2 ^ 2 * 41 ∧
      3 * (41 : ℤ) - 1 = 2 ^ 1 * 61 ∧ 3 * (61 : ℤ) - 1 = 2 ^ 1 * 91 ∧
      3 * (91 : ℤ) - 1 = 2 ^ 4 * 17) := by
  refine ⟨⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by decide, by norm_num, by norm_num, by norm_num⟩,
    ⟨by decide, by norm_num⟩,
    ⟨by decide, by norm_num⟩,
    ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Concrete non-vacuity witnesses instantiating Pillars 1, 2, and 3 of `SB #755`. -/
theorem sb755_nonvacuity_witnesses :
    (uCoeff5 0 = 3 ∧ uCoeff5 1 = 41943 ∧
      uCoeff5 1 ≡ uCoeff5 0 + 3 * 5 ^ 1 [MOD 5 ^ 2]) ∧
    (1 ∈ primModes5Pow 2 ∧ 1 ∈ primModes5Pow 3 ∧
      ‖syracuseCouplingG5 2 1 1 1‖ = (1 / 4 : ℝ) ∧
      ‖syracuseCouplingG5 2 1 1 1‖ ^ 2 = (1 / 16 : ℝ)) ∧
    (leg5 1 = 1 ∧ leg5 2 = -1 ∧ postnikovEps5 2 1 = 1 ∧ postnikovEps5 3 2 = -1) ∧
    (11 ∈ coprimeModP 5 2 ∧
      p5R0 ((2 : ℝ) ^ (-twinRootS 5)) ≤
        hStatIter 5 1 (twinRootS 5) 1 11 / h1Stat 5 (twinRootS 5) (11 % 5)) ∧
    ((6368 / 10000 : ℝ) < twinWeightW 5 ∧ twinWeightW 5 < (6370 / 10000 : ℝ) ∧
      (316 / 1000 : ℝ) ≤ feketeKrasikovFloor 5 (twinRootS 5) ∧
      1 - Real.log (feketeKrasikovFloor 5 (twinRootS 5)) / Real.log 5 < (7 / 4 : ℝ) ∧
      1 < cTwoConst 5 (twinWeightW 5)) := by
  have hs := twinRoot_spec (p := 5) (by decide)
  have hm2 : 1 ∈ primModes5Pow 2 := by
    change 1 ∈ (Finset.range (4 * 5 ^ (2 - 1))).filter (fun m => ¬ (5 ∣ m))
    decide
  have hm3 : 1 ∈ primModes5Pow 3 := by
    change 1 ∈ (Finset.range (4 * 5 ^ (3 - 1))).filter (fun m => ¬ (5 ∣ m))
    decide
  have hflat := syracuseCouplingG5_complex_hadamard_flatness 2 le_rfl 1 (by decide) 1 hm2 1 hm3
  have h11 : 11 ∈ coprimeModP 5 2 := by decide
  refine ⟨⟨by decide, by decide, uCoeff5_succ_mod_all 0⟩,
    ⟨hm2, hm3, by simpa using hflat.1, by simpa using hflat.2⟩,
    ⟨by simp [leg5], by simp [leg5], by simp [postnikovEps5], by simp [postnikovEps5, leg5]⟩,
    ⟨h11, p5_mod25_relative_ratio_ge_R0 hs.1 h11⟩,
    ⟨p5_twin_z_star_bracket.1, p5_twin_z_star_bracket.2,
      p5_twin_fekete_ge_316_div_1000.1, p5_twin_alpha_max_lt_seven_fourths.1,
      p5_c2_twin_gt_one⟩⟩

/-! ## Section 2: Principal Bundle Theorem (`SB #755`) -/

/-- Principal `SB #755` bundle theorem uniting:
1. 5-adic primitive characters, uniform all-`r ≥ 0` LTE, `order_two_mod_five_pow`, character/
   point/primitive orthogonality, `C`-covariance, and unique Postnikov critical point;
2. Exact mod-5 quadratic Gauss sum `odd_gauss5_eval`, purely real `postnikovEps5 = ±1`
   (no `M = 3` anomaly), exact Postnikov closed forms for `syracuseKStepKernel5` and
   `syracuseCouplingG5`, Complex-Hadamard flatness, column isometry `G_M^* G_M = 5 I`, and
   unit row `ℓ^2`-norm squared;
3. Mod-25 four-chain disjoint partition, exact halving-chain multipliers (`2^(3α)`, `2^(6α)`,
   `2^(7α)`), lightweight Fekete lower bound, exact mod-25 ratio collapse `≥ p5R0`,
   `6368/10000 < twinWeightW 5 < 6370/10000`, `316/1000 ≤ feketeKrasikovFloor 5 (twinRootS 5)`,
   `1 - log_5(feketeKrasikovFloor 5 (twinRootS 5)) < 7/4 < 2`, three-threshold separation
   `log_2(5/4) < log_2(3/2) < twinRootS 5 < 1`, `cTwoConst 5 (2^(-α)) < 1 ↔ α < log_2(3/2)`,
   super-`L^2` divergence `1 < cTwoConst 5 (twinWeightW 5)`, and four-regime / `p = 7` separation;
4. Multi-foil separation (`p = 5` vs `p = 3` vs `p = 7`; literal integer cycles for
   `5x + 1`, `5x + 3`, `5x - 1`, `3x + 1`, `3x + 5`, `3x - 1`).

Attribution: explicitly credits `rStation` `collatz_489` and `collatz_491` by `cassian_mahler`
for the prose `5x + 1` Kontorovich-Lagarias lower exponent `≥ s_*(5)`.
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`. -/
theorem sb755_p5_hadamard_postnikov_and_fekete_core :
    -- Pillar 1: 5-adic LTE, order, orthogonality, covariance, critical point
    (∀ r : ℕ, uCoeff5 (r + 1) ≡ uCoeff5 r + 3 * 5 ^ (r + 1) [MOD 5 ^ (r + 2)]) ∧
    (∀ M : ℕ, 1 ≤ M → ∀ j : ℕ, 2 ^ j ≡ 1 [MOD 5 ^ M] ↔ 4 * 5 ^ (M - 1) ∣ j) ∧
    (∀ M m₁ m₂ : ℕ, 1 ≤ M → m₁ < 4 * 5 ^ (M - 1) → m₂ < 4 * 5 ^ (M - 1) →
      ∑ w ∈ unitMod5Pow M, (starRingEnd ℂ) (chi5Pow M m₁ w) * chi5Pow M m₂ w =
        if m₁ = m₂ then ((4 * 5 ^ (M - 1) : ℕ) : ℂ) else 0) ∧
    (∀ M w₁ w₂ : ℕ, 2 ≤ M → w₁ ∈ unitMod5Pow M → w₂ ∈ unitMod5Pow M →
      ∑ m ∈ primModes5Pow M, chi5Pow M m w₁ * (starRingEnd ℂ) (chi5Pow M m w₂) =
        (if w₁ = w₂ then ((4 * 5 ^ (M - 1) : ℕ) : ℂ) else 0) -
          if w₁ % 5 ^ (M - 1) = w₂ % 5 ^ (M - 1) then ((4 * 5 ^ (M - 2) : ℕ) : ℂ) else 0) ∧
    (∀ M k : ℕ, 1 ≤ M → 1 ≤ k → ∀ m m' : ℕ, ¬ (5 ∣ m) → ¬ (5 ∣ m') →
      ∃! w₀, w₀ ∈ unitMod5Pow M ∧ (w₀ : ℤ) * ((m' : ℤ) - 5 ^ k * (m : ℤ)) ≡ (m : ℤ) [ZMOD 5 ^ M]) ∧
    -- Pillar 2: mod-5 Gauss sum, real Postnikov phase, flatness, isometry, row norm
    (∀ m : ℕ, ¬ (5 ∣ m) →
      ∑ j ∈ Finset.range 5, eZ 5 (-(m : ℤ) * (j : ℤ) ^ 2) = (leg5 m : ℂ) * (Real.sqrt 5 : ℂ)) ∧
    (∀ M m : ℕ, ‖postnikovEps5 M m‖ = 1) ∧
    (∀ M k : ℕ, 2 ≤ M → 1 ≤ k → ∀ m ∈ primModes5Pow M, ∀ m' ∈ primModes5Pow (M + k),
      ∀ w₀ ∈ unitMod5Pow M, (w₀ : ℤ) * ((m' : ℤ) - 5 ^ k * (m : ℤ)) ≡ (m : ℤ) [ZMOD 5 ^ M] →
        syracuseKStepKernel5 M k 1 m' m =
          postnikovEps5 M m / (4 * Complex.ofReal ((5 : ℝ) ^ (((M : ℝ) - 2) / 2))) * chi5Pow M m w₀ *
            (starRingEnd ℂ) (chi5Pow (M + k) m' ((5 ^ k * w₀ + 1) % 5 ^ (M + k)))) ∧
    (∀ M : ℕ, 2 ≤ M → ∀ c : ℤ, ¬ ((5 : ℤ) ∣ c) →
      ∀ m ∈ primModes5Pow M, ∀ m' ∈ primModes5Pow (M + 1),
        ‖syracuseCouplingG5 M c m' m‖ = 1 / (4 * (5 : ℝ) ^ (((M : ℝ) - 2) / 2)) ∧
        ‖syracuseCouplingG5 M c m' m‖ ^ 2 = 1 / (16 * 5 ^ (M - 2))) ∧
    (∀ M : ℕ, 2 ≤ M → ∀ c : ℤ, ¬ ((5 : ℤ) ∣ c) →
      (∀ m₁ ∈ primModes5Pow M, ∀ m₂ ∈ primModes5Pow M,
        ∑ m' ∈ primModes5Pow (M + 1),
          (starRingEnd ℂ) (syracuseCouplingG5 M c m' m₁) * syracuseCouplingG5 M c m' m₂ =
          if m₁ = m₂ then 5 else 0) ∧
      ∀ m' ∈ primModes5Pow (M + 1),
        ∑ m ∈ primModes5Pow M, ‖syracuseCouplingG5 M c m' m‖ ^ 2 = 1) ∧
    -- Pillar 3: mod-25 four-chain partition, Fekete certificates, thresholds, regimes
    (p5Chain11.toFinset ∪ p5Chain6.toFinset ∪ p5Chain16.toFinset ∪ p5Chain21.toFinset =
      coprimeModP 5 2 ∧ (coprimeModP 5 2).card = 20) ∧
    (∀ α : ℝ, 0 < α → ∀ w ∈ coprimeModP 5 2,
      p5R0 ((2 : ℝ) ^ (-α)) ≤ hStatIter 5 1 α 1 w / h1Stat 5 α (w % 5)) ∧
    ((6368 / 10000 : ℝ) < twinWeightW 5 ∧ twinWeightW 5 < (6370 / 10000 : ℝ)) ∧
    ((316 / 1000 : ℝ) ≤ feketeKrasikovFloor 5 (twinRootS 5) ∧
      (3 / 10 : ℝ) ≤ feketeKrasikovFloor 5 (twinRootS 5) ∧
      1 - Real.log (feketeKrasikovFloor 5 (twinRootS 5)) / Real.log 5 < (7 / 4 : ℝ) ∧
      1 - Real.log (feketeKrasikovFloor 5 (twinRootS 5)) / Real.log 5 < 2) ∧
    (Real.log (5 / 4) / Real.log 2 < Real.log (3 / 2) / Real.log 2 ∧
      Real.log (3 / 2) / Real.log 2 < twinRootS 5 ∧ twinRootS 5 < 1 ∧
      (∀ α : ℝ, 0 < α →
        (cTwoConst 5 ((2 : ℝ) ^ (-α)) < 1 ↔ α < Real.log (3 / 2) / Real.log 2)) ∧
      1 < cTwoConst 5 (twinWeightW 5)) ∧
    -- Four-regime, p = 7 dead coset, and literal integer cycle foils
    (hStatIter 5 1 1 1 11 / h1Stat 5 1 (11 % 5) = (2206 / 13981 : ℝ) ∧
      hStatIter 3 1 2 1 5 / h1Stat 3 2 (5 % 3) = (4 / 91 : ℝ) ∧
      minSyracuseDensity 7 1 (twinRootS 5) 1 = 0 ∧
      feketeKrasikovFloor 7 (twinRootS 5) = 0 ∧
      5 * (1 : ℤ) + 1 = 2 ^ 1 * 3 ∧ 5 * (13 : ℤ) + 1 = 2 ^ 1 * 33 ∧
      5 * (17 : ℤ) + 1 = 2 ^ 1 * 43 ∧ 5 * (3 : ℤ) + 3 = 2 ^ 1 * 9 ∧
      5 * (1 : ℤ) - 1 = 2 ^ 2 * 1 ∧ 3 * (1 : ℤ) + 1 = 2 ^ 2 * 1 ∧
      3 * (19 : ℤ) + 5 = 2 ^ 1 * 31 ∧ 3 * (5 : ℤ) - 1 = 2 ^ 1 * 7) :=
  ⟨uCoeff5_succ_mod_all,
    order_two_mod_five_pow,
    chi5Pow_char_orthog,
    chi5Pow_prim_orthog,
    postnikov_critical_point5_exists_unique,
    odd_gauss5_eval,
    norm_postnikovEps5,
    syracuseKStepKernel5_postnikov_exact,
    syracuseCouplingG5_complex_hadamard_flatness,
    syracuseCouplingG5_column_isometry_and_row_norm,
    ⟨p5_mod25_four_chain_disjoint_partition.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      p5_mod25_four_chain_disjoint_partition.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    fun _ hα _ hw => p5_mod25_relative_ratio_ge_R0 hα hw,
    p5_twin_z_star_bracket,
    ⟨p5_twin_fekete_ge_316_div_1000.1,
      p5_twin_fekete_ge_316_div_1000.2,
      p5_twin_alpha_max_lt_seven_fourths.1,
      p5_twin_alpha_max_lt_seven_fourths.2⟩,
    ⟨p5_three_threshold_separation.1,
      p5_three_threshold_separation.2.1,
      p5_three_threshold_separation.2.2.1,
      fun _ hα => p5_c2_lt_one_iff hα,
      p5_c2_twin_gt_one⟩,
    ⟨p5_four_regime_and_p7_separation.2.1.1,
      p5_four_regime_and_p7_separation.2.2.1.1,
      p5_four_regime_and_p7_separation.2.2.2.1,
      p5_four_regime_and_p7_separation.2.2.2.2,
      sb755_foil_literal_integer_cycles.1.2.1,
      sb755_foil_literal_integer_cycles.1.2.2.2.1,
      sb755_foil_literal_integer_cycles.1.2.2.2.2.2.2.1,
      sb755_foil_literal_integer_cycles.2.1.2.2.1,
      sb755_foil_literal_integer_cycles.2.2.1.2,
      sb755_foil_literal_integer_cycles.2.2.2.1.2,
      sb755_foil_literal_integer_cycles.2.2.2.2.1.2.2.2.1,
      sb755_foil_literal_integer_cycles.2.2.2.2.2.2.2.1⟩⟩

end CollatzAnalytic

/- APAF Bioinformatics | SyracusePrimitive5HadamardPostnikovAndFeketeCore.lean | Approved | 2026-12-31 -/
