/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue
import CollatzAnalytic.KrasikovPoleConditionalEntropyFloorBase
import CollatzAnalytic.KrasikovSubexpMinToQ1Bridge

/-!
# Cramer-Kakutani Pole-Conditional Digit-Entropy Floor (`SB #679` Core)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub imports)
structural suite formalising the exact Cramer-Kakutani pole obstruction against naive `r = 1`
Varju worst-case digit-entropy decay (`α_max → 0`):

1. **Universal pole-conditional missing-digit entropy floor** across all odd primes `p ≥ 3`,
   `p ∤ c`, `α > log_2(p / (p - 1))`, and all levels `M : ℕ` (child level `1 + M + 1 ≥ 2`),
   including exact `×2`-permutation equality at the off-shell preimage `poleHalfModP p c (1 + M)`
   (`-1/2 mod 3^{1+M}` at `p = 3, c = 1`) and permanent refutation of `α_max → 0`.
2. **Certified explicit lower bounds and non-vacuity witnesses:**
   - `(p = 3, ∀ 3 ∤ c, α = 1)`: `cond ≥ 1/2` and `missingDigitEntropy ≥ 1/20` for all `M : ℕ`,
     plus exact `M = 0` (`mod 3^2 = 9`) value `cond(8 | 2) = cond(4 | 1) = 11/21`.
   - `(p = 5, ∀ 5 ∤ c, α = s_*(5))`: existence of `s_star ∈ (1/2, 1)` with
     `kirchhoffLamP 5 s_star = 1`, proof that every root satisfies `1/2 < s_star`, and
     `missingDigitEntropy ≥ 1/100` for all `M : ℕ`.
   - `(p = 7, c = 1, α = 1)`: dead-coset non-vacuity witness (`cond ≥ 1/2`,
     `missingDigitEntropy ≥ 1/10` on strictly positive pole cylinders for all `M : ℕ`).
3. **Honest non-circular contrast with `SB #676` (`KrasikovSubexpMinToQ1Bridge`):**
   `SubexpMin ⇒ Q1` imposes no upper bound on `maxMissingDigitEntropy`, and an explicit valid
   probability vector `(1/4, 1/4, 1/2)` on `Finset.range 3` simultaneously satisfies a uniform
   positive mass floor `≥ 1/4` and a missing-digit entropy floor `≥ 1/20`.
-/

namespace CollatzAnalytic.KrasikovPoleConditionalEntropyFloorCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore
open CollatzAnalytic.KirchhoffOperatorNilpotencyBase
open CollatzAnalytic.KirchhoffOperatorNilpotencyCore
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanKakutaniCornerBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovUltrametricTreeDoublingAndConvexDominationBase
open CollatzAnalytic.KrasikovSubexpMinToQ1Bridge
open CollatzAnalytic.KrasikovPoleConditionalEntropyFloorBase

/-! ## 1. Universal Pole-Conditional Digit-Entropy Floor (`α > log_2(p / (p - 1))`) -/

/-- Exact binary-KL lower floor on `missingDigitEntropy` at the Kakutani pole parent
`kakutaniCornerModP p c (1 + M)` (strictly positive cylinder mass for every odd prime `p ≥ 3`,
including dead-coset primes like `p = 7`). -/
theorem pole_missingDigitEntropy_ge_binKL {p M : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hgt : Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log 2 < α) :
    binKL (1 - (2 : ℝ) ^ (-α)) (1 / (p : ℝ)) / Real.log (p : ℝ) ≤
      missingDigitEntropy p c α M (kakutaniCornerModP p c (1 + M)) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have hα : 0 < α :=
    lt_trans (div_pos (Real.log_pos (by rw [one_lt_div (by linarith)]; linarith))
      (Real.log_pos (by norm_num))) hgt
  have hτ_lo : (1 : ℝ) / (p : ℝ) ≤ 1 - (2 : ℝ) ^ (-α) :=
    ((inv_p_lt_one_sub_two_rpow_neg_iff hp hp_odd).mpr hgt).le
  have hy_k := kakutaniCornerModP_mem (c := c) hp hp_odd hc (k := 1 + M) (by omega)
  have hy_k1 := kakutaniCornerModP_mem (c := c) hp hp_odd hc (k := 1 + M + 1) (by omega)
  have hmem_fib : kakutaniCornerModP p c (1 + M + 1) ∈
      liftFiber p (1 + M) (kakutaniCornerModP p c (1 + M)) :=
    mem_liftFiber_iff.mpr ⟨hy_k1, kakutaniCornerModP_mod_pred hp hp_odd⟩
  exact missingDigitEntropy_ge_binKL_of_child_ge hp hp_odd hc hα hy_k
    (statSyracuseDensity_kakutaniCorner_pos hp hp_odd hc hα M) hmem_fib hτ_lo
    (condChildProb_kakutaniCorner_ge hp hp_odd hc hα)

/-- Explicit algebraic Pinsker floor on `missingDigitEntropy` at the Kakutani pole parent. -/
theorem pole_missingDigitEntropy_ge_pinsker {p M : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hgt : Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log 2 < α) :
    2 * (1 - (2 : ℝ) ^ (-α) - 1 / (p : ℝ)) ^ 2 / Real.log (p : ℝ) ≤
      missingDigitEntropy p c α M (kakutaniCornerModP p c (1 + M)) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have hα : 0 < α :=
    lt_trans (div_pos (Real.log_pos (by rw [one_lt_div (by linarith)]; linarith))
      (Real.log_pos (by norm_num))) hgt
  have hτ_lo : (1 : ℝ) / (p : ℝ) ≤ 1 - (2 : ℝ) ^ (-α) :=
    ((inv_p_lt_one_sub_two_rpow_neg_iff hp hp_odd).mpr hgt).le
  have hy_k := kakutaniCornerModP_mem (c := c) hp hp_odd hc (k := 1 + M) (by omega)
  have hy_k1 := kakutaniCornerModP_mem (c := c) hp hp_odd hc (k := 1 + M + 1) (by omega)
  have hmem_fib : kakutaniCornerModP p c (1 + M + 1) ∈
      liftFiber p (1 + M) (kakutaniCornerModP p c (1 + M)) :=
    mem_liftFiber_iff.mpr ⟨hy_k1, kakutaniCornerModP_mod_pred hp hp_odd⟩
  exact missingDigitEntropy_ge_pinsker_of_child_ge hp hp_odd hc hα hy_k
    (statSyracuseDensity_kakutaniCorner_pos hp hp_odd hc hα M) hmem_fib hτ_lo
    (condChildProb_kakutaniCorner_ge hp hp_odd hc hα)

/-- Exact equality of conditional missing-digit entropy at the off-shell `×2⁻¹` preimage
`poleHalfModP p c (1 + M)` (`-1/2 mod 3^{1+M}` at `p = 3, c = 1`) and the Kakutani pole
`kakutaniCornerModP p c (1 + M)` for every `M ≥ 1`. -/
theorem missingDigitEntropy_poleHalf_eq_kakutaniCorner {p M : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) (hM : 1 ≤ M) :
    missingDigitEntropy p c α M (poleHalfModP p c (1 + M)) =
      missingDigitEntropy p c α M (kakutaniCornerModP p c (1 + M)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  have hu_off : poleHalfModP p c (1 + (m + 1)) ∉ oddChildLevel2Shell p c (m + 1) := by
    simpa [show 1 + (m + 1) = (m + 1) + 1 by omega] using
      poleHalfModP_not_mem_shell (c := c) hp hp_odd hc (k := m + 1) (by omega)
  have h := missingDigitEntropy_off_shell_mul2_eq hp hp_odd hc hα hM
    (poleHalfModP_mem hp hp_odd hc (by omega)) hu_off
    (statSyracuseDensity_poleHalf_pos hp hp_odd hc hα hM)
  rwa [mul2PowP_poleHalfModP_eq hp hp_odd hc (by omega)] at h

/-- **Universal Cramer-Kakutani worst-case conditional entropy floor:**
For every odd prime `p ≥ 3`, `p ∤ c`, and `α > log_2(p / (p - 1))`, there exists `c_pole > 0`
such that for every `M : ℕ` (child level `1 + M + 1 ≥ 2`), both the strictly positive Kakutani
pole parent cylinder and `maxMissingDigitEntropy` stay at least `c_pole`. -/
theorem maxMissingDigitEntropy_ge_pole_floor {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hgt : Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log 2 < α) :
    ∃ c_pole : ℝ, 0 < c_pole ∧
      ∀ M : ℕ,
        0 < statSyracuseDensity p c α M (kakutaniCornerModP p c (1 + M)) ∧
        c_pole ≤ missingDigitEntropy p c α M (kakutaniCornerModP p c (1 + M)) ∧
        c_pole ≤ maxMissingDigitEntropy hp c α M := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have hα : 0 < α :=
    lt_trans (div_pos (Real.log_pos (by rw [one_lt_div (by linarith)]; linarith))
      (Real.log_pos (by norm_num))) hgt
  have hdiff : 0 < (1 - (2 : ℝ) ^ (-α)) - 1 / (p : ℝ) :=
    sub_pos.mpr ((inv_p_lt_one_sub_two_rpow_neg_iff hp hp_odd).mpr hgt)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  refine ⟨2 * (1 - (2 : ℝ) ^ (-α) - 1 / (p : ℝ)) ^ 2 / Real.log (p : ℝ), by positivity, fun M => ?_⟩
  have hpos := statSyracuseDensity_kakutaniCorner_pos (c := c) hp hp_odd hc hα M
  have hlb := pole_missingDigitEntropy_ge_pinsker (M := M) hp hp_odd hc hgt
  have hsup : missingDigitEntropy p c α M (kakutaniCornerModP p c (1 + M)) ≤
      maxMissingDigitEntropy hp c α M :=
    Finset.le_sup' (missingDigitEntropy p c α M)
      (kakutaniCornerModP_mem hp hp_odd hc (k := 1 + M) (by omega))
  exact ⟨hpos, hlb, hlb.trans hsup⟩

/-- **Permanent obstruction to naive `r = 1` Varju `α_max → 0` proofs** on every odd prime
`p ≥ 3`, `p ∤ c`, and `α > log_2(p / (p - 1))`. -/
theorem not_tendsto_maxMissingDigitEntropy_zero {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hgt : Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log 2 < α) :
    ¬ Tendsto (fun M : ℕ => maxMissingDigitEntropy hp c α M) atTop (nhds 0) := by
  intro ht
  obtain ⟨c_pole, hc_pos, hlb⟩ := maxMissingDigitEntropy_ge_pole_floor hp hp_odd hc hgt
  obtain ⟨M, hM⟩ := (ht.eventually (gt_mem_nhds hc_pos)).exists
  linarith [(hlb M).2.2]

/-! ## 2. Certified Explicit Witnesses (`p = 3`, `p = 5` at `s_*(5)`, and `p = 7`) -/

private lemma log_three_lt_ten_ninths : Real.log 3 < (10 / 9 : ℝ) := by
  have he : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlt : (3 : ℝ) ^ (9 : ℕ) < Real.exp 10 := by
    calc (3 : ℝ) ^ (9 : ℕ) < (271 / 100 : ℝ) ^ (10 : ℕ) := by norm_num
      _ < (Real.exp 1) ^ (10 : ℕ) := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ 9) hlt
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  linarith

private lemma log_five_lt_five_thirds : Real.log 5 < (5 / 3 : ℝ) := by
  have he : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlt : (5 : ℝ) ^ (3 : ℕ) < Real.exp 5 := by
    calc (5 : ℝ) ^ (3 : ℕ) < (271 / 100 : ℝ) ^ (5 : ℕ) := by norm_num
      _ < (Real.exp 1) ^ (5 : ℕ) := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < (5 : ℝ) ^ 3) hlt
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  linarith

private lemma log_seven_lt_two : Real.log 7 < (2 : ℝ) := by
  have he : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlt : (7 : ℝ) < Real.exp 2 := by
    calc (7 : ℝ) < (271 / 100 : ℝ) ^ (2 : ℕ) := by norm_num
      _ < (Real.exp 1) ^ (2 : ℕ) := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 7) hlt
  rwa [Real.log_exp] at hlog

private lemma p3_one_gt_s_sing : Real.log ((3 : ℝ) / ((3 : ℝ) - 1)) / Real.log 2 < (1 : ℝ) := by
  have hp : Nat.Prime 3 := by decide
  have hgt_nat : Real.log (((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1)) / Real.log 2 < (1 : ℝ) := by
    rw [← inv_p_lt_one_sub_two_rpow_neg_iff hp (by decide), Real.rpow_neg_one]; norm_num
  simpa using hgt_nat

private lemma p5_half_gt_s_sing : Real.log ((5 : ℝ) / ((5 : ℝ) - 1)) / Real.log 2 < (1 / 2 : ℝ) := by
  have hp : Nat.Prime 5 := by decide
  have hgt_nat : Real.log (((5 : ℕ) : ℝ) / (((5 : ℕ) : ℝ) - 1)) / Real.log 2 < (1 / 2 : ℝ) := by
    rw [← inv_p_lt_one_sub_two_rpow_neg_iff hp (by decide)]
    have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h2half : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
    rw [h2half, show ((5 : ℕ) : ℝ) = (5 : ℝ) by norm_num]
    have h1 : (Real.sqrt 2)⁻¹ < 4 / 5 := by
      rw [inv_lt_comm₀ hsq_pos (by norm_num : (0 : ℝ) < 4 / 5)]
      have h := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 4)).mpr (by norm_num : (5 / 4 : ℝ) ^ 2 < 2)
      norm_num at h ⊢; exact h
    linarith
  simpa using hgt_nat

/-- **Certified `(p = 3, ∀ 3 ∤ c, α = 1)` pole-conditional entropy floor:**
For every `3 ∤ c` and every `M : ℕ`, `cond ≥ 1/2` and `missingDigitEntropy ≥ 1/20`. -/
theorem p3_alpha1_pole_entropy_floor {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (M : ℕ) :
    (1 / 2 : ℝ) ≤
      condChildProb 3 c 1 M (kakutaniCornerModP 3 c (1 + M)) (kakutaniCornerModP 3 c (1 + M + 1)) ∧
    (1 / 20 : ℝ) ≤ missingDigitEntropy 3 c 1 M (kakutaniCornerModP 3 c (1 + M)) ∧
    (1 / 20 : ℝ) ≤ maxMissingDigitEntropy (by decide : Nat.Prime 3) c 1 M := by
  have hp : Nat.Prime 3 := by decide
  have hcond : (1 / 2 : ℝ) ≤
      condChildProb 3 c 1 M (kakutaniCornerModP 3 c (1 + M)) (kakutaniCornerModP 3 c (1 + M + 1)) := by
    have h := condChildProb_kakutaniCorner_ge (p := 3) (M := M) (c := c) (α := 1) hp (by decide) hc one_pos
    rw [Real.rpow_neg_one] at h; norm_num at h; exact h
  have hpin := pole_missingDigitEntropy_ge_pinsker (p := 3) (M := M) (c := c) (α := 1)
    hp (by decide) hc p3_one_gt_s_sing
  rw [Real.rpow_neg_one] at hpin
  have hlog_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hval : (1 / 20 : ℝ) ≤ 2 * (1 - (2 : ℝ)⁻¹ - 1 / ((3 : ℕ) : ℝ)) ^ 2 / Real.log ((3 : ℕ) : ℝ) := by
    rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, le_div_iff₀ hlog_pos]
    nlinarith [log_three_lt_ten_ninths]
  have hlb := hval.trans hpin
  exact ⟨hcond, hlb, hlb.trans (Finset.le_sup' (missingDigitEntropy 3 c 1 M)
    (kakutaniCornerModP_mem hp (by decide) hc (k := 1 + M) (by omega)))⟩

/-- Exact `p = 3, c = 1, α = 1, M = 0` (`mod 3^2 = 9`) verification matching `oracle_w15b.py`:
`kakutaniCornerModP = 2 → 8` (`j = 2`), `poleHalfModP = 1 → 4` (`j = 1`), and
`cond(8 | 2) = cond(4 | 1) = 11 / 21`. -/
theorem p3_alpha1_m0_exact_witness :
    kakutaniCornerModP 3 1 1 = 2 ∧
    kakutaniCornerModP 3 1 2 = 8 ∧
    poleHalfModP 3 1 1 = 1 ∧
    poleHalfModP 3 1 2 = 4 ∧
    condChildProb 3 1 1 0 2 8 = (11 / 21 : ℝ) ∧
    condChildProb 3 1 1 0 1 4 = (11 / 21 : ℝ) := by
  have hp : Nat.Prime 3 := by decide
  have hc1 : ¬ ((3 : ℤ) ∣ (1 : ℤ)) := by decide
  have hy1 : kakutaniCornerModP 3 1 1 = 2 := by rw [kakutaniCornerModP_three_one_eq 1 le_rfl]; norm_num
  have hy2 : kakutaniCornerModP 3 1 2 = 8 := by rw [kakutaniCornerModP_three_one_eq 2 (by decide)]; norm_num
  have hh1 : poleHalfModP 3 1 1 = 1 := by rw [(poleHalfModP_three_one_eq 1 le_rfl).1]; norm_num
  have hh2 : poleHalfModP 3 1 2 = 4 := by rw [(poleHalfModP_three_one_eq 2 (by decide)).1]; norm_num
  have hwt1 : ∀ u ∈ coprimeModP 3 1, statSyracuseDensity 3 1 1 0 u =
      if u = 1 then (2 / 3 : ℝ) else (4 / 3 : ℝ) := fun u hu => by
    rw [statSyracuseDensity_three_one_eq_kirchhoffWeight hc1 hu,
        kirchhoffWeight_pos_one_eq_two_div_21_towerEigVec 1 le_rfl u]
    have h12 : u = 1 ∨ u = 2 := by simpa [show coprimeModP 3 1 = {1, 2} by decide] using hu
    rcases h12 with rfl | rfl <;> simp [towerEigVec, towerBaseV1,
      CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase.modThreeFibreAvg] <;> norm_num
  have hwt2 : ∀ r ∈ coprimeModP 3 2, statSyracuseDensity 3 1 1 1 r =
      if r = 1 then 16 / 21 else if r = 2 then 32 / 21
      else if r = 4 then 22 / 21 else if r = 5 then 8 / 21
      else if r = 7 then 4 / 21 else 44 / 21 := fun r hr => by
    rw [statSyracuseDensity_three_one_eq_kirchhoffWeight hc1 hr,
        kirchhoffWeight_pos_one_eq_two_div_21_towerEigVec 2 (by decide) r,
        towerEigVec_succ_eq (k := 1) le_rfl r]
    simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, towerRHS,
      towerEigVec, towerBaseV1,
      CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase.modThreeFibreAvg]
    have hs : r ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ) := by
      simpa [show coprimeModP 3 2 = {1, 2, 4, 5, 7, 8} by decide] using hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hcond28 : condChildProb 3 1 1 0 2 8 = (11 / 21 : ℝ) := by
    rw [condChildProb_eq_div_p_mul hp (by decide) hc1 one_pos (by decide),
        hwt2 8 (by decide), hwt1 2 (by decide)]
    norm_num
  have hcond14 : condChildProb 3 1 1 0 1 4 = (11 / 21 : ℝ) := by
    rw [condChildProb_eq_div_p_mul hp (by decide) hc1 one_pos (by decide),
        hwt2 4 (by decide), hwt1 1 (by decide)]
    norm_num
  exact ⟨hy1, hy2, hh1, hh2, hcond28, hcond14⟩

/-- **Exact `p = 5` critical root `s_*(5)` properties:**
1. There exists `s_star ∈ (1/2, 1)` with `kirchhoffLamP 5 s_star = 1`.
2. Every `s_star ∈ (0, 1)` with `kirchhoffLamP 5 s_star = 1` satisfies `1/2 < s_star`. -/
theorem p5_sStar_exists_and_gt_half :
    (∃ s_star : ℝ, (1 / 2 : ℝ) < s_star ∧ s_star < 1 ∧ kirchhoffLamP 5 s_star = 1) ∧
    (∀ s_star : ℝ, 0 < s_star → kirchhoffLamP 5 s_star = 1 → (1 / 2 : ℝ) < s_star) := by
  have hlam_half_gt1 : (1 : ℝ) < kirchhoffLamP 5 (1 / 2) := by
    unfold kirchhoffLamP
    have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
    have h5 : (5 : ℝ) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt 5)⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
          Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
    have hs2_gt1 : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    rw [show ((5 : ℕ) : ℝ) = (5 : ℝ) by norm_num, h2, h5, one_lt_div (by linarith)]
    have hprod : (Real.sqrt 2 - 1) * Real.sqrt 5 < 1 := by
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have h14 : (14 : ℝ) < 10 * Real.sqrt 2 := by nlinarith
      nlinarith
    have := mul_lt_mul_of_pos_right hprod (inv_pos.mpr hs5_pos)
    rwa [mul_assoc, mul_inv_cancel₀ hs5_pos.ne', mul_one, one_mul] at this
  have hlam_five_sixths_lt1 : kirchhoffLamP 5 (5 / 6) < 1 := by
    unfold kirchhoffLamP
    have h2_pos : 0 < (2 : ℝ) ^ (5 / 6 : ℝ) - 1 := by
      linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 5 / 6)]
    rw [show ((5 : ℕ) : ℝ) = (5 : ℝ) by norm_num, div_lt_one h2_pos]
    have h5_lt : (5 : ℝ) ^ ((5 / 6 : ℝ) - 1) < 10 / 13 := by
      rw [show (5 / 6 : ℝ) - 1 = -(1 / 6 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          inv_lt_comm₀ (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)]
      have hpow : (13 / 10 : ℝ) ^ (6 : ℕ) < ((5 : ℝ) ^ (1 / 6 : ℝ)) ^ (6 : ℕ) := by
        rw [← Real.rpow_natCast ((5 : ℝ) ^ (1 / 6 : ℝ)) 6,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
      by_contra hle; push Not at hle
      linarith [pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5) _) hle 6]
    have h2_gt : (23 / 13 : ℝ) < (2 : ℝ) ^ (5 / 6 : ℝ) := by
      have hpow : (23 / 13 : ℝ) ^ (6 : ℕ) < ((2 : ℝ) ^ (5 / 6 : ℝ)) ^ (6 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (5 / 6 : ℝ)) 6,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      by_contra hle; push Not at hle
      linarith [pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hle 6]
    linarith
  have hcont : ContinuousOn (kirchhoffLamP 5) (Icc (1 / 2 : ℝ) (5 / 6)) := fun t ht => by
    unfold kirchhoffLamP
    have hnum : ContinuousAt (fun x : ℝ => ((5 : ℕ) : ℝ) ^ (x - 1)) t :=
      (Real.continuousAt_const_rpow (by norm_num : ((5 : ℕ) : ℝ) ≠ 0)).comp
        (continuousAt_id.sub continuousAt_const)
    have hden : ContinuousAt (fun x : ℝ => (2 : ℝ) ^ x - 1) t :=
      ((Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).comp continuousAt_id).sub
        continuousAt_const
    have hne : (2 : ℝ) ^ t - 1 ≠ 0 := by
      have := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith [ht.1] : 0 < t)
      linarith
    exact (hnum.div hden hne).continuousWithinAt
  have hex : ∃ s_star : ℝ, (1 / 2 : ℝ) < s_star ∧ s_star < 1 ∧ kirchhoffLamP 5 s_star = 1 := by
    have hmem : (1 : ℝ) ∈ Ioo (kirchhoffLamP 5 (5 / 6)) (kirchhoffLamP 5 (1 / 2)) :=
      ⟨hlam_five_sixths_lt1, hlam_half_gt1⟩
    have hsub := intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 5 / 6) hcont
    obtain ⟨s, hs, hseq⟩ := hsub ⟨hmem.1.le, hmem.2.le⟩
    refine ⟨s, lt_of_le_of_ne hs.1 fun h => ?_, by linarith [hs.2], hseq⟩
    rw [← h] at hseq; linarith [hmem.2]
  have hlog_deriv_neg : ∀ t ∈ Ioc (0 : ℝ) (1 / 2),
      HasDerivAt (fun x : ℝ => Real.log (kirchhoffLamP 5 x))
        (Real.log 5 - Real.log 2 / (1 - (2 : ℝ) ^ (-t))) t ∧
      Real.log 5 - Real.log 2 / (1 - (2 : ℝ) ^ (-t)) < 0 := by
    intro t ht
    have h2t_gt1 : (1 : ℝ) < (2 : ℝ) ^ t := Real.one_lt_rpow (by norm_num) ht.1
    have hden_pos : 0 < (2 : ℝ) ^ t - 1 := by linarith
    have hd_num : HasDerivAt (fun x : ℝ => (x - 1) * Real.log 5) (Real.log 5) t := by
      simpa using ((hasDerivAt_id t).sub (hasDerivAt_const t (1 : ℝ))).mul_const (Real.log 5)
    have hd_2 : HasDerivAt (fun x : ℝ => (2 : ℝ) ^ x - 1) ((2 : ℝ) ^ t * Real.log 2) t := by
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (x * Real.log 2))
          (Real.exp (t * Real.log 2) * Real.log 2) t := by
        simpa using ((hasDerivAt_id t).mul_const (Real.log 2)).exp
      have h2x : (fun x : ℝ => (2 : ℝ) ^ x) = fun x : ℝ => Real.exp (x * Real.log 2) :=
        funext fun x => by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      have hsub := hexp.sub (hasDerivAt_const t (1 : ℝ))
      rw [← h2x, show Real.exp (t * Real.log 2) = (2 : ℝ) ^ t by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]] at hsub
      simpa [Pi.sub_def] using hsub
    have hd_log : HasDerivAt (fun x : ℝ => Real.log ((2 : ℝ) ^ x - 1))
        ((2 : ℝ) ^ t * Real.log 2 / ((2 : ℝ) ^ t - 1)) t :=
      hd_2.log hden_pos.ne'
    have hlog_eq : (fun x : ℝ => Real.log (kirchhoffLamP 5 x)) =ᶠ[nhds t]
        fun x : ℝ => (x - 1) * Real.log 5 - Real.log ((2 : ℝ) ^ x - 1) := by
      filter_upwards [lt_mem_nhds ht.1] with x hx
      have hdx : 0 < (2 : ℝ) ^ x - 1 := by linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hx]
      unfold kirchhoffLamP
      rw [show ((5 : ℕ) : ℝ) = (5 : ℝ) by norm_num,
          Real.log_div (Real.rpow_pos_of_pos (by norm_num) _).ne' hdx.ne',
          Real.log_rpow (by norm_num : (0 : ℝ) < 5)]
    have hfrac_eq : (2 : ℝ) ^ t * Real.log 2 / ((2 : ℝ) ^ t - 1) =
        Real.log 2 / (1 - (2 : ℝ) ^ (-t)) := by
      have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by linarith
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [h2t_pos.ne', hden_pos.ne']
    have hd : HasDerivAt (fun x : ℝ => Real.log (kirchhoffLamP 5 x))
        (Real.log 5 - Real.log 2 / (1 - (2 : ℝ) ^ (-t))) t :=
      ((hd_num.sub hd_log).congr_of_eventuallyEq hlog_eq).congr_deriv (by rw [hfrac_eq])
    have h1m_pos : 0 < 1 - (2 : ℝ) ^ (-t) := by
      linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith [ht.1] : -t < 0)]
    have h1m_lt : 1 - (2 : ℝ) ^ (-t) < 3 / 10 := by
      have hle : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-t) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith [ht.2])
      have hgt : (7 / 10 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
            lt_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
        have := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 10 / 7)).mpr (by norm_num : (2 : ℝ) < (10 / 7 : ℝ) ^ 2)
        norm_num at this ⊢; exact this
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h10_3 : Real.log 5 < (10 / 3 : ℝ) * Real.log 2 := by
      have h3 : ((3 : ℕ) : ℝ) * Real.log 5 < ((10 : ℕ) : ℝ) * Real.log 2 := by
        rw [← Real.log_pow, ← Real.log_pow]
        exact Real.log_lt_log (by norm_num) (by norm_num)
      push_cast at h3; linarith
    have hdiv_gt : (10 / 3 : ℝ) * Real.log 2 < Real.log 2 / (1 - (2 : ℝ) ^ (-t)) := by
      rw [lt_div_iff₀ h1m_pos]; nlinarith
    exact ⟨hd, by linarith⟩
  refine ⟨hex, fun s hs0 hroot => ?_⟩
  by_contra hle
  push Not at hle
  have hanti : AntitoneOn (fun x : ℝ => Real.log (kirchhoffLamP 5 x)) (Icc s (1 / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s (1 / 2)) ?_ ?_ ?_
    · intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hs0 ht.1
      have hden_ne : (2 : ℝ) ^ t - 1 ≠ 0 := by
        linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) ht_pos]
      have hd := (hlog_deriv_neg t ⟨ht_pos, ht.2⟩).1
      exact hd.continuousAt.continuousWithinAt
    · rw [interior_Icc]; intro t ht
      exact (hlog_deriv_neg t ⟨lt_trans hs0 ht.1, ht.2.le⟩).1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht
      have h := hlog_deriv_neg t ⟨lt_trans hs0 ht.1, ht.2.le⟩
      rw [h.1.deriv]; exact h.2.le
  have hge := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  have hlog_pos : 0 < Real.log (kirchhoffLamP 5 (1 / 2)) := Real.log_pos hlam_half_gt1
  dsimp only at hge
  rw [hroot, Real.log_one] at hge
  linarith

/-- **Certified `(p = 5, ∀ 5 ∤ c, α = s_*(5))` pole-conditional entropy floor:**
For every `s_star > 0` with `kirchhoffLamP 5 s_star = 1`, every `5 ∤ c`, and every `M : ℕ`,
`1/100 ≤ missingDigitEntropy 5 c s_star M (kakutaniCornerModP 5 c (1 + M))`. -/
theorem p5_sStar_pole_entropy_floor {c : ℤ} {s_star : ℝ}
    (hc : ¬ ((5 : ℤ) ∣ c)) (hs0 : 0 < s_star) (hroot : kirchhoffLamP 5 s_star = 1) (M : ℕ) :
    (1 / 100 : ℝ) ≤ missingDigitEntropy 5 c s_star M (kakutaniCornerModP 5 c (1 + M)) ∧
    (1 / 100 : ℝ) ≤ maxMissingDigitEntropy (by decide : Nat.Prime 5) c s_star M := by
  have hp : Nat.Prime 5 := by decide
  have hs_half : (1 / 2 : ℝ) < s_star := p5_sStar_exists_and_gt_half.2 s_star hs0 hroot
  have hgt : Real.log ((5 : ℝ) / ((5 : ℝ) - 1)) / Real.log 2 < s_star :=
    lt_trans p5_half_gt_s_sing hs_half
  have hpin := pole_missingDigitEntropy_ge_pinsker (p := 5) (M := M) (c := c) (α := s_star)
    hp (by decide) hc hgt
  have hdiff_ge : (92 / 1000 : ℝ) ≤ 1 - (2 : ℝ) ^ (-s_star) - 1 / ((5 : ℕ) : ℝ) := by
    have hpow_le : (2 : ℝ) ^ (-s_star) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
    have h2half : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 708 / 1000 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
          inv_lt_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
      have := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1000 / 708)).mpr
        (by norm_num : (1000 / 708 : ℝ) ^ 2 < 2)
      norm_num at this ⊢; exact this
    rw [show ((5 : ℕ) : ℝ) = (5 : ℝ) by norm_num]; linarith
  have hlog_pos : 0 < Real.log ((5 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  have hval : (1 / 100 : ℝ) ≤
      2 * (1 - (2 : ℝ) ^ (-s_star) - 1 / ((5 : ℕ) : ℝ)) ^ 2 / Real.log ((5 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    have hsq : (92 / 1000 : ℝ) ^ 2 ≤ (1 - (2 : ℝ) ^ (-s_star) - 1 / ((5 : ℕ) : ℝ)) ^ 2 := by nlinarith
    have hlog5 : Real.log ((5 : ℕ) : ℝ) < (5 / 3 : ℝ) := by simpa using log_five_lt_five_thirds
    have h1 : (1 / 100 : ℝ) * Real.log ((5 : ℕ) : ℝ) ≤ (1 / 100 : ℝ) * (5 / 3 : ℝ) := by linarith
    have h2 : (1 / 100 : ℝ) * (5 / 3 : ℝ) ≤ 2 * (92 / 1000 : ℝ) ^ 2 := by norm_num
    linarith
  have hlb := hval.trans hpin
  exact ⟨hlb, hlb.trans (Finset.le_sup' (missingDigitEntropy 5 c s_star M)
    (kakutaniCornerModP_mem hp (by decide) hc (k := 1 + M) (by omega)))⟩

/-- **Dead-coset non-vacuity witness (`p = 7, c = 1, α = 1`):**
Even though `p = 7` has dead cosets (`feketeKrasikovFloor 7 1 = 0`), its Kakutani pole remains
strictly positive with `cond ≥ 1/2` and `missingDigitEntropy ≥ 1/10` for every `M : ℕ`. -/
theorem p7_alpha1_dead_coset_pole_still_biased (M : ℕ) :
    0 < statSyracuseDensity 7 1 1 M (kakutaniCornerModP 7 1 (1 + M)) ∧
    (1 / 2 : ℝ) ≤
      condChildProb 7 1 1 M (kakutaniCornerModP 7 1 (1 + M)) (kakutaniCornerModP 7 1 (1 + M + 1)) ∧
    (1 / 10 : ℝ) ≤ missingDigitEntropy 7 1 1 M (kakutaniCornerModP 7 1 (1 + M)) := by
  have hp : Nat.Prime 7 := by decide
  have hc1 : ¬ ((7 : ℤ) ∣ (1 : ℤ)) := by decide
  have hgt : Real.log ((7 : ℝ) / ((7 : ℝ) - 1)) / Real.log 2 < (1 : ℝ) := by
    have hgt_nat : Real.log (((7 : ℕ) : ℝ) / (((7 : ℕ) : ℝ) - 1)) / Real.log 2 < (1 : ℝ) := by
      rw [← inv_p_lt_one_sub_two_rpow_neg_iff hp (by decide), Real.rpow_neg_one]; norm_num
    simpa using hgt_nat
  have hcond : (1 / 2 : ℝ) ≤
      condChildProb 7 1 1 M (kakutaniCornerModP 7 1 (1 + M)) (kakutaniCornerModP 7 1 (1 + M + 1)) := by
    have h := condChildProb_kakutaniCorner_ge (p := 7) (M := M) (c := 1) (α := 1) hp (by decide) hc1 one_pos
    rw [Real.rpow_neg_one] at h; norm_num at h; exact h
  have hpin := pole_missingDigitEntropy_ge_pinsker (p := 7) (M := M) (c := 1) (α := 1)
    hp (by decide) hc1 hgt
  rw [Real.rpow_neg_one] at hpin
  have hlog_pos : 0 < Real.log (7 : ℝ) := Real.log_pos (by norm_num)
  have hval : (1 / 10 : ℝ) ≤ 2 * (1 - (2 : ℝ)⁻¹ - 1 / ((7 : ℕ) : ℝ)) ^ 2 / Real.log ((7 : ℕ) : ℝ) := by
    rw [show ((7 : ℕ) : ℝ) = (7 : ℝ) by norm_num, le_div_iff₀ hlog_pos]
    nlinarith [log_seven_lt_two]
  exact ⟨statSyracuseDensity_kakutaniCorner_pos hp (by decide) hc1 one_pos M, hcond, hval.trans hpin⟩

/-! ## 3. Honest Non-Circular Contrast with `SB #676` (`KrasikovSubexpMinToQ1Bridge`) -/

/-- **Non-circular refinement note (`SB #679` vs `SB #676`):**
`maxMissingDigitEntropy ≥ c_pole > 0` rules out naive `r = 1` Varju `α_max → 0` proofs, NOT
`SB #676` (`SubexpMin ⇒ Q1`). This theorem connects both side-by-side: even in the presence of
the uniform pole entropy floor, any eventual subexponential lower envelope on
`statSyracuseDensity p 1 α` still closes `feketeKrasikovFloor p α = 1` via `SB #676`.
`collatz_conjecture_closed = false`. -/
theorem pole_floor_compatible_with_subexp_min_to_q1 {p : ℕ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hgt : Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log 2 < α)
    (hf_pos : ∀ᶠ M : ℕ in atTop, 0 < f M)
    (hf_lim : Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1))
    (hf_le : ∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
      f M ≤ statSyracuseDensity p 1 α M r) :
    (∃ c_pole : ℝ, 0 < c_pole ∧ ∀ M : ℕ, c_pole ≤ maxMissingDigitEntropy hp 1 α M) ∧
    feketeKrasikovFloor p α = 1 := by
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun hd => hp.not_dvd_one (Int.natCast_dvd.mp hd)
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have hα : 0 < α :=
    lt_trans (div_pos (Real.log_pos (by rw [one_lt_div (by linarith)]; linarith))
      (Real.log_pos (by norm_num))) hgt
  obtain ⟨c_pole, hc_pos, hlb⟩ := maxMissingDigitEntropy_ge_pole_floor hp hp_odd hc1 hgt
  exact ⟨⟨c_pole, hc_pos, fun M => (hlb M).2.2⟩,
    eventually_subexp_min_stat_implies_fekete_floor_one hp hp_odd hα hf_pos hf_lim hf_le⟩

/-- **Algebraic compatibility witness:** the probability vector `(1/4, 1/4, 1/2)` on
`Finset.range 3` simultaneously has a uniform positive mass floor `≥ 1/4` AND a positive
missing-digit entropy floor `1 - H / log 3 ≥ 1/20`. -/
theorem pole_bias_compatible_with_uniform_min_floor :
    let q : ℕ → ℝ := fun i => if i = 2 then (1 / 2 : ℝ) else (1 / 4 : ℝ)
    (∀ i ∈ Finset.range 3, (1 / 4 : ℝ) ≤ q i) ∧
    (∑ i ∈ Finset.range 3, q i = 1) ∧
    (1 / 20 : ℝ) ≤ 1 - finsetEntropy (Finset.range 3) q / Real.log 3 := by
  intro q
  have hnn : ∀ i ∈ Finset.range 3, 0 ≤ q i := fun i _ => by dsimp [q]; split_ifs <;> norm_num
  have hsum : ∑ i ∈ Finset.range 3, q i = 1 := by
    simp [Finset.sum_range_succ, q]; norm_num
  have hdp := binKL_le_log_card_sub_finsetEntropy (S := Finset.range 3) (q := q) (r₀ := 2)
    (by simp) (by simp) hnn hsum
  simp only [Finset.card_range, show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num,
    show q 2 = (1 / 2 : ℝ) by simp [q]] at hdp
  have hpin := CollatzAnalytic.KrasikovDoobThermodynamicFreeEnergyBase.binary_kl_ge_two_mul_sq
    (x := (1 / 2 : ℝ)) (y := (1 / 3 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hval : (1 / 20 : ℝ) ≤ 2 * ((1 / 2 : ℝ) - 1 / 3) ^ 2 / Real.log 3 := by
    rw [le_div_iff₀ hlog_pos]; nlinarith [log_three_lt_ten_ninths]
  have hent : (1 / 20 : ℝ) ≤ 1 - finsetEntropy (Finset.range 3) q / Real.log 3 := by
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    have := hval.trans (div_le_div_of_nonneg_right (hpin.trans hdp) hlog_pos.le)
    rw [sub_div, div_self hlog_pos.ne'] at this
    linarith
  exact ⟨fun i _ => by dsimp [q]; split_ifs <;> norm_num, hsum, hent⟩

/-! ## 4. Principal Declaration (`SB #679`) -/

/-- **Principal Declaration (`SB #679`: `krasikov_pole_conditional_entropy_floor_core`):**
Unconditional, non-closing (`collatz_conjecture_closed = false`) Cramer-Kakutani pole-conditional
digit-entropy floor suite across all odd primes `p ≥ 3`, `p ∤ c`, `α > log_2(p / (p - 1))`, and
levels `M : ℕ` (child level `1 + M + 1 ≥ 2`), with exact `poleHalfModP` `×2`-invariance,
certified `p = 3` (`α = 1`), `p = 5` (`α = s_*(5)`), and dead-coset `p = 7` witnesses, and
honest non-circular contrast with `SB #676` (`KrasikovSubexpMinToQ1Bridge`). -/
theorem krasikov_pole_conditional_entropy_floor_core :
    (∀ {p M r : ℕ} {c : ℤ} {α : ℝ}, p.Prime → p % 2 = 1 → 0 < α →
      r ∈ coprimeModP p (1 + M + 1) →
      statSyracuseDensity p c α (M + 1) r =
        (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) *
            dualCP p c (1 + M + 1) (statSyracuseDensity p c α M) r +
          (2 : ℝ) ^ (-α) *
            statSyracuseDensity p c α (M + 1) (mul2PowP p (1 + M + 1) 1 r)) ∧
    (∀ {p M : ℕ} {c : ℤ} {α : ℝ}, p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α →
      1 - (2 : ℝ) ^ (-α) ≤
        condChildProb p c α M (kakutaniCornerModP p c (1 + M))
          (kakutaniCornerModP p c (1 + M + 1))) ∧
    (∀ {p : ℕ} {c : ℤ} {α : ℝ} (hp : p.Prime), p % 2 = 1 → ¬ ((p : ℤ) ∣ c) →
      Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log 2 < α →
      ∃ c_pole : ℝ, 0 < c_pole ∧
        ∀ M : ℕ,
          0 < statSyracuseDensity p c α M (kakutaniCornerModP p c (1 + M)) ∧
          c_pole ≤ missingDigitEntropy p c α M (kakutaniCornerModP p c (1 + M)) ∧
          c_pole ≤ maxMissingDigitEntropy hp c α M) ∧
    (∀ {p : ℕ} {c : ℤ} {α : ℝ} (hp : p.Prime), p % 2 = 1 → ¬ ((p : ℤ) ∣ c) →
      Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log 2 < α →
      ¬ Tendsto (fun M : ℕ => maxMissingDigitEntropy hp c α M) atTop (nhds 0)) ∧
    (∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) → ∀ M : ℕ,
      (1 / 20 : ℝ) ≤ missingDigitEntropy 3 c 1 M (kakutaniCornerModP 3 c (1 + M))) ∧
    (∀ {c : ℤ} {s_star : ℝ}, ¬ ((5 : ℤ) ∣ c) → 0 < s_star → kirchhoffLamP 5 s_star = 1 →
      ∀ M : ℕ, (1 / 100 : ℝ) ≤ missingDigitEntropy 5 c s_star M (kakutaniCornerModP 5 c (1 + M))) ∧
    (∀ {p : ℕ} {α : ℝ} {f : ℕ → ℝ} (hp : p.Prime), p % 2 = 1 →
      Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log 2 < α →
      (∀ᶠ M : ℕ in atTop, 0 < f M) →
      Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) →
      (∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M), f M ≤ statSyracuseDensity p 1 α M r) →
      (∃ c_pole : ℝ, 0 < c_pole ∧ ∀ M : ℕ, c_pole ≤ maxMissingDigitEntropy hp 1 α M) ∧
        feketeKrasikovFloor p α = 1) :=
  ⟨fun hp ho hα hr => statSyracuseDensity_two_map_pullback hp ho hα hr,
   fun hp ho hc hα => condChildProb_kakutaniCorner_ge hp ho hc hα,
   fun hp ho hc hgt => maxMissingDigitEntropy_ge_pole_floor hp ho hc hgt,
   fun hp ho hc hgt => not_tendsto_maxMissingDigitEntropy_zero hp ho hc hgt,
   fun hc M => (p3_alpha1_pole_entropy_floor hc M).2.1,
   fun hc hs0 hroot M => (p5_sStar_pole_entropy_floor hc hs0 hroot M).1,
   fun hp ho hgt hfp hfl hfle => pole_floor_compatible_with_subexp_min_to_q1 hp ho hgt hfp hfl hfle⟩

end

end CollatzAnalytic.KrasikovPoleConditionalEntropyFloorCore

-- APAF Bioinformatics | KrasikovPoleConditionalEntropyFloorCore.lean | Approved | 2026-12-26