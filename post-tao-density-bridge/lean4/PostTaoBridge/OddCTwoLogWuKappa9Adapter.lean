/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoLogWuPadeKappa9

/-!
# Unconditional `κ = 9` Irrationality-Measure Adapter (`OddCTwoLogWuKappa9Adapter`)

Isolates `CollatzAnalytic.TwoLogWuPadeKappa9` (zero `MeasureTheory` in theorem statements) and
converts `linear_form_two_log_kappa9_unconditional : ∃ C₉ : ℝ, HasTwoLogMeasure 9 C₉` into
`|q * log₂ 3 - p| ≥ c_irr * |q|^(-9)` for all `q ≠ 0, p : ℤ`.
Attribution: Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `22986677`, tag `r8`), Idris Ali
Shaik (`SSRN 7290240`, `aiXiv:2610.02411`), Lech Mazur (`aiXiv:2609.01706`), Jaan Allikvere
(`doi:10.5281/zenodo.21499244`), Naoufal El Jaouhari (`doi:10.5281/zenodo.23377671`, `24143728`),
Terence Tao (`arXiv:1909.03562`). Posture: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCTwoLogWuKappa9Adapter

open Real CollatzAnalytic CollatzAnalytic.TwoLogWuPadeKappa9

theorem logTwoThree_gt_nineteen_twelfths : (19 : ℝ) / 12 < Real.log 3 / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ (19 : ℕ) < (3 : ℝ) ^ (12 : ℕ))
  rw [Real.log_pow, Real.log_pow] at hlt
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 12) hlog2]
  linarith [show (19 : ℝ) * Real.log 2 < 12 * Real.log 3 by simpa using hlt]

theorem logTwoThree_lt_eight_fifths : Real.log 3 / Real.log 2 < (8 : ℝ) / 5 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ))
  rw [Real.log_pow, Real.log_pow] at hlt
  rw [div_lt_div_iff₀ hlog2 (by norm_num : (0 : ℝ) < 5)]
  linarith [show (5 : ℝ) * Real.log 3 < 8 * Real.log 2 by simpa using hlt]

/-- Parametric four-case conversion (`p ≤ 0`, `1 ≤ p < q`, `q ≤ p ≤ 2q`, `p > 2q`) of
`HasTwoLogMeasure κ Cκ` into the standard irrationality-measure lower bound on
`|(q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ)|`. -/
theorem log2_3_irrationality_measure_of_hasTwoLogMeasure {κ Cκ : ℝ}
    (hmeas : HasTwoLogMeasure κ Cκ) :
    ∃ c_irr : ℝ, 0 < c_irr ∧ ∀ q : ℕ, 1 ≤ q → ∀ p : ℤ,
      c_irr * (q : ℝ) ^ (-κ) ≤ |(q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ)| := by
  rcases hmeas with ⟨hκ, hCκ, hbound⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2κ : 0 < (2 : ℝ) ^ κ := Real.rpow_pos_of_pos (by norm_num) κ
  let c_mid : ℝ := 1 / ((2 : ℝ) ^ κ * Cκ * Real.log 2)
  have hc_mid : 0 < c_mid := by dsimp [c_mid]; positivity
  let c_irr : ℝ := min (2 / 5 : ℝ) c_mid
  have hc_irr : 0 < c_irr := lt_min (by norm_num) hc_mid
  refine ⟨c_irr, hc_irr, fun q hq p => ?_⟩
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le zero_lt_one hq_ge1
  have hqrpow_pos : 0 < (q : ℝ) ^ (-κ) := Real.rpow_pos_of_pos hq_pos (-κ)
  have hbase_25 : c_irr * (q : ℝ) ^ (-κ) ≤ (2 / 5 : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 (by linarith))
      hc_irr.le).trans (by rw [mul_one]; exact min_le_left _ _)
  have hgt1912 := logTwoThree_gt_nineteen_twelfths
  have hlt85 := logTwoThree_lt_eight_fifths
  by_cases hp0 : p ≤ 0
  · have hp_r : (p : ℝ) ≤ 0 := by exact_mod_cast hp0
    have hdiff : (1 : ℝ) ≤ (q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ) := by nlinarith
    rw [abs_of_nonneg (by linarith)]; linarith
  · push Not at hp0
    by_cases hpq : p < (q : ℤ)
    · have hp_r : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
      have hdiff : (7 / 12 : ℝ) ≤ (q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ) := by nlinarith
      rw [abs_of_nonneg (by linarith)]; linarith
    · push Not at hpq
      by_cases hp2q : p ≤ 2 * (q : ℤ)
      · let S : ℕ := p.toNat
        have hS_real : (S : ℝ) = (p : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ p)
        have hraw := hbound S q (by omega) (by omega)
        have habs_eq : |(S : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3| =
            Real.log 2 * |(q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ)| := by
          rw [show (S : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 =
            -(Real.log 2 * ((q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ))) by
              rw [hS_real]; field_simp [hlog2.ne']; ring, abs_neg, abs_mul, abs_of_pos hlog2]
        have hS_rpow : (S : ℝ) ^ κ ≤ (2 : ℝ) ^ κ * (q : ℝ) ^ κ :=
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : S ≤ 2 * q) : (S : ℝ) ≤ 2 * (q : ℝ)) hκ.le).trans_eq
            (Real.mul_rpow (by norm_num) hq_pos.le)
        rw [habs_eq] at hraw
        have hprod : (1 : ℝ) ≤ ((2 : ℝ) ^ κ * Cκ * Real.log 2) * (q : ℝ) ^ κ *
            |(q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ)| := by
          linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS_rpow hCκ.le)
            (by positivity : 0 ≤ Real.log 2 * |(q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ)|)]
        have hmid_le : c_mid * (q : ℝ) ^ (-κ) ≤ |(q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ)| := by
          rw [show c_mid * (q : ℝ) ^ (-κ) = 1 / ((2 : ℝ) ^ κ * Cκ * Real.log 2 * (q : ℝ) ^ κ) by
            dsimp [c_mid]; rw [Real.rpow_neg hq_pos.le]
            field_simp [h2κ.ne', hCκ.ne', hlog2.ne', (Real.rpow_pos_of_pos hq_pos κ).ne'],
            div_le_iff₀ (by positivity)]
          linarith
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hqrpow_pos.le).trans hmid_le
      · push Not at hp2q
        have hp_r : 2 * (q : ℝ) < (p : ℝ) := by exact_mod_cast hp2q
        have hdiff : (2 / 5 : ℝ) ≤ (p : ℝ) - (q : ℝ) * (Real.log 3 / Real.log 2) := by nlinarith
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith

/-- Unconditional irrationality measure `κ = 9` for `Real.log 3 / Real.log 2` on `q ≥ 1`. -/
theorem log2_3_irrationality_measure_9_uncond :
    ∃ c_irr : ℝ, 0 < c_irr ∧ ∀ q : ℕ, 1 ≤ q → ∀ p : ℤ,
      c_irr * (q : ℝ) ^ (-(9 : ℝ)) ≤ |(q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ)| := by
  obtain ⟨_, hmeas⟩ := linear_form_two_log_kappa9_unconditional
  exact log2_3_irrationality_measure_of_hasTwoLogMeasure hmeas

/-- Two-sided integer irrationality measure `κ = 9` for all `q : ℤ, q ≠ 0` and `p : ℤ`. -/
theorem log2_3_dist_int_ge_kappa9 :
    ∃ c_irr : ℝ, 0 < c_irr ∧ ∀ q : ℤ, q ≠ 0 → ∀ p : ℤ,
      c_irr * |(q : ℝ)| ^ (-(9 : ℝ)) ≤ |(q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ)| := by
  obtain ⟨c_irr, hc_pos, hbound⟩ := log2_3_irrationality_measure_9_uncond
  refine ⟨c_irr, hc_pos, fun q hq p => ?_⟩
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · let qn : ℕ := (-q).toNat
    have hqn_r : (qn : ℝ) = -(q : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -q)
    have h := hbound qn (by omega) (-p)
    rw [abs_of_neg (by exact_mod_cast hneg), ← hqn_r]
    rwa [show |(qn : ℝ) * (Real.log 3 / Real.log 2) - ((-p : ℤ) : ℝ)| =
      |(q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ)| by
      rw [hqn_r, Int.cast_neg, show -(q : ℝ) * (Real.log 3 / Real.log 2) - -(p : ℝ) =
        -((q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ)) by ring, abs_neg]] at h
  · let qn : ℕ := q.toNat
    have hqn_r : (qn : ℝ) = (q : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ q)
    have h := hbound qn (by omega) p
    rw [abs_of_pos (by exact_mod_cast hpos)]
    rwa [hqn_r] at h

/-- **Principal Declaration (`odd_c_twolog_wu_kappa9_adapter_core`):**
Bundles the unconditional `ℕ` and `ℤ` `κ = 9` irrationality-measure bounds for `log₂ 3`,
exact brackets `3 ^ 5 < 2 ^ 8` and `2 ^ 19 < 3 ^ 12`, and non-vacuity witnesses at
`(q, p) = (1, 2)` (`≥ 2 / 5`) and `(q, p) = (12, 19)` (`> 0`). -/
theorem odd_c_twolog_wu_kappa9_adapter_core :
    (∃ c_irr : ℝ, 0 < c_irr ∧ ∀ q : ℕ, 1 ≤ q → ∀ p : ℤ,
      c_irr * (q : ℝ) ^ (-(9 : ℝ)) ≤ |(q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ)|) ∧
    (∃ c_irr : ℝ, 0 < c_irr ∧ ∀ q : ℤ, q ≠ 0 → ∀ p : ℤ,
      c_irr * |(q : ℝ)| ^ (-(9 : ℝ)) ≤ |(q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ)|) ∧
    ((3 : ℕ) ^ 5 < 2 ^ 8 ∧ (2 : ℕ) ^ 19 < 3 ^ 12) ∧
    ((2 / 5 : ℝ) ≤ |(1 : ℝ) * (Real.log 3 / Real.log 2) - (2 : ℝ)| ∧
      0 < |(12 : ℝ) * (Real.log 3 / Real.log 2) - (19 : ℝ)|) := by
  refine ⟨log2_3_irrationality_measure_9_uncond, log2_3_dist_int_ge_kappa9, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · have hlt := logTwoThree_lt_eight_fifths
    rw [one_mul, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · exact lt_of_lt_of_le (by linarith [logTwoThree_gt_nineteen_twelfths]) (le_abs_self _)

end PostTaoBridge.OddCTwoLogWuKappa9Adapter

/- APAF Bioinformatics | OddCTwoLogWuKappa9Adapter.lean | Approved | 2026-12-30 -/
