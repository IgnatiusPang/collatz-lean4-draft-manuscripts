/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase

/-!
# Tube-Transfer Matrix `(65, 41)` `R = 5.45` (`W = 101`, `r = 64`) Certificate (`Track 55A` Part 2)

Provides the kernel-checked finite transfer-matrix certificate on `VecTree ℕ 7` for Campaign 55
Track A (`R = 5.45 = 109 / 20`):

- `W = 101 < 128`, `up = 24`, `dn = 41`, `r = 64`:
  `F = (iterTubeTree 101 24 41 64 (initTubeTree 101)).foldMax = 3265173504 = 2^11 * 3^13`,
  satisfying `F^2 < 2^64` and entropy rate `h_cert = log₂ F / 64 < 40 / 81 < 1 / 2`, so
  `1 / h_cert > 81 / 40 = 2.025 > 2.0247`.
-/

namespace CollatzAnalytic.TubeTransferR545Cert

open Real
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase

/-- Converts any kernel-checked natural-number power inequality `a ^ n < b ^ m` into
`(n : ℝ) * Real.log a < (m : ℝ) * Real.log b` without triggering MetaM numeral recursion. -/
lemma nat_pow_lt_imp_log_lt {a b n m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a ^ n < b ^ m) :
    (n : ℝ) * Real.log (a : ℝ) < (m : ℝ) * Real.log (b : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hr : (a : ℝ) ^ n < (b : ℝ) ^ m := by
    have hc : ((a ^ n : ℕ) : ℝ) < ((b ^ m : ℕ) : ℝ) := Nat.cast_lt.mpr h
    simpa only [Nat.cast_pow] using hc
  have hl := Real.log_lt_log (pow_pos ha_pos n) hr
  rwa [Real.log_pow, Real.log_pow] at hl

/-- Exact kernel `decide` certificate for `65/41` (`up = 24, dn = 41, W = 101, r = 64`):
`foldMax = 3265173504` (`F^2 < 2^64`). -/
theorem tube_65_41_w101_r64_cert :
    (iterTubeTree 101 24 41 64 (initTubeTree 101)).foldMax = 3265173504 ∧
    (3265173504 : ℕ) ^ 2 < 2 ^ 64 := by
  decide

/-- Entropy-rate and reciprocal exponent bounds for the `R = 5.45` (`W = 101, r = 64`) certificate:
`h_cert < 2971 / 6016 < 1 / 2` and `20247 / 10000 < 6016 / 2971 < 1 / h_cert`. -/
theorem tube_65_41_w101_entropy_rate_bound :
    let h_cert : ℝ := Real.log (3265173504 : ℝ) / ((64 : ℝ) * Real.log 2)
    0 < h_cert ∧
    h_cert < (2971 / 6016 : ℝ) ∧
    h_cert < (1 / 2 : ℝ) ∧
    (20247 / 10000 : ℝ) < (6016 / 2971 : ℝ) ∧
    (6016 / 2971 : ℝ) < 1 / h_cert := by
  dsimp only
  set h_cert : ℝ := Real.log (3265173504 : ℝ) / ((64 : ℝ) * Real.log 2)
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh_pos : 0 < h_cert := div_pos (Real.log_pos (by norm_num)) (mul_pos (by norm_num) hl2_pos)
  have hl3_pow := nat_pow_lt_imp_log_lt (by decide) (by decide)
    (by decide +kernel : (3 : ℕ) ^ 94 < 2 ^ 149)
  have hF_fac : (3265173504 : ℝ) = (2 : ℝ) ^ (11 : ℕ) * (3 : ℝ) ^ (13 : ℕ) := by norm_num
  have hlogF : Real.log (3265173504 : ℝ) = 11 * Real.log 2 + 13 * Real.log 3 := by
    rw [hF_fac, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hh_lt : h_cert < (2971 / 6016 : ℝ) := by
    dsimp [h_cert]
    rw [hlogF, div_lt_div_iff₀ (mul_pos (by norm_num) hl2_pos) (by norm_num)]
    push_cast at hl3_pow
    nlinarith [hl2_pos]
  have hh_half : h_cert < (1 / 2 : ℝ) := hh_lt.trans (by norm_num)
  have hinv_gt : (6016 / 2971 : ℝ) < 1 / h_cert := by
    rw [lt_div_iff₀ hh_pos]
    nlinarith
  exact ⟨hh_pos, hh_lt, hh_half, by norm_num, hinv_gt⟩

end CollatzAnalytic.TubeTransferR545Cert

-- APAF Bioinformatics | TubeTransferR545Cert.lean | Approved | 2026-12-15
