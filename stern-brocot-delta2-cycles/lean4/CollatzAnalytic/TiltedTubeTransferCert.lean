/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase

/-!
# Zero-Crossing-Penalty `N`-Tilted `VecTree ℕ 7` Certificates (`Track 55C` Part 1)

Defines outgoing state-weighted integer transfer trees (`tiltWeight`, `stepTiltedTubeTree`,
`iterTiltedTubeTree`) over `VecTree ℕ 7` (`W < 128`) and verifies by kernel `decide` the three
Campaign 55 Track C occupancy-tilted certificates (`r = 64`):

1. `65/41` on `[5.30, 35.0]`: `W = 113, mult = 2, z_cap = 41`, `F_tilt = 2591129315051569152` (`ρ_crit < 46/100`).
2. `65/41` on `[1, 8]`: `W = 124, mult = 2, z_cap = 41`, `F_tilt = 5368889407124275200` (`ρ_crit < 48/100`).
3. `19/12` on `[1, 35]`: `W = 63, mult = 4, z_cap = 12`, `F_tilt = 983643163322028771255813937024` (`ρ_crit < 53/100`).
-/

namespace CollatzAnalytic.TiltedTubeTransferCert

open Real
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase

/-- Outgoing state-exit multiplier `mult` on bottom states `z ≤ z_cap`, and `1` above. -/
def tiltWeight (mult z_cap z : ℕ) : ℕ :=
  if z ≤ z_cap then mult else 1

/-- Single backward-weighted step of the `VecTree ℕ 7` tilted transfer operator. -/
def stepTiltedTubeTree (W up dn mult z_cap : ℕ) (v : VecTree ℕ 7) : VecTree ℕ 7 :=
  VecTree.tabulate 7 fun z =>
    if z ≤ W then
      (if dn ≤ z then tiltWeight mult z_cap (z - dn) * v.get (z - dn) else 0) +
      (if z + up ≤ W then tiltWeight mult z_cap (z + up) * v.get (z + up) else 0)
    else 0

/-- `r`-step iteration of `stepTiltedTubeTree` on `VecTree ℕ 7`. -/
def iterTiltedTubeTree (W up dn mult z_cap : ℕ) : ℕ → VecTree ℕ 7 → VecTree ℕ 7
  | 0, v => v
  | r + 1, v => iterTiltedTubeTree W up dn mult z_cap r (stepTiltedTubeTree W up dn mult z_cap v)

/-- Kernel `decide` certificate for `65/41` on `[5.30, 35.0]` (`W = 113, mult = 2, z_cap = 41, r = 64`). -/
theorem tilted_65_41_w113_band_cert :
    (iterTiltedTubeTree 113 24 41 2 41 64 (initTubeTree 113)).foldMax = 2591129315051569152 := by
  decide +kernel

/-- Kernel `decide` certificate for `65/41` on `[1, 8]` (`W = 124, mult = 2, z_cap = 41, r = 64`). -/
theorem tilted_65_41_w124_r8_cert :
    (iterTiltedTubeTree 124 24 41 2 41 64 (initTubeTree 124)).foldMax = 5368889407124275200 := by
  decide +kernel

/-- Kernel `decide` certificate for `19/12` on `[1, 35]` (`W = 63, mult = 4, z_cap = 12, r = 64`). -/
theorem tilted_19_12_w63_r35_cert :
    (iterTiltedTubeTree 63 7 12 4 12 64 (initTubeTree 63)).foldMax =
      983643163322028771255813937024 := by
  decide +kernel

private lemma tilt_entropy_lt_nat {F q n : ℕ} (hF : 1 ≤ F) (hq : 1 ≤ q)
    (hpow : F ^ q < 2 ^ n) :
    Real.log (F : ℝ) / ((64 : ℝ) * Real.log 2) < (n : ℝ) / (64 * (q : ℝ)) := by
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hF_pos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF
  have hr : (F : ℝ) ^ q < (2 : ℝ) ^ n := by
    have hc : ((F ^ q : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := Nat.cast_lt.mpr hpow
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hc
  have hl := Real.log_lt_log (by positivity) hr
  rw [Real.log_pow, Real.log_pow] at hl
  rw [div_lt_div_iff₀ (mul_pos (by norm_num) hl2_pos) (by positivity)]
  nlinarith

/-- Critical bottom-shell occupancy thresholds from the three tilted `VecTree ℕ 7` certificates:
`ρ_crit([5.30, 35.0]) < 46/100`, `ρ_crit([1, 8]) < 48/100`, and `ρ_crit([1, 35]) < 53/100`. -/
theorem tilted_tube_critical_occupancy_bounds :
    let h₁ : ℝ := Real.log (2591129315051569152 : ℝ) / ((64 : ℝ) * Real.log 2)
    let h₂ : ℝ := Real.log (5368889407124275200 : ℝ) / ((64 : ℝ) * Real.log 2)
    let h₃ : ℝ := Real.log (983643163322028771255813937024 : ℝ) / ((64 : ℝ) * Real.log 2)
    h₁ - (1 / 2 : ℝ) < (46 / 100 : ℝ) ∧
    h₂ - (1 / 2 : ℝ) < (48 / 100 : ℝ) ∧
    (h₃ - (1 / 2 : ℝ)) / 2 < (53 / 100 : ℝ) := by
  dsimp only
  have hn1 : (2591129315051569152 : ℕ) ^ 3 < 2 ^ 184 := by decide +kernel
  have hn2 : (5368889407124275200 : ℕ) ^ 2 < 2 ^ 125 := by decide +kernel
  have hn3 : (983643163322028771255813937024 : ℕ) ^ 3 < 2 ^ 150 * 2 ^ 149 := by decide +kernel
  have hn3' : (983643163322028771255813937024 : ℕ) ^ 3 < 2 ^ 299 := by
    rw [show 299 = 150 + 149 by rfl, pow_add]; exact hn3
  have h1_lt : Real.log (2591129315051569152 : ℝ) / ((64 : ℝ) * Real.log 2) < (184 : ℕ) / (64 * (3 : ℕ)) :=
    tilt_entropy_lt_nat (by decide +kernel) (by decide +kernel) hn1
  have h2_lt : Real.log (5368889407124275200 : ℝ) / ((64 : ℝ) * Real.log 2) < (125 : ℕ) / (64 * (2 : ℕ)) :=
    tilt_entropy_lt_nat (by decide +kernel) (by decide +kernel) hn2
  have h3_lt : Real.log (983643163322028771255813937024 : ℝ) / ((64 : ℝ) * Real.log 2) < (299 : ℕ) / (64 * (3 : ℕ)) :=
    tilt_entropy_lt_nat (by decide +kernel) (by decide +kernel) hn3'
  norm_num at h1_lt h2_lt h3_lt
  exact ⟨by linarith, by linarith, by linarith⟩

end CollatzAnalytic.TiltedTubeTransferCert

-- APAF Bioinformatics | TiltedTubeTransferCert.lean | Approved | 2026-12-15
