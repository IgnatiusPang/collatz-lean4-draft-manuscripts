/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.DyadicShellNaturalDensity
import PostTaoBridge.CycleWordEntropyAnnihilation
import PostTaoBridge.SubQuinticNecklaceCollapse

/-!
# Syracuse & Terras Shell Foundations (`PostTaoBridge.SyracuseShellFoundations`)

Shared foundational lemmas promoted from downstream shell and coalescence modules:
- `shortcutItinerary_add_two_pow`: `M`-step shortcut itinerary periodicity modulo `2^M`.
- `terrasVec_mod_pow2`: `terrasVec M x = terrasVec M (x % 2^M)`.
- `two_mul_add_one_le_two_pow` and `half_k_le_valley_horizon`: dyadic valley-horizon bounds.
-/

namespace PostTaoBridge.SyracuseShellFoundations

open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CycleWordEntropyAnnihilation
open PostTaoBridge.SubQuinticNecklaceCollapse

/-- `M`-step shortcut parity itinerary depends only on `x mod 2^M`. -/
lemma shortcutItinerary_add_two_pow :
    ∀ (M x q : ℕ), shortcutItinerary M (x + 2 ^ M * q) = shortcutItinerary M x
  | 0, _, _ => rfl
  | M + 1, x, q => by
    rw [shortcutItinerary, shortcutItinerary]
    have hpow : 2 ^ (M + 1) * q = 2 * (2 ^ M * q) := by rw [pow_succ', mul_assoc]
    have hmod : (x + 2 ^ (M + 1) * q) % 2 = x % 2 := by
      rw [hpow, Nat.add_mul_mod_self_left]
    have hdec : decide ((x + 2 ^ (M + 1) * q) % 2 = 1) = decide (x % 2 = 1) := by rw [hmod]
    rw [hdec]
    congr 1
    by_cases hev : x % 2 = 0
    · have hev' : (x + 2 ^ (M + 1) * q) % 2 = 0 := by omega
      have hdiv2 : (x + 2 ^ (M + 1) * q) / 2 = x / 2 + 2 ^ M * q := by
        rw [hpow, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      have hnext : collatzShortcut (x + 2 ^ (M + 1) * q) = collatzShortcut x + 2 ^ M * q := by
        unfold collatzShortcut
        simp only [hev, hev', ↓reduceIte, hdiv2]
      rw [hnext, shortcutItinerary_add_two_pow M]
    · have hev' : (x + 2 ^ (M + 1) * q) % 2 ≠ 0 := by omega
      have h3rew : 3 * (x + 2 ^ (M + 1) * q) + 1 = (3 * x + 1) + 2 * (2 ^ M * (3 * q)) := by
        rw [hpow]; ring
      have hdiv2 : (3 * (x + 2 ^ (M + 1) * q) + 1) / 2 = (3 * x + 1) / 2 + 2 ^ M * (3 * q) := by
        rw [h3rew, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      have hnext : collatzShortcut (x + 2 ^ (M + 1) * q) = collatzShortcut x + 2 ^ M * (3 * q) := by
        unfold collatzShortcut
        simp only [hev, hev', ↓reduceIte, hdiv2]
      rw [hnext, shortcutItinerary_add_two_pow M]

/-- Terras `M`-step parity vector depends only on `x mod 2^M`. -/
lemma terrasVec_mod_pow2 (M x : ℕ) :
    terrasVec M x = terrasVec M (x % 2 ^ M) := by
  have h : shortcutItinerary M x = shortcutItinerary M (x % 2 ^ M) := by
    conv_lhs => rw [← Nat.mod_add_div x (2 ^ M), shortcutItinerary_add_two_pow]
  ext i
  simp only [terrasVec, h]

/-- Elementary exponential bound `2 * (L + 1) ≤ 2^L` for `L ≥ 3`. -/
lemma two_mul_add_one_le_two_pow : ∀ L : ℕ, 3 ≤ L → 2 * (L + 1) ≤ 2 ^ L
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | L + 4, _ => by
    have ih := two_mul_add_one_le_two_pow (L + 3) (by omega)
    rw [pow_succ']
    omega

/-- Dyadic valley horizon `M = k - (Nat.log 2 k + 1)` satisfies `1 ≤ M ≤ k ≤ 2 * M` for `k ≥ 8`. -/
lemma half_k_le_valley_horizon {k : ℕ} (hk : 8 ≤ k) :
    let M := k - (Nat.log 2 k + 1)
    1 ≤ M ∧ M ≤ k ∧ k ≤ 2 * M := by
  intro M
  have hlog3 : 3 ≤ Nat.log 2 k :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by omega)
  have hpow_le : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  have h2L : 2 * (Nat.log 2 k + 1) ≤ 2 ^ Nat.log 2 k := two_mul_add_one_le_two_pow _ hlog3
  dsimp [M]
  omega

end PostTaoBridge.SyracuseShellFoundations
