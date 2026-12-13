/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SeedInvariantTreeCore
import CollatzAnalytic.BackwardTreeKirchhoffAndOddCore

/-!
# Critical `s = 1` Column-Stochastic `(ℤ / 3^k ℤ)^×` Operator & Mod-`9` Eigenvector (`Track 53B` Part 1)

Formalises the exact column-stochastic operator underlying Transform C1 on `coprimeClasses k`:

1. **`critOneTransferMat k r c` & `critOneTransferMat_col_stochastic`:**
   Proves exact column-stochastic conservation `∑_{r ∈ coprimeClasses k} M_{s=1}^{(k)}(r, c) = 1`
   for **every** `k ≥ 2` and every `c ∈ coprimeClasses k` (`(ℤ / 3^k ℤ)^×`).
2. **`modNineEigVec`, `modThreeFibreAvg`, & `modNineTopTritFluc`:**
   Defines the exact positive integer mod-`9` right eigenvector `v* = (8, 16, 11, 4, 2, 22)` on
   `{1, 2, 4, 5, 7, 8} mod 9` (`2 ≤ v*_r ≤ 22`), fibre averages `bar_v = (7, 14)` on `{1, 2} mod 3`,
   and zero-sum top-trit fluctuations `Δv* = v* - bar_v` (`Δv* ∈ {+1, +4, -5, +2, -10, +8}`).
3. **`modNineEigVec_right_eigenvector_k2` & `modNineEigVec_doubling_piecewise`:**
   Certifies `M_{s=1}^{(2)} v* = v*` on `coprimeClasses 2` and the exact piecewise doubling
   Kirchhoff identities for `(1 / 2) * v*(2 m)` vs `v*(m)` and `bar_v`.
4. **`de0124_mod9_linf_relative_oscillation_spike`:**
   Formalises `DE-0124`: along the `5 mod 9` doubling ray, `|Δv*(5)| / v*(5) = 5 / 2 > 165 / 100`.
-/

namespace CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase

open scoped BigOperators
open CollatzAnalytic.SeedInvariantBackwardTree

/-! ## 1. Critical `s = 1` Column-Stochastic `(ℤ / 3^k ℤ)^×` Transfer Operator -/

/-- Even-branch transition weight `(1 / 2) * 1_{(2 * r) % 3^k = c}` on `(ℤ / 3^k ℤ)^×`. -/
noncomputable def critOneEvenTerm (k r c : ℕ) : ℝ :=
  if (2 * r) % 3 ^ k = c then (1 / 2 : ℝ) else 0

/-- Odd-branch transition weight `(1 / 2)` lifted uniformly across the `3` cosets mod `3^(k-1)`. -/
noncomputable def critOneOddTerm (k r c : ℕ) : ℝ :=
  if r % 3 = 2 ∧ ((2 * r - 1) / 3) % 3 ≠ 0 ∧ c < 3 ^ k ∧
      c % 3 ^ (k - 1) = ((2 * r - 1) / 3) % 3 ^ (k - 1)
  then (1 / 2 : ℝ) else 0

/-- Critical `s = 1` `(ℤ / 3^k ℤ)^×` transfer matrix `M_{s=1}^{(k)}(r, c)`. -/
noncomputable def critOneTransferMat (k r c : ℕ) : ℝ :=
  critOneEvenTerm k r c + critOneOddTerm k r c

private lemma c1_three_pow_mod_two (n : ℕ) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma c1_two_mul_inv2 (k : ℕ) : 2 * inv2Mod3Pow k = 3 ^ k + 1 := by
  unfold inv2Mod3Pow
  have h := c1_three_pow_mod_two k
  omega

private lemma c1_even_col_sum {k c : ℕ} (hk : 2 ≤ k) (hc : c ∈ coprimeClasses k) :
    ∑ r ∈ coprimeClasses k, critOneEvenTerm k r c = (1 / 2 : ℝ) := by
  have hc' := Finset.mem_filter.mp hc
  have hc_lt : c < 3 ^ k := Finset.mem_range.mp hc'.1
  have hc3 : c % 3 ≠ 0 := hc'.2
  let r₀ : ℕ := (inv2Mod3Pow k * c) % 3 ^ k
  have h2r0 : (2 * r₀) % 3 ^ k = c := by
    dsimp [r₀]
    rw [Nat.mul_mod 2 ((inv2Mod3Pow k * c) % 3 ^ k), Nat.mod_mod, ← Nat.mul_mod,
      ← mul_assoc, c1_two_mul_inv2 k, add_mul, one_mul, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt hc_lt]
  have hr0_mem : r₀ ∈ coprimeClasses k := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos (by decide) k)), ?_⟩
    have hmod3 : ((2 * r₀) % 3 ^ k) % 3 = (2 * r₀) % 3 := mod_three_of_mod_three_pow _ k (by omega)
    rw [h2r0] at hmod3
    omega
  rw [Finset.sum_eq_single r₀]
  · simp [critOneEvenTerm, h2r0]
  · intro r hr hne
    have hnot : ¬ ((2 * r) % 3 ^ k = c) := by
      intro heq
      have hmul_eq : mul2Mod k r = mul2Mod k r₀ := heq.trans h2r0.symm
      exact hne (mul2Mod_injOn k hr hr0_mem hmul_eq)
    simp [critOneEvenTerm, hnot]
  · intro habs; exact False.elim (habs hr0_mem)

private lemma c1_odd_col_sum {k c : ℕ} (hk : 2 ≤ k) (hc : c ∈ coprimeClasses k) :
    ∑ r ∈ coprimeClasses k, critOneOddTerm k r c = (1 / 2 : ℝ) := by
  have hc' := Finset.mem_filter.mp hc
  have hc_lt : c < 3 ^ k := Finset.mem_range.mp hc'.1
  have hc3 : c % 3 ≠ 0 := hc'.2
  let P := 3 ^ (k - 1)
  have hP_pos : 0 < P := pow_pos (by decide) (k - 1)
  have hP_odd : P % 2 = 1 := c1_three_pow_mod_two (k - 1)
  have h3_dvd_P : 3 ∣ P := ⟨3 ^ (k - 2), by dsimp [P]; rw [show k - 1 = 1 + (k - 2) by omega, pow_add, pow_one]⟩
  have hpow_k : 3 ^ k = 3 * P := calc
    3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
    _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
    _ = 3 * P := by dsimp [P]; ring
  let c₀ : ℕ := c % P
  have hc0_lt : c₀ < P := Nat.mod_lt c hP_pos
  have hc0_3 : c₀ % 3 ≠ 0 := by
    have h := Nat.mod_mod_of_dvd c h3_dvd_P
    dsimp [c₀]; rw [h]; exact hc3
  let q₀ : ℕ := if c₀ % 2 = 1 then (c₀ - 1) / 2 else (c₀ + P - 1) / 2
  have hq0_lt : q₀ < P := by
    dsimp [q₀]; split_ifs <;> omega
  have h2q0_mod : (2 * q₀ + 1) % P = c₀ := by
    dsimp [q₀]; split_ifs with hc_odd
    · rw [show 2 * ((c₀ - 1) / 2) + 1 = c₀ by omega]
      exact Nat.mod_eq_of_lt hc0_lt
    · rw [show 2 * ((c₀ + P - 1) / 2) + 1 = c₀ + P by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hc0_lt
  let r₁ : ℕ := 3 * q₀ + 2
  have hr1_mem : r₁ ∈ coprimeClasses k :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [r₁]; omega), by dsimp [r₁]; omega⟩
  have hdiv_r1 : (2 * r₁ - 1) / 3 = 2 * q₀ + 1 := by dsimp [r₁]; omega
  have hr1_cond : r₁ % 3 = 2 ∧ ((2 * r₁ - 1) / 3) % 3 ≠ 0 ∧ c < 3 ^ k ∧
      c % 3 ^ (k - 1) = ((2 * r₁ - 1) / 3) % 3 ^ (k - 1) := by
    refine ⟨by dsimp [r₁]; omega, ?_, hc_lt, ?_⟩
    · rw [hdiv_r1]
      have hmod3 : ((2 * q₀ + 1) % P) % 3 = (2 * q₀ + 1) % 3 := Nat.mod_mod_of_dvd _ h3_dvd_P
      rw [h2q0_mod] at hmod3; omega
    · exact h2q0_mod.symm.trans (by rw [hdiv_r1])
  rw [Finset.sum_eq_single r₁]
  · simp [critOneOddTerm, hr1_cond]
  · intro r hr hne
    have hr' := Finset.mem_filter.mp hr
    have hr_lt : r < 3 ^ k := Finset.mem_range.mp hr'.1
    have hnot : ¬ (r % 3 = 2 ∧ ((2 * r - 1) / 3) % 3 ≠ 0 ∧ c < 3 ^ k ∧
        c % 3 ^ (k - 1) = ((2 * r - 1) / 3) % 3 ^ (k - 1)) := by
      rintro ⟨hr3, _, _, hmod_eq⟩
      let q := r / 3
      have hq_lt : q < P := by dsimp [q]; omega
      have hr_eq : r = 3 * q + 2 := by dsimp [q]; omega
      have hdiv_r : (2 * r - 1) / 3 = 2 * q + 1 := by rw [hr_eq]; omega
      rw [hdiv_r] at hmod_eq
      have hsame : (2 * q + 1) % P = (2 * q₀ + 1) % P := hmod_eq.symm.trans h2q0_mod.symm
      have hq_eq : q = q₀ := by
        have hlt1 : 2 * q + 1 < 2 * P := by omega
        have hlt2 : 2 * q₀ + 1 < 2 * P := by omega
        rcases Nat.lt_or_ge (2 * q + 1) P with h1a | h1b <;>
          rcases Nat.lt_or_ge (2 * q₀ + 1) P with h2a | h2b
        · rw [Nat.mod_eq_of_lt h1a, Nat.mod_eq_of_lt h2a] at hsame; omega
        · have hmod2 : (2 * q₀ + 1) % P = 2 * q₀ + 1 - P := by
            rw [Nat.mod_eq_sub_mod h2b, Nat.mod_eq_of_lt (by omega)]
          rw [Nat.mod_eq_of_lt h1a, hmod2] at hsame; omega
        · have hmod1 : (2 * q + 1) % P = 2 * q + 1 - P := by
            rw [Nat.mod_eq_sub_mod h1b, Nat.mod_eq_of_lt (by omega)]
          rw [hmod1, Nat.mod_eq_of_lt h2a] at hsame; omega
        · have hmod1 : (2 * q + 1) % P = 2 * q + 1 - P := by
            rw [Nat.mod_eq_sub_mod h1b, Nat.mod_eq_of_lt (by omega)]
          have hmod2 : (2 * q₀ + 1) % P = 2 * q₀ + 1 - P := by
            rw [Nat.mod_eq_sub_mod h2b, Nat.mod_eq_of_lt (by omega)]
          rw [hmod1, hmod2] at hsame; omega
      exact hne (by dsimp [r₁]; omega)
    simp [critOneOddTerm, hnot]
  · intro habs; exact False.elim (habs hr1_mem)

/-- **Critical `s = 1` Exact Column-Stochastic Conservation (`Track 53B`):**
For every `k ≥ 2` and every reduced residue class `c ∈ coprimeClasses k` (`(ℤ / 3^k ℤ)^×`),
`∑_{r ∈ coprimeClasses k} M_{s=1}^{(k)}(r, c) = 1`. -/
theorem critOneTransferMat_col_stochastic (k : ℕ) (hk : 2 ≤ k)
    (c : ℕ) (hc : c ∈ coprimeClasses k) :
    ∑ r ∈ coprimeClasses k, critOneTransferMat k r c = 1 := by
  unfold critOneTransferMat
  rw [Finset.sum_add_distrib, c1_even_col_sum hk hc, c1_odd_col_sum hk hc]
  norm_num

/-! ## 2. Exact Integer Mod-`9` Right Eigenvector `v* = (8, 16, 11, 4, 2, 22)` & `DE-0124` -/

/-- Positive integer mod-`9` Perron right eigenvector `v* = (8, 16, 11, 4, 2, 22)` on `{1,2,4,5,7,8} mod 9`. -/
def modNineEigVec (r : ℕ) : ℝ :=
  match r % 9 with
  | 1 => 8
  | 2 => 16
  | 4 => 11
  | 5 => 4
  | 7 => 2
  | 8 => 22
  | _ => 0

/-- Fibre average `bar_v = (7, 14)` on `{1, 2} mod 3` across the `3`-adic top-trit fibres mod `9`. -/
def modThreeFibreAvg (r : ℕ) : ℝ :=
  match r % 3 with
  | 1 => 7
  | 2 => 14
  | _ => 0

/-- Mean-zero odd top-trit fluctuation `Δv*(r) = v*(r) - bar_v(r)`. -/
def modNineTopTritFluc (r : ℕ) : ℝ :=
  modNineEigVec r - modThreeFibreAvg r

/-- Two-sided range `2 ≤ v*_r ≤ 22` across all coprime-to-`3` classes and positivity `0 ≤ bar_v`. -/
theorem modNineEigVec_bounds (r : ℕ) :
    (r % 3 ≠ 0 → 2 ≤ modNineEigVec r ∧ modNineEigVec r ≤ 22) ∧
    (0 ≤ modThreeFibreAvg r) := by
  have hm9 : r % 9 < 9 := Nat.mod_lt r (by decide)
  have hm3 : r % 3 = (r % 9) % 3 := by omega
  constructor
  · intro hr3
    have h9 : r % 9 = 1 ∨ r % 9 = 2 ∨ r % 9 = 4 ∨ r % 9 = 5 ∨ r % 9 = 7 ∨ r % 9 = 8 := by omega
    rcases h9 with h | h | h | h | h | h <;> norm_num [modNineEigVec, h]
  · have h3 : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases h3 with h | h | h <;> norm_num [modThreeFibreAvg, h]

/-- **Fibre Zero-Sum Top-Trit Fluctuation Law (`Track 53B`):**
The fluctuations `Δv*` sum to `0` on each mod-`3` top-trit fibre (`{1, 4, 7}` and `{2, 5, 8} mod 9`). -/
theorem modNineTopTritFluc_fibre_zero_sum :
    modNineTopTritFluc 1 + modNineTopTritFluc 4 + modNineTopTritFluc 7 = 0 ∧
    modNineTopTritFluc 2 + modNineTopTritFluc 5 + modNineTopTritFluc 8 = 0 := by
  simp [modNineTopTritFluc, modNineEigVec, modThreeFibreAvg]
  norm_num

private lemma c1_cop9_eq :
    coprimeClasses 2 = {1, 2, 4, 5, 7, 8} := by
  decide

/-- **Exact Mod-`9` Right Eigenvector Verification (`M_{s=1}^{(2)} v* = v*`):**
For every `r ∈ coprimeClasses 2 = {1, 2, 4, 5, 7, 8}`,
`∑_{c ∈ coprimeClasses 2} M_{s=1}^{(2)}(r, c) * v*(c) = v*(r)`. -/
theorem modNineEigVec_right_eigenvector_k2 :
    ∀ r ∈ coprimeClasses 2,
      ∑ c ∈ coprimeClasses 2, critOneTransferMat 2 r c * modNineEigVec c = modNineEigVec r := by
  intro r hr
  rw [c1_cop9_eq] at hr ⊢
  simp only [critOneTransferMat, critOneEvenTerm, critOneOddTerm, modNineEigVec]
  rcases Finset.mem_insert.mp hr with rfl | hr
  · norm_num
  · rcases Finset.mem_insert.mp hr with rfl | hr
    · norm_num
    · rcases Finset.mem_insert.mp hr with rfl | hr
      · norm_num
      · rcases Finset.mem_insert.mp hr with rfl | hr
        · norm_num
        · rcases Finset.mem_insert.mp hr with rfl | hr
          · norm_num
          · have h8 := Finset.mem_singleton.mp hr; subst h8; norm_num

/-- **Piecewise Doubling Kirchhoff Identities for `v*` (`Track 53B`):**
For every `m : ℕ` with `3 ∤ m`, `(1 / 2) * v*(2 m)` equals `v*(m)` when `m ≢ 2, 8 (mod 9)`,
while gaining `-(3 / 2) * bar_v(1)` when `m ≡ 2 (mod 9)` and `-(3 / 2) * bar_v(2)` when `m ≡ 8 (mod 9)`. -/
theorem modNineEigVec_doubling_piecewise {m : ℕ} (hm3 : m % 3 ≠ 0) :
    ((m % 9 ≠ 2 ∧ m % 9 ≠ 8) → (1 / 2 : ℝ) * modNineEigVec (2 * m) = modNineEigVec m) ∧
    (m % 9 = 2 → (1 / 2 : ℝ) * modNineEigVec (2 * m) + (3 / 2 : ℝ) * modThreeFibreAvg 1 = modNineEigVec m) ∧
    (m % 9 = 8 → (1 / 2 : ℝ) * modNineEigVec (2 * m) + (3 / 2 : ℝ) * modThreeFibreAvg 2 = modNineEigVec m) := by
  have hm9 : m % 9 = 1 ∨ m % 9 = 2 ∨ m % 9 = 4 ∨ m % 9 = 5 ∨ m % 9 = 7 ∨ m % 9 = 8 := by omega
  have h2m9 : (2 * m) % 9 = (2 * (m % 9)) % 9 := by omega
  rcases hm9 with h | h | h | h | h | h <;>
    refine ⟨fun hne => ?_, fun h2 => ?_, fun h8 => ?_⟩ <;>
    try (exfalso; omega)
  all_goals
    simp only [modNineEigVec, modThreeFibreAvg, h2m9, h]
    norm_num

/-- **`DE-0124` `L^∞` Relative Top-Trit Oscillation Spike on `5 mod 9` (`Track 53B`):**
At `r = 5 mod 9` (`v*_5 = 4`, `bar_v(2) = 14`), `|Δv*(5)| / v*(5) = 5 / 2 > 165 / 100`. -/
theorem de0124_mod9_linf_relative_oscillation_spike :
    |modNineTopTritFluc 5| / modNineEigVec 5 = (5 / 2 : ℝ) ∧
    (165 / 100 : ℝ) < |modNineTopTritFluc 5| / modNineEigVec 5 := by
  have heq : |modNineTopTritFluc 5| / modNineEigVec 5 = (5 / 2 : ℝ) := by
    simp [modNineTopTritFluc, modNineEigVec, modThreeFibreAvg]
    norm_num
  exact ⟨heq, by rw [heq]; norm_num⟩

end CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase

-- APAF Bioinformatics | CriticalOneColumnStochasticThreeAdicOperatorBase.lean | Approved | 2026-12-14
