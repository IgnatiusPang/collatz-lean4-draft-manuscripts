/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
import CollatzAnalytic.ModTwentySevenMartingaleEigenvectorAndSiblingZeroSumBase

/-!
# Universal `mod 3^k` Martingale `L²` Orthogonality, Legacy Recovery, & `DE-0136` (`Track 57A` Part 3, `#389`)

Closes Track 57A on top of `ModThreePowMartingaleTowerResolventBase` and
`ModTwentySevenMartingaleEigenvectorAndSiblingZeroSumBase`:

1. **`towerEigVec_k2_eq_modNineEigVec` & `towerEigVec_k3_eq_mod27EigVec`:**
   Proves algebraically (via `doubling_fixed_eq_zero`, zero extra `decide`) that the closed-form
   resolvent tower recovers Campaign 53's `modNineEigVec = (8, 16, 11, 4, 2, 22)` at `k = 2` and
   Campaign 54's `mod27EigVec = mod27EigVec1387 / 1387` at `k = 3`.
2. **`towerTopTritFluc_sum_zero` & `tower_martingale_l2_pythagoras`:**
   Proves exact zero-sum top-trit increments `Δv^(k) = v^(k) - v^(k - 1)` (`∀ k ≥ 2`), constant
   expectation `𝔼[v^(k)] = 21 / 2` (`∀ k ≥ 1`), and exact martingale `L²` Pythagoras orthogonality
   `𝔼[(v^(k))^2] = 𝔼[(v^(1))^2] + ∑_{j=2}^k 𝔼[(Δv^(j))^2]`.
3. **`de0136_singular_martingale_variance_growth_certificate` & `#389`:**
   Formalises `DE-0136` (`𝔼[(v^(1))^2] = 245 / 2`, `𝔼[(Δv^(2))^2] = 35`, `v_max^(k) ≥ 22 * (3 / 2)^(k - 2)`)
   and exports principal declaration `#389`:
   `mod_three_pow_tower_martingale_resolvent_and_l2_orthogonality`.
-/

namespace CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore

open scoped BigOperators
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase
open CollatzAnalytic.ModTwentySevenMartingaleEigenvectorAndSiblingZeroSumBase
open CollatzAnalytic.TwoPowOrderModThreePowLTEBase
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase

/-! ## 1. Exact `k = 2, 3` Legacy Recovery & Corner Sup Lower Bound -/

/-- Level-`k` martingale difference (top-trit increment) `Δv^(k)(r) = v^(k)(r) - v^(k - 1)(r)`. -/
noncomputable def towerTopTritFluc (k r : ℕ) : ℝ :=
  towerEigVec k r - towerEigVec (k - 1) r

/-- Empirical expectation `𝔼_{(ℤ/3^k ℤ)^×}[f]` over reduced residue classes mod `3^k`. -/
noncomputable def coprimeMean (k : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ r ∈ coprimeClasses k, f r) / ((coprimeClasses k).card : ℝ)

private lemma modNineEigVec_mod_eq (r : ℕ) : modNineEigVec (r % 9) = modNineEigVec r := by
  simp only [modNineEigVec, Nat.mod_mod]

private lemma modNineEigVec_zero_dvd3 {r : ℕ} (hr : r % 3 = 0) : modNineEigVec r = 0 := by
  have hm9 : r % 9 = 0 ∨ r % 9 = 3 ∨ r % 9 = 6 := by omega
  rcases hm9 with h | h | h <;> simp [modNineEigVec, h]

/-- Exact recovery of Campaign 53's mod-`9` Perron eigenvector at `k = 2`. -/
theorem towerEigVec_k2_eq_modNineEigVec (r : ℕ) : towerEigVec 2 r = modNineEigVec r := by
  by_cases hr3 : r % 3 = 0
  · rw [towerEigVec_zero_of_dvd_three (by decide : 1 ≤ 2) hr3, modNineEigVec_zero_dvd3 hr3]
  · let d : ℕ → ℝ := fun x => towerEigVec 2 x - modNineEigVec x
    have hd_mod : ∀ x, d (x % 3 ^ 2) = d x := fun x => by
      change towerEigVec 2 (x % 3 ^ 2) - modNineEigVec (x % 9) = towerEigVec 2 x - modNineEigVec x
      rw [towerEigVec_mod_eq (by decide : 1 ≤ 2), modNineEigVec_mod_eq]
    have hd_eq : ∀ x, x % 3 ≠ 0 → d x = (1 / 2 : ℝ) * d (2 * x) := fun x hx => by
      have hdoub := towerEigVec_doubling_eq (by decide : 1 ≤ 1) x
      rw [towerRHS_eq_of_mod_three (by decide : 1 ≤ 1) (towerEigVec_mod_eq (by decide : 1 ≤ 1))] at hdoub
      have hpw := modNineEigVec_doubling_piecewise hx
      dsimp [d]
      by_cases h2 : x % 9 = 2
      · have hpw2 := hpw.2.1 h2
        have h28 : x % 9 = 2 ∨ x % 9 = 8 := Or.inl h2
        have havg : towerEigVec 1 ((2 * x - 1) / 3) = modThreeFibreAvg 1 := by
          simp [towerEigVec, towerBaseV1, modThreeFibreAvg, show ((2 * x - 1) / 3) % 3 = 1 by omega]
        simp only [h28, ↓reduceIte, havg] at hdoub
        linarith only [hdoub, hpw2]
      · by_cases h8 : x % 9 = 8
        · have hpw8 := hpw.2.2 h8
          have h28 : x % 9 = 2 ∨ x % 9 = 8 := Or.inr h8
          have havg : towerEigVec 1 ((2 * x - 1) / 3) = modThreeFibreAvg 2 := by
            simp [towerEigVec, towerBaseV1, modThreeFibreAvg, show ((2 * x - 1) / 3) % 3 = 2 by omega]
          simp only [h28, ↓reduceIte, havg] at hdoub
          linarith only [hdoub, hpw8]
        · have hpw0 := hpw.1 ⟨h2, h8⟩
          have hn28 : ¬ (x % 9 = 2 ∨ x % 9 = 8) := not_or.mpr ⟨h2, h8⟩
          simp only [hn28, ↓reduceIte] at hdoub
          linarith only [hdoub, hpw0]
    have hd0 := doubling_fixed_eq_zero (by decide : 1 ≤ 2) hd_mod hd_eq r hr3
    dsimp [d] at hd0; linarith only [hd0]

private lemma mod27EigVec_mod_eq (r : ℕ) : mod27EigVec (r % 27) = mod27EigVec r := by
  simp only [mod27EigVec, mod27EigVec1387, Nat.mod_mod]

private lemma mod27EigVec_zero_dvd3 {r : ℕ} (hr : r % 3 = 0) : mod27EigVec r = 0 := by
  have hm27 : r % 27 < 27 := Nat.mod_lt r (by decide)
  have hrm : (r % 27) % 3 = 0 := by omega
  rcases (by omega : r % 27 = 0 ∨ r % 27 = 3 ∨ r % 27 = 6 ∨ r % 27 = 9 ∨ r % 27 = 12 ∨
      r % 27 = 15 ∨ r % 27 = 18 ∨ r % 27 = 21 ∨ r % 27 = 24) with
    h | h | h | h | h | h | h | h | h <;> simp [mod27EigVec, mod27EigVec1387, h]

private lemma mod27_even_sum {r : ℕ} (hr : r ∈ coprimeClasses 3) :
    ∑ c ∈ coprimeClasses 3, critOneEvenTerm 3 r c * mod27EigVec c =
      (1 / 2 : ℝ) * mod27EigVec (2 * r) := by
  have hmem : (2 * r) % 27 ∈ coprimeClasses 3 := by
    simpa [mul2Mod] using mul2Mod_mem_coprimeClasses (by decide : 1 ≤ 3) hr
  rw [Finset.sum_eq_single ((2 * r) % 27)]
  · simp [critOneEvenTerm, mod27EigVec_mod_eq]
  · intro c _ hne; simp [critOneEvenTerm, hne.symm]
  · intro habs; exact False.elim (habs hmem)

private lemma mod27_odd_sum {r : ℕ} (hr : r ∈ coprimeClasses 3) :
    ∑ c ∈ coprimeClasses 3, critOneOddTerm 3 r c * mod27EigVec c =
      towerRHS (towerEigVec 2) 2 r := by
  have hrm := mem_coprimeClasses_iff.mp hr
  rw [towerRHS_eq_of_mod_three (by decide : 1 ≤ 2) (towerEigVec_mod_eq (by decide : 1 ≤ 2))]
  by_cases h28 : r % 9 = 2 ∨ r % 9 = 8
  · simp only [h28, ↓reduceIte]
    have hcond : r % 3 = 2 ∧ ((2 * r - 1) / 3) % 3 ≠ 0 := by rcases h28 with h | h <;> omega
    let c₀ := ((2 * r - 1) / 3) % 9
    have hc0_mem : c₀ ∈ coprimeClasses 2 := by
      rw [mem_coprimeClasses_iff]; refine ⟨Nat.mod_lt _ (by decide), by omega⟩
    have hfilt : (coprimeClasses 3).filter (fun c => c % 9 = c₀) = {c₀, c₀ + 9, c₀ + 18} := by
      have hc0_lt : c₀ < 9 := Nat.mod_lt _ (by decide)
      have hc0_3 : c₀ % 3 ≠ 0 := by omega
      ext c
      simp only [mem_coprimeClasses_iff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hc_lt, _⟩, hc_mod⟩
        have hc_cases : c / 9 = 0 ∨ c / 9 = 1 ∨ c / 9 = 2 := by omega
        rcases hc_cases with hj | hj | hj
        · left; omega
        · right; left; omega
        · right; right; omega
      · rintro (rfl | rfl | rfl) <;> refine ⟨⟨by omega, by omega⟩, by omega⟩
    have hsplit : ∑ c ∈ coprimeClasses 3, critOneOddTerm 3 r c * mod27EigVec c =
        ∑ c ∈ (coprimeClasses 3).filter (fun c => c % 9 = c₀), critOneOddTerm 3 r c * mod27EigVec c := by
      rw [← Finset.sum_filter_add_sum_filter_not (coprimeClasses 3) (fun c => c % 9 = c₀)]
      have hz : ∑ c ∈ (coprimeClasses 3).filter (fun c => ¬ (c % 9 = c₀)),
          critOneOddTerm 3 r c * mod27EigVec c = 0 := by
        refine Finset.sum_eq_zero fun c hc => ?_
        have hne : c % 9 ≠ c₀ := (Finset.mem_filter.mp hc).2
        have hf : critOneOddTerm 3 r c = 0 := by
          unfold critOneOddTerm
          exact ite_eq_right_iff.mpr fun h => absurd (by simpa [c₀] using h.2.2.2) hne
        rw [hf, zero_mul]
      rw [hz, add_zero]
    rw [hsplit, hfilt, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    have hc_ok : ∀ j : ℕ, j < 3 → critOneOddTerm 3 r (c₀ + 9 * j) = (1 / 2 : ℝ) := fun j hj => by
      have hc0_lt : c₀ < 9 := Nat.mod_lt _ (by decide)
      have hlt : c₀ + 9 * j < 27 := by omega
      unfold critOneOddTerm
      have hcd : r % 3 = 2 ∧ ((2 * r - 1) / 3) % 3 ≠ 0 ∧ c₀ + 9 * j < 3 ^ 3 ∧
          (c₀ + 9 * j) % 3 ^ (3 - 1) = ((2 * r - 1) / 3) % 3 ^ (3 - 1) :=
        ⟨hcond.1, hcond.2, hlt, by dsimp [c₀]; omega⟩
      exact ite_eq_left_iff.mpr fun h => absurd hcd h
    rw [show c₀ = c₀ + 9 * 0 by ring, hc_ok 0 (by decide), show c₀ + 9 * 0 = c₀ by ring,
      show c₀ + 9 = c₀ + 9 * 1 by ring, hc_ok 1 (by decide), show c₀ + 9 * 1 = c₀ + 9 by ring,
      show c₀ + 18 = c₀ + 9 * 2 by ring, hc_ok 2 (by decide), show c₀ + 9 * 2 = c₀ + 18 by ring]
    have hmart := mod27_three_adic_martingale_and_l1_decay.1 c₀ hc0_mem
    rw [towerEigVec_k2_eq_modNineEigVec, ← modNineEigVec_mod_eq ((2 * r - 1) / 3)]
    change _ = (3 / 2 : ℝ) * modNineEigVec c₀
    linarith only [hmart]
  · simp only [h28, ↓reduceIte]
    have hncond : ¬ (r % 3 = 2 ∧ ((2 * r - 1) / 3) % 3 ≠ 0) := by omega
    refine Finset.sum_eq_zero fun c _ => ?_
    have hf : critOneOddTerm 3 r c = 0 := by
      unfold critOneOddTerm
      have hn : ¬ (r % 3 = 2 ∧ ((2 * r - 1) / 3) % 3 ≠ 0 ∧ c < 3 ^ 3 ∧
          c % 3 ^ (3 - 1) = ((2 * r - 1) / 3) % 3 ^ (3 - 1)) := fun h => hncond ⟨h.1, h.2.1⟩
      simp only [hn, ↓reduceIte]
    rw [hf, zero_mul]

/-- Exact recovery of Campaign 54's mod-`27` Perron eigenvector `mod27EigVec1387 / 1387` at `k = 3`. -/
theorem towerEigVec_k3_eq_mod27EigVec (r : ℕ) : towerEigVec 3 r = mod27EigVec r := by
  by_cases hr3 : r % 3 = 0
  · rw [towerEigVec_zero_of_dvd_three (by decide : 1 ≤ 3) hr3, mod27EigVec_zero_dvd3 hr3]
  · let d : ℕ → ℝ := fun x => towerEigVec 3 x - mod27EigVec x
    have hd_mod : ∀ x, d (x % 3 ^ 3) = d x := fun x => by
      change towerEigVec 3 (x % 3 ^ 3) - mod27EigVec (x % 27) = towerEigVec 3 x - mod27EigVec x
      rw [towerEigVec_mod_eq (by decide : 1 ≤ 3), mod27EigVec_mod_eq]
    have hd_eq : ∀ x, x % 3 ≠ 0 → d x = (1 / 2 : ℝ) * d (2 * x) := fun x hx => by
      let xm := x % 27
      have hxm_mem : xm ∈ coprimeClasses 3 := by
        rw [mem_coprimeClasses_iff]; exact ⟨Nat.mod_lt x (by decide), by omega⟩
      have hstat := mod27_eigvec_stationary_and_bounds.2 xm hxm_mem
      have hadd : ∀ c : ℕ, critOneTransferMat 3 xm c * mod27EigVec c =
          critOneEvenTerm 3 xm c * mod27EigVec c + critOneOddTerm 3 xm c * mod27EigVec c := fun c => by
        unfold critOneTransferMat; ring
      simp_rw [hadd, Finset.sum_add_distrib] at hstat
      rw [mod27_even_sum hxm_mem, mod27_odd_sum hxm_mem] at hstat
      have hdoub := towerEigVec_doubling_eq (by decide : 1 ≤ 2) xm
      have hdx : d x = d xm := by rw [← hd_mod x]; rfl
      have h2x_mod : (2 * x) % 27 = (2 * xm) % 27 := by dsimp [xm]; rw [Nat.mul_mod_mod]
      have hd2x : d (2 * x) = d (2 * xm) := by
        rw [← hd_mod (2 * x), show (3 : ℕ) ^ 3 = 27 by decide, h2x_mod,
          ← show (3 : ℕ) ^ 3 = 27 by decide, hd_mod (2 * xm)]
      rw [hdx, hd2x]
      dsimp [d]; linarith only [hdoub, hstat]
    have hd0 := doubling_fixed_eq_zero (by decide : 1 ≤ 3) hd_mod hd_eq r hr3
    dsimp [d] at hd0; linarith only [hd0]

theorem towerTopTritFluc_k2_eq (r : ℕ) : towerTopTritFluc 2 r = modNineTopTritFluc r := by
  simp only [towerTopTritFluc, towerEigVec_k2_eq_modNineEigVec]
  rfl

theorem towerTopTritFluc_k3_eq (r : ℕ) : towerTopTritFluc 3 r = siblingRayG r := by
  rw [towerTopTritFluc, towerEigVec_k3_eq_mod27EigVec, show (3 - 1 : ℕ) = 2 by decide,
    towerEigVec_k2_eq_modNineEigVec]
  rfl

/-- Exact maximum `v_max^(2) = 22` and `v_max^(3) = 46570 / 1387`. -/
theorem towerSupMax_k2_and_k3 :
    towerSupMax 2 = 22 ∧ towerSupMax 3 = (46570 / 1387 : ℝ) := by
  constructor
  · apply le_antisymm
    · unfold towerSupMax; simp only [show 1 ≤ 2 by decide, ↓reduceDIte]
      refine Finset.sup'_le _ _ fun r hr => ?_
      rw [towerEigVec_k2_eq_modNineEigVec]
      exact ((modNineEigVec_bounds r).1 (mem_coprimeClasses_iff.mp hr).2).2
    · have h22 : towerEigVec 2 8 = 22 := by
        rw [towerEigVec_k2_eq_modNineEigVec]; simp [modNineEigVec]
      rw [← h22]; exact towerEigVec_le_supMax (by decide)
  · apply le_antisymm
    · unfold towerSupMax; simp only [show 1 ≤ 3 by decide, ↓reduceDIte]
      refine Finset.sup'_le _ _ fun r hr => ?_
      rw [towerEigVec_k3_eq_mod27EigVec]
      exact (mod27_eigvec_stationary_and_bounds.1 r (mem_coprimeClasses_iff.mp hr).2).2.1
    · have h26 : towerEigVec 3 26 = (46570 / 1387 : ℝ) := by
        rw [towerEigVec_k3_eq_mod27EigVec]; norm_num [mod27EigVec, mod27EigVec1387]
      rw [← h26]; exact towerEigVec_le_supMax (by decide)

/-- Universal geometric sup lower bound `22 * (3 / 2)^(k - 2) ≤ towerSupMax k` (`∀ k ≥ 2`). -/
theorem towerSupMax_geom_lower {k : ℕ} (hk : 2 ≤ k) :
    22 * (3 / 2 : ℝ) ^ (k - 2) ≤ towerSupMax k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [show m + 2 - 2 = m by omega]
  have hcorner : ∀ n : ℕ, 22 * (3 / 2 : ℝ) ^ n ≤ towerEigVec (n + 2) (3 ^ (n + 2) - 1) := by
    intro n
    induction n with
    | zero =>
        rw [pow_zero, mul_one, show (3 : ℕ) ^ 2 - 1 = 8 by decide, towerEigVec_k2_eq_modNineEigVec]
        simp [modNineEigVec]
    | succ j ih =>
        have hstep := towerEigVec_geom_lower_at_minus_one (by omega : 2 ≤ j + 3)
        rw [show j + 3 - 1 = j + 2 by omega] at hstep
        have hmul := mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 3 / 2)
        have hpow : (22 : ℝ) * (3 / 2 : ℝ) ^ (j + 1) = (3 / 2 : ℝ) * (22 * (3 / 2 : ℝ) ^ j) := by
          rw [pow_succ']; ring
        linarith only [hstep, hmul, hpow]
  exact (hcorner m).trans (towerEigVec_le_supMax (by omega))

/-! ## 2. Zero-Sum Fluctuations, Constant Mean `21 / 2`, `L²` Pythagoras, & `DE-0136` -/

/-- Exact top-trit fibre zero-sum `Δv^(k)(r₀) + Δv^(k)(r₀ + 3^(k-1)) + Δv^(k)(r₀ + 2*3^(k-1)) = 0` (`∀ k ≥ 2`). -/
theorem towerTopTritFluc_sum_zero {k r₀ : ℕ} (hk : 2 ≤ k) (hr0 : r₀ % 3 ≠ 0) :
    towerTopTritFluc k r₀ + towerTopTritFluc k (r₀ + 3 ^ (k - 1)) +
      towerTopTritFluc k (r₀ + 2 * 3 ^ (k - 1)) = 0 := by
  have hmart := towerEigVec_martingale_fibre_avg (k - 1) (by omega) r₀ hr0
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hmart
  have hm1 : towerEigVec (k - 1) (r₀ + 3 ^ (k - 1)) = towerEigVec (k - 1) r₀ := by
    rw [← towerEigVec_mod_eq (by omega : 1 ≤ k - 1) (r₀ + 3 ^ (k - 1)), Nat.add_mod_right,
      towerEigVec_mod_eq (by omega : 1 ≤ k - 1)]
  have hm2 : towerEigVec (k - 1) (r₀ + 2 * 3 ^ (k - 1)) = towerEigVec (k - 1) r₀ := by
    rw [← towerEigVec_mod_eq (by omega : 1 ≤ k - 1) (r₀ + 2 * 3 ^ (k - 1)), Nat.add_mul_mod_self_right,
      towerEigVec_mod_eq (by omega : 1 ≤ k - 1)]
  simp only [towerTopTritFluc, hm1, hm2]
  linarith only [hmart]

/-- Constant first moment `𝔼_{(ℤ/3^k ℤ)^×}[v^(k)] = 21 / 2` across all `k ≥ 1`. -/
theorem tower_martingale_mean_const {k : ℕ} (hk : 1 ≤ k) :
    coprimeMean k (towerEigVec k) = (21 / 2 : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m with
  | zero =>
      have hc1 : coprimeClasses 1 = {1, 2} := by decide
      simp [coprimeMean, hc1, towerEigVec, towerBaseV1, modThreeFibreAvg]; norm_num
  | succ n ih =>
      have hk1 : 1 ≤ n + 1 := by omega
      have hsplit := sum_coprimeClasses_succ hk1 (towerEigVec (n + 2))
      have hfib : ∑ r₀ ∈ coprimeClasses (n + 1), (towerEigVec (n + 2) r₀ +
          towerEigVec (n + 2) (r₀ + 3 ^ (n + 1)) + towerEigVec (n + 2) (r₀ + 2 * 3 ^ (n + 1))) =
          3 * ∑ r₀ ∈ coprimeClasses (n + 1), towerEigVec (n + 1) r₀ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₀ hr₀ => ?_
        have hmart := towerEigVec_martingale_fibre_avg (n + 1) hk1 r₀ (mem_coprimeClasses_iff.mp hr₀).2
        linarith only [hmart]
      have hcard_prev : (coprimeClasses (n + 1)).card = 2 * 3 ^ n := coprimeClasses_card hk1
      have hcard_next : (coprimeClasses (n + 2)).card = 2 * 3 ^ (n + 1) := coprimeClasses_card (by omega)
      have hcard_rel : ((coprimeClasses (n + 2)).card : ℝ) = 3 * ((coprimeClasses (n + 1)).card : ℝ) := by
        rw [hcard_prev, hcard_next]; push_cast; rw [pow_succ']; ring
      have hcard_ne : ((coprimeClasses (n + 1)).card : ℝ) ≠ 0 := by rw [hcard_prev]; positivity
      unfold coprimeMean at ih ⊢
      rw [hsplit, hfib, hcard_rel]
      calc (3 * ∑ r₀ ∈ coprimeClasses (n + 1), towerEigVec (n + 1) r₀) / (3 * ((coprimeClasses (n + 1)).card : ℝ))
          = (∑ r₀ ∈ coprimeClasses (n + 1), towerEigVec (n + 1) r₀) / ((coprimeClasses (n + 1)).card : ℝ) :=
              mul_div_mul_left _ _ (by norm_num)
        _ = (21 / 2 : ℝ) := ih

private lemma tower_martingale_cross_zero {j : ℕ} (hj : 2 ≤ j) :
    ∑ r ∈ coprimeClasses j, towerEigVec (j - 1) r * towerTopTritFluc j r = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 by omega]
  rw [sum_coprimeClasses_succ (by omega : 1 ≤ n + 1)]
  refine Finset.sum_eq_zero fun r₀ hr₀ => ?_
  have hr0_3 : r₀ % 3 ≠ 0 := (mem_coprimeClasses_iff.mp hr₀).2
  have hm1 : towerEigVec (n + 1) (r₀ + 3 ^ (n + 1)) = towerEigVec (n + 1) r₀ := by
    rw [← towerEigVec_mod_eq (by omega : 1 ≤ n + 1) (r₀ + 3 ^ (n + 1)), Nat.add_mod_right,
      towerEigVec_mod_eq (by omega : 1 ≤ n + 1)]
  have hm2 : towerEigVec (n + 1) (r₀ + 2 * 3 ^ (n + 1)) = towerEigVec (n + 1) r₀ := by
    rw [← towerEigVec_mod_eq (by omega : 1 ≤ n + 1) (r₀ + 2 * 3 ^ (n + 1)), Nat.add_mul_mod_self_right,
      towerEigVec_mod_eq (by omega : 1 ≤ n + 1)]
  have hzero := towerTopTritFluc_sum_zero (by omega : 2 ≤ n + 2) hr0_3
  rw [show n + 2 - 1 = n + 1 by omega] at hzero
  rw [hm1, hm2]
  calc towerEigVec (n + 1) r₀ * towerTopTritFluc (n + 2) r₀ +
        towerEigVec (n + 1) r₀ * towerTopTritFluc (n + 2) (r₀ + 3 ^ (n + 1)) +
        towerEigVec (n + 1) r₀ * towerTopTritFluc (n + 2) (r₀ + 2 * 3 ^ (n + 1))
      = towerEigVec (n + 1) r₀ * (towerTopTritFluc (n + 2) r₀ +
          towerTopTritFluc (n + 2) (r₀ + 3 ^ (n + 1)) +
          towerTopTritFluc (n + 2) (r₀ + 2 * 3 ^ (n + 1))) := by ring
    _ = 0 := by rw [hzero, mul_zero]

private lemma tower_martingale_l2_step {j : ℕ} (hj : 2 ≤ j) :
    coprimeMean j (fun r => (towerEigVec j r) ^ 2) =
      coprimeMean (j - 1) (fun r => (towerEigVec (j - 1) r) ^ 2) +
        coprimeMean j (fun r => (towerTopTritFluc j r) ^ 2) := by
  have hsq : ∀ r : ℕ, (towerEigVec j r) ^ 2 = (towerEigVec (j - 1) r) ^ 2 +
      2 * (towerEigVec (j - 1) r * towerTopTritFluc j r) + (towerTopTritFluc j r) ^ 2 := fun r => by
    dsimp [towerTopTritFluc]; ring
  have hprev_lift : ∑ r ∈ coprimeClasses j, (towerEigVec (j - 1) r) ^ 2 =
      3 * ∑ r₀ ∈ coprimeClasses (j - 1), (towerEigVec (j - 1) r₀) ^ 2 := by
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
    rw [show n + 2 - 1 = n + 1 by omega, sum_coprimeClasses_succ (by omega : 1 ≤ n + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₀ _ => ?_
    have hm1 : towerEigVec (n + 1) (r₀ + 3 ^ (n + 1)) = towerEigVec (n + 1) r₀ := by
      rw [← towerEigVec_mod_eq (by omega : 1 ≤ n + 1) (r₀ + 3 ^ (n + 1)), Nat.add_mod_right,
        towerEigVec_mod_eq (by omega : 1 ≤ n + 1)]
    have hm2 : towerEigVec (n + 1) (r₀ + 2 * 3 ^ (n + 1)) = towerEigVec (n + 1) r₀ := by
      rw [← towerEigVec_mod_eq (by omega : 1 ≤ n + 1) (r₀ + 2 * 3 ^ (n + 1)), Nat.add_mul_mod_self_right,
        towerEigVec_mod_eq (by omega : 1 ≤ n + 1)]
    rw [hm1, hm2]; ring
  have hcard_j : (coprimeClasses j).card = 2 * 3 ^ (j - 1) := coprimeClasses_card (by omega)
  have hcard_p : (coprimeClasses (j - 1)).card = 2 * 3 ^ (j - 2) := coprimeClasses_card (by omega)
  have hcard_rel : ((coprimeClasses j).card : ℝ) = 3 * ((coprimeClasses (j - 1)).card : ℝ) := by
    rw [hcard_j, hcard_p]; push_cast
    rw [show j - 1 = (j - 2) + 1 by omega, pow_succ']; ring
  have hcard_p_ne : ((coprimeClasses (j - 1)).card : ℝ) ≠ 0 := by rw [hcard_p]; positivity
  unfold coprimeMean
  simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, tower_martingale_cross_zero hj, mul_zero,
    add_zero, hprev_lift, add_div]
  congr 1
  rw [hcard_rel]
  field_simp [hcard_p_ne]

/-- **All-`k` Martingale `L²` Pythagoras Orthogonality (`Track 57A`):**
For every `k ≥ 1`, `𝔼[(v^(k))^2] = 𝔼[(v^(1))^2] + ∑_{j=2}^k 𝔼[(Δv^(j))^2]`. -/
theorem tower_martingale_l2_pythagoras {k : ℕ} (hk : 1 ≤ k) :
    coprimeMean k (fun r => (towerEigVec k r) ^ 2) =
      coprimeMean 1 (fun r => (towerEigVec 1 r) ^ 2) +
        ∑ j ∈ Finset.Icc 2 k, coprimeMean j (fun r => (towerTopTritFluc j r) ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m with
  | zero => simp
  | succ n ih =>
      rw [tower_martingale_l2_step (by omega : 2 ≤ n + 2), show n + 2 - 1 = n + 1 by omega, ih,
        Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 2)]
      ring

/-- **`DE-0136` Singular Martingale `L²` Variance-Growth Certificate (`Track 57A`):**
Certifies `𝔼[(v^(1))^2] = 245 / 2`, `𝔼[(Δv^(2))^2] = 35`, `𝔼[(v^(2))^2] = 315 / 2`,
universal corner growth `v_max^(k) ≥ 22 * (3 / 2)^(k - 2)`, and linear variance divergence `Θ(k)`
whenever step increments remain `L²`-uniformly bounded away from zero. -/
theorem de0136_singular_martingale_variance_growth_certificate :
    coprimeMean 1 (fun r => (towerEigVec 1 r) ^ 2) = (245 / 2 : ℝ) ∧
    coprimeMean 2 (fun r => (towerTopTritFluc 2 r) ^ 2) = 35 ∧
    coprimeMean 2 (fun r => (towerEigVec 2 r) ^ 2) = (315 / 2 : ℝ) ∧
    (∀ k : ℕ, 2 ≤ k → 22 * (3 / 2 : ℝ) ^ (k - 2) ≤ towerSupMax k) ∧
    (∀ c : ℝ, 0 < c → (∀ j : ℕ, 2 ≤ j → c ≤ coprimeMean j (fun r => (towerTopTritFluc j r) ^ 2)) →
      ∀ k : ℕ, 1 ≤ k → 245 / 2 + ((k - 1 : ℕ) : ℝ) * c ≤ coprimeMean k (fun r => (towerEigVec k r) ^ 2)) := by
  have he1 : coprimeMean 1 (fun r => (towerEigVec 1 r) ^ 2) = (245 / 2 : ℝ) := by
    have hc1 : coprimeClasses 1 = {1, 2} := by decide
    simp [coprimeMean, hc1, towerEigVec, towerBaseV1, modThreeFibreAvg]; norm_num
  have hd2 : coprimeMean 2 (fun r => (towerTopTritFluc 2 r) ^ 2) = 35 := by
    have hc2 : coprimeClasses 2 = {1, 2, 4, 5, 7, 8} := by decide
    simp only [coprimeMean, hc2]
    simp_rw [towerTopTritFluc_k2_eq]
    simp [modNineTopTritFluc, modNineEigVec, modThreeFibreAvg]; norm_num
  have he2 : coprimeMean 2 (fun r => (towerEigVec 2 r) ^ 2) = (315 / 2 : ℝ) := by
    rw [tower_martingale_l2_pythagoras (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton, he1, hd2]
    norm_num
  refine ⟨he1, hd2, he2, fun k hk => towerSupMax_geom_lower hk, fun c _hc hstep k hk => ?_⟩
  rw [tower_martingale_l2_pythagoras hk, he1]
  have hcard : (Finset.Icc 2 k).card = k - 1 := by rw [Nat.card_Icc]; omega
  have hsum : ((k - 1 : ℕ) : ℝ) * c ≤ ∑ j ∈ Finset.Icc 2 k, coprimeMean j (fun r => (towerTopTritFluc j r) ^ 2) := by
    calc ((k - 1 : ℕ) : ℝ) * c = ((Finset.Icc 2 k).card : ℝ) * c := by rw [hcard]
      _ = ∑ _j ∈ Finset.Icc 2 k, c := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Icc 2 k, coprimeMean j (fun r => (towerTopTritFluc j r) ^ 2) :=
          Finset.sum_le_sum fun j hj => hstep j (Finset.mem_Icc.mp hj).1
  linarith only [hsum]

/-! ## 3. Principal Declaration (`#389`) -/

/-- **Principal Declaration `#389` (`Track 57A`: Universal `mod 3^k` Resolvent Tower, Stationarity,
Martingale Consistency, `L²` Pythagoras Orthogonality, & `DE-0136`):** -/
theorem mod_three_pow_tower_martingale_resolvent_and_l2_orthogonality :
    (∀ {k : ℕ}, 1 ≤ k → ∀ {r : ℕ}, r % 3 ≠ 0 →
      7 * (5 / 21 : ℝ) ^ (k - 1) ≤ towerEigVec k r ∧ towerEigVec k r ≤ towerSupMax k ∧
      towerSupMax (k + 1) ≤ (40 / 21 : ℝ) * towerSupMax k) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ r ∈ coprimeClasses k,
      ∑ c ∈ coprimeClasses k, critOneTransferMat k r c * towerEigVec k c = towerEigVec k r) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ r₀ : ℕ, r₀ % 3 ≠ 0 →
      (1 / 3 : ℝ) * (towerEigVec (k + 1) r₀ + towerEigVec (k + 1) (r₀ + 3 ^ k) +
        towerEigVec (k + 1) (r₀ + 2 * 3 ^ k)) = towerEigVec k r₀) ∧
    ((∀ r : ℕ, towerEigVec 2 r = modNineEigVec r) ∧ (∀ r : ℕ, towerEigVec 3 r = mod27EigVec r) ∧
      towerSupMax 2 = 22 ∧ towerSupMax 3 = (46570 / 1387 : ℝ)) ∧
    (∀ {k : ℕ}, 1 ≤ k → coprimeMean k (towerEigVec k) = (21 / 2 : ℝ) ∧
      coprimeMean k (fun r => (towerEigVec k r) ^ 2) =
        coprimeMean 1 (fun r => (towerEigVec 1 r) ^ 2) +
          ∑ j ∈ Finset.Icc 2 k, coprimeMean j (fun r => (towerTopTritFluc j r) ^ 2)) ∧
    (coprimeMean 1 (fun r => (towerEigVec 1 r) ^ 2) = (245 / 2 : ℝ) ∧
      coprimeMean 2 (fun r => (towerTopTritFluc 2 r) ^ 2) = 35 ∧
      (∀ k : ℕ, 2 ≤ k → 22 * (3 / 2 : ℝ) ^ (k - 2) ≤ towerSupMax k)) :=
  ⟨fun {_} hk {_} hr => ⟨(towerEigVec_pos hk hr).1, towerEigVec_le_supMax hk, towerEigVec_sup_bound hk⟩,
   critOneTransferMat_towerEigVec_stationary,
   towerEigVec_martingale_fibre_avg,
   ⟨towerEigVec_k2_eq_modNineEigVec, towerEigVec_k3_eq_mod27EigVec, towerSupMax_k2_and_k3.1,
    towerSupMax_k2_and_k3.2⟩,
   fun {_} hk => ⟨tower_martingale_mean_const hk, tower_martingale_l2_pythagoras hk⟩,
   ⟨de0136_singular_martingale_variance_growth_certificate.1,
    de0136_singular_martingale_variance_growth_certificate.2.1,
    de0136_singular_martingale_variance_growth_certificate.2.2.2.1⟩⟩

end CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore

-- APAF Bioinformatics | ModThreePowMartingaleOrthogonalityAndSingularityCore.lean | Approved | 2026-12-15
