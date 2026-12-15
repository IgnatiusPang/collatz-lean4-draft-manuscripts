/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
import CollatzAnalytic.ModNineKirchhoffHarmonicFluxAndZeroDriftCore
import CollatzAnalytic.DyadicKirchhoffShellTelescopingAndAlphaOneBase

/-!
# All-Level `mod 3^k` Zero-Drift Kirchhoff Harmonic Flux & Dyadic Telescoping (`Track 57B` Part 1)

Lifts Campaign 53's `mod 9` Kirchhoff conservation identity to arbitrary `3`-adic level `k ≥ 2`:

1. **`towerOddJacSlack`, `towerOddTopTritFluc`, & `towerKirchhoffScore`:**
   Generalises `oddJacSlack`, `oddTopTritFluc`, and the cumulative Kirchhoff score
   `S_k(x₀, X) = v^(k)(x₀)/x₀ + ∑_{oddExit} v^(k)(n)/n + ∑_{oddIn} Δv^(k)(n)/n`.
2. **`towerDoublingDefect_piecewise` & `zero_drift_eigvec_mod3pow_kirchhoff_harmonic_flux_identity`:**
   For every `k ≥ 2` and non-periodic odd `x₀ ≤ X` (`3 ≤ x₀, 3 ∤ x₀`), proves exact `v^(k)`-weighted
   zero-drift Kirchhoff harmonic flux conservation on `reachCop3Set x₀ X`.
3. **`all_level_dyadic_kirchhoff_shell_telescoping`:**
   Telescopes dyadic shells `2^j * x₀` (`0 ≤ j < J`), bounding `J * v^(k)(x₀)/x₀ + ∑ ∑ (jacSlack_k + fluc_k)`
   above by `((1 / 2) * towerSupMax k) * logHarmonicSum (ReachesSeed x₀) (2^J * x₀)`.
-/

namespace CollatzAnalytic.AllLevelZeroDriftKirchhoffFluxBase

open scoped BigOperators Classical
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.ModNineKirchhoffHarmonicFluxAndZeroDriftCore
open CollatzAnalytic.DyadicKirchhoffShellTelescopingAndAlphaOneBase
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore

/-! ## 1. Level-`k` Kirchhoff Terms & Piecewise Doubling Defect -/

/-- Non-negative level-`k` interior odd-map Jacobian surplus `v^(k - 1)(n) / (n * (3 * n + 1))`. -/
noncomputable def towerOddJacSlack (k n : ℕ) : ℝ :=
  towerEigVec (k - 1) n / ((n : ℝ) * (3 * (n : ℝ) + 1))

/-- Signed level-`k` top-trit fluctuation term `Δv^(k)(n) / n`. -/
noncomputable def towerOddTopTritFluc (k n : ℕ) : ℝ :=
  towerTopTritFluc k n / (n : ℝ)

/-- Level-`k` cumulative Kirchhoff exit-plus-fluctuation score `S_k(x₀, X)`. -/
noncomputable def towerKirchhoffScore (k x₀ X : ℕ) : ℝ :=
  towerEigVec k x₀ / (x₀ : ℝ) +
    ∑ n ∈ oddExitSet x₀ X, towerEigVec k n / (n : ℝ) +
    ∑ n ∈ oddInSet x₀ X, towerOddTopTritFluc k n

lemma towerOddJacSlack_nonneg {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn3 : n % 3 ≠ 0) :
    0 ≤ towerOddJacSlack k n :=
  div_nonneg (towerEigVec_pos (by omega : 1 ≤ k - 1) hn3).2.2.le (by positivity)

/-- **Piecewise Doubling Defect Identity for `towerEigVec k` (`∀ k ≥ 2`):**
`(1 / 2) * v^(k)(2 * m) - v^(k)(m)` vanishes off `m % 9 ∈ {2, 8}` and equals
`-(3 / 2) * v^(k - 1)((2 * m - 1) / 3)` on `m % 9 ∈ {2, 8}`. -/
theorem towerDoublingDefect_piecewise {k m : ℕ} (hk : 2 ≤ k) (_hm3 : m % 3 ≠ 0) :
    (¬ (m % 9 = 2 ∨ m % 9 = 8) →
      (1 / 2 : ℝ) * towerEigVec k (2 * m) - towerEigVec k m = 0) ∧
    ((m % 9 = 2 ∨ m % 9 = 8) →
      (1 / 2 : ℝ) * towerEigVec k (2 * m) - towerEigVec k m =
        -((3 / 2 : ℝ) * towerEigVec (k - 1) ((2 * m - 1) / 3))) := by
  have hd := towerEigVec_doubling_eq (by omega : 1 ≤ k - 1) m
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k),
    towerRHS_eq_of_mod_three (by omega : 1 ≤ k - 1) (towerEigVec_mod_eq (by omega : 1 ≤ k - 1))] at hd
  constructor
  · intro hnot; simp only [hnot, ↓reduceIte] at hd; linarith only [hd]
  · intro h28; simp only [h28, ↓reduceIte] at hd; linarith only [hd]

/-! ## 2. All-Level Zero-Drift Kirchhoff Flux & Dyadic Shell Telescoping -/

/-- **All-Level Zero-Drift Kirchhoff Harmonic Flux Identity (`Track 57B`):**
For every `k ≥ 2` and every non-periodic odd `x₀ ≤ X` (`3 ≤ x₀`, `3 ∤ x₀`):
`(1 / 2) ∑_{m ∈ evenShellSet x₀ X} v^(k)(2 * m) / m =
  v^(k)(x₀) / x₀ + ∑_{n ∈ oddExitSet x₀ X} v^(k)(n) / n +
  ∑_{n ∈ oddInSet x₀ X} (towerOddJacSlack k n + towerOddTopTritFluc k n)`. -/
theorem zero_drift_eigvec_mod3pow_kirchhoff_harmonic_flux_identity {k x₀ X : ℕ}
    (hk : 2 ≤ k) (hx0_ge3 : 3 ≤ x₀) (hx0_odd : x₀ % 2 = 1) (hx0_cop3 : x₀ % 3 ≠ 0)
    (hnp : ∀ j : ℕ, 1 ≤ j → iterShortcut j x₀ ≠ x₀) (hx0_X : x₀ ≤ X) :
    (1 / 2 : ℝ) * ∑ m ∈ evenShellSet x₀ X, towerEigVec k (2 * m) / (m : ℝ) =
      towerEigVec k x₀ / (x₀ : ℝ) +
        ∑ n ∈ oddExitSet x₀ X, towerEigVec k n / (n : ℝ) +
        ∑ n ∈ oddInSet x₀ X, (towerOddJacSlack k n + towerOddTopTritFluc k n) := by
  have hpart := m9k_sum_partition hx0_ge3 hx0_odd hx0_cop3 hx0_X (fun n => towerEigVec k n / (n : ℝ))
  have hshell := m9k_shell_split x₀ X (fun m => towerEigVec k (2 * m) / (m : ℝ))
  have heven_half : ∑ m ∈ reachCop3Set x₀ (X / 2), towerEigVec k (2 * m) / ((2 * m : ℕ) : ℝ) =
      (1 / 2 : ℝ) * ∑ m ∈ reachCop3Set x₀ X, towerEigVec k (2 * m) / (m : ℝ) -
        (1 / 2 : ℝ) * ∑ m ∈ evenShellSet x₀ X, towerEigVec k (2 * m) / (m : ℝ) := by
    have h2 : ∀ m : ℕ, towerEigVec k (2 * m) / ((2 * m : ℕ) : ℝ) =
        (1 / 2 : ℝ) * (towerEigVec k (2 * m) / (m : ℝ)) := fun m => by push_cast; ring
    simp_rw [h2]; rw [← Finset.mul_sum]; linarith only [hshell]
  have hdoub_split :
      ∑ m ∈ reachCop3Set x₀ X, ((1 / 2 : ℝ) * towerEigVec k (2 * m) - towerEigVec k m) / (m : ℝ) =
        -∑ n ∈ oddInSet x₀ X, (3 / 2 : ℝ) * towerEigVec (k - 1) n / (((3 * n + 1) / 2 : ℕ) : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (reachCop3Set x₀ X) (fun m => m % 9 = 2 ∨ m % 9 = 8)]
    have hzero : ∑ m ∈ (reachCop3Set x₀ X).filter (fun m => ¬ (m % 9 = 2 ∨ m % 9 = 8)),
        ((1 / 2 : ℝ) * towerEigVec k (2 * m) - towerEigVec k m) / (m : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rcases Finset.mem_filter.mp hm with ⟨hmR, hnot⟩
      have hm3 := (Finset.mem_filter.mp hmR).2.1
      rw [(towerDoublingDefect_piecewise hk hm3).1 hnot, zero_div]
    rw [hzero, add_zero]
    change ∑ m ∈ modNineTwoEightSet x₀ X, _ = _
    rw [← Finset.sum_neg_distrib, m9k_oddIn_sum_eq_modNineTwoEight hnp]
    refine Finset.sum_congr rfl fun m hm => ?_
    rcases Finset.mem_filter.mp hm with ⟨hmR, hm9⟩
    have hm3 := (Finset.mem_filter.mp hmR).2.1
    have hquot : (3 * ((2 * m - 1) / 3) + 1) / 2 = m := by omega
    rw [hquot, (towerDoublingDefect_piecewise hk hm3).2 hm9]
    ring
  have hodd_comb :
      ∑ n ∈ oddInSet x₀ X, (towerEigVec k n / (n : ℝ) -
          (3 / 2 : ℝ) * towerEigVec (k - 1) n / (((3 * n + 1) / 2 : ℕ) : ℝ)) =
        ∑ n ∈ oddInSet x₀ X, (towerOddJacSlack k n + towerOddTopTritFluc k n) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnIcc := (Finset.mem_filter.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hnIcc).1
    have hn_odd := (Finset.mem_filter.mp hn).2.1
    have hstepR : (((3 * n + 1) / 2 : ℕ) : ℝ) = (3 * (n : ℝ) + 1) / 2 := by
      have h2n : 2 * ((3 * n + 1) / 2) = 3 * n + 1 := by omega
      have h2R : (2 : ℝ) * (((3 * n + 1) / 2 : ℕ) : ℝ) = 3 * (n : ℝ) + 1 := by exact_mod_cast h2n
      linarith only [h2R]
    have hfluc : towerEigVec k n = towerEigVec (k - 1) n + towerTopTritFluc k n := by
      dsimp [towerTopTritFluc]; ring
    have h3n1 : (0 : ℝ) < 3 * (n : ℝ) + 1 := by linarith only [hn_pos]
    unfold towerOddJacSlack towerOddTopTritFluc
    rw [hstepR, hfluc]
    field_simp [hn_pos.ne', h3n1.ne']; ring
  have hdiff_split :
      ∑ m ∈ reachCop3Set x₀ X, ((1 / 2 : ℝ) * towerEigVec k (2 * m) - towerEigVec k m) / (m : ℝ) =
        (1 / 2 : ℝ) * ∑ m ∈ reachCop3Set x₀ X, towerEigVec k (2 * m) / (m : ℝ) -
          ∑ m ∈ reachCop3Set x₀ X, towerEigVec k m / (m : ℝ) := by
    have hlin : ∀ m : ℕ, ((1 / 2 : ℝ) * towerEigVec k (2 * m) - towerEigVec k m) / (m : ℝ) =
        (1 / 2 : ℝ) * (towerEigVec k (2 * m) / (m : ℝ)) - towerEigVec k m / (m : ℝ) := fun _ => by ring
    simp_rw [hlin, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_sub_distrib] at hodd_comb
  rw [heven_half] at hpart
  linarith only [hpart, hdoub_split, hodd_comb, hdiff_split]

/-- **All-Level Dyadic Kirchhoff Shell Telescoping Bound (`Track 57B`):**
For every `k ≥ 2`, non-periodic odd `x₀ ≥ 3` (`3 ∤ x₀`), and `J : ℕ`:
`J * (v^(k)(x₀) / x₀) + ∑_{j < J} ∑_{n ∈ oddInSet x₀ (2^j * x₀)} (towerOddJacSlack k n + towerOddTopTritFluc k n) ≤
  ((1 / 2) * towerSupMax k) * logHarmonicSum (ReachesSeed x₀) (2^J * x₀)`. -/
theorem all_level_dyadic_kirchhoff_shell_telescoping {k x₀ : ℕ} (hk : 2 ≤ k)
    (hx0_ge3 : 3 ≤ x₀) (hx0_odd : x₀ % 2 = 1) (hx0_cop3 : x₀ % 3 ≠ 0)
    (hnp : ∀ j : ℕ, 1 ≤ j → iterShortcut j x₀ ≠ x₀) (J : ℕ) :
    (J : ℝ) * (towerEigVec k x₀ / (x₀ : ℝ)) +
      ∑ j ∈ Finset.range J, ∑ n ∈ oddInSet x₀ (2 ^ j * x₀),
        (towerOddJacSlack k n + towerOddTopTritFluc k n) ≤
      ((1 / 2 : ℝ) * towerSupMax k) * logHarmonicSum (ReachesSeed x₀) (2 ^ J * x₀) := by
  have hk1 : 1 ≤ k := by omega
  have hstep_le : ∀ j ∈ Finset.range J,
      towerEigVec k x₀ / (x₀ : ℝ) +
        ∑ n ∈ oddInSet x₀ (2 ^ j * x₀), (towerOddJacSlack k n + towerOddTopTritFluc k n) ≤
        (1 / 2 : ℝ) * ∑ m ∈ evenShellSet x₀ (2 ^ j * x₀), towerEigVec k (2 * m) / (m : ℝ) := by
    intro j _
    have hx0_le : x₀ ≤ 2 ^ j * x₀ := Nat.le_mul_of_pos_left x₀ (pow_pos (by decide : 0 < 2) j)
    have hflux := zero_drift_eigvec_mod3pow_kirchhoff_harmonic_flux_identity hk hx0_ge3 hx0_odd hx0_cop3 hnp hx0_le
    have hexit_nn : 0 ≤ ∑ n ∈ oddExitSet x₀ (2 ^ j * x₀), towerEigVec k n / (n : ℝ) := by
      refine Finset.sum_nonneg fun n hn => div_nonneg ?_ (Nat.cast_nonneg n)
      exact (towerEigVec_pos hk1 (Finset.mem_filter.mp hn).2.2.1).2.2.le
    linarith only [hflux, hexit_nn]
  have hsum_shells := Finset.sum_le_sum hstep_le
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hsum_shells
  have hsup_nn : 0 ≤ towerSupMax k := (towerSupMax_pos hk1).le
  have hshell_ub : ∀ j ∈ Finset.range J,
      ∑ m ∈ evenShellSet x₀ (2 ^ j * x₀), towerEigVec k (2 * m) / (m : ℝ) ≤
        towerSupMax k * ∑ m ∈ evenShellSet x₀ (2 ^ j * x₀), (1 : ℝ) / (m : ℝ) := fun j _ => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (towerEigVec_le_supMax hk1) (Nat.cast_nonneg m)
  have hcomb := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hshell_ub) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Finset.mul_sum] at hcomb
  have hbi_disj : Set.PairwiseDisjoint (Finset.range J : Set ℕ) (fun j => evenShellSet x₀ (2 ^ j * x₀)) :=
    fun _ _ _ _ hne => evenShellSet_dyadic_pairwiseDisjoint x₀ hne
  have hbi_eq : ∑ j ∈ Finset.range J, ∑ m ∈ evenShellSet x₀ (2 ^ j * x₀), (1 : ℝ) / (m : ℝ) =
      ∑ m ∈ (Finset.range J).biUnion (fun j => evenShellSet x₀ (2 ^ j * x₀)), (1 : ℝ) / (m : ℝ) :=
    (Finset.sum_biUnion hbi_disj).symm
  have hsub : (Finset.range J).biUnion (fun j => evenShellSet x₀ (2 ^ j * x₀)) ⊆
      (Finset.Icc 1 (2 ^ J * x₀)).filter (ReachesSeed x₀) := fun m hm => by
    rcases Finset.mem_biUnion.mp hm with ⟨j, hj, hm_j⟩
    rcases Finset.mem_filter.mp (evenShellSet_subset_reachCop3Set (Finset.mem_range.mp hj).le hm_j) with ⟨hI, _, hmr⟩
    exact Finset.mem_filter.mpr ⟨hI, hmr⟩
  have hbi_le : ∑ m ∈ (Finset.range J).biUnion (fun j => evenShellSet x₀ (2 ^ j * x₀)), (1 : ℝ) / (m : ℝ) ≤
      logHarmonicSum (ReachesSeed x₀) (2 ^ J * x₀) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hrhs_le : (1 / 2 : ℝ) * ∑ j ∈ Finset.range J,
        ∑ m ∈ evenShellSet x₀ (2 ^ j * x₀), towerEigVec k (2 * m) / (m : ℝ) ≤
      ((1 / 2 : ℝ) * towerSupMax k) * logHarmonicSum (ReachesSeed x₀) (2 ^ J * x₀) := by
    rw [hbi_eq] at hcomb
    calc (1 / 2 : ℝ) * ∑ j ∈ Finset.range J, ∑ m ∈ evenShellSet x₀ (2 ^ j * x₀), towerEigVec k (2 * m) / (m : ℝ)
        ≤ (1 / 2 : ℝ) * (towerSupMax k * ∑ m ∈ (Finset.range J).biUnion (fun j => evenShellSet x₀ (2 ^ j * x₀)),
            (1 : ℝ) / (m : ℝ)) := hcomb
      _ = ((1 / 2 : ℝ) * towerSupMax k) *
            ∑ m ∈ (Finset.range J).biUnion (fun j => evenShellSet x₀ (2 ^ j * x₀)), (1 : ℝ) / (m : ℝ) := by ring
      _ ≤ ((1 / 2 : ℝ) * towerSupMax k) * logHarmonicSum (ReachesSeed x₀) (2 ^ J * x₀) :=
            mul_le_mul_of_nonneg_left hbi_le (by positivity)
  exact hsum_shells.trans hrhs_le

end CollatzAnalytic.AllLevelZeroDriftKirchhoffFluxBase

-- APAF Bioinformatics | AllLevelZeroDriftKirchhoffFluxBase.lean | Approved | 2026-12-15
