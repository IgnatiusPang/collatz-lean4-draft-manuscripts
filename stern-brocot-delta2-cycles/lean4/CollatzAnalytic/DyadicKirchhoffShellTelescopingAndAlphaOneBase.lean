/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ModNineKirchhoffHarmonicFluxAndZeroDriftCore
import CollatzAnalytic.AbelianSummationByPartsAndSubcriticalSaturationBase

/-!
# Dyadic Kirchhoff Shell Telescoping & `α = 1` Linear Divergence (`Track 53C` Part 1)

Summing `zero_drift_eigvec_mod9_kirchhoff_harmonic_flux_identity` across dyadic shells
`X_j = 2^j * x₀` (`0 ≤ j < J`) with pairwise-disjoint top shells `evenShellSet x₀ (2^j * x₀)`:

1. **`evenShellSet_dyadic_pairwiseDisjoint`:** Distinct dyadic indices `j₁ ≠ j₂` yield
   pairwise disjoint top shells `evenShellSet x₀ (2^j * x₀) ⊆ reachCop3Set x₀ (2^J * x₀)`.
2. **`dyadic_kirchhoff_shell_telescoping_bound`:** Dropping non-negative `oddExitSet` and
   `oddJacSlack` terms yields
   `J * (v*(x₀) / x₀) + ∑_{j < J} ∑_{n ∈ oddInSet x₀ (2^j x₀)} oddTopTritFluc n ≤ 11 * logHarmonicSum (ReachesSeed x₀) (2^J * x₀)`.
3. **`dyadic_kirchhoff_alpha_one_linear_divergence`:** Under any post-scale top-trit
   fluctuation floor `-(J / x₀) ≤ ∑_{j < J} ∑ oddTopTritFluc`, `logHarmonicSum (ReachesSeed x₀) X`
   diverges linearly at exponent `α = 1` (`≥ c * (1 / x₀) * log (X / x₀)`).
-/

namespace CollatzAnalytic.DyadicKirchhoffShellTelescopingAndAlphaOneBase

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase
open CollatzAnalytic.ModNineKirchhoffHarmonicFluxAndZeroDriftCore
open CollatzAnalytic.AbelianSummationByPartsAndSubcriticalSaturationBase
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore

/-! ## 1. Jacobian Positivity, Dyadic Shell Disjointness, & Telescoping Sum -/

/-- Strictly non-negative interior odd-map Jacobian surplus `bar_v(n) / (n * (3 * n + 1))`. -/
noncomputable def oddJacSlack (n : ℕ) : ℝ :=
  modThreeFibreAvg n / ((n : ℝ) * (3 * (n : ℝ) + 1))

/-- Signed mean-zero mod-`9` top-trit fluctuation term `Δv*(n) / n`. -/
noncomputable def oddTopTritFluc (n : ℕ) : ℝ :=
  modNineTopTritFluc n / (n : ℝ)

lemma oddJacSlack_nonneg (n : ℕ) : 0 ≤ oddJacSlack n :=
  div_nonneg (modNineEigVec_bounds n).2 (by positivity)

lemma evenShellSet_dyadic_pairwiseDisjoint (x₀ : ℕ) :
    Pairwise (fun j₁ j₂ => Disjoint (evenShellSet x₀ (2 ^ j₁ * x₀)) (evenShellSet x₀ (2 ^ j₂ * x₀))) := by
  intro j₁ j₂ hne
  wlog hlt : j₁ < j₂
  · exact (this x₀ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  rw [Finset.disjoint_left]
  intro m hm1 hm2
  have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1).1).2
  have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm2).1).1
  have hpow : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by decide : 0 < 2) hlt
  have hmul : 2 * (2 ^ j₁ * x₀) ≤ 2 ^ j₂ * x₀ := by
    calc 2 * (2 ^ j₁ * x₀) = 2 ^ (j₁ + 1) * x₀ := by rw [pow_succ']; ring
      _ ≤ 2 ^ j₂ * x₀ := Nat.mul_le_mul_right x₀ hpow
  omega

lemma evenShellSet_subset_reachCop3Set {x₀ j J : ℕ} (hj : j ≤ J) :
    evenShellSet x₀ (2 ^ j * x₀) ⊆ reachCop3Set x₀ (2 ^ J * x₀) := by
  intro m hm
  rcases Finset.mem_filter.mp hm with ⟨hmIcc, hm3, hmr⟩
  have hI := Finset.mem_Icc.mp hmIcc
  have hpow : 2 ^ j ≤ 2 ^ J := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hle : 2 ^ j * x₀ ≤ 2 ^ J * x₀ := Nat.mul_le_mul_right x₀ hpow
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hI.2.trans hle⟩, hm3, hmr⟩

/-- **Dyadic Kirchhoff Shell Telescoping Bound (`Track 53C`):**
Summing exact mod-`9` Kirchhoff conservation across shells `2^j * x₀` (`0 ≤ j < J`) collapses onto
disjoint shells inside `reachCop3Set x₀ (2^J * x₀)`, bounding
`(J : ℝ) * (v*(x₀) / x₀) + ∑_{j < J} ∑_{oddInSet} oddTopTritFluc` by `11 * logHarmonicSum (ReachesSeed x₀) (2^J * x₀)`. -/
theorem dyadic_kirchhoff_shell_telescoping_bound {x₀ : ℕ}
    (hx0_ge3 : 3 ≤ x₀) (hx0_odd : x₀ % 2 = 1) (hx0_cop3 : x₀ % 3 ≠ 0)
    (hnp : ∀ k : ℕ, 1 ≤ k → iterShortcut k x₀ ≠ x₀) (J : ℕ) :
    (J : ℝ) * (modNineEigVec x₀ / (x₀ : ℝ)) +
      ∑ j ∈ Finset.range J, ∑ n ∈ oddInSet x₀ (2 ^ j * x₀), oddTopTritFluc n ≤
      11 * logHarmonicSum (ReachesSeed x₀) (2 ^ J * x₀) := by
  have hstep_le : ∀ j ∈ Finset.range J,
      modNineEigVec x₀ / (x₀ : ℝ) + ∑ n ∈ oddInSet x₀ (2 ^ j * x₀), oddTopTritFluc n ≤
        (1 / 2 : ℝ) * ∑ m ∈ evenShellSet x₀ (2 ^ j * x₀), modNineEigVec (2 * m) / (m : ℝ) := by
    intro j _
    have hx0_le : x₀ ≤ 2 ^ j * x₀ := Nat.le_mul_of_pos_left x₀ (pow_pos (by decide : 0 < 2) j)
    have hflux := zero_drift_eigvec_mod9_kirchhoff_harmonic_flux_identity hx0_ge3 hx0_odd hx0_cop3 hnp hx0_le
    have hexit_nn : 0 ≤ ∑ n ∈ oddExitSet x₀ (2 ^ j * x₀), modNineEigVec n / (n : ℝ) := by
      refine Finset.sum_nonneg fun n hn => div_nonneg ?_ (Nat.cast_nonneg n)
      have hn3 := (Finset.mem_filter.mp hn).2.2.1
      exact le_trans (by norm_num) ((modNineEigVec_bounds n).1 hn3).1
    have hjac_nn : 0 ≤ ∑ n ∈ oddInSet x₀ (2 ^ j * x₀),
        modThreeFibreAvg n / ((n : ℝ) * (3 * (n : ℝ) + 1)) :=
      Finset.sum_nonneg fun n _ => oddJacSlack_nonneg n
    change modNineEigVec x₀ / (x₀ : ℝ) + ∑ n ∈ oddInSet x₀ (2 ^ j * x₀), modNineTopTritFluc n / (n : ℝ) ≤ _
    linarith
  have hsum_shells := Finset.sum_le_sum hstep_le
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hsum_shells
  have hrhs_le : (1 / 2 : ℝ) * ∑ j ∈ Finset.range J,
        ∑ m ∈ evenShellSet x₀ (2 ^ j * x₀), modNineEigVec (2 * m) / (m : ℝ) ≤
      11 * logHarmonicSum (ReachesSeed x₀) (2 ^ J * x₀) := by
    have hshell_ub : ∀ j ∈ Finset.range J,
        ∑ m ∈ evenShellSet x₀ (2 ^ j * x₀), modNineEigVec (2 * m) / (m : ℝ) ≤
          22 * ∑ m ∈ evenShellSet x₀ (2 ^ j * x₀), (1 : ℝ) / (m : ℝ) := by
      intro j _
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have hm3 := (Finset.mem_filter.mp hm).2.1
      have h2m3 : (2 * m) % 3 ≠ 0 := by omega
      have hv_ub : modNineEigVec (2 * m) ≤ 22 := ((modNineEigVec_bounds (2 * m)).1 h2m3).2
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hv_ub (Nat.cast_nonneg m)
    have hcomb := (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hshell_ub) (by norm_num : (0 : ℝ) ≤ 1 / 2))
    rw [← Finset.mul_sum] at hcomb
    have hbi_disj : Set.PairwiseDisjoint (Finset.range J : Set ℕ) (fun j => evenShellSet x₀ (2 ^ j * x₀)) :=
      fun j₁ _ j₂ _ hne => evenShellSet_dyadic_pairwiseDisjoint x₀ hne
    have hbi_eq : ∑ j ∈ Finset.range J, ∑ m ∈ evenShellSet x₀ (2 ^ j * x₀), (1 : ℝ) / (m : ℝ) =
        ∑ m ∈ (Finset.range J).biUnion (fun j => evenShellSet x₀ (2 ^ j * x₀)), (1 : ℝ) / (m : ℝ) :=
      (Finset.sum_biUnion hbi_disj).symm
    have hsub : (Finset.range J).biUnion (fun j => evenShellSet x₀ (2 ^ j * x₀)) ⊆
        (Finset.Icc 1 (2 ^ J * x₀)).filter (ReachesSeed x₀) := by
      intro m hm
      rcases Finset.mem_biUnion.mp hm with ⟨j, hj, hm_j⟩
      have hj_le : j ≤ J := (Finset.mem_range.mp hj).le
      have hm_r := evenShellSet_subset_reachCop3Set hj_le hm_j
      rcases Finset.mem_filter.mp hm_r with ⟨hmIcc, _, hmr⟩
      exact Finset.mem_filter.mpr ⟨hmIcc, hmr⟩
    have hbi_le : ∑ m ∈ (Finset.range J).biUnion (fun j => evenShellSet x₀ (2 ^ j * x₀)), (1 : ℝ) / (m : ℝ) ≤
        logHarmonicSum (ReachesSeed x₀) (2 ^ J * x₀) := by
      unfold logHarmonicSum
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    rw [hbi_eq] at hcomb
    linarith
  exact hsum_shells.trans hrhs_le

/-! ## 2. Conditional `α = 1` Linear Divergence from Top-Trit Zero-Drift Lower Bounds -/

/-- **`α = 1` Dyadic Kirchhoff Linear Divergence (`Track 53C`):**
Under any dyadic top-trit fluctuation lower bound `-(δ_fluc * (J : ℝ)) ≤ ∑_{j < J} ∑ oddTopTritFluc`
(`0 ≤ δ_fluc < 1` so `2 ≤ v*(x₀) - δ_fluc * 1`, concretely `-(J / x₀) ≤ ∑ ...`), every `X ≥ 2 * x₀`
attains linear logarithmic growth `(1 / (11 * Real.log 2)) * (1 / x₀) * (Real.log (X / x₀) - Real.log 2) ≤ logHarmonicSum (ReachesSeed x₀) X`. -/
theorem dyadic_kirchhoff_alpha_one_linear_divergence {x₀ X : ℕ}
    (hx0_ge3 : 3 ≤ x₀) (hx0_odd : x₀ % 2 = 1) (hx0_cop3 : x₀ % 3 ≠ 0)
    (hnp : ∀ k : ℕ, 1 ≤ k → iterShortcut k x₀ ≠ x₀) (hX : 2 * x₀ ≤ X)
    (hfluc : let J := Nat.log 2 (X / x₀);
      -((J : ℝ) / (x₀ : ℝ)) ≤ ∑ j ∈ Finset.range J, ∑ n ∈ oddInSet x₀ (2 ^ j * x₀), oddTopTritFluc n) :
    (1 / (11 * Real.log 2)) * ((1 : ℝ) / (x₀ : ℝ)) * (Real.log ((X : ℝ) / (x₀ : ℝ)) - Real.log 2) ≤
      logHarmonicSum (ReachesSeed x₀) X := by
  let J := Nat.log 2 (X / x₀)
  have htel := dyadic_kirchhoff_shell_telescoping_bound hx0_ge3 hx0_odd hx0_cop3 hnp J
  have hx0_pos : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast (by omega : 0 < x₀)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hv_lo : (2 : ℝ) ≤ modNineEigVec x₀ := ((modNineEigVec_bounds x₀).1 hx0_cop3).1
  have hpow_le : 2 ^ J * x₀ ≤ X := by
    have h1 := Nat.pow_log_le_self 2 (Nat.div_pos (by omega : x₀ ≤ X) (by omega : 0 < x₀)).ne'
    have h2 : (X / x₀) * x₀ ≤ X := Nat.div_mul_le_self X x₀
    calc 2 ^ J * x₀ ≤ (X / x₀) * x₀ := Nat.mul_le_mul_right x₀ h1
      _ ≤ X := h2
  have hlog_mono : logHarmonicSum (ReachesSeed x₀) (2 ^ J * x₀) ≤ logHarmonicSum (ReachesSeed x₀) X := by
    unfold logHarmonicSum
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity)
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, hnr⟩
    have hI := Finset.mem_Icc.mp hnIcc
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hI.1, hI.2.trans hpow_le⟩, hnr⟩
  have hJ_ge : (Real.log ((X : ℝ) / (x₀ : ℝ)) - Real.log 2) / Real.log 2 ≤ (J : ℝ) := by
    have hlt_nat : X / x₀ < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X / x₀)
    have hX_div : (X : ℝ) / (x₀ : ℝ) < ((X / x₀ : ℕ) : ℝ) + 1 := by
      have hdiv_mod := Nat.div_add_mod X x₀
      have hmod_lt : X % x₀ < x₀ := Nat.mod_lt X (by omega)
      have hR : (X : ℝ) = (x₀ : ℝ) * ((X / x₀ : ℕ) : ℝ) + ((X % x₀ : ℕ) : ℝ) := by
        exact_mod_cast hdiv_mod.symm
      rw [div_lt_iff₀ hx0_pos]
      nlinarith [show ((X % x₀ : ℕ) : ℝ) < (x₀ : ℝ) by exact_mod_cast hmod_lt]
    have hlt_R : (X : ℝ) / (x₀ : ℝ) < (2 : ℝ) ^ (J + 1) := by
      have hle_nat : ((X / x₀ + 1 : ℕ) : ℝ) ≤ ((2 ^ (J + 1) : ℕ) : ℝ) := by
        exact_mod_cast (hlt_nat : X / x₀ + 1 ≤ 2 ^ (J + 1))
      push_cast at hle_nat
      exact lt_of_lt_of_le hX_div hle_nat
    have hl := Real.log_lt_log (div_pos (by exact_mod_cast (by omega : 0 < X)) hx0_pos) hlt_R
    rw [Real.log_pow] at hl
    push_cast at hl
    exact (div_le_iff₀ hl2).mpr (by linarith)
  have h1_le_lh : (J : ℝ) / (11 * (x₀ : ℝ)) ≤ logHarmonicSum (ReachesSeed x₀) X := by
    have hsub : (J : ℝ) / (x₀ : ℝ) ≤ (J : ℝ) * (modNineEigVec x₀ / (x₀ : ℝ)) +
        ∑ j ∈ Finset.range J, ∑ n ∈ oddInSet x₀ (2 ^ j * x₀), oddTopTritFluc n := by
      have hmul : (2 : ℝ) * ((J : ℝ) / (x₀ : ℝ)) ≤ (J : ℝ) * (modNineEigVec x₀ / (x₀ : ℝ)) := by
        rw [show (2 : ℝ) * ((J : ℝ) / (x₀ : ℝ)) = (J : ℝ) * (2 / (x₀ : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hv_lo hx0_pos.le) (Nat.cast_nonneg J)
      dsimp only at hfluc
      linarith
    have h11 : (J : ℝ) / (x₀ : ℝ) ≤ 11 * logHarmonicSum (ReachesSeed x₀) X :=
      hsub.trans (htel.trans (mul_le_mul_of_nonneg_left hlog_mono (by norm_num : (0 : ℝ) ≤ 11)))
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 11 * (x₀ : ℝ))]
    calc (J : ℝ) = (x₀ : ℝ) * ((J : ℝ) / (x₀ : ℝ)) := by field_simp [hx0_pos.ne']
      _ ≤ (x₀ : ℝ) * (11 * logHarmonicSum (ReachesSeed x₀) X) := mul_le_mul_of_nonneg_left h11 hx0_pos.le
      _ = logHarmonicSum (ReachesSeed x₀) X * (11 * (x₀ : ℝ)) := by ring
  have hJ_mul : (1 / (11 * Real.log 2)) * ((1 : ℝ) / (x₀ : ℝ)) * (Real.log ((X : ℝ) / (x₀ : ℝ)) - Real.log 2) ≤
      (J : ℝ) / (11 * (x₀ : ℝ)) := by
    calc (1 / (11 * Real.log 2)) * ((1 : ℝ) / (x₀ : ℝ)) * (Real.log ((X : ℝ) / (x₀ : ℝ)) - Real.log 2)
        = (1 : ℝ) / (11 * (x₀ : ℝ)) * ((Real.log ((X : ℝ) / (x₀ : ℝ)) - Real.log 2) / Real.log 2) := by ring
      _ ≤ (1 : ℝ) / (11 * (x₀ : ℝ)) * (J : ℝ) := mul_le_mul_of_nonneg_left hJ_ge (by positivity)
      _ = (J : ℝ) / (11 * (x₀ : ℝ)) := by ring
  exact hJ_mul.trans h1_le_lh

end CollatzAnalytic.DyadicKirchhoffShellTelescopingAndAlphaOneBase

-- APAF Bioinformatics | DyadicKirchhoffShellTelescopingAndAlphaOneBase.lean | Approved | 2026-12-14
