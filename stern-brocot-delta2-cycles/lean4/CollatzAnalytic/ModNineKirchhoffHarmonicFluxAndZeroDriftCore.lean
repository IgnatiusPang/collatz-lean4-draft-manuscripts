/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase
import CollatzAnalytic.BackwardTreeKirchhoffAndOddCore

/-!
# Mod-`9` Kirchhoff Harmonic Flux & Exact Zero-Drift Identity (`Track 53B` Part 2)

Formalises the exact `v*`-weighted Kirchhoff conservation law on bounded coprime-to-`3` backward
Collatz trees `reachCop3Set x₀ X` (`{n ∈ [1, X] | 3 ∤ n ∧ ReachesSeed x₀ n}`):

1. **`uniform_mod9_kirchhoff_harmonic_flux_identity`:** Shows that uniform weight `1 / n` incurs the
   non-zero doubling leak `(1/2) (3 ∑_{m ∈ modNineTwoEightSet} 1/m - ∑_{m ∈ reachCop3Set} 1/m)`.
2. **`zero_drift_eigvec_mod9_kirchhoff_harmonic_flux_identity`:** Replaces `1` by `v*` from
   `CriticalOneColumnStochasticThreeAdicOperatorBase`, eliminating every non-root doubling defect
   and leaving `(1/2) ∑_{evenShellSet} v*(2m)/m = v*(x₀)/x₀ + ∑_{oddExitSet} v*(n)/n +
   ∑_{oddInSet} bar_v(n)/(n(3n+1)) + ∑_{oddInSet} Δv*(n)/n`.
-/

namespace CollatzAnalytic.ModNineKirchhoffHarmonicFluxAndZeroDriftCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.BackwardTreeKirchhoffAndOddCore
open CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase

/-! ## 1. Bounded Coprime-to-`3` Kirchhoff Sets & Preimage Partition -/

/-- Bounded coprime-to-`3` backward tree `{n ∈ [1, X] | 3 ∤ n ∧ ReachesSeed x₀ n}`. -/
noncomputable def reachCop3Set (x₀ X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun n => n % 3 ≠ 0 ∧ ReachesSeed x₀ n)

/-- Dyadic top shell `{m ∈ [X / 2 + 1, X] | 3 ∤ m ∧ ReachesSeed x₀ m}` (`2 * m > X`). -/
noncomputable def evenShellSet (x₀ X : ℕ) : Finset ℕ :=
  (Finset.Icc (X / 2 + 1) X).filter (fun m => m % 3 ≠ 0 ∧ ReachesSeed x₀ m)

/-- Odd non-root nodes exiting `[1, X]` under `n ↦ (3 * n + 1) / 2`. -/
noncomputable def oddExitSet (x₀ X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ n % 3 ≠ 0 ∧ n ≠ x₀ ∧ ReachesSeed x₀ n ∧ X < (3 * n + 1) / 2)

/-- Odd non-root nodes remaining in `[1, X]` under `n ↦ (3 * n + 1) / 2`. -/
noncomputable def oddInSet (x₀ X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ n % 3 ≠ 0 ∧ n ≠ x₀ ∧ ReachesSeed x₀ n ∧ (3 * n + 1) / 2 ≤ X)

/-- `mod 9 ∈ {2, 8}` leakage / odd-parent-receiving subset of `reachCop3Set x₀ X`. -/
noncomputable def modNineTwoEightSet (x₀ X : ℕ) : Finset ℕ :=
  (reachCop3Set x₀ X).filter (fun m => m % 9 = 2 ∨ m % 9 = 8)

private lemma m9k_reach_step {x₀ k : ℕ} (hk : ReachesSeed x₀ k) (hne : k ≠ x₀) :
    ReachesSeed x₀ (shortcutStep k) := by
  rcases hk with ⟨t, ht⟩
  cases t with
  | zero => exact False.elim (hne (by simpa [iterShortcut] using ht))
  | succ t => exact ⟨t, by rwa [iterShortcut] at ht⟩

private lemma m9k_shell_split (x₀ X : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ reachCop3Set x₀ X, f m =
      ∑ m ∈ reachCop3Set x₀ (X / 2), f m + ∑ m ∈ evenShellSet x₀ X, f m := by
  have hdisj : Disjoint (reachCop3Set x₀ (X / 2)) (evenShellSet x₀ X) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1).1).2
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm2).1).1
    omega
  have hunion : reachCop3Set x₀ X = reachCop3Set x₀ (X / 2) ∪ evenShellSet x₀ X := by
    ext m
    simp only [reachCop3Set, evenShellSet, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hm1, hmX⟩, hm3, hmr⟩
      by_cases hm_half : m ≤ X / 2
      · exact Or.inl ⟨⟨hm1, hm_half⟩, hm3, hmr⟩
      · exact Or.inr ⟨⟨by omega, hmX⟩, hm3, hmr⟩
    · rintro (⟨⟨hm1, hm_half⟩, hm3, hmr⟩ | ⟨⟨hm_lo, hmX⟩, hm3, hmr⟩)
      · exact ⟨⟨hm1, by omega⟩, hm3, hmr⟩
      · exact ⟨⟨by omega, hmX⟩, hm3, hmr⟩
  rw [hunion, Finset.sum_union hdisj]

private lemma m9k_even_half_eq {x₀ X : ℕ} (hx0_odd : x₀ % 2 = 1) :
    (reachCop3Set x₀ X).filter (fun k => k % 2 = 0) = (reachCop3Set x₀ (X / 2)).image (2 * ·) := by
  ext k
  simp only [reachCop3Set, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨hk1, hkX⟩, hk3, hkr⟩, hk2⟩
    refine ⟨k / 2, ⟨⟨⟨by omega, by omega⟩, by omega, ?_⟩, by omega⟩⟩
    have hpow : ReachesSeed x₀ (2 ^ 1 * (k / 2)) := by rwa [show 2 ^ 1 * (k / 2) = k by omega]
    exact (odd_target_reachesSeed_two_pow_iff.1 hx0_odd 1 (k / 2)).mp hpow
  · rintro ⟨m, ⟨⟨hm1, hmX⟩, hm3, hmr⟩, rfl⟩
    refine ⟨⟨⟨by omega, by omega⟩, by omega, ?_⟩, by omega⟩
    exact (odd_target_reachesSeed_two_pow_iff.1 hx0_odd 1 m).mpr (by simpa using hmr)

private lemma m9k_sum_partition {x₀ X : ℕ} (hx0_ge3 : 3 ≤ x₀) (hx0_odd : x₀ % 2 = 1)
    (hx0_cop3 : x₀ % 3 ≠ 0) (hx0_X : x₀ ≤ X) (g : ℕ → ℝ) :
    ∑ k ∈ reachCop3Set x₀ X, g k =
      g x₀ + ∑ m ∈ reachCop3Set x₀ (X / 2), g (2 * m) +
        ∑ n ∈ oddExitSet x₀ X, g n + ∑ n ∈ oddInSet x₀ X, g n := by
  let S := reachCop3Set x₀ X
  let S_ev := S.filter (fun k => k % 2 = 0)
  have hx0_mem : x₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hx0_X⟩, hx0_cop3, reachesSeed_self x₀⟩
  have h1 : S = insert x₀ (S.erase x₀) := (Finset.insert_erase hx0_mem).symm
  have hx0_notin : x₀ ∉ S.erase x₀ := Finset.notMem_erase x₀ S
  have hS_split : S.erase x₀ = S_ev ∪ (oddExitSet x₀ X ∪ oddInSet x₀ X) := by
    ext k
    simp only [S, S_ev, reachCop3Set, oddExitSet, oddInSet, Finset.mem_erase, Finset.mem_union,
      Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hk_ne, hkIcc, hk3, hkr⟩
      by_cases hk2 : k % 2 = 0
      · exact Or.inl ⟨⟨hkIcc, hk3, hkr⟩, hk2⟩
      · have hk_odd : k % 2 = 1 := by omega
        by_cases hlt : X < (3 * k + 1) / 2
        · exact Or.inr (Or.inl ⟨hkIcc, hk_odd, hk3, hk_ne, hkr, hlt⟩)
        · exact Or.inr (Or.inr ⟨hkIcc, hk_odd, hk3, hk_ne, hkr, by omega⟩)
    · rintro (⟨⟨hkIcc, hk3, hkr⟩, hk2⟩ | ⟨hkIcc, _, hk3, hk_ne, hkr, _⟩ | ⟨hkIcc, _, hk3, hk_ne, hkr, _⟩)
      · exact ⟨by intro h; rw [h] at hk2; omega, hkIcc, hk3, hkr⟩
      · exact ⟨hk_ne, hkIcc, hk3, hkr⟩
      · exact ⟨hk_ne, hkIcc, hk3, hkr⟩
  have hdisj1 : Disjoint S_ev (oddExitSet x₀ X ∪ oddInSet x₀ X) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have hk_ev := (Finset.mem_filter.mp hk1).2
    rcases Finset.mem_union.mp hk2 with h | h <;> have hk_odd := (Finset.mem_filter.mp h).2.1 <;> omega
  have hdisj2 : Disjoint (oddExitSet x₀ X) (oddInSet x₀ X) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1' := (Finset.mem_filter.mp hk1).2.2.2.2.2
    have h2' := (Finset.mem_filter.mp hk2).2.2.2.2.2
    omega
  have hev_sum : ∑ k ∈ S_ev, g k = ∑ m ∈ reachCop3Set x₀ (X / 2), g (2 * m) := by
    dsimp [S_ev, S]
    rw [m9k_even_half_eq hx0_odd, Finset.sum_image]
    intro a _ b _ heq; exact Nat.mul_left_cancel (by decide : 0 < 2) heq
  calc ∑ k ∈ S, g k = g x₀ + ∑ k ∈ S.erase x₀, g k := by rw [← Finset.sum_insert hx0_notin, ← h1]
    _ = g x₀ + (∑ k ∈ S_ev, g k + (∑ n ∈ oddExitSet x₀ X, g n + ∑ n ∈ oddInSet x₀ X, g n)) := by
        rw [hS_split, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    _ = g x₀ + ∑ m ∈ reachCop3Set x₀ (X / 2), g (2 * m) +
          ∑ n ∈ oddExitSet x₀ X, g n + ∑ n ∈ oddInSet x₀ X, g n := by rw [hev_sum]; ring

private lemma m9k_oddIn_sum_eq_modNineTwoEight {x₀ X : ℕ}
    (hnp : ∀ k : ℕ, 1 ≤ k → iterShortcut k x₀ ≠ x₀) (f : ℕ → ℝ) :
    ∑ n ∈ oddInSet x₀ X, f n = ∑ m ∈ modNineTwoEightSet x₀ X, f ((2 * m - 1) / 3) := by
  refine Finset.sum_nbij' (fun n => (3 * n + 1) / 2) (fun m => (2 * m - 1) / 3) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, hn2, hn3, hne, hnr, hleX⟩
    have hn1 := (Finset.mem_Icc.mp hnIcc).1
    have hstep : shortcutStep n = (3 * n + 1) / 2 := by
      unfold shortcutStep; simp [show n % 2 ≠ 0 by omega]
    have hmr : ReachesSeed x₀ ((3 * n + 1) / 2) := hstep ▸ m9k_reach_step hnr hne
    have hmod : ((3 * n + 1) / 2) % 9 = 2 ∨ ((3 * n + 1) / 2) % 9 = 8 := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hleX⟩, by omega, hmr⟩, hmod⟩
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmR, hm9⟩
    rcases Finset.mem_filter.mp hmR with ⟨hmIcc, _, hmr⟩
    have hm_ge1 := (Finset.mem_Icc.mp hmIcc).1
    have hm_leX := (Finset.mem_Icc.mp hmIcc).2
    have hn1 : 1 ≤ (2 * m - 1) / 3 := by omega
    have hstep : shortcutStep ((2 * m - 1) / 3) = m := by
      unfold shortcutStep; have ho : ((2 * m - 1) / 3) % 2 ≠ 0 := by omega
      simp only [ho, ↓reduceIte]; omega
    have hnr : ReachesSeed x₀ ((2 * m - 1) / 3) := reachesSeed_trans ⟨1, by simpa [iterShortcut] using hstep⟩ hmr
    have hne : (2 * m - 1) / 3 ≠ x₀ := by
      intro heq
      have hm_eq : shortcutStep x₀ = m := by rw [← heq]; exact hstep
      rcases hmr with ⟨t, ht⟩
      exact hnp (t + 1) (by omega) (by rwa [iterShortcut, hm_eq])
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, by omega⟩, by omega, by omega, hne, hnr, by omega⟩
  · intro n hn; have := (Finset.mem_filter.mp hn).2.1; omega
  · intro m hm; have := (Finset.mem_filter.mp hm).2; omega
  · intro n hn; have := (Finset.mem_filter.mp hn).2.1; congr 1; omega

/-! ## 2. Uniform vs Mod-`9` Eigenvector-Weighted Kirchhoff Harmonic Flux Identities -/

/-- **Uniform Kirchhoff Harmonic Flux Identity & Mod-`9` Leak (`Track 53B`):**
Uniform weights `1 / n` satisfy Kirchhoff conservation up to the non-zero signed doubling leak
`(1 / 2) * (3 * ∑_{m ∈ modNineTwoEightSet x₀ X} 1 / m - ∑_{m ∈ reachCop3Set x₀ X} 1 / m)`. -/
theorem uniform_mod9_kirchhoff_harmonic_flux_identity {x₀ X : ℕ}
    (hx0_ge3 : 3 ≤ x₀) (hx0_odd : x₀ % 2 = 1) (hx0_cop3 : x₀ % 3 ≠ 0)
    (hnp : ∀ k : ℕ, 1 ≤ k → iterShortcut k x₀ ≠ x₀) (hx0_X : x₀ ≤ X) :
    (1 / 2 : ℝ) * ∑ m ∈ evenShellSet x₀ X, (1 : ℝ) / (m : ℝ) -
      ∑ n ∈ oddExitSet x₀ X, (1 : ℝ) / (n : ℝ) =
      (1 : ℝ) / (x₀ : ℝ) +
        ∑ m ∈ modNineTwoEightSet x₀ X, (3 : ℝ) / (2 * (m : ℝ) * (2 * (m : ℝ) - 1)) +
        (1 / 2 : ℝ) * (3 * ∑ m ∈ modNineTwoEightSet x₀ X, (1 : ℝ) / (m : ℝ) -
          ∑ m ∈ reachCop3Set x₀ X, (1 : ℝ) / (m : ℝ)) := by
  have hpart := m9k_sum_partition hx0_ge3 hx0_odd hx0_cop3 hx0_X (fun k => (1 : ℝ) / (k : ℝ))
  have hshell := m9k_shell_split x₀ X (fun m => (1 : ℝ) / (m : ℝ))
  have heven_half : ∑ m ∈ reachCop3Set x₀ (X / 2), (1 : ℝ) / ((2 * m : ℕ) : ℝ) =
      (1 / 2 : ℝ) * ∑ m ∈ reachCop3Set x₀ X, (1 : ℝ) / (m : ℝ) -
        (1 / 2 : ℝ) * ∑ m ∈ evenShellSet x₀ X, (1 : ℝ) / (m : ℝ) := by
    have h2 : ∀ m : ℕ, (1 : ℝ) / ((2 * m : ℕ) : ℝ) = (1 / 2 : ℝ) * ((1 : ℝ) / (m : ℝ)) := fun m => by
      push_cast; ring
    simp_rw [h2]; rw [← Finset.mul_sum]; linarith
  have hodd_in : ∑ n ∈ oddInSet x₀ X, (1 : ℝ) / (n : ℝ) =
      ∑ m ∈ modNineTwoEightSet x₀ X, (3 : ℝ) / (2 * (m : ℝ) - 1) := by
    rw [m9k_oddIn_sum_eq_modNineTwoEight hnp]
    refine Finset.sum_congr rfl fun m hm => ?_
    rcases Finset.mem_filter.mp hm with ⟨hmR, _⟩
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmR).1).1
    have hm1_eq : 3 * ((2 * m - 1) / 3) + 1 = 2 * m := by omega
    have hdivR : (3 : ℝ) * (((2 * m - 1) / 3 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast hm1_eq
    have hpos : (0 : ℝ) < (((2 * m - 1) / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (2 * m - 1) / 3)
    have hm_ne : (2 * (m : ℝ) - 1) ≠ 0 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    field_simp [hpos.ne', hm_ne]; linarith
  have hsplit_28 : ∑ m ∈ modNineTwoEightSet x₀ X, (3 : ℝ) / (2 * (m : ℝ) - 1) =
      ∑ m ∈ modNineTwoEightSet x₀ X, ((3 : ℝ) / (2 * (m : ℝ) * (2 * (m : ℝ) - 1)) +
        (3 / 2 : ℝ) * ((1 : ℝ) / (m : ℝ))) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm2_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
    field_simp [hm_pos.ne', hm2_pos.ne']; ring
  rw [heven_half, hodd_in, hsplit_28, Finset.sum_add_distrib, ← Finset.mul_sum] at hpart
  linarith

/-- **Exact Mod-`9` Zero-Drift Kirchhoff Harmonic Flux Identity (`Track 53B`):**
Weighting by `v* = (8, 16, 11, 4, 2, 22)` zeroes out all non-root doubling defects across
`reachCop3Set x₀ X`:
`(1 / 2) ∑_{m ∈ evenShellSet x₀ X} v*(2 * m) / m =
  v*(x₀) / x₀ + ∑_{n ∈ oddExitSet x₀ X} v*(n) / n +
  ∑_{n ∈ oddInSet x₀ X} bar_v(n) / (n * (3 * n + 1)) +
  ∑_{n ∈ oddInSet x₀ X} Δv*(n) / n`. -/
theorem zero_drift_eigvec_mod9_kirchhoff_harmonic_flux_identity {x₀ X : ℕ}
    (hx0_ge3 : 3 ≤ x₀) (hx0_odd : x₀ % 2 = 1) (hx0_cop3 : x₀ % 3 ≠ 0)
    (hnp : ∀ k : ℕ, 1 ≤ k → iterShortcut k x₀ ≠ x₀) (hx0_X : x₀ ≤ X) :
    (1 / 2 : ℝ) * ∑ m ∈ evenShellSet x₀ X, modNineEigVec (2 * m) / (m : ℝ) =
      modNineEigVec x₀ / (x₀ : ℝ) +
        ∑ n ∈ oddExitSet x₀ X, modNineEigVec n / (n : ℝ) +
        ∑ n ∈ oddInSet x₀ X, modThreeFibreAvg n / ((n : ℝ) * (3 * (n : ℝ) + 1)) +
        ∑ n ∈ oddInSet x₀ X, modNineTopTritFluc n / (n : ℝ) := by
  have hpart := m9k_sum_partition hx0_ge3 hx0_odd hx0_cop3 hx0_X (fun k => modNineEigVec k / (k : ℝ))
  have hshell := m9k_shell_split x₀ X (fun m => modNineEigVec (2 * m) / (m : ℝ))
  have heven_half : ∑ m ∈ reachCop3Set x₀ (X / 2), modNineEigVec (2 * m) / ((2 * m : ℕ) : ℝ) =
      (1 / 2 : ℝ) * ∑ m ∈ reachCop3Set x₀ X, modNineEigVec (2 * m) / (m : ℝ) -
        (1 / 2 : ℝ) * ∑ m ∈ evenShellSet x₀ X, modNineEigVec (2 * m) / (m : ℝ) := by
    have h2 : ∀ m : ℕ, modNineEigVec (2 * m) / ((2 * m : ℕ) : ℝ) = (1 / 2 : ℝ) * (modNineEigVec (2 * m) / (m : ℝ)) :=
      fun m => by push_cast; ring
    simp_rw [h2]; rw [← Finset.mul_sum]; linarith
  have hdoub_split : ∑ m ∈ reachCop3Set x₀ X, ((1 / 2 : ℝ) * modNineEigVec (2 * m) - modNineEigVec m) / (m : ℝ) =
      -∑ n ∈ oddInSet x₀ X, (3 / 2 : ℝ) * modThreeFibreAvg n / (((3 * n + 1) / 2 : ℕ) : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (reachCop3Set x₀ X) (fun m => m % 9 = 2 ∨ m % 9 = 8)]
    have hzero : ∑ m ∈ (reachCop3Set x₀ X).filter (fun m => ¬ (m % 9 = 2 ∨ m % 9 = 8)),
        ((1 / 2 : ℝ) * modNineEigVec (2 * m) - modNineEigVec m) / (m : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rcases Finset.mem_filter.mp hm with ⟨hmR, hnot⟩
      have hm3 := (Finset.mem_filter.mp hmR).2.1
      have hpw := (modNineEigVec_doubling_piecewise hm3).1 (not_or.mp hnot)
      rw [hpw, sub_self, zero_div]
    rw [hzero, add_zero]
    change ∑ m ∈ modNineTwoEightSet x₀ X, _ = _
    rw [← Finset.sum_neg_distrib, m9k_oddIn_sum_eq_modNineTwoEight hnp]
    refine Finset.sum_congr rfl fun m hm => ?_
    rcases Finset.mem_filter.mp hm with ⟨hmR, hm9⟩
    have hm3 := (Finset.mem_filter.mp hmR).2.1
    have hquot : (3 * ((2 * m - 1) / 3) + 1) / 2 = m := by omega
    rw [hquot]
    rcases hm9 with h2 | h8
    · have hpw := (modNineEigVec_doubling_piecewise hm3).2.1 h2
      have havg : modThreeFibreAvg ((2 * m - 1) / 3) = modThreeFibreAvg 1 := by
        simp [modThreeFibreAvg, show ((2 * m - 1) / 3) % 3 = 1 by omega]
      rw [havg]; calc
        ((1 / 2 : ℝ) * modNineEigVec (2 * m) - modNineEigVec m) / (m : ℝ)
            = -((3 / 2 : ℝ) * modThreeFibreAvg 1) / (m : ℝ) := by rw [← hpw]; ring
        _ = -((3 / 2 : ℝ) * modThreeFibreAvg 1 / (m : ℝ)) := by ring
    · have hpw := (modNineEigVec_doubling_piecewise hm3).2.2 h8
      have havg : modThreeFibreAvg ((2 * m - 1) / 3) = modThreeFibreAvg 2 := by
        simp [modThreeFibreAvg, show ((2 * m - 1) / 3) % 3 = 2 by omega]
      rw [havg]; calc
        ((1 / 2 : ℝ) * modNineEigVec (2 * m) - modNineEigVec m) / (m : ℝ)
            = -((3 / 2 : ℝ) * modThreeFibreAvg 2) / (m : ℝ) := by rw [← hpw]; ring
        _ = -((3 / 2 : ℝ) * modThreeFibreAvg 2 / (m : ℝ)) := by ring
  have hodd_comb : ∑ n ∈ oddInSet x₀ X, (modNineEigVec n / (n : ℝ) -
        (3 / 2 : ℝ) * modThreeFibreAvg n / (((3 * n + 1) / 2 : ℕ) : ℝ)) =
      ∑ n ∈ oddInSet x₀ X, (modThreeFibreAvg n / ((n : ℝ) * (3 * (n : ℝ) + 1)) +
        modNineTopTritFluc n / (n : ℝ)) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnIcc := (Finset.mem_filter.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hnIcc).1
    have hn_odd := (Finset.mem_filter.mp hn).2.1
    have hstepR : (((3 * n + 1) / 2 : ℕ) : ℝ) = (3 * (n : ℝ) + 1) / 2 := by
      have : 2 * ((3 * n + 1) / 2) = 3 * n + 1 := by omega
      have : (2 : ℝ) * (((3 * n + 1) / 2 : ℕ) : ℝ) = 3 * (n : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hfluc : modNineEigVec n = modThreeFibreAvg n + modNineTopTritFluc n := by
      dsimp [modNineTopTritFluc]; ring
    rw [hstepR, hfluc]
    have h3n1 : (0 : ℝ) < 3 * (n : ℝ) + 1 := by linarith
    field_simp [hn_pos.ne', h3n1.ne']; ring
  have hdiff_split : ∑ m ∈ reachCop3Set x₀ X, ((1 / 2 : ℝ) * modNineEigVec (2 * m) - modNineEigVec m) / (m : ℝ) =
      (1 / 2 : ℝ) * ∑ m ∈ reachCop3Set x₀ X, modNineEigVec (2 * m) / (m : ℝ) -
        ∑ m ∈ reachCop3Set x₀ X, modNineEigVec m / (m : ℝ) := by
    have hlin : ∀ m : ℕ, ((1 / 2 : ℝ) * modNineEigVec (2 * m) - modNineEigVec m) / (m : ℝ) =
        (1 / 2 : ℝ) * (modNineEigVec (2 * m) / (m : ℝ)) - modNineEigVec m / (m : ℝ) := fun _ => by ring
    simp_rw [hlin, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hodd_comb
  rw [heven_half] at hpart
  linarith

end CollatzAnalytic.ModNineKirchhoffHarmonicFluxAndZeroDriftCore

-- APAF Bioinformatics | ModNineKirchhoffHarmonicFluxAndZeroDriftCore.lean | Approved | 2026-12-14
