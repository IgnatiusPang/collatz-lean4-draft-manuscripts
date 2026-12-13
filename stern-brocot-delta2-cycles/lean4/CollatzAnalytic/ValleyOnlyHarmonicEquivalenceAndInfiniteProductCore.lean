/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.KirchhoffCriticalBetaOneAndValleyRemainderCore
import CollatzAnalytic.GlobalBoundedOrbitAntichainAndBetaOneCollapseCore

/-!
# Valley-Only Harmonic Equivalence, Product Identities, & Dichotomy (`Track 47B`)

Advances Track 44B–46B across four structural results:
1. **Non-Periodic Valley Product Identities (`syr_nonperiodic_valley_product_identity`):**
   Exact multiplicative telescoping of `(u N : ℝ)` and `((u N : ℝ) + 1)` over peak/valley steps
   `2 ≤ syrExp u hu k` (since `syrExp u hu k = 1` contributes zero `+1`-excess).
2. **Four-Way Archimedean Boundedness Equivalence (`syr_archimedean_bounded_four_way_equivalence`):**
   Proves equivalence on any non-periodic Syracuse orbit between:
   (a) bounded `2^(S_N) * u_N / 3^N`,
   (b) convergent full inverse series `∑_{t=1}^N 1 / u_t`,
   (c) convergent valley-only inverse series `∑_{t ∈ V_N} 1 / u_t`, and
   (d) bounded weighted peak-drop series `∑_{k < N} (2^(a_k) - 2) / (u_k + 1)`.
3. **Syracuse Valley-Harmonic Dichotomy (`syr_valley_harmonic_dichotomy` & seed corollary):**
   Every odd Syracuse orbit either enters a cycle, converges to a bounded Archimedean remainder
   limit with `3^N / 2^(S_N) → ∞` and `2^(a_N) / u_N → 0`, or diverges along valley entries.
4. **Tao 2019 + Valley-Side-Root `β = 1` Cascade (`tao_2019_plus_valley_side_root_beta_one_forces_full_cascade`):**
   Restricting the `β = 1` side-branch logarithmic density floor to valley entries suffices to
   trigger the full Archimedean convergence and peak-drop cascade on every unbounded seed.
-/

namespace CollatzAnalytic.ValleyOnlyHarmonicEquivalenceAndInfiniteProductCore

open scoped BigOperators Classical
open Real Filter
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore
open CollatzAnalytic.ForwardInvariantBoundaryAntichainCore
open CollatzAnalytic.KirchhoffCriticalBetaOneAndValleyRemainderCore
open CollatzAnalytic.GlobalBoundedOrbitAntichainAndBetaOneCollapseCore

/-! ## 1. Valley-Entry Predicate & Exact Non-Periodic Product Identities -/

/-- A trajectory index `t` on a non-periodic Syracuse orbit is a valley entry if `t = 0` or its
incoming step had `2`-adic valuation `a_{t-1} ≥ 2`. -/
def isSyrValleyEntry (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (t : ℕ) : Prop :=
  t = 0 ∨ 2 ≤ syrExp u hu (t - 1)

/-- Exact multiplicative and `+1`-shifted valley product identities for any `N : ℕ`. -/
theorem syr_nonperiodic_valley_product_identity {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    ∀ N : ℕ,
      ((2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k) * (u N : ℝ) =
        (3 : ℝ) ^ N * (u 0 : ℝ) * ∏ k ∈ Finset.range N, (1 + 1 / (3 * (u k : ℝ)))) ∧
      ((2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k) * ((u N : ℝ) + 1) =
        (3 : ℝ) ^ N * ((u 0 : ℝ) + 1) *
          ∏ k ∈ (Finset.range N).filter (fun k => 2 ≤ syrExp u hu k),
            (1 + ((2 : ℝ) ^ syrExp u hu k - 2) / (3 * ((u k : ℝ) + 1))))
  | 0 => by simp
  | N + 1 => by
      rcases syr_nonperiodic_valley_product_identity hu N with ⟨ih1, ih2⟩
      obtain ⟨ha1, hstep_nat⟩ := syrExp_spec hu N
      have hstep : (2 : ℝ) ^ syrExp u hu N * (u (N + 1) : ℝ) = 3 * (u N : ℝ) + 1 := by
        exact_mod_cast hstep_nat
      have huN_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hu.1 N).1
      have huN1_pos : (0 : ℝ) < (u N : ℝ) + 1 := by linarith only [huN_pos]
      have hstep1 : (2 : ℝ) ^ syrExp u hu N * (u (N + 1) : ℝ) =
          3 * (u N : ℝ) * (1 + 1 / (3 * (u N : ℝ))) := by
        field_simp [huN_pos.ne']; linarith only [hstep]
      have hstep2 : (2 : ℝ) ^ syrExp u hu N * ((u (N + 1) : ℝ) + 1) =
          3 * ((u N : ℝ) + 1) * (1 + ((2 : ℝ) ^ syrExp u hu N - 2) / (3 * ((u N : ℝ) + 1))) := by
        field_simp [huN1_pos.ne']; linarith only [hstep]
      have hlhs1 : (2 : ℝ) ^ (∑ k ∈ Finset.range (N + 1), syrExp u hu k) * (u (N + 1) : ℝ) =
          (3 : ℝ) ^ (N + 1) * (u 0 : ℝ) * ∏ k ∈ Finset.range (N + 1), (1 + 1 / (3 * (u k : ℝ))) := by
        rw [Finset.sum_range_succ, pow_add, mul_assoc, hstep1, Finset.prod_range_succ, pow_succ]
        calc (2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k) *
                (3 * (u N : ℝ) * (1 + 1 / (3 * (u N : ℝ))))
            = 3 * ((2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k) * (u N : ℝ)) *
                (1 + 1 / (3 * (u N : ℝ))) := by ring
          _ = 3 * ((3 : ℝ) ^ N * (u 0 : ℝ) * ∏ k ∈ Finset.range N, (1 + 1 / (3 * (u k : ℝ)))) *
                (1 + 1 / (3 * (u N : ℝ))) := by rw [ih1]
          _ = _ := by ring
      have hlhs2 : (2 : ℝ) ^ (∑ k ∈ Finset.range (N + 1), syrExp u hu k) * ((u (N + 1) : ℝ) + 1) =
          (3 : ℝ) ^ (N + 1) * ((u 0 : ℝ) + 1) *
            ∏ k ∈ (Finset.range (N + 1)).filter (fun k => 2 ≤ syrExp u hu k),
              (1 + ((2 : ℝ) ^ syrExp u hu k - 2) / (3 * ((u k : ℝ) + 1))) := by
        rw [Finset.sum_range_succ, pow_add, mul_assoc, hstep2, pow_succ]
        have hflt : (Finset.range (N + 1)).filter (fun k => 2 ≤ syrExp u hu k) =
            if 2 ≤ syrExp u hu N then insert N ((Finset.range N).filter (fun k => 2 ≤ syrExp u hu k))
            else (Finset.range N).filter (fun k => 2 ≤ syrExp u hu k) := by
          rw [Finset.range_add_one, Finset.filter_insert]
        by_cases ha2 : 2 ≤ syrExp u hu N
        · rw [hflt, if_pos ha2, Finset.prod_insert (by simp)]
          calc (2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k) *
                  (3 * ((u N : ℝ) + 1) *
                    (1 + ((2 : ℝ) ^ syrExp u hu N - 2) / (3 * ((u N : ℝ) + 1))))
              = 3 * ((2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k) * ((u N : ℝ) + 1)) *
                  (1 + ((2 : ℝ) ^ syrExp u hu N - 2) / (3 * ((u N : ℝ) + 1))) := by ring
            _ = 3 * ((3 : ℝ) ^ N * ((u 0 : ℝ) + 1) *
                    ∏ k ∈ (Finset.range N).filter (fun k => 2 ≤ syrExp u hu k),
                      (1 + ((2 : ℝ) ^ syrExp u hu k - 2) / (3 * ((u k : ℝ) + 1)))) *
                  (1 + ((2 : ℝ) ^ syrExp u hu N - 2) / (3 * ((u N : ℝ) + 1))) := by rw [ih2]
            _ = _ := by ring
        · have ha_eq1 : syrExp u hu N = 1 := by omega
          have hzero : 1 + ((2 : ℝ) ^ syrExp u hu N - 2) / (3 * ((u N : ℝ) + 1)) = 1 := by
            rw [ha_eq1]; norm_num
          rw [hflt, if_neg ha2, hzero, mul_one]
          calc (2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k) * (3 * ((u N : ℝ) + 1))
              = 3 * ((2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k) * ((u N : ℝ) + 1)) := by ring
            _ = 3 * ((3 : ℝ) ^ N * ((u 0 : ℝ) + 1) *
                    ∏ k ∈ (Finset.range N).filter (fun k => 2 ≤ syrExp u hu k),
                      (1 + ((2 : ℝ) ^ syrExp u hu k - 2) / (3 * ((u k : ℝ) + 1)))) := by rw [ih2]
            _ = _ := by ring
      exact ⟨hlhs1, hlhs2⟩

/-! ## 2. Four-Way Archimedean Boundedness & Valley-Harmonic Equivalence -/

private lemma voe_geom_bound {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {M : ℝ} (_hM : 0 < M)
    (hbd : ∀ N : ℕ, (2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k) * (u N : ℝ) / (3 : ℝ) ^ N ≤ M) :
    ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ 3 * M := by
  intro N
  let S : ℕ → ℕ := fun n => ∑ k ∈ Finset.range n, syrExp u hu k
  let A : ℕ → ℝ := fun n => (2 : ℝ) ^ S n * (u n : ℝ) / (3 : ℝ) ^ n
  have hA_ge_one : ∀ t : ℕ, 1 ≤ A t := fun t => by
    have hid := (syracuse_affine_sum_identity hu t).symm
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range t, (2 : ℝ) ^ S j / (3 : ℝ) ^ j :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hu0 : (1 : ℝ) ≤ (u 0 : ℝ) := by exact_mod_cast (hu.1 0).1
    dsimp [A, S]; linarith only [hid, hsum_nn, hu0]
  have hterm_le : ∀ t : ℕ, (1 : ℝ) / (u t : ℝ) ≤ (2 : ℝ) ^ S t / (3 : ℝ) ^ t := fun t => by
    have hut_pos : (0 : ℝ) < (u t : ℝ) := by exact_mod_cast (hu.1 t).1
    have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S t := by positivity
    have h3t_pos : (0 : ℝ) < (3 : ℝ) ^ t := by positivity
    have h1 : (2 : ℝ) ^ S t / (3 : ℝ) ^ t = A t * ((1 : ℝ) / (u t : ℝ)) := by
      dsimp [A]; field_simp [hut_pos.ne', h3t_pos.ne']
    have h2 : (1 : ℝ) * ((1 : ℝ) / (u t : ℝ)) ≤ A t * ((1 : ℝ) / (u t : ℝ)) :=
      mul_le_mul_of_nonneg_right (hA_ge_one t) (by positivity)
    linarith only [h1, h2]
  have hidN := (syracuse_affine_sum_identity hu (N + 1)).symm
  have hu0_pos : (0 : ℝ) < (u 0 : ℝ) := by exact_mod_cast (hu.1 0).1
  have hsum_r : ∑ t ∈ Finset.range (N + 1), (2 : ℝ) ^ S t / (3 : ℝ) ^ t ≤ 3 * M := by
    have hbdN := hbd (N + 1)
    dsimp [S] at hidN hbdN ⊢; linarith only [hidN, hbdN, hu0_pos]
  have hsub : Finset.Icc 1 N ⊆ Finset.range (N + 1) := fun t ht =>
    Finset.mem_range.mpr (by rw [Finset.mem_Icc] at ht; omega)
  calc ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ)
      ≤ ∑ t ∈ Finset.Icc 1 N, (2 : ℝ) ^ S t / (3 : ℝ) ^ t := Finset.sum_le_sum fun t _ => hterm_le t
    _ ≤ ∑ t ∈ Finset.range (N + 1), (2 : ℝ) ^ S t / (3 : ℝ) ^ t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ 3 * M := hsum_r

private lemma voe_valley_to_full {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C_V : ℝ}
    (hV : ∀ N : ℕ, ∑ t ∈ (Finset.Icc 1 N).filter (isSyrValleyEntry u hu), (1 : ℝ) / (u t : ℝ) ≤ C_V) :
    ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ 3 * C_V + 2 := by
  intro N
  let V := (Finset.Icc 1 N).filter (isSyrValleyEntry u hu)
  let NV := (Finset.Icc 1 N).filter (fun t => ¬ isSyrValleyEntry u hu t)
  have hsplit : ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) =
      ∑ t ∈ V, (1 : ℝ) / (u t : ℝ) + ∑ t ∈ NV, (1 : ℝ) / (u t : ℝ) := by
    simpa [V, NV, add_comm] using
      (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (isSyrValleyEntry u hu)
        (fun t => (1 : ℝ) / (u t : ℝ))).symm
  have hnonval_step : ∀ t ∈ NV, (1 : ℝ) / (u t : ℝ) ≤ (2 / 3 : ℝ) * ((1 : ℝ) / (u (t - 1) : ℝ)) := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    have ht1 : 1 ≤ t := ht.1.1
    have hnt : ¬ isSyrValleyEntry u hu t := ht.2
    have hexp_eq1 : syrExp u hu (t - 1) = 1 := by
      have hge1 := (syrExp_spec hu (t - 1)).1
      by_contra hne
      apply hnt
      right; omega
    obtain ⟨_, hst⟩ := syrExp_spec hu (t - 1)
    rw [hexp_eq1, pow_one, show t - 1 + 1 = t by omega] at hst
    have hut_pos : (0 : ℝ) < (u t : ℝ) := by exact_mod_cast (hu.1 t).1
    have hup_pos : (0 : ℝ) < (u (t - 1) : ℝ) := by exact_mod_cast (hu.1 (t - 1)).1
    have h23 : 3 * (u (t - 1) : ℝ) ≤ 2 * (u t : ℝ) := by
      exact_mod_cast (by omega : 3 * u (t - 1) ≤ 2 * u t)
    rw [div_le_iff₀ hut_pos]
    have hmul_eq : (2 / 3 : ℝ) * ((1 : ℝ) / (u (t - 1) : ℝ)) * (u t : ℝ) =
        (2 * (u t : ℝ)) / (3 * (u (t - 1) : ℝ)) := by ring
    rw [hmul_eq, le_div_iff₀ (by positivity)]
    linarith only [h23]
  have hNV_le : ∑ t ∈ NV, (1 : ℝ) / (u t : ℝ) ≤
      (2 / 3 : ℝ) * ((1 : ℝ) / (u 0 : ℝ) + ∑ s ∈ Finset.Icc 1 N, (1 : ℝ) / (u s : ℝ)) := by
    have hinj : Set.InjOn (fun t : ℕ => t - 1) (NV : Set ℕ) := fun a ha b hb hab => by
      dsimp only at hab
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
      rcases ha with ⟨⟨ha1, _⟩, _⟩; rcases hb with ⟨⟨hb1, _⟩, _⟩; omega
    have hsub : NV.image (fun t => t - 1) ⊆ insert 0 (Finset.Icc 1 N) := fun s hs => by
      rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at ht
      rw [Finset.mem_insert, Finset.mem_Icc]; omega
    calc ∑ t ∈ NV, (1 : ℝ) / (u t : ℝ)
        ≤ ∑ t ∈ NV, (2 / 3 : ℝ) * ((1 : ℝ) / (u (t - 1) : ℝ)) := Finset.sum_le_sum hnonval_step
      _ = (2 / 3 : ℝ) * ∑ t ∈ NV, (1 : ℝ) / (u (t - 1) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = (2 / 3 : ℝ) * ∑ s ∈ NV.image (fun t => t - 1), (1 : ℝ) / (u s : ℝ) := by
          rw [Finset.sum_image hinj]
      _ ≤ (2 / 3 : ℝ) * ∑ s ∈ insert 0 (Finset.Icc 1 N), (1 : ℝ) / (u s : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_) (by norm_num)
          intro _ _ _; positivity
      _ = (2 / 3 : ℝ) * ((1 : ℝ) / (u 0 : ℝ) + ∑ s ∈ Finset.Icc 1 N, (1 : ℝ) / (u s : ℝ)) := by
          rw [Finset.sum_insert (by simp)]
  have hu0_ge1 : (1 : ℝ) ≤ (u 0 : ℝ) := by exact_mod_cast (hu.1 0).1
  have hu0_le1 : (1 : ℝ) / (u 0 : ℝ) ≤ 1 := div_le_one_of_le₀ hu0_ge1 (by linarith)
  have hVN := hV N
  linarith only [hsplit, hNV_le, hu0_le1, hVN]

private lemma voe_peak_to_archimedean {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C_P : ℝ}
    (hP : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((2 : ℝ) ^ syrExp u hu k - 2) / ((u k : ℝ) + 1) ≤ C_P) :
    ∀ N : ℕ, (2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k) * (u N : ℝ) / (3 : ℝ) ^ N ≤
      ((u 0 : ℝ) + 1) * Real.exp (C_P / 3) := by
  intro N
  have hprod := (syr_nonperiodic_valley_product_identity hu N).2
  have hw_nn : ∀ k : ℕ, 0 ≤ ((2 : ℝ) ^ syrExp u hu k - 2) / ((u k : ℝ) + 1) := fun k => by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ syrExp u hu k := by
      exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (syrExp_spec hu k).1)
    exact div_nonneg (by linarith) (by positivity)
  let T := (Finset.range N).filter (fun k => 2 ≤ syrExp u hu k)
  have hprod_le : ∏ k ∈ T, (1 + ((2 : ℝ) ^ syrExp u hu k - 2) / (3 * ((u k : ℝ) + 1))) ≤
      Real.exp (C_P / 3) := by
    have hexp_pt : ∀ k ∈ T,
        1 + ((2 : ℝ) ^ syrExp u hu k - 2) / (3 * ((u k : ℝ) + 1)) ≤
          Real.exp (((2 : ℝ) ^ syrExp u hu k - 2) / (3 * ((u k : ℝ) + 1))) := fun k _ => by
      linarith [Real.add_one_le_exp (((2 : ℝ) ^ syrExp u hu k - 2) / (3 * ((u k : ℝ) + 1)))]
    have hsum_T : ∑ k ∈ T, ((2 : ℝ) ^ syrExp u hu k - 2) / (3 * ((u k : ℝ) + 1)) ≤ C_P / 3 := by
      calc ∑ k ∈ T, ((2 : ℝ) ^ syrExp u hu k - 2) / (3 * ((u k : ℝ) + 1))
          = (1 / 3 : ℝ) * ∑ k ∈ T, ((2 : ℝ) ^ syrExp u hu k - 2) / ((u k : ℝ) + 1) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by
                field_simp [(by positivity : (u k : ℝ) + 1 ≠ 0)]
        _ ≤ (1 / 3 : ℝ) * ∑ k ∈ Finset.range N, ((2 : ℝ) ^ syrExp u hu k - 2) / ((u k : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hw_nn _)
              (by norm_num)
        _ ≤ (1 / 3 : ℝ) * C_P := mul_le_mul_of_nonneg_left (hP N) (by norm_num)
        _ = C_P / 3 := by ring
    have hfac_nn : ∀ k : ℕ, 0 ≤ 1 + ((2 : ℝ) ^ syrExp u hu k - 2) / (3 * ((u k : ℝ) + 1)) := fun k => by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ syrExp u hu k := by
        exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (syrExp_spec hu k).1)
      exact add_nonneg zero_le_one (div_nonneg (by linarith) (by positivity))
    have hprod_le' : ∀ S : Finset ℕ, S ⊆ T →
        ∏ k ∈ S, (1 + ((2 : ℝ) ^ syrExp u hu k - 2) / (3 * ((u k : ℝ) + 1))) ≤
          ∏ k ∈ S, Real.exp (((2 : ℝ) ^ syrExp u hu k - 2) / (3 * ((u k : ℝ) + 1))) := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp
      | @insert k S hk ih =>
          rw [Finset.prod_insert hk, Finset.prod_insert hk]
          have hkT := hS (Finset.mem_insert_self k S)
          have hS_sub : S ⊆ T := fun z hz => hS (Finset.mem_insert_of_mem hz)
          exact mul_le_mul (hexp_pt k hkT) (ih hS_sub)
            (Finset.prod_nonneg fun z _ => hfac_nn z) (Real.exp_pos _).le
    calc ∏ k ∈ T, (1 + ((2 : ℝ) ^ syrExp u hu k - 2) / (3 * ((u k : ℝ) + 1)))
        ≤ ∏ k ∈ T, Real.exp (((2 : ℝ) ^ syrExp u hu k - 2) / (3 * ((u k : ℝ) + 1))) :=
            hprod_le' T Finset.Subset.rfl
      _ = Real.exp (∑ k ∈ T, ((2 : ℝ) ^ syrExp u hu k - 2) / (3 * ((u k : ℝ) + 1))) :=
            (Real.exp_sum _ _).symm
      _ ≤ Real.exp (C_P / 3) := Real.exp_le_exp.mpr hsum_T
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ N := by positivity
  have huN_le : (u N : ℝ) ≤ (u N : ℝ) + 1 := by linarith
  calc (2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k) * (u N : ℝ) / (3 : ℝ) ^ N
      ≤ (2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k) * ((u N : ℝ) + 1) / (3 : ℝ) ^ N := by
          gcongr
    _ = ((u 0 : ℝ) + 1) * ∏ k ∈ T, (1 + ((2 : ℝ) ^ syrExp u hu k - 2) / (3 * ((u k : ℝ) + 1))) := by
          rw [hprod]; field_simp [h3_pos.ne']; ring
    _ ≤ ((u 0 : ℝ) + 1) * Real.exp (C_P / 3) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)

/-- **Four-Way Archimedean Boundedness Equivalence (`Track 47B`):** -/
theorem syr_archimedean_bounded_four_way_equivalence {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    ((∃ M : ℝ, 0 < M ∧ ∀ N : ℕ,
        (2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k) * (u N : ℝ) / (3 : ℝ) ^ N ≤ M) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C)) ∧
    ((∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) ↔
      (∃ C_V : ℝ, 0 < C_V ∧ ∀ N : ℕ,
        ∑ t ∈ (Finset.Icc 1 N).filter (isSyrValleyEntry u hu), (1 : ℝ) / (u t : ℝ) ≤ C_V)) ∧
    ((∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) ↔
      (∃ C_P : ℝ, 0 < C_P ∧ ∀ N : ℕ,
        ∑ k ∈ Finset.range N, ((2 : ℝ) ^ syrExp u hu k - 2) / ((u k : ℝ) + 1) ≤ C_P)) := by
  have h12 : (∃ M : ℝ, 0 < M ∧ ∀ N : ℕ,
      (2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k) * (u N : ℝ) / (3 : ℝ) ^ N ≤ M) →
      (∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) := by
    rintro ⟨M, hM, hbd⟩; exact ⟨3 * M, by positivity, voe_geom_bound hu hM hbd⟩
  have h23 : (∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) →
      (∃ C_V : ℝ, 0 < C_V ∧ ∀ N : ℕ,
        ∑ t ∈ (Finset.Icc 1 N).filter (isSyrValleyEntry u hu), (1 : ℝ) / (u t : ℝ) ≤ C_V) := by
    rintro ⟨C, hC, hser⟩
    exact ⟨C, hC, fun N => (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => by positivity).trans (hser N)⟩
  have h32 : (∃ C_V : ℝ, 0 < C_V ∧ ∀ N : ℕ,
      ∑ t ∈ (Finset.Icc 1 N).filter (isSyrValleyEntry u hu), (1 : ℝ) / (u t : ℝ) ≤ C_V) →
      (∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) := by
    rintro ⟨C_V, hCV, hV⟩; exact ⟨3 * C_V + 2, by positivity, voe_valley_to_full hu hV⟩
  have h24 : (∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) →
      (∃ C_P : ℝ, 0 < C_P ∧ ∀ N : ℕ,
        ∑ k ∈ Finset.range N, ((2 : ℝ) ^ syrExp u hu k - 2) / ((u k : ℝ) + 1) ≤ C_P) := by
    rintro ⟨C, hC, hser⟩
    obtain ⟨hsum, htsum⟩ := syr_weighted_peak_drop_series_summable hu hC hser
    let w : ℕ → ℝ := fun k => ((2 : ℝ) ^ syrExp u hu k - 2) / ((u k : ℝ) + 1)
    have hw_nn : ∀ k : ℕ, 0 ≤ w k := fun k => by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ syrExp u hu k := by
        exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (syrExp_spec hu k).1)
      exact div_nonneg (by linarith) (by positivity)
    have ht_nn : 0 ≤ ∑' k : ℕ, w k := tsum_nonneg hw_nn
    refine ⟨3 * syrArchimedeanLimit u hu / ((u 0 : ℝ) + 1) + 1, by linarith, fun N => ?_⟩
    exact ((sum_le_hasSum (Finset.range N) (fun k _ => hw_nn k) hsum.hasSum).trans htsum).trans (by linarith)
  have h41 : (∃ C_P : ℝ, 0 < C_P ∧ ∀ N : ℕ,
      ∑ k ∈ Finset.range N, ((2 : ℝ) ^ syrExp u hu k - 2) / ((u k : ℝ) + 1) ≤ C_P) →
      (∃ M : ℝ, 0 < M ∧ ∀ N : ℕ,
        (2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k) * (u N : ℝ) / (3 : ℝ) ^ N ≤ M) := by
    rintro ⟨C_P, _, hP⟩
    exact ⟨((u 0 : ℝ) + 1) * Real.exp (C_P / 3), by positivity, voe_peak_to_archimedean hu hP⟩
  exact ⟨⟨h12, fun h2 => h41 (h24 h2)⟩, ⟨h23, h32⟩, ⟨h24, fun h4 => h12 (h41 h4)⟩⟩

/-! ## 3. Syracuse Valley-Harmonic Dichotomy -/

/-- **Unconditional Valley-Harmonic Dichotomy (`Track 47B`):** -/
theorem syr_valley_harmonic_dichotomy {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    ((∃ C_V : ℝ, 0 < C_V ∧ ∀ N : ℕ,
        ∑ t ∈ (Finset.Icc 1 N).filter (isSyrValleyEntry u hu), (1 : ℝ) / (u t : ℝ) ≤ C_V) ∧
      Tendsto (fun N : ℕ => (3 : ℝ) ^ N / (2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k)) atTop atTop ∧
      Tendsto (fun N : ℕ => (2 : ℝ) ^ (syrExp u hu N) / (u N : ℝ)) atTop (nhds 0)) ∨
    ((∀ M : ℝ, ∃ N : ℕ,
        M ≤ ∑ t ∈ (Finset.Icc 1 N).filter (isSyrValleyEntry u hu), (1 : ℝ) / (u t : ℝ)) ∧
      (∀ M : ℝ, ∃ N : ℕ,
        M ≤ (2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k) * (u N : ℝ) / (3 : ℝ) ^ N)) := by
  by_cases hbd : ∃ C_V : ℝ, 0 < C_V ∧ ∀ N : ℕ,
      ∑ t ∈ (Finset.Icc 1 N).filter (isSyrValleyEntry u hu), (1 : ℝ) / (u t : ℝ) ≤ C_V
  · left
    obtain ⟨C, hC, hser⟩ := (syr_archimedean_bounded_four_way_equivalence hu).2.1.mpr hbd
    exact ⟨hbd, Filter.tendsto_atTop.mpr fun M =>
        Filter.eventually_atTop.mpr (syr_three_pow_div_two_pow_tendsto_top hu hC hser M),
      (syr_relative_excess_and_peak_drop_tendsto_zero hu hC hser).2.2⟩
  · right
    have hV_unb : ∀ M : ℝ, ∃ N : ℕ,
        M ≤ ∑ t ∈ (Finset.Icc 1 N).filter (isSyrValleyEntry u hu), (1 : ℝ) / (u t : ℝ) := fun M => by
      by_contra hnot
      push_neg at hnot
      exact hbd ⟨max M 1, by positivity, fun N => (hnot N).le.trans (le_max_left _ _)⟩
    have hA_unb : ∀ M : ℝ, ∃ N : ℕ,
        M ≤ (2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k) * (u N : ℝ) / (3 : ℝ) ^ N := fun M => by
      by_contra hnot
      push_neg at hnot
      exact hbd ((syr_archimedean_bounded_four_way_equivalence hu).2.1.mp
        ((syr_archimedean_bounded_four_way_equivalence hu).1.mp
          ⟨max M 1, by positivity, fun N => (hnot N).le.trans (le_max_left _ _)⟩))
    exact ⟨hV_unb, hA_unb⟩

/-- Seed-level Syracuse periodic-vs-valley dichotomy along `u k := syrStepNat^[k] x₀`. -/
theorem syr_seed_trajectory_periodic_or_valley_dichotomy {x₀ : ℕ} (hx0 : 1 ≤ x₀) (hx_odd : x₀ % 2 = 1) :
    let u : ℕ → ℕ := fun k => syrStepNat^[k] x₀
    (∃ i j : ℕ, i < j ∧ u i = u j) ∨
    (∃ hu : IsNonperiodicSyracuseOrbit u,
      ((∃ C_V : ℝ, 0 < C_V ∧ ∀ N : ℕ,
          ∑ t ∈ (Finset.Icc 1 N).filter (isSyrValleyEntry u hu), (1 : ℝ) / (u t : ℝ) ≤ C_V) ∧
        Tendsto (fun N : ℕ => (3 : ℝ) ^ N / (2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k)) atTop atTop) ∨
      (∀ M : ℝ, ∃ N : ℕ,
        M ≤ ∑ t ∈ (Finset.Icc 1 N).filter (isSyrValleyEntry u hu), (1 : ℝ) / (u t : ℝ))) := by
  intro u
  by_cases hrep : ∃ i j : ℕ, i < j ∧ u i = u j
  · exact Or.inl hrep
  · right
    have hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1 := fun t => by
      induction t with
      | zero => exact ⟨hx0, hx_odd⟩
      | succ t ih =>
          have hs := fiba_syrStepNat_spec ih.1
          simpa [u, Function.iterate_succ_apply'] using hs.2
    have hinj : Function.Injective u := fun a b hab => by
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact False.elim (hrep ⟨a, b, hlt, hab⟩)
      · rfl
      · exact False.elim (hrep ⟨b, a, hgt, hab.symm⟩)
    have hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + 1 := fun t => by
      have hs := fiba_syrStepNat_spec (hodd t).1
      refine ⟨padicValNat 2 (3 * u t + 1), ?_, ?_⟩
      · have : Fact (Nat.Prime 2) := ⟨by decide⟩
        have hpos : 3 * u t + 1 ≠ 0 := by omega
        have h2d : 2 ∣ 3 * u t + 1 := by have := (hodd t).2; omega
        rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff_le hpos).mp h2d
      · simpa [u, Function.iterate_succ_apply'] using hs.1
    let hu : IsNonperiodicSyracuseOrbit u := ⟨hodd, hinj, hstep⟩
    refine ⟨hu, ?_⟩
    rcases syr_valley_harmonic_dichotomy hu with hconv | hdiv
    · exact Or.inl ⟨hconv.1, hconv.2.1⟩
    · exact Or.inr hdiv.1

/-! ## 4. Tao 2019 + Valley-Side-Root `β = 1` Full Cascade -/

/-- Inverse-linear logarithmic density restricted solely to backward trees rooted at valley-entry
side branches `orbitLiveSideRoot u t` (`isSyrValleyEntry u hu t`). -/
def ValleySideRootLinearLogDensity : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (t : ℕ),
    1 ≤ t → isSyrValleyEntry u hu t →
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (c₀ / (orbitLiveSideRoot u t : ℝ)) * Real.log (X : ℝ) ≤
          logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X

/-- **Tao 2019 + Valley-Side-Root `β = 1` Cascade (`Track 47B`):** -/
theorem tao_2019_plus_valley_side_root_beta_one_forces_full_cascade
    (htao : TaoAlmostAllArbitrarilySmall) (hval : ValleySideRootLinearLogDensity)
    {x₀ : ℕ} (hx0 : 1 ≤ x₀) (hunb : UnboundedOrbit x₀) :
    ∃ (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (C : ℝ), 0 < C ∧
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) ∧
      Tendsto (fun N : ℕ => (3 : ℝ) ^ N / (2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k)) atTop atTop ∧
      Tendsto (fun N : ℕ => (2 : ℝ) ^ (syrExp u hu N) / (u N : ℝ)) atTop (nhds 0) := by
  rcases hval with ⟨c₀, hc0, hfloor⟩
  rcases tao_2019_forces_cofinite_sideBranch_union_log_density_vanishing htao hx0 hunb (1 : ℝ) zero_lt_one with
    ⟨u, hu, F, X₁, hX1⟩
  have hdisj := nonperiodic_orbit_live_sideBranch_disjoint_trees hu
  let C_F : ℝ := ∑ t ∈ F, (1 : ℝ) / ((max (u t) 1 : ℕ) : ℝ)
  have hCV_bd : ∀ N : ℕ,
      ∑ t ∈ (Finset.Icc 1 N).filter (isSyrValleyEntry u hu), (1 : ℝ) / (u t : ℝ) ≤ 22 / c₀ + C_F := by
    intro N
    let V_all := (Finset.Icc 1 N).filter (isSyrValleyEntry u hu)
    let T_in := V_all.filter (· ∉ F)
    let T_F := V_all.filter (· ∈ F)
    have hsplit : ∑ t ∈ V_all, (1 : ℝ) / (u t : ℝ) =
        ∑ t ∈ T_in, (1 : ℝ) / (u t : ℝ) + ∑ t ∈ T_F, (1 : ℝ) / (u t : ℝ) := by
      simpa [T_in, T_F, add_comm] using
        (Finset.sum_filter_add_sum_filter_not V_all (· ∈ F) (fun t => (1 : ℝ) / (u t : ℝ))).symm
    have hTF_le : ∑ t ∈ T_F, (1 : ℝ) / (u t : ℝ) ≤ C_F := by
      have heq : ∑ t ∈ T_F, (1 : ℝ) / (u t : ℝ) = ∑ t ∈ T_F, (1 : ℝ) / ((max (u t) 1 : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun t _ => by rw [max_eq_left (hu.1 t).1]
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => (Finset.mem_filter.mp ht).2)
        (fun _ _ _ => by positivity)
    have hTin_prop : ∀ t ∈ T_in, 1 ≤ t ∧ isSyrValleyEntry u hu t := fun t ht => by
      have hm := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
      exact ⟨(Finset.mem_Icc.mp hm.1).1, hm.2⟩
    let X₀_fn : ℕ → ℕ := fun t =>
      if h : 1 ≤ t ∧ isSyrValleyEntry u hu t then (hfloor u hu t h.1 h.2).choose else 0
    let X := max (max X₁ 3) (T_in.sup X₀_fn)
    have hlog_pos : 0 < Real.log (X : ℝ) :=
      Real.log_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 3) ((le_max_right _ _).trans (le_max_left _ _)))
    have hsum_in : ∑ t ∈ T_in, (c₀ / (orbitLiveSideRoot u t : ℝ)) * Real.log (X : ℝ) ≤ Real.log (X : ℝ) := by
      have h1 : ∑ t ∈ T_in, (c₀ / (orbitLiveSideRoot u t : ℝ)) * Real.log (X : ℝ) ≤
          ∑ t ∈ T_in, logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X := by
        refine Finset.sum_le_sum fun t ht => ?_
        have hp := hTin_prop t ht
        have hspec := (hfloor u hu t hp.1 hp.2).choose_spec
        have hle_X : (hfloor u hu t hp.1 hp.2).choose ≤ X := by
          have hs := Finset.le_sup (f := X₀_fn) ht
          have heq : X₀_fn t = (hfloor u hu t hp.1 hp.2).choose := dif_pos hp
          omega
        exact hspec X hle_X
      have hdisj_T : (T_in : Set ℕ).PairwiseDisjoint
          (fun t => (Finset.Icc 1 X).filter (ReachesSeed (orbitLiveSideRoot u t))) := fun t₁ ht₁ t₂ ht₂ hne => by
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        rw [Finset.mem_filter] at hn1 hn2
        exact hdisj.2.1 t₁ t₂ (hTin_prop t₁ ht₁).1 (hTin_prop t₂ ht₂).1 hne n ⟨hn1.2, hn2.2⟩
      have hbi : ∑ t ∈ T_in, logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X =
          ∑ n ∈ T_in.biUnion (fun t => (Finset.Icc 1 X).filter (ReachesSeed (orbitLiveSideRoot u t))),
            (1 : ℝ) / (n : ℝ) := (Finset.sum_biUnion hdisj_T).symm
      have hsub_u : T_in.biUnion (fun t => (Finset.Icc 1 X).filter (ReachesSeed (orbitLiveSideRoot u t))) ⊆
          (Finset.Icc 1 X).filter (fun n => ∃ t ≥ 1, t ∉ F ∧ ReachesSeed (orbitLiveSideRoot u t) n) := by
        intro n hn
        rcases Finset.mem_biUnion.mp hn with ⟨t, ht, hnt⟩
        rw [Finset.mem_filter] at hnt ⊢
        exact ⟨hnt.1, t, (hTin_prop t ht).1, (Finset.mem_filter.mp ht).2, hnt.2⟩
      have hle_tot : ∑ t ∈ T_in, logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X ≤
          logHarmonicSum (fun n => ∃ t ≥ 1, t ∉ F ∧ ReachesSeed (orbitLiveSideRoot u t) n) X := by
        rw [hbi]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun _ _ _ => by positivity
      exact (h1.trans hle_tot).trans
        (by simpa only [one_mul] using hX1 X ((le_max_left _ _).trans (le_max_left _ _)))
    have hsum_roots : ∑ t ∈ T_in, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ) ≤ 1 / c₀ := by
      have hmul : c₀ * Real.log (X : ℝ) * ∑ t ∈ T_in, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ) ≤ 1 * Real.log (X : ℝ) := by
        rw [Finset.mul_sum]
        calc ∑ t ∈ T_in, c₀ * Real.log (X : ℝ) * ((1 : ℝ) / (orbitLiveSideRoot u t : ℝ))
            = ∑ t ∈ T_in, (c₀ / (orbitLiveSideRoot u t : ℝ)) * Real.log (X : ℝ) :=
                Finset.sum_congr rfl fun t _ => by ring
          _ ≤ Real.log (X : ℝ) := hsum_in
          _ = 1 * Real.log (X : ℝ) := (one_mul _).symm
      have h1 : c₀ * ∑ t ∈ T_in, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ) ≤ 1 :=
        le_of_mul_le_mul_right (by linarith only [hmul, show c₀ * Real.log (X : ℝ) * ∑ t ∈ T_in, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ) = (c₀ * ∑ t ∈ T_in, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ)) * Real.log (X : ℝ) by ring]) hlog_pos
      exact (le_div_iff₀ hc0).mpr (by linarith only [h1])
    have hTin_le : ∑ t ∈ T_in, (1 : ℝ) / (u t : ℝ) ≤ 22 / c₀ := by
      calc ∑ t ∈ T_in, (1 : ℝ) / (u t : ℝ)
          ≤ ∑ t ∈ T_in, 22 * ((1 : ℝ) / (orbitLiveSideRoot u t : ℝ)) := by
              refine Finset.sum_le_sum fun t ht => ?_
              rcases hdisj.1 t (hTin_prop t ht).1 with ⟨_, _, hw1, _, _, _, hw22⟩
              have hw_pos : (0 : ℝ) < (orbitLiveSideRoot u t : ℝ) := by exact_mod_cast hw1
              have hu_pos : (0 : ℝ) < (u t : ℝ) := by exact_mod_cast (hu.1 t).1
              have h22r : (orbitLiveSideRoot u t : ℝ) ≤ 22 * (u t : ℝ) := by exact_mod_cast hw22.le
              rw [div_le_iff₀ hu_pos]
              have hmul_eq : 22 * ((1 : ℝ) / (orbitLiveSideRoot u t : ℝ)) * (u t : ℝ) =
                  (22 * (u t : ℝ)) / (orbitLiveSideRoot u t : ℝ) := by ring
              rw [hmul_eq, le_div_iff₀ hw_pos]; linarith only [h22r]
        _ = 22 * ∑ t ∈ T_in, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 22 * (1 / c₀) := mul_le_mul_of_nonneg_left hsum_roots (by norm_num)
        _ = 22 / c₀ := by ring
    linarith only [hsplit, hTin_le, hTF_le]
  obtain ⟨C, hC, hser⟩ := (syr_archimedean_bounded_four_way_equivalence hu).2.1.mpr
    ⟨22 / c₀ + C_F + 1, by positivity, fun N => (hCV_bd N).trans (by linarith)⟩
  exact ⟨u, hu, C, hC, hser,
    Filter.tendsto_atTop.mpr fun M =>
      Filter.eventually_atTop.mpr (syr_three_pow_div_two_pow_tendsto_top hu hC hser M),
    (syr_relative_excess_and_peak_drop_tendsto_zero hu hC hser).2.2⟩

end CollatzAnalytic.ValleyOnlyHarmonicEquivalenceAndInfiniteProductCore

-- APAF Bioinformatics | ValleyOnlyHarmonicEquivalenceAndInfiniteProductCore.lean | Approved | 2026-12-13
