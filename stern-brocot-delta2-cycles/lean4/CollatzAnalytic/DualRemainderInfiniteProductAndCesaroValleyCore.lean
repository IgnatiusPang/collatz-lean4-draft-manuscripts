/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ValleyOnlyHarmonicEquivalenceAndInfiniteProductCore

/-!
# Dual `3x - 1` Remainder Product Envelope, Tail Persistence, & Cesàro Valley Cascade (`Track 48B`)

Advances Track 47B across four unconditional results on harmonic-convergent non-periodic Syracuse
orbits (`∑_{t=1}^N 1 / u_t ≤ C`):

1. **`nonperiodic_syracuse_ge_three` & `nonperiodic_syracuse_next_le_five_thirds`:**
   Every iterate along a non-periodic odd Syracuse orbit satisfies `3 ≤ u t` and
   `3 * u (t + 1) ≤ 5 * u t`, giving unconditional summability and tail convergence
   `syrHarmonicTail u N := ∑' k, 1 / u (N + k) → 0`.
2. **`syr_dual_remainder_infinite_product_envelope`:**
   Proves the exact dual identity `2^(S_N) * (u_N + R_N) = 3^N * α(u)`, the real `3x - 1`
   remainder lock (`1 < R_N`, `2^(a_N) * R_(N + 1) = 3 * R_N - 1`), the multiplicative tail
   envelope `1 + R_N / u_N ≤ exp (syrHarmonicTail u N / 3)`, and the squeeze limits
   `R_N / u_N → 0` and `u_N → +∞`.
3. **`syr_harmonic_tail_anti_superexponential_persistence`:**
   From `3 * u (t + 1) ≤ 5 * u t`, proves that harmonic tails cannot decay super-exponentially:
   `(3 / 5)^m * syrHarmonicTail u N ≤ syrHarmonicTail u (N + m)` for all `N m : ℕ` (and in
   particular `3^(-m) * syrHarmonicTail u N ≤ syrHarmonicTail u (N + m)`).
4. **`CesaroValleySideRootLinearLogDensity` & Tao (2019) Cascade:**
   Weakens pointwise `ValleySideRootLinearLogDensity` to the averaged Cesàro window floor
   `CesaroValleySideRootLinearLogDensity`, proving `ValleySideRootLinearLogDensity → Cesaro`
   and unlocking the full dual remainder + tail persistence cascade from Tao (2019).
-/

namespace CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore

open scoped BigOperators Classical
open Real Filter
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.KirchhoffCriticalBetaOneAndValleyRemainderCore
open CollatzAnalytic.ValleyOnlyHarmonicEquivalenceAndInfiniteProductCore

/-! ## 1. Non-Periodic Syracuse Tail Summability & `3 u_{t+1} ≤ 5 u_t` Step Bound -/

/-- Tail harmonic series `τ_N = ∑_{k=0}^∞ 1 / u_{N+k}` along a Syracuse orbit `u`. -/
noncomputable def syrHarmonicTail (u : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑' k : ℕ, (1 : ℝ) / (u (N + k) : ℝ)

/-- Every iterate on a non-periodic odd Syracuse orbit is at least `3` (since `u t = 1` forces
`u (t + 1) = 1`, violating injectivity). -/
lemma nonperiodic_syracuse_ge_three {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (t : ℕ) :
    3 ≤ u t := by
  have h1 := (hu.1 t).1
  have hodd := (hu.1 t).2
  by_contra hlt
  have hu1 : u t = 1 := by omega
  obtain ⟨_, hstep⟩ := syrExp_spec hu t
  rw [hu1] at hstep
  have h4 : 2 ^ syrExp u hu t * u (t + 1) = 4 := by linarith only [hstep]
  have hdiv : u (t + 1) ∣ 4 := ⟨2 ^ syrExp u hu t, by linarith only [h4]⟩
  have hu1_next := (hu.1 (t + 1)).1
  have hodd_next := (hu.1 (t + 1)).2
  have hnext_eq : u (t + 1) = 1 := by
    have hle4 : u (t + 1) ≤ 4 := Nat.le_of_dvd (by decide) hdiv
    have hcases : u (t + 1) = 1 ∨ u (t + 1) = 3 := by omega
    rcases hcases with h1' | h3'
    · exact h1'
    · exfalso; rw [h3'] at hdiv; norm_num at hdiv
  have heq_t : t + 1 = t := hu.2.1 (hnext_eq.trans hu1.symm)
  omega

/-- Growth cap between consecutive odd Syracuse iterates: `3 * u (t + 1) ≤ 5 * u t`. -/
lemma nonperiodic_syracuse_next_le_five_thirds {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (t : ℕ) :
    3 * u (t + 1) ≤ 5 * u t := by
  have hu3 := nonperiodic_syracuse_ge_three hu t
  obtain ⟨ha1, hstep⟩ := syrExp_spec hu t
  have h2_le : 2 ≤ 2 ^ syrExp u hu t := by
    exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
  have hmul : 2 * u (t + 1) ≤ 2 ^ syrExp u hu t * u (t + 1) :=
    Nat.mul_le_mul_right _ h2_le
  omega

/-- Unconditional summability of `1 / u t` and shifted tails `1 / u (N + k)` from bounded
partial harmonic sums `∑_{t=1}^N 1 / u t ≤ C`. -/
lemma syr_inv_summable {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (_hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    Summable (fun t : ℕ => (1 : ℝ) / (u t : ℝ)) ∧
    ∀ N : ℕ, Summable (fun k : ℕ => (1 : ℝ) / (u (N + k) : ℝ)) := by
  have hnn : ∀ t : ℕ, 0 ≤ (1 : ℝ) / (u t : ℝ) := fun _ => by positivity
  have hbd : ∀ N : ℕ, ∑ t ∈ Finset.range N, (1 : ℝ) / (u t : ℝ) ≤ 1 + C := fun N => by
    cases N with
    | zero => simp; positivity
    | succ N' =>
        have hsplit : Finset.range (N' + 1) = insert 0 (Finset.Icc 1 N') := by
          ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have h0_le : (1 : ℝ) / (u 0 : ℝ) ≤ 1 := by
          have hu1 : (1 : ℝ) ≤ (u 0 : ℝ) := by exact_mod_cast (hu.1 0).1
          exact (div_le_one (by positivity)).mpr hu1
        linarith only [h0_le, hser N']
  have hs : Summable (fun t : ℕ => (1 : ℝ) / (u t : ℝ)) :=
    summable_of_sum_range_le hnn hbd
  refine ⟨hs, fun N => hs.comp_injective (fun _ _ h => by omega)⟩

/-- Basic positivity, head separation, and `τ_N → 0` for `syrHarmonicTail u`. -/
lemma syrHarmonicTail_pos_and_tendsto_zero {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {C : ℝ} (hC : 0 < C) (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    (∀ N : ℕ, (1 : ℝ) / (u N : ℝ) ≤ syrHarmonicTail u N ∧
      0 < syrHarmonicTail u N ∧
      syrHarmonicTail u N = (1 : ℝ) / (u N : ℝ) + syrHarmonicTail u (N + 1)) ∧
    Tendsto (syrHarmonicTail u) atTop (nhds 0) := by
  obtain ⟨hsum, hsum_shift⟩ := syr_inv_summable hu hC hser
  have htail_prop : ∀ N : ℕ, (1 : ℝ) / (u N : ℝ) ≤ syrHarmonicTail u N ∧
      0 < syrHarmonicTail u N ∧
      syrHarmonicTail u N = (1 : ℝ) / (u N : ℝ) + syrHarmonicTail u (N + 1) := fun N => by
    have hsplit : syrHarmonicTail u N = (1 : ℝ) / (u N : ℝ) + syrHarmonicTail u (N + 1) := by
      unfold syrHarmonicTail
      have hts := (hsum_shift N).tsum_eq_zero_add
      have hcon : (fun k => (1 : ℝ) / (u (N + (k + 1)) : ℝ)) =
          fun k => (1 : ℝ) / (u (N + 1 + k) : ℝ) := funext fun k => by rw [Nat.add_assoc, Nat.add_comm k 1, ← Nat.add_assoc]
      rw [hcon] at hts
      simpa only [Nat.add_zero] using hts
    have ht_nn : 0 ≤ syrHarmonicTail u (N + 1) :=
      tsum_nonneg fun _ => by positivity
    have hu_pos : (0 : ℝ) < (1 : ℝ) / (u N : ℝ) := by
      have : 0 < u N := (hu.1 N).1
      positivity
    refine ⟨by linarith only [hsplit, ht_nn], by linarith only [hsplit, ht_nn, hu_pos], hsplit⟩
  have htend : Tendsto (syrHarmonicTail u) atTop (nhds 0) := by
    have hsplit_tot : ∀ N : ℕ, ∑ t ∈ Finset.range N, (1 : ℝ) / (u t : ℝ) + syrHarmonicTail u N =
        ∑' t : ℕ, (1 : ℝ) / (u t : ℝ) := by
      intro N; induction N with
      | zero => simp [syrHarmonicTail]
      | succ N ih =>
          rw [Finset.sum_range_succ]
          have hs := (htail_prop N).2.2
          linarith only [ih, hs]
    have h_eq : syrHarmonicTail u = fun N =>
        (∑' t : ℕ, (1 : ℝ) / (u t : ℝ)) - ∑ t ∈ Finset.range N, (1 : ℝ) / (u t : ℝ) := by
      ext N; linarith only [hsplit_tot N]
    rw [h_eq]
    have hsum_tend : Tendsto (fun N => ∑ t ∈ Finset.range N, (1 : ℝ) / (u t : ℝ)) atTop
        (nhds (∑' t : ℕ, (1 : ℝ) / (u t : ℝ))) := hsum.hasSum.tendsto_sum_nat
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' t : ℕ, (1 : ℝ) / (u t : ℝ))).sub hsum_tend
  exact ⟨htail_prop, htend⟩

/-! ## 2. Exact Dual Infinite-Product Envelope & Tail Persistence -/

private noncomputable def drpc_scaledA (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (M : ℕ) : ℝ :=
  (2 : ℝ) ^ (∑ i ∈ Finset.range M, syrExp u hu i) * (u M : ℝ) / (3 : ℝ) ^ M

private lemma drpc_scaledA_add_eq {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ) :
    ∀ K : ℕ, drpc_scaledA u hu (N + K) =
      drpc_scaledA u hu N * ∏ k ∈ Finset.range K, (1 + 1 / (3 * (u (N + k) : ℝ)))
  | 0 => by simp
  | K + 1 => by
      have ih := drpc_scaledA_add_eq hu N K
      let M := N + K
      obtain ⟨_, hstep_nat⟩ := syrExp_spec hu M
      have hstep : (2 : ℝ) ^ syrExp u hu M * (u (M + 1) : ℝ) = 3 * (u M : ℝ) + 1 := by
        exact_mod_cast hstep_nat
      have huM_pos : (0 : ℝ) < (u M : ℝ) := by exact_mod_cast (hu.1 M).1
      have hstep_A : drpc_scaledA u hu (M + 1) =
          drpc_scaledA u hu M * (1 + 1 / (3 * (u M : ℝ))) := by
        dsimp [drpc_scaledA]
        rw [Finset.sum_range_succ, pow_add, pow_succ (3 : ℝ) M]
        have h2_ne : (2 : ℝ) ^ (∑ i ∈ Finset.range M, syrExp u hu i) ≠ 0 := by positivity
        have h3_ne : (3 : ℝ) ^ M ≠ 0 := by positivity
        calc (2 : ℝ) ^ (∑ i ∈ Finset.range M, syrExp u hu i) * (2 : ℝ) ^ syrExp u hu M *
                (u (M + 1) : ℝ) / ((3 : ℝ) ^ M * 3)
            = ((2 : ℝ) ^ (∑ i ∈ Finset.range M, syrExp u hu i) / ((3 : ℝ) ^ M * 3)) *
                (3 * (u M : ℝ) + 1) := by rw [← hstep]; ring
          _ = ((2 : ℝ) ^ (∑ i ∈ Finset.range M, syrExp u hu i) * (u M : ℝ) / (3 : ℝ) ^ M) *
                (1 + 1 / (3 * (u M : ℝ))) := by
              field_simp [h3_ne, huM_pos.ne']
      rw [show N + (K + 1) = M + 1 by dsimp [M]; omega, hstep_A, ih, Finset.prod_range_succ]
      dsimp [M]; ring

/-- **Dual `3x - 1` Remainder Product Envelope (`Track 48B`):**
On any harmonic-convergent non-periodic Syracuse orbit (`∑_{t=1}^N 1/u_t ≤ C`):
1. Exact dual scaled identity `2^(S_N) (u_N + R_N) = 3^N α(u)`.
2. Dual real `3x - 1` recurrence `2^(a_N) R_{N+1} = 3 R_N - 1`, `1 < R_N`, `2^(a_N) < 3 R_N - 1`.
3. Multiplicative infinite-product tail envelope
   `1 + R_N / u_N ≤ exp (syrHarmonicTail u N / 3)`.
4. Squeeze limits `R_N / u_N → 0` and `u_N → +∞`. -/
theorem syr_dual_remainder_infinite_product_envelope
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    let S : ℕ → ℕ := fun N => ∑ i ∈ Finset.range N, syrExp u hu i
    let α := syrArchimedeanLimit u hu
    let R := syrArchimedeanRemainder u hu
    (∀ N : ℕ, (2 : ℝ) ^ S N * ((u N : ℝ) + R N) = (3 : ℝ) ^ N * α) ∧
    (∀ N : ℕ, 1 < R N ∧ (2 : ℝ) ^ syrExp u hu N < 3 * R N - 1 ∧
      (2 : ℝ) ^ syrExp u hu N * R (N + 1) = 3 * R N - 1) ∧
    (∀ N : ℕ, 1 + R N / (u N : ℝ) ≤ Real.exp (syrHarmonicTail u N / 3)) ∧
    Tendsto (fun N : ℕ => R N / (u N : ℝ)) atTop (nhds 0) ∧
    Tendsto (fun N : ℕ => (u N : ℝ)) atTop atTop := by
  intro S α R
  have hlim := harmonic_convergence_forces_archimedean_limit_and_real_3x_minus_1_remainder hu hC hser
  have hboot := harmonic_convergent_remainder_bootstrap_and_peak_series hu hC hser
  have hdual_eq : ∀ N : ℕ, (2 : ℝ) ^ S N * ((u N : ℝ) + R N) = (3 : ℝ) ^ N * α := fun N => by
    dsimp [R, α, S, syrArchimedeanRemainder]
    field_simp [(by positivity : (2 : ℝ) ^ (∑ i ∈ Finset.range N, syrExp u hu i) ≠ 0)]
    ring
  have hlock : ∀ N : ℕ, 1 < R N ∧ (2 : ℝ) ^ syrExp u hu N < 3 * R N - 1 ∧
      (2 : ℝ) ^ syrExp u hu N * R (N + 1) = 3 * R N - 1 := fun N =>
    ⟨hboot.2.1 N, hboot.2.2.1 N, hlim.2.2.2.2.1 N⟩
  let f : ℕ → ℝ := fun t => (2 : ℝ) ^ S t / (3 : ℝ) ^ t
  have hf_nn : ∀ t : ℕ, 0 ≤ f t := fun t => by dsimp [f]; positivity
  have hsum_f_bd : ∀ M : ℕ, ∑ t ∈ Finset.range M, f t ≤ 3 * α := fun M => by
    have haff := syracuse_affine_sum_identity hu M
    have hB_lt := (hboot.2.2.2.2.1 M).2
    have hA_lt : drpc_scaledA u hu M < α := by
      have huM_lt : (u M : ℝ) < (u M : ℝ) + 1 := by linarith
      have hmul : (2 : ℝ) ^ S M * (u M : ℝ) / (3 : ℝ) ^ M <
          (2 : ℝ) ^ S M * ((u M : ℝ) + 1) / (3 : ℝ) ^ M :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left huM_lt (by positivity)) (by positivity)
      exact hmul.trans hB_lt
    have hu0_nn : (0 : ℝ) ≤ (u 0 : ℝ) := Nat.cast_nonneg _
    have h_eq : drpc_scaledA u hu M = (u 0 : ℝ) + (1 / 3 : ℝ) * ∑ t ∈ Finset.range M, f t := haff
    linarith only [hA_lt, h_eq, hu0_nn]
  have hf_sum : Summable f := summable_of_sum_range_le hf_nn hsum_f_bd
  have hA_tend : Tendsto (drpc_scaledA u hu) atTop (nhds α) := by
    have h_eq : drpc_scaledA u hu = fun M => (u 0 : ℝ) + (1 / 3 : ℝ) * ∑ t ∈ Finset.range M, f t := by
      ext M; exact syracuse_affine_sum_identity hu M
    rw [h_eq]
    have ht_sum : Tendsto (fun M => ∑ t ∈ Finset.range M, f t) atTop (nhds (∑' t : ℕ, f t)) :=
      hf_sum.hasSum.tendsto_sum_nat
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul ht_sum)
  have htail := syrHarmonicTail_pos_and_tendsto_zero hu hC hser
  have hsum_inv := (syr_inv_summable hu hC hser).2
  have henv : ∀ N : ℕ, 1 + R N / (u N : ℝ) ≤ Real.exp (syrHarmonicTail u N / 3) := fun N => by
    have hA_pos : 0 < drpc_scaledA u hu N := by
      have := (hu.1 N).1; dsimp [drpc_scaledA]; positivity
    have hK_bd : ∀ K : ℕ, drpc_scaledA u hu (N + K) ≤
        drpc_scaledA u hu N * Real.exp (syrHarmonicTail u N / 3) := fun K => by
      rw [drpc_scaledA_add_eq hu N K]
      refine mul_le_mul_of_nonneg_left ?_ hA_pos.le
      have hprod_le : ∏ k ∈ Finset.range K, (1 + 1 / (3 * (u (N + k) : ℝ))) ≤
          ∏ k ∈ Finset.range K, Real.exp ((1 / 3 : ℝ) * ((1 : ℝ) / (u (N + k) : ℝ))) := by
        induction K with
        | zero => simp
        | succ k ihk =>
            rw [Finset.prod_range_succ, Finset.prod_range_succ]
            have heq : 1 + (1 / 3 : ℝ) * ((1 : ℝ) / (u (N + k) : ℝ)) = 1 + 1 / (3 * (u (N + k) : ℝ)) := by ring
            have hle_k : 1 + 1 / (3 * (u (N + k) : ℝ)) ≤ Real.exp ((1 / 3 : ℝ) * ((1 : ℝ) / (u (N + k) : ℝ))) := by
              rw [← heq]; linarith only [Real.add_one_le_exp ((1 / 3 : ℝ) * ((1 : ℝ) / (u (N + k) : ℝ)))]
            exact mul_le_mul ihk hle_k (by positivity) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      rw [← Real.exp_sum, ← Finset.mul_sum] at hprod_le
      have hpart_le : (1 / 3 : ℝ) * ∑ k ∈ Finset.range K, (1 : ℝ) / (u (N + k) : ℝ) ≤
          syrHarmonicTail u N / 3 := by
        have hts := (hsum_inv N).sum_le_tsum (Finset.range K) (fun _ _ => by positivity)
        change ∑ k ∈ Finset.range K, (1 : ℝ) / (u (N + k) : ℝ) ≤ syrHarmonicTail u N at hts
        linarith only [hts]
      exact hprod_le.trans (Real.exp_le_exp.mpr hpart_le)
    have htend_N : Tendsto (fun K : ℕ => drpc_scaledA u hu (N + K)) atTop (nhds α) :=
      hA_tend.comp ((tendsto_add_atTop_nat N).congr (fun k => Nat.add_comm k N))
    have hα_bd : α ≤ drpc_scaledA u hu N * Real.exp (syrHarmonicTail u N / 3) :=
      le_of_tendsto htend_N (Eventually.of_forall hK_bd)
    have hdiv : α / drpc_scaledA u hu N ≤ Real.exp (syrHarmonicTail u N / 3) :=
      (div_le_iff₀ hA_pos).mpr (by linarith only [hα_bd])
    have huN_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hu.1 N).1
    have hratio : α / drpc_scaledA u hu N = 1 + R N / (u N : ℝ) := by
      have heq := hdual_eq N
      dsimp [drpc_scaledA]
      field_simp [huN_pos.ne', (by positivity : (2 : ℝ) ^ S N ≠ 0), (by positivity : (3 : ℝ) ^ N ≠ 0)]
      change (2 : ℝ) ^ S N * ((u N : ℝ) + R N) = (3 : ℝ) ^ N * α at heq
      linarith only [heq]
    linarith only [hdiv, hratio]
  have hratio_tend : Tendsto (fun N : ℕ => R N / (u N : ℝ)) atTop (nhds 0) := by
    have hlo : ∀ N : ℕ, (0 : ℝ) ≤ R N / (u N : ℝ) := fun N =>
      div_nonneg (by linarith only [(hlock N).1]) (Nat.cast_nonneg _)
    have hhi : ∀ N : ℕ, R N / (u N : ℝ) ≤ Real.exp (syrHarmonicTail u N / 3) - 1 := fun N => by
      linarith only [henv N]
    have hexp_tend : Tendsto (fun N : ℕ => Real.exp (syrHarmonicTail u N / 3) - 1) atTop (nhds 0) := by
      have hdiv3 : Tendsto (fun N : ℕ => syrHarmonicTail u N / 3) atTop (nhds (0 / 3)) :=
        htail.2.div_const 3
      rw [zero_div] at hdiv3
      have hsub : Tendsto (fun N : ℕ => Real.exp (syrHarmonicTail u N / 3) - 1) atTop (nhds (Real.exp 0 - 1)) :=
        ((Real.continuous_exp.tendsto 0).comp hdiv3).sub_const 1
      simpa only [Real.exp_zero, sub_self] using hsub
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_tend hlo hhi
  have hu_tend : Tendsto (fun N : ℕ => (u N : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    rw [Filter.eventually_atTop]
    let B : ℝ := max M 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hinv_pos : 0 < 1 / B := by positivity
    rcases (Metric.tendsto_atTop.mp htail.2) (1 / B) hinv_pos with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN => ?_⟩
    have hlt_tail : syrHarmonicTail u N < 1 / B := by
      have hd := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_pos (htail.1 N).2.1] at hd
      exact hd
    have hlt_inv : (1 : ℝ) / (u N : ℝ) < 1 / B := (htail.1 N).1.trans_lt hlt_tail
    have hu_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hu.1 N).1
    have hB_lt : B < (u N : ℝ) := by
      rw [div_lt_div_iff₀ hu_pos hB_pos, one_mul, one_mul] at hlt_inv
      exact hlt_inv
    exact (le_max_left M 1).trans hB_lt.le
  exact ⟨hdual_eq, hlock, henv, hratio_tend, hu_tend⟩

/-- **Anti-Super-Exponential Tail Persistence (`Track 48B`):**
Along every harmonic-convergent non-periodic Syracuse orbit, the harmonic tail satisfies
`(3 / 5)^m * syrHarmonicTail u N ≤ syrHarmonicTail u (N + m)` and
`(1 / 3)^m * syrHarmonicTail u N ≤ syrHarmonicTail u (N + m)` for all `N m : ℕ`. -/
theorem syr_harmonic_tail_anti_superexponential_persistence
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    ∀ N m : ℕ,
      (3 / 5 : ℝ) ^ m * syrHarmonicTail u N ≤ syrHarmonicTail u (N + m) ∧
      (1 / 3 : ℝ) ^ m * syrHarmonicTail u N ≤ syrHarmonicTail u (N + m) := by
  have hsum_shift := (syr_inv_summable hu hC hser).2
  have htail_nn : ∀ N : ℕ, 0 ≤ syrHarmonicTail u N := fun N => tsum_nonneg fun _ => by positivity
  have hone : ∀ N : ℕ, (3 / 5 : ℝ) * syrHarmonicTail u N ≤ syrHarmonicTail u (N + 1) := fun N => by
    have hpt : ∀ k : ℕ, (3 / 5 : ℝ) * ((1 : ℝ) / (u (N + k) : ℝ)) ≤ (1 : ℝ) / (u (N + 1 + k) : ℝ) := fun k => by
      have hu0_pos : (0 : ℝ) < (u (N + k) : ℝ) := by exact_mod_cast (hu.1 (N + k)).1
      have hu1_pos : (0 : ℝ) < (u (N + 1 + k) : ℝ) := by exact_mod_cast (hu.1 (N + 1 + k)).1
      have hle_nat : 3 * u (N + 1 + k) ≤ 5 * u (N + k) := by
        simpa [Nat.add_assoc, Nat.add_comm k 1] using nonperiodic_syracuse_next_le_five_thirds hu (N + k)
      have hle_real : 3 * (u (N + 1 + k) : ℝ) ≤ 5 * (u (N + k) : ℝ) := by exact_mod_cast hle_nat
      rw [show (3 / 5 : ℝ) * ((1 : ℝ) / (u (N + k) : ℝ)) = 3 / (5 * (u (N + k) : ℝ)) by ring,
        div_le_div_iff₀ (by positivity) hu1_pos, one_mul]
      exact hle_real
    have hsmul : Summable (fun k : ℕ => (3 / 5 : ℝ) * ((1 : ℝ) / (u (N + k) : ℝ))) :=
      (hsum_shift N).mul_left (3 / 5 : ℝ)
    have hts := hsmul.tsum_le_tsum hpt (hsum_shift (N + 1))
    rw [tsum_mul_left] at hts
    exact hts
  intro N m
  have hm35 : (3 / 5 : ℝ) ^ m * syrHarmonicTail u N ≤ syrHarmonicTail u (N + m) := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ', mul_assoc, ← Nat.add_assoc]
        exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (hone (N + m))
  have h13_le : (1 / 3 : ℝ) ^ m ≤ (3 / 5 : ℝ) ^ m := by
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
  exact ⟨hm35, (mul_le_mul_of_nonneg_right h13_le (htail_nn N)).trans hm35⟩

/-! ## 3. Weakened Cesàro-Window Valley Side-Root Density & Tao (2019) Cascade -/

/-- Averaged Cesàro-window linear inverse logarithmic-density floor on valley side-root trees:
at scale `X ≥ X₀`, only the *sum* over non-exceptional valley side-branch roots `T ⊆ V ∩ [1, N] \ F`
is required to stay at least `c₀ * (∑_{t ∈ T} 1 / w_t) * log X` (strictly weaker than
requiring a uniform `X₀` or tree-by-tree floor on every single `w_t`). -/
def CesaroValleySideRootLinearLogDensity : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u)
    (F : Finset ℕ) (N : ℕ),
    let T := ((Finset.Icc 1 N).filter (isSyrValleyEntry u hu)).filter (· ∉ F)
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c₀ * (∑ t ∈ T, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ)) * Real.log (X : ℝ) ≤
        ∑ t ∈ T, logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X

/-- Pointwise `ValleySideRootLinearLogDensity` automatically implies the averaged Cesàro form
`CesaroValleySideRootLinearLogDensity`. -/
theorem valley_side_root_implies_cesaro_valley_side_root :
    ValleySideRootLinearLogDensity → CesaroValleySideRootLinearLogDensity := by
  rintro ⟨c₀, hc0, hfloor⟩
  refine ⟨c₀, hc0, fun u hu F N => ?_⟩
  intro T
  have hpt : ∀ t ∈ T, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (c₀ / (orbitLiveSideRoot u t : ℝ)) * Real.log (X : ℝ) ≤
        logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X := fun t ht => by
    have hmem := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
    exact hfloor u hu t (Finset.mem_Icc.mp hmem.1).1 hmem.2
  choose X_fn hX_fn using fun t : {x // x ∈ T} => hpt t.1 t.2
  let X₀ : ℕ := T.attach.sup X_fn
  refine ⟨X₀, fun X hX => ?_⟩
  calc c₀ * (∑ t ∈ T, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ)) * Real.log (X : ℝ)
      = ∑ t ∈ T, (c₀ / (orbitLiveSideRoot u t : ℝ)) * Real.log (X : ℝ) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => by ring
    _ ≤ ∑ t ∈ T, logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hle : X_fn ⟨t, ht⟩ ≤ X := (Finset.le_sup (Finset.mem_attach _ ⟨t, ht⟩)).trans hX
          exact hX_fn ⟨t, ht⟩ X hle

/-- **Tao (2019) + Weakened Cesàro Valley Side-Root Cascade (`Track 48B`):**
Every `UnboundedOrbit x₀` (`1 ≤ x₀`) under `TaoAlmostAllArbitrarilySmall` and
`CesaroValleySideRootLinearLogDensity` produces a harmonic-convergent non-periodic Syracuse orbit `u`
carrying the full dual remainder infinite-product envelope and `(3 / 5)^m` tail persistence. -/
theorem tao_2019_plus_cesaro_valley_side_root_forces_dual_remainder_cascade
    (htao : TaoAlmostAllArbitrarilySmall) (hces : CesaroValleySideRootLinearLogDensity)
    {x₀ : ℕ} (hx0 : 1 ≤ x₀) (hunb : UnboundedOrbit x₀) :
    ∃ (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (C : ℝ), 0 < C ∧
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) ∧
      (∀ N : ℕ, (2 : ℝ) ^ (∑ i ∈ Finset.range N, syrExp u hu i) *
          ((u N : ℝ) + syrArchimedeanRemainder u hu N) =
        (3 : ℝ) ^ N * syrArchimedeanLimit u hu) ∧
      (∀ N : ℕ, 1 < syrArchimedeanRemainder u hu N) ∧
      (∀ N : ℕ, 1 + syrArchimedeanRemainder u hu N / (u N : ℝ) ≤
        Real.exp (syrHarmonicTail u N / 3)) ∧
      Tendsto (fun N : ℕ => syrArchimedeanRemainder u hu N / (u N : ℝ)) atTop (nhds 0) ∧
      (∀ N m : ℕ, (3 / 5 : ℝ) ^ m * syrHarmonicTail u N ≤ syrHarmonicTail u (N + m)) := by
  rcases hces with ⟨c₀, hc0, hsum_floor⟩
  rcases tao_2019_forces_cofinite_sideBranch_union_log_density_vanishing htao hx0 hunb (1 : ℝ) zero_lt_one with
    ⟨u, hu, F, X₁, hX1⟩
  have hdisj := nonperiodic_orbit_live_sideBranch_disjoint_trees hu
  let C_F : ℝ := ∑ t ∈ F, (1 : ℝ) / ((max (u t) 1 : ℕ) : ℝ)
  have hCF_nn : 0 ≤ C_F := Finset.sum_nonneg fun _ _ => by positivity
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
    obtain ⟨X₀, hX0⟩ := hsum_floor u hu F N
    let X : ℕ := max (max X₁ X₀) 3
    have hlog_pos : 0 < Real.log (X : ℝ) :=
      Real.log_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 3) (le_max_right _ _))
    have hTin_prop : ∀ t ∈ T_in, 1 ≤ t := fun t ht =>
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1
    have hdisj_T : (T_in : Set ℕ).PairwiseDisjoint
        (fun t => (Finset.Icc 1 X).filter (ReachesSeed (orbitLiveSideRoot u t))) := fun t₁ ht₁ t₂ ht₂ hne => by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro n hn1 hn2
      rw [Finset.mem_filter] at hn1 hn2
      exact hdisj.2.1 t₁ t₂ (hTin_prop t₁ ht₁) (hTin_prop t₂ ht₂) hne n ⟨hn1.2, hn2.2⟩
    have hbi : ∑ t ∈ T_in, logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X =
        ∑ n ∈ T_in.biUnion (fun t => (Finset.Icc 1 X).filter (ReachesSeed (orbitLiveSideRoot u t))),
          (1 : ℝ) / (n : ℝ) := (Finset.sum_biUnion hdisj_T).symm
    have hsub_u : T_in.biUnion (fun t => (Finset.Icc 1 X).filter (ReachesSeed (orbitLiveSideRoot u t))) ⊆
        (Finset.Icc 1 X).filter (fun n => ∃ t ≥ 1, t ∉ F ∧ ReachesSeed (orbitLiveSideRoot u t) n) := by
      intro n hn
      rcases Finset.mem_biUnion.mp hn with ⟨t, ht, hnt⟩
      rw [Finset.mem_filter] at hnt ⊢
      exact ⟨hnt.1, t, hTin_prop t ht, (Finset.mem_filter.mp ht).2, hnt.2⟩
    have hsum_in : c₀ * (∑ t ∈ T_in, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ)) * Real.log (X : ℝ) ≤
        Real.log (X : ℝ) := by
      have h1 := hX0 X ((le_max_right _ _).trans (le_max_left _ _))
      have h2 : ∑ t ∈ T_in, logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X ≤
          logHarmonicSum (fun n => ∃ t ≥ 1, t ∉ F ∧ ReachesSeed (orbitLiveSideRoot u t) n) X := by
        rw [hbi]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun _ _ _ => by positivity
      have h3 := hX1 X ((le_max_left _ _).trans (le_max_left _ _))
      exact h1.trans (h2.trans (by simpa only [one_mul] using h3))
    have hsum_roots : ∑ t ∈ T_in, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ) ≤ 1 / c₀ := by
      have h1 : c₀ * (∑ t ∈ T_in, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ)) ≤ 1 :=
        le_of_mul_le_mul_right (by linarith only [hsum_in]) hlog_pos
      exact (le_div_iff₀ hc0).mpr (by linarith only [h1])
    have hTin_le : ∑ t ∈ T_in, (1 : ℝ) / (u t : ℝ) ≤ 22 / c₀ := calc
      ∑ t ∈ T_in, (1 : ℝ) / (u t : ℝ)
          ≤ ∑ t ∈ T_in, 22 * ((1 : ℝ) / (orbitLiveSideRoot u t : ℝ)) := by
              refine Finset.sum_le_sum fun t ht => ?_
              rcases hdisj.1 t (hTin_prop t ht) with ⟨_, _, hw1, _, _, _, hw22⟩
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
  have henv := syr_dual_remainder_infinite_product_envelope hu hC hser
  have hpers := syr_harmonic_tail_anti_superexponential_persistence hu hC hser
  exact ⟨u, hu, C, hC, hser, henv.1, fun N => (henv.2.1 N).1, henv.2.2.1, henv.2.2.2.1,
    fun N m => (hpers N m).1⟩

end CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore

-- APAF Bioinformatics | DualRemainderInfiniteProductAndCesaroValleyCore.lean | Approved | 2026-12-13
