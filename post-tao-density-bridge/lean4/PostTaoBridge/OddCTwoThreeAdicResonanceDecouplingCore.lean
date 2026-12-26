/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PostTaoBridge.OddCTwoThreeAdicResonanceDecouplingBase
import PostTaoBridge.OddCDirichletMultiPrimeAndCrtCore

/-!
# Odd-`c` `2`-Adic / `3`-Adic Resonance Decoupling & Carry-Regeneration Coupling (`PT #263`)

Completes the uniform lift of `PostTaoBridge.TwoThreeAdicResonanceDecoupling` (Declarations 7 to
12) to every odd integer `c ≥ 1` with `3 ∤ c`, building directly on
`OddCTwoThreeAdicResonanceDecouplingBase`, `OddCRenewalAndClimbingCore`, and
`OddCDirichletMultiPrimeAndCrtCore` (`sorryAx`-free, `Lean.ofReduceBool`-free,
`maxHeartbeats`-override-free; zero duplicated helpers; `collatz_conjecture_closed = false`):

1. **Stopped carry-regeneration coupling avoiding any forward-invariant finite trap set `T`
   (`stopped_syracuse_carry_regeneration_coupling_odd_c`, Declaration 11 lift):**
   Preserves the probability simplex, agrees identically with `syrOddStepC c` on active orbits,
   evolves purely via `syracuseRenewalOpC` (reaching `π_c` identically in `N` steps) once all
   trajectories are absorbed, and satisfies the partial-absorption `ℓ₁` bound
   `∑ y, |stoppedCoupledDistC ... (s + N) y - π_c y| ≤ 2 * (1 - α)` for every step `s`.
2. **Resonance isolation bridge & Lock B post-exhaustion decay dichotomy
   (`three_adic_resonance_isolation_to_nat_density_bridge_odd_c`,
   `lock_b_post_exhaustion_decay_dichotomy_odd_c`, Declaration 12 lift):**
   Upgrades active `O(2^(-δ k))` (`0 < δ`) shell decay to `HasNatDensityOne` and super-dyadic
   `δ > 1` non-dropping decay on `collatzShortcutC c` to zero shell exceptions above `k₀` and
   global periodic bounds `(S_max, X_max)`.
3. **Non-vacuity & `3x + 5` trap-cycle compatibility (`five_trap_coupling_and_bias_witness`):**
   Certifies `fiveTrapSet` has `π_5` mass `< 1` at `N = 2` (missing `(7 : ZMod 9)` with
   `π_5 7 > 0`), active (`{3, 7}`) and absorbed (`{1, 19, 23}`) coupling instances, and `k₁ = 6`
   compatibility with `{1, 5, 19, 23}`.
4. **Principal declaration (`PT #263`):** `odd_c_two_three_adic_resonance_decoupling_core`.
-/

namespace PostTaoBridge.OddCTwoThreeAdicResonanceDecouplingCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCRenewalAndClimbingCore
open PostTaoBridge.OddCPeriodicSeedFrontierCore
open PostTaoBridge.OddCDirichletMultiPrimeAndCrtCore

/-! ## 1. Stopped Carry-Regeneration Coupling Avoiding Any Trap Set `T` (Declaration 11 Lift) -/

/-- Absorbed mass on `ZMod (3^N)` evolving via `syracuseRenewalOpC` once orbits enter trap set `T`. -/
noncomputable def stoppedAbsorbedMassC (c N : ℕ) (T Ω : Finset ℕ) (w : ℕ → ℝ) :
    ℕ → ZMod (3 ^ N) → ℝ
  | 0, y => ∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) 0 x ∈ T
      then (if ((Nat.iterate (syrOddStepC c) 0 x : ℕ) : ZMod (3 ^ N)) = y then w x else 0) else 0
  | s + 1, y => syracuseRenewalOpC (c : ℤ) N (stoppedAbsorbedMassC c N T Ω w s) y +
      ∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) s x ∉ T ∧ Nat.iterate (syrOddStepC c) (s + 1) x ∈ T
        then (if ((Nat.iterate (syrOddStepC c) (s + 1) x : ℕ) : ZMod (3 ^ N)) = y then w x else 0)
        else 0

/-- Stopped geometric continuation avoiding any forward-invariant finite trap set `T`. -/
noncomputable def stoppedCoupledDistC (c N : ℕ) (T Ω : Finset ℕ) (w : ℕ → ℝ) (s : ℕ)
    (y : ZMod (3 ^ N)) : ℝ :=
  (∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) s x ∉ T ∧
      ((Nat.iterate (syrOddStepC c) s x : ℕ) : ZMod (3 ^ N)) = y
      then w x else 0) +
    stoppedAbsorbedMassC c N T Ω w s y

private lemma stoppedAbsorbedMassC_nonneg (c N : ℕ) (T Ω : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ x ∈ Ω, 0 ≤ w x) : ∀ s y, 0 ≤ stoppedAbsorbedMassC c N T Ω w s y
  | 0, _ => Finset.sum_nonneg fun x hx => by
      split_ifs <;> [exact hw x hx; exact le_rfl; exact le_rfl]
  | s + 1, y => add_nonneg
      (syracuseRenewalOpC_nonneg (c : ℤ) N _ (stoppedAbsorbedMassC_nonneg c N T Ω w hw s) y)
      (Finset.sum_nonneg fun x hx => by split_ifs <;> [exact hw x hx; exact le_rfl; exact le_rfl])

private lemma stoppedAbsorbedMassC_iter_le (c N : ℕ) (T Ω : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ x ∈ Ω, 0 ≤ w x) (s t : ℕ) (y : ZMod (3 ^ N)) :
    (syracuseRenewalOpC (c : ℤ) N)^[t] (stoppedAbsorbedMassC c N T Ω w s) y ≤
      stoppedAbsorbedMassC c N T Ω w (s + t) y := by
  induction t generalizing y with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, Function.iterate_succ_apply']
    have hstep : stoppedAbsorbedMassC c N T Ω w (s + t + 1) y =
        syracuseRenewalOpC (c : ℤ) N (stoppedAbsorbedMassC c N T Ω w (s + t)) y +
          ∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) (s + t) x ∉ T ∧
              Nat.iterate (syrOddStepC c) (s + t + 1) x ∈ T
            then (if ((Nat.iterate (syrOddStepC c) (s + t + 1) x : ℕ) : ZMod (3 ^ N)) = y
              then w x else 0) else 0 := rfl
    rw [hstep]
    have hnew : 0 ≤ ∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) (s + t) x ∉ T ∧
        Nat.iterate (syrOddStepC c) (s + t + 1) x ∈ T
        then (if ((Nat.iterate (syrOddStepC c) (s + t + 1) x : ℕ) : ZMod (3 ^ N)) = y
          then w x else 0) else 0 :=
      Finset.sum_nonneg fun x hx => by split_ifs <;> [exact hw x hx; exact le_rfl; exact le_rfl]
    exact (syracuseRenewalOpC_mono (c : ℤ) N (fun z => ih z) y).trans (le_add_of_nonneg_right hnew)

/-- **Odd-`c` Declaration 11 (`stopped_syracuse_carry_regeneration_coupling_odd_c`):**
Stopped geometric continuation avoiding any forward-invariant finite trap set `T` (`c % 3 ≠ 0`,
`1 ≤ N`): preserves the probability simplex, agrees identically with `syrOddStepC c` on active
trajectories, evolves purely via `syracuseRenewalOpC` (reaching `π_c` in `N` steps) once all
trajectories are absorbed, and obeys the partial-absorption `ℓ₁` bound `2 * (1 - α)` at `s + N`. -/
theorem stopped_syracuse_carry_regeneration_coupling_odd_c
    {c N : ℕ} (hc3 : c % 3 ≠ 0) (hN : 1 ≤ N)
    (T : Finset ℕ) (hT_inv : ∀ x ∈ T, syrOddStepC c x ∈ T)
    (Ω : Finset ℕ) (w : ℕ → ℝ)
    (hw_nn : ∀ x ∈ Ω, 0 ≤ w x) (hw_sum : ∑ x ∈ Ω, w x = 1) :
    (∀ s y, 0 ≤ stoppedCoupledDistC c N T Ω w s y) ∧
    (∀ s, ∑ y : ZMod (3 ^ N), stoppedCoupledDistC c N T Ω w s y = 1) ∧
    (∀ s, (∀ x ∈ Ω, Nat.iterate (syrOddStepC c) s x ∉ T) →
      ∀ y, stoppedCoupledDistC c N T Ω w s y =
        ∑ x ∈ Ω, if ((Nat.iterate (syrOddStepC c) s x : ℕ) : ZMod (3 ^ N)) = y then w x else 0) ∧
    (∀ s, (∀ x ∈ Ω, Nat.iterate (syrOddStepC c) s x ∈ T) →
      (∀ t, stoppedCoupledDistC c N T Ω w (s + t) =
        (syracuseRenewalOpC (c : ℤ) N)^[t] (stoppedCoupledDistC c N T Ω w s)) ∧
      stoppedCoupledDistC c N T Ω w (s + N) = stationarySyracuseMeasureC (c : ℤ) N) ∧
    (∀ s, ∑ y : ZMod (3 ^ N),
        |stoppedCoupledDistC c N T Ω w (s + N) y - stationarySyracuseMeasureC (c : ℤ) N y| ≤
      2 * (1 - ∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) s x ∈ T then w x else 0)) := by
  have hcZ : (c : ℤ) % 3 ≠ 0 := by omega
  have hnn : ∀ s y, 0 ≤ stoppedCoupledDistC c N T Ω w s y := fun s y =>
    add_nonneg (Finset.sum_nonneg fun x hx => by split_ifs <;> [exact hw_nn x hx; exact le_rfl])
      (stoppedAbsorbedMassC_nonneg c N T Ω w hw_nn s y)
  have habs_sum : ∀ t, ∑ y : ZMod (3 ^ N), stoppedAbsorbedMassC c N T Ω w t y =
      ∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) t x ∈ T then w x else 0 := by
    intro t
    induction t with
    | zero =>
      unfold stoppedAbsorbedMassC; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => by
        by_cases hT : Nat.iterate (syrOddStepC c) 0 x ∈ T
        · simp only [hT, ↓reduceIte]; simp [eq_comm]
        · simp only [hT, ↓reduceIte, Finset.sum_const_zero]
    | succ t ih =>
      have hstep : stoppedAbsorbedMassC c N T Ω w (t + 1) = fun y =>
          syracuseRenewalOpC (c : ℤ) N (stoppedAbsorbedMassC c N T Ω w t) y +
            ∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) t x ∉ T ∧
                Nat.iterate (syrOddStepC c) (t + 1) x ∈ T
              then (if ((Nat.iterate (syrOddStepC c) (t + 1) x : ℕ) : ZMod (3 ^ N)) = y
                then w x else 0) else 0 := by funext y; rfl
      rw [hstep, Finset.sum_add_distrib, syracuseRenewalOpC_sum_eq, ih, Finset.sum_comm]
      have htail : (∑ x ∈ Ω, ∑ y : ZMod (3 ^ N),
          if Nat.iterate (syrOddStepC c) t x ∉ T ∧ Nat.iterate (syrOddStepC c) (t + 1) x ∈ T
            then (if ((Nat.iterate (syrOddStepC c) (t + 1) x : ℕ) : ZMod (3 ^ N)) = y
              then w x else 0) else 0) =
          ∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) t x ∉ T ∧
              Nat.iterate (syrOddStepC c) (t + 1) x ∈ T then w x else 0 :=
        Finset.sum_congr rfl fun x _ => by split_ifs <;> simp [eq_comm]
      rw [htail, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases ht : Nat.iterate (syrOddStepC c) t x ∈ T
      · have ht1 : Nat.iterate (syrOddStepC c) (t + 1) x ∈ T := by
          rw [Function.iterate_succ_apply']; exact hT_inv _ ht
        simp only [ht, ht1, not_true_eq_false, false_and, ↓reduceIte, add_zero]
      · by_cases ht1 : Nat.iterate (syrOddStepC c) (t + 1) x ∈ T
        · simp only [ht, ht1, not_false_eq_true, and_self, ↓reduceIte, zero_add]
        · simp only [ht, ht1, and_false, ↓reduceIte, add_zero]
  have hsum : ∀ s, ∑ y : ZMod (3 ^ N), stoppedCoupledDistC c N T Ω w s y = 1 := by
    intro s
    unfold stoppedCoupledDistC
    rw [Finset.sum_add_distrib, habs_sum s, Finset.sum_comm]
    have hact : (∑ x ∈ Ω, ∑ y : ZMod (3 ^ N),
        if Nat.iterate (syrOddStepC c) s x ∉ T ∧
            ((Nat.iterate (syrOddStepC c) s x : ℕ) : ZMod (3 ^ N)) = y then w x else 0) =
        ∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) s x ∉ T then w x else 0 :=
      Finset.sum_congr rfl fun x _ => by
        by_cases hT : Nat.iterate (syrOddStepC c) s x ∈ T <;> simp [hT, eq_comm]
    rw [hact, ← Finset.sum_add_distrib]
    calc ∑ x ∈ Ω, ((if Nat.iterate (syrOddStepC c) s x ∉ T then w x else 0) +
            if Nat.iterate (syrOddStepC c) s x ∈ T then w x else 0)
        = ∑ x ∈ Ω, w x := Finset.sum_congr rfl fun x _ => by
            by_cases hT : Nat.iterate (syrOddStepC c) s x ∈ T <;> simp [hT]
      _ = 1 := hw_sum
  refine ⟨hnn, hsum, ?_, ?_, ?_⟩
  · intro s hact y
    have habs_zero : ∀ t ≤ s, stoppedAbsorbedMassC c N T Ω w t y = 0 := by
      intro t
      induction t generalizing y with
      | zero =>
        intro _; unfold stoppedAbsorbedMassC
        exact Finset.sum_eq_zero fun x hx => by
          simp only [show Nat.iterate (syrOddStepC c) 0 x ∉ T from fun hT =>
            hact x hx (iterate_mem_of_forward_inv hT_inv hT s), ↓reduceIte]
      | succ t ih =>
        intro hts
        have hstep : stoppedAbsorbedMassC c N T Ω w (t + 1) y =
            syracuseRenewalOpC (c : ℤ) N (stoppedAbsorbedMassC c N T Ω w t) y +
              ∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) t x ∉ T ∧
                  Nat.iterate (syrOddStepC c) (t + 1) x ∈ T
                then (if ((Nat.iterate (syrOddStepC c) (t + 1) x : ℕ) : ZMod (3 ^ N)) = y
                  then w x else 0) else 0 := rfl
        have hop0 : syracuseRenewalOpC (c : ℤ) N (stoppedAbsorbedMassC c N T Ω w t) y = 0 := by
          unfold syracuseRenewalOpC
          exact Finset.sum_eq_zero fun x _ => by rw [ih x (by omega), zero_mul]
        have hsum0 : (∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) t x ∉ T ∧
            Nat.iterate (syrOddStepC c) (t + 1) x ∈ T
              then (if ((Nat.iterate (syrOddStepC c) (t + 1) x : ℕ) : ZMod (3 ^ N)) = y
                then w x else 0) else 0) = 0 :=
          Finset.sum_eq_zero fun x hx => by
            have hnot : Nat.iterate (syrOddStepC c) (t + 1) x ∉ T := fun hT => by
              have hs := iterate_mem_of_forward_inv hT_inv hT (s - (t + 1))
              rw [← Function.iterate_add_apply, show s - (t + 1) + (t + 1) = s by omega] at hs
              exact hact x hx hs
            simp only [hnot, and_false, ↓reduceIte]
        rw [hstep, hop0, hsum0, add_zero]
    unfold stoppedCoupledDistC; rw [habs_zero s le_rfl, add_zero]
    exact Finset.sum_congr rfl fun x hx => by simp [hact x hx]
  · intro s habs
    have hact_zero : ∀ t y,
        (∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) (s + t) x ∉ T ∧
            ((Nat.iterate (syrOddStepC c) (s + t) x : ℕ) : ZMod (3 ^ N)) = y
            then w x else 0) = 0 := fun t y =>
      Finset.sum_eq_zero fun x hx => by
        have hT : Nat.iterate (syrOddStepC c) (s + t) x ∈ T := by
          rw [add_comm, Function.iterate_add_apply]
          exact iterate_mem_of_forward_inv hT_inv (habs x hx) t
        simp [hT]
    have hevol : ∀ t, stoppedAbsorbedMassC c N T Ω w (s + t) =
        (syracuseRenewalOpC (c : ℤ) N)^[t] (stoppedAbsorbedMassC c N T Ω w s) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        funext y; rw [← add_assoc, Function.iterate_succ_apply']
        have hstep : stoppedAbsorbedMassC c N T Ω w (s + t + 1) y =
            syracuseRenewalOpC (c : ℤ) N (stoppedAbsorbedMassC c N T Ω w (s + t)) y +
              ∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) (s + t) x ∉ T ∧
                  Nat.iterate (syrOddStepC c) (s + t + 1) x ∈ T
                then (if ((Nat.iterate (syrOddStepC c) (s + t + 1) x : ℕ) : ZMod (3 ^ N)) = y
                  then w x else 0) else 0 := rfl
        have hzero : (∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) (s + t) x ∉ T ∧
            Nat.iterate (syrOddStepC c) (s + t + 1) x ∈ T
              then (if ((Nat.iterate (syrOddStepC c) (s + t + 1) x : ℕ) : ZMod (3 ^ N)) = y
                then w x else 0) else 0) = 0 :=
          Finset.sum_eq_zero fun x hx => by
            have hT : Nat.iterate (syrOddStepC c) (s + t) x ∈ T := by
              rw [add_comm, Function.iterate_add_apply]
              exact iterate_mem_of_forward_inv hT_inv (habs x hx) t
            simp [hT]
        rw [hstep, hzero, add_zero, ih]
    have hcoup_eq : ∀ t, stoppedCoupledDistC c N T Ω w (s + t) =
        (syracuseRenewalOpC (c : ℤ) N)^[t] (stoppedCoupledDistC c N T Ω w s) := by
      intro t
      have hs0 : stoppedCoupledDistC c N T Ω w s = stoppedAbsorbedMassC c N T Ω w s := by
        funext y; unfold stoppedCoupledDistC
        have h0 := hact_zero 0 y; simp only [add_zero] at h0; rw [h0, zero_add]
      funext y
      change (∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) (s + t) x ∉ T ∧
            ((Nat.iterate (syrOddStepC c) (s + t) x : ℕ) : ZMod (3 ^ N)) = y then w x else 0) +
          stoppedAbsorbedMassC c N T Ω w (s + t) y =
        (syracuseRenewalOpC (c : ℤ) N)^[t] (stoppedCoupledDistC c N T Ω w s) y
      rw [hact_zero t y, zero_add, hs0, hevol t]
    exact ⟨hcoup_eq, by
      rw [hcoup_eq N]
      exact syracuseRenewalOpC_pow_eq_stationary_pi hcZ hN _ (hnn s) (hsum s)⟩
  · intro s
    let α := ∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) s x ∈ T then w x else 0
    let μ := stationarySyracuseMeasureC (c : ℤ) N
    let q : ZMod (3 ^ N) → ℝ := fun y => α * μ y
    have hπ := stationarySyracuseMeasureC_prob hc3 N
    have hα_le : α ≤ 1 := by
      rw [← hw_sum]
      exact Finset.sum_le_sum fun x hx => by split_ifs <;> [exact le_rfl; exact hw_nn x hx]
    have hq_eq : (syracuseRenewalOpC (c : ℤ) N)^[N] (stoppedAbsorbedMassC c N T Ω w s) = q := by
      rw [syracuseRenewalOpC_pow_eq_scaled_stationary_pi hcZ hN _
        (stoppedAbsorbedMassC_nonneg c N T Ω w hw_nn s), habs_sum s]
    have hq_le_coup : ∀ y, q y ≤ stoppedCoupledDistC c N T Ω w (s + N) y := by
      intro y
      have h1 := stoppedAbsorbedMassC_iter_le c N T Ω w hw_nn s N y
      rw [hq_eq] at h1
      have hact_nn : 0 ≤ ∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) (s + N) x ∉ T ∧
          ((Nat.iterate (syrOddStepC c) (s + N) x : ℕ) : ZMod (3 ^ N)) = y then w x else 0 :=
        Finset.sum_nonneg fun x hx => by split_ifs <;> [exact hw_nn x hx; exact le_rfl]
      exact h1.trans (le_add_of_nonneg_left hact_nn)
    have hq_le_μ : ∀ y, q y ≤ μ y := fun y => by dsimp only [q]; nlinarith [hπ.1 y]
    have hq_sum : ∑ y : ZMod (3 ^ N), q y = α := by
      dsimp only [q]; rw [← Finset.mul_sum, hπ.2, mul_one]
    calc ∑ y : ZMod (3 ^ N), |stoppedCoupledDistC c N T Ω w (s + N) y - μ y|
        ≤ ∑ y : ZMod (3 ^ N), ((stoppedCoupledDistC c N T Ω w (s + N) y - q y) + (μ y - q y)) :=
          Finset.sum_le_sum fun y _ => by
            have h1 := hq_le_coup y; have h2 := hq_le_μ y; rw [abs_le]; constructor <;> linarith
      _ = (∑ y, stoppedCoupledDistC c N T Ω w (s + N) y - ∑ y, q y) +
            (∑ y, μ y - ∑ y, q y) := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = 2 * (1 - α) := by rw [hsum (s + N), hπ.2, hq_sum]; ring

/-! ## 2. Odd-`c` Resonance Isolation Bridge & Lock B Dichotomy (Declaration 12 Lift) -/

/-- `L²` discrepancy between `p` and `stationarySyracuseMeasureC (c : ℤ) N` on `ZMod (3^N)`. -/
noncomputable def resonanceDiscrepancyL2C (c N : ℕ) (p : ZMod (3 ^ N) → ℝ) : ℝ :=
  ∑ x : ZMod (3 ^ N), (p x - stationarySyracuseMeasureC (c : ℤ) N x) ^ 2

lemma collisionEnergy_le_two_mul_stationary_add_discrepancy_odd_c
    (c N : ℕ) (p : ZMod (3 ^ N) → ℝ) :
    collisionEnergy p ≤
      2 * collisionEnergy (stationarySyracuseMeasureC (c : ℤ) N) +
        2 * resonanceDiscrepancyL2C c N p := by
  unfold collisionEnergy resonanceDiscrepancyL2C
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hsq : 0 ≤ (2 * stationarySyracuseMeasureC (c : ℤ) N x - p x) ^ 2 := sq_nonneg _
  linarith

/-- Odd-`c` lift of `three_adic_resonance_isolation_to_nat_density_bridge`, connecting
`resonanceDiscrepancyL2C` with `hasNatDensityOne_of_shell_energy_flattening` and
`power_saving_horner_equidistribution_implies_stopping_tail_odd_c`. -/
theorem three_adic_resonance_isolation_to_nat_density_bridge_odd_c
    (c N k : ℕ) (hk : k ≤ N) (p : ZMod (3 ^ N) → ℝ)
    (hnonneg : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (η : ℝ) (hE : collisionEnergy p ≤ (1 + (3 : ℝ) ^ (-η * (N : ℝ))) / (3 : ℝ) ^ N)
    (P : ℕ → Prop) (ε : ℕ → ℝ)
    (hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hshell : ∀ m : ℕ, dyadicShellDensity {n : ℕ | ¬ P n} m ≤ ε m)
    (k₁ : ℕ) (δ : ℝ) (hδ : 1 < δ)
    (hflat : ∀ m ≥ k₁,
      (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
        (fun n => ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)).card : ℝ) ≤
        (2 : ℝ) ^ ((1 - δ) * (m : ℝ))) :
    collisionEnergy p ≤
        2 * collisionEnergy (stationarySyracuseMeasureC (c : ℤ) N) +
          2 * resonanceDiscrepancyL2C c N p ∧
      (HasDyadicShellDecay {n : ℕ | ¬ P n} ∧ HasNatDensityOne P) ∧
      (((N - k : ℕ) : ℝ) * Real.log 3 - (3 : ℝ) ^ (-η * (N : ℝ)) ≤ condEntropy3 N k hk p ∧
        HasNatDensityOne
          (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)) ∧
        ∃ S_max X_max : ℕ, ∀ n S : ℕ, 1 ≤ n → 1 ≤ S →
          Nat.iterate (collatzShortcutC c) S n = n →
          minimalShortcutPeriodC c n ≤ S_max ∧ n ≤ X_max) :=
  ⟨collisionEnergy_le_two_mul_stationary_add_discrepancy_odd_c c N p,
   hasNatDensityOne_of_shell_energy_flattening P ε hε_tendsto hshell,
   power_saving_horner_equidistribution_implies_stopping_tail_odd_c
     c N k hk p hnonneg hsum η hE k₁ δ hδ hflat⟩

/-- **Odd-`c` Declaration 12 (`lock_b_post_exhaustion_decay_dichotomy_odd_c`):**
(a) Active decay `dyadicShellDensity {n | ¬ P n} k ≤ C * 2^(-δ * k)` (`0 < C`, `0 < δ`) yields
    `HasDyadicShellDecay {n | ¬ P n} ∧ HasNatDensityOne P`.
(b) For every odd `c` with `3 ∤ c`, super-dyadic `δ > 1` non-dropping decay on
    `collatzShortcutC c` forces zero shell exceptions for all `k ≥ k₀`, `HasNatDensityOne` for
    dropping orbits, and global periodic bounds `(S_max, X_max)`. -/
theorem lock_b_post_exhaustion_decay_dichotomy_odd_c :
    (∀ (P : ℕ → Prop) (C δ : ℝ) (k₁ : ℕ), 0 < C → 0 < δ →
      (∀ k ≥ k₁, dyadicShellDensity {n : ℕ | ¬ P n} k ≤ C * (2 : ℝ) ^ (-δ * (k : ℝ))) →
      HasDyadicShellDecay {n : ℕ | ¬ P n} ∧ HasNatDensityOne P) ∧
    (∀ (c : ℕ), c % 2 = 1 → c % 3 ≠ 0 →
      ∀ (C δ : ℝ) (k₁ : ℕ), 0 < C → 1 < δ →
      (∀ k ≥ k₁,
        (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)).card : ℝ) ≤
          C * (2 : ℝ) ^ ((1 - δ) * (k : ℝ))) →
      (∃ k₀ ≥ k₁, ∀ k ≥ k₀,
        ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)).card = 0) ∧
      HasNatDensityOne
        (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)) ∧
      ∃ S_max X_max : ℕ, ∀ n S : ℕ, 1 ≤ n → 1 ≤ S →
        Nat.iterate (collatzShortcutC c) S n = n →
        minimalShortcutPeriodC c n ≤ S_max ∧ n ≤ X_max) := by
  refine ⟨lock_b_post_exhaustion_decay_dichotomy.1, fun c _ hc3 C δ k₁ _ hδ hflat => ?_⟩
  have hcZ : (c : ℤ) % 3 ≠ 0 := by omega
  have htend : Filter.Tendsto (fun k : ℕ => C * (2 : ℝ) ^ ((1 - δ) * (k : ℝ)))
      Filter.atTop (nhds 0) := by
    have hbase_lt : (2 : ℝ) ^ (1 - δ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hmul := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.rpow_nonneg (by norm_num) _) hbase_lt).const_mul C
    rw [mul_zero] at hmul
    exact hmul.congr fun k => by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨M, hM⟩ := htend 1 (by norm_num)
  let k₀ := max k₁ M
  have hzero : ∀ k ≥ k₀,
      ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun n => ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)).card = 0 := by
    intro k hk
    have hlt1 := hM k (le_trans (le_max_right k₁ M) hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt1
    have hnat : ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun n => ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)).card < 1 := by
      exact_mod_cast lt_of_le_of_lt (hflat k (le_trans (le_max_left k₁ M) hk)) hlt1
    omega
  have htail0 : ∀ k ≥ k₀,
      (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun n => ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)).card : ℝ) ≤
        (2 : ℝ) ^ ((1 - δ) * (k : ℝ)) := fun k hk => by
    rw [hzero k hk, Nat.cast_zero]; positivity
  have hpi := stationarySyracuseMeasureC_prob hc3 1
  have hE1 : collisionEnergy (stationarySyracuseMeasureC (c : ℤ) 1) ≤
      (1 + (3 : ℝ) ^ (-(0 : ℝ) * (1 : ℝ))) / (3 : ℝ) ^ 1 := by
    unfold collisionEnergy
    rw [← Equiv.sum_comp (mulOddCEquiv (c : ℤ) 1 hcZ)]
    have hrew : (∑ w : ZMod (3 ^ 1),
        (stationarySyracuseMeasureC (c : ℤ) 1 (mulOddCEquiv (c : ℤ) 1 hcZ w)) ^ 2) =
        ∑ w : ZMod (3 ^ 1), (stationarySyracuseMeasure 1 w) ^ 2 :=
      Finset.sum_congr rfl fun w _ => by
        change (stationarySyracuseMeasureC (c : ℤ) 1 (((c : ℤ) : ZMod (3 ^ 1)) * w)) ^ 2 = _
        rw [stationarySyracuseMeasureC_mul (c : ℤ) 1 hcZ w]
    have h1 := stationarySyracuseMeasure_one_vals
    have hu : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
    rw [hrew, hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, h1.1, h1.2.1, h1.2.2]
    norm_num
  have hbridge := three_adic_resonance_isolation_to_nat_density_bridge_odd_c c 1 0 (by decide)
    (stationarySyracuseMeasureC (c : ℤ) 1) hpi.1 hpi.2 0 hE1
    (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n))
    (fun k => if k < k₀ then 1 else 0)
    (by
      rw [Metric.tendsto_atTop]
      exact fun r hr => ⟨k₀, fun k hk => by simp [show ¬ (k < k₀) by omega, hr]⟩)
    (fun k => by
      generalize hE :
        ({n : ℕ | ¬ ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)} : Set ℕ) = E
      by_cases hk : k < k₀
      · simp only [hk, ↓reduceIte]; unfold dyadicShellDensity
        rw [div_le_one (by positivity)]
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp [Nat.pow_succ, Nat.mul_two])
      · simp only [hk, ↓reduceIte]; unfold dyadicShellDensity
        have hsub : dyadicShell E k ⊆
            (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
              (fun n => ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n) := by
          intro x hx; rw [dyadicShell, Finset.mem_filter] at hx
          rw [Finset.mem_filter]; refine ⟨hx.1, ?_⟩
          have hx2 := hx.2; rw [← hE] at hx2; dsimp at hx2; push Not at hx2; exact hx2.2
        have hc0 : (dyadicShell E k).card = 0 := by
          have hle := Finset.card_le_card hsub; rw [hzero k (by omega)] at hle; omega
        rw [hc0, Nat.cast_zero, zero_div])
    k₀ δ hδ htail0
  exact ⟨⟨k₀, le_max_left _ _, hzero⟩, hbridge.2.2.2.1, hbridge.2.2.2.2⟩

/-! ## 3. Non-Vacuity Witnesses, `3x + 5` Compatibility, & Principal Declaration (`PT #263`) -/

private lemma stationarySyracuseMeasure_two_pos_of_unit (y : ZMod (3 ^ 2)) (hy : IsUnit y) :
    0 < stationarySyracuseMeasure 2 y := by
  have hq_prob := syracuseRenewalOp_iter_prob 2 1 (fun x : ZMod (3 ^ 2) => if x = 0 then 1 else 0)
    (fun x => by split_ifs <;> norm_num) (by simp)
  have hex_x : ∃ x : ZMod (3 ^ 2),
      0 < (syracuseRenewalOp 2)^[1] (fun z => if z = 0 then 1 else 0) x := by
    by_contra hall; push Not at hall
    have h0 : ∑ x : ZMod (3 ^ 2), (syracuseRenewalOp 2)^[1] (fun z => if z = 0 then 1 else 0) x = 0 :=
      Finset.sum_eq_zero fun x _ => le_antisymm (hall x) (hq_prob.1 x)
    linarith [hq_prob.2]
  obtain ⟨x, hx_pos⟩ := hex_x
  have h3x_unit : IsUnit (3 * x + 1 : ZMod (3 ^ 2)) :=
    (show ∀ z : ZMod (3 ^ 2), IsUnit (3 * z + 1) by decide) x
  have hinv_unit : IsUnit ((3 * x + 1 : ZMod (3 ^ 2))⁻¹) :=
    isUnit_iff_exists_inv.mpr ⟨3 * x + 1, ZMod.inv_mul_of_unit _ h3x_unit⟩
  let u : ZMod (3 ^ 2) := y * (3 * x + 1)⁻¹
  have hu : IsUnit u := hy.mul hinv_unit
  have hex_k : ∃ k ∈ Finset.Icc 1 (syracusePeriod 2),
      (2 : ZMod (3 ^ 2)) ^ (syracusePeriod 2 - k) = u := by
    have hdec : ∀ v : ZMod (3 ^ 2), IsUnit v →
        ∃ k ∈ Finset.Icc 1 6, (2 : ZMod (3 ^ 2)) ^ (6 - k) = v := by decide
    simpa [syracusePeriod] using hdec u hu
  obtain ⟨k, hk_mem, hk_eq⟩ := hex_k
  have hstep : (3 * x + 1) * (2 : ZMod (3 ^ 2)) ^ (syracusePeriod 2 - k) = y := by
    rw [hk_eq]; dsimp only [u]
    rw [mul_comm y, ← mul_assoc, ZMod.mul_inv_of_unit _ h3x_unit, one_mul]
  have hwt_pos : 0 < syracuseWeight 2 k := by
    unfold syracuseWeight
    have h2L : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ syracusePeriod 2 :=
      pow_le_pow_right₀ (by norm_num) (syracusePeriod_pos 2)
    exact div_pos (by positivity) (by linarith)
  have hstat : stationarySyracuseMeasure 2 y =
      syracuseRenewalOp 2 ((syracuseRenewalOp 2)^[1] (fun z => if z = 0 then 1 else 0)) y := by
    unfold stationarySyracuseMeasure; rw [Function.iterate_succ_apply']
  rw [hstat]; unfold syracuseRenewalOp
  have hterm_ge := Finset.single_le_sum
    (f := fun z : ZMod (3 ^ 2) =>
      (syracuseRenewalOp 2)^[1] (fun t => if t = 0 then 1 else 0) z *
        ∑ j ∈ Finset.Icc 1 (syracusePeriod 2),
          if (3 * z + 1) * (2 : ZMod (3 ^ 2)) ^ (syracusePeriod 2 - j) = y
          then syracuseWeight 2 j else 0)
    (fun z _ => mul_nonneg (hq_prob.1 z) (Finset.sum_nonneg fun j _ => by
      split_ifs <;> [exact syracuseWeight_nonneg 2 j; exact le_rfl]))
    (Finset.mem_univ x)
  have hinner_ge := Finset.single_le_sum
    (f := fun j : ℕ =>
      if (3 * x + 1) * (2 : ZMod (3 ^ 2)) ^ (syracusePeriod 2 - j) = y
      then syracuseWeight 2 j else 0)
    (fun j _ => by split_ifs <;> [exact syracuseWeight_nonneg 2 j; exact le_rfl])
    hk_mem
  simp only [hstep, ↓reduceIte] at hinner_ge
  exact lt_of_lt_of_le (mul_pos hx_pos hwt_pos)
    ((mul_le_mul_of_nonneg_left hinner_ge (hq_prob.1 x)).trans hterm_ge)

/-- Non-vacuity and `3x + 5` trap-cycle witness certifying `fiveTrapSet` forward invariance,
strict `< 1` stationary mass at `N = 2` (missing `(7 : ZMod 9)` with `π_5 7 > 0`), exact `N = 1`
values `π_5 1 = 2 / 3` and `π_5 5 = 1 / 3`, active (`{3, 7}`) and absorbed (`{1, 19, 23}`)
coupling instances, and `k₁ = 6` compatibility (`2^6 = 64 > 49`). -/
theorem five_trap_coupling_and_bias_witness :
    let T5 : Finset (ZMod (3 ^ 2)) := fiveTrapSet.image (fun x : ℕ => (x : ZMod (3 ^ 2)))
    (∀ x ∈ fiveTrapSet, syrOddStepC 5 x ∈ fiveTrapSet) ∧
      (∑ y ∈ T5, stationarySyracuseMeasureC 5 2 y < 1) ∧
      (stationarySyracuseMeasureC 5 1 1 = 2 / 3 ∧ stationarySyracuseMeasureC 5 1 5 = 1 / 3) ∧
      (∀ y : ZMod (3 ^ 2),
        stoppedCoupledDistC 5 2 fiveTrapSet {3, 7} (fun _ => (1 / 2 : ℝ)) 0 y =
          ∑ x ∈ ({3, 7} : Finset ℕ), if (x : ZMod (3 ^ 2)) = y then (1 / 2 : ℝ) else 0) ∧
      stoppedCoupledDistC 5 2 fiveTrapSet {1, 19, 23} (fun _ => (1 / 3 : ℝ)) 2 =
        stationarySyracuseMeasureC 5 2 ∧
      (∀ x ∈ fiveTrapSet, x < 2 ^ 6) := by
  intro T5
  have hinv := syrOddStepC_five_trap_cycles_inv.2.2.2.2
  have h7_not : (7 : ZMod (3 ^ 2)) ∉ T5 := by decide
  have h7_pos : 0 < stationarySyracuseMeasureC 5 2 7 := by
    have hm := stationarySyracuseMeasureC_mul 5 2 (by decide) 5
    have heq : (5 : ZMod (3 ^ 2)) * 5 = 7 := by decide
    rw [show ((5 : ℤ) : ZMod (3 ^ 2)) = (5 : ZMod (3 ^ 2)) by norm_num, heq] at hm
    rw [hm]; exact stationarySyracuseMeasure_two_pos_of_unit 5 (by decide)
  have hpi2 := stationarySyracuseMeasureC_prob (c := 5) (by decide) 2
  simp only [Nat.cast_ofNat] at hpi2
  have hT5_lt1 : ∑ y ∈ T5, stationarySyracuseMeasureC 5 2 y < 1 := by
    have hle : stationarySyracuseMeasureC 5 2 7 + ∑ y ∈ T5, stationarySyracuseMeasureC 5 2 y ≤
        ∑ y : ZMod (3 ^ 2), stationarySyracuseMeasureC 5 2 y := by
      rw [← Finset.sum_insert h7_not]
      exact Finset.sum_le_univ_sum_of_nonneg (fun y => hpi2.1 y)
    linarith [hpi2.2]
  have h5_1 : stationarySyracuseMeasureC 5 1 1 = 2 / 3 := by
    have hm := stationarySyracuseMeasureC_mul 5 1 (by decide) 2
    rw [show ((5 : ℤ) : ZMod (3 ^ 1)) * 2 = 1 by decide] at hm
    rw [hm]; exact stationarySyracuseMeasure_one_vals.2.2
  have h5_5 : stationarySyracuseMeasureC 5 1 5 = 1 / 3 := by
    have hm := stationarySyracuseMeasureC_mul 5 1 (by decide) 1
    rw [show ((5 : ℤ) : ZMod (3 ^ 1)) * 1 = 5 by decide] at hm
    rw [hm]; exact stationarySyracuseMeasure_one_vals.2.1
  have hcoup_act := stopped_syracuse_carry_regeneration_coupling_odd_c
    (c := 5) (N := 2) (by decide) (by decide) fiveTrapSet hinv {3, 7} (fun _ => (1 / 2 : ℝ))
    (fun _ _ => by norm_num) (by norm_num)
  have hcoup_abs := stopped_syracuse_carry_regeneration_coupling_odd_c
    (c := 5) (N := 2) (by decide) (by decide) fiveTrapSet hinv {1, 19, 23} (fun _ => (1 / 3 : ℝ))
    (fun _ _ => by norm_num) (by simp)
  exact ⟨hinv, hT5_lt1, ⟨h5_1, h5_5⟩,
    fun y => by simpa using hcoup_act.2.2.1 0 (by decide) y,
    by simpa using (hcoup_abs.2.2.2.1 0 (by decide)).2,
    by decide⟩

/-- **PT `#263` (`odd_c_two_three_adic_resonance_decoupling_core`):**
Unified odd-`c` (`c % 2 = 1`, `c % 3 ≠ 0`) lift of `TwoThreeAdicResonanceDecoupling`
(Declarations 7 to 12), reusing `syracuse_halving_tuple_locks_three_adic_state_odd_c` and
`pre_exhaustion_dyadic_shell_exponential_renewal_convergence_odd_c` from
`OddCRenewalAndClimbingCore`, paired with `five_trap_coupling_and_bias_witness` and
`collatz_conjecture_closed = false`. -/
theorem odd_c_two_three_adic_resonance_decoupling_core :
    (∀ (c t x₀ N : ℕ), c % 2 = 1 → 1 ≤ x₀ → x₀ % 2 = 1 → N ≤ t →
      let ks := syrHalvingTupleC c t x₀
      let K := ks.sum
      let x_t := Nat.iterate (syrOddStepC c) t x₀
      ks.length = t ∧ (∀ a ∈ ks, 1 ≤ a) ∧
        2 ^ K * x_t = 3 ^ t * x₀ + syracuseTupleCC c ks ∧
        (x_t : ZMod (3 ^ N)) = ((2 : ZMod (3 ^ N)) ^ K)⁻¹ * (syracuseTupleCC c ks : ZMod (3 ^ N))) ∧
    (∀ (c k : ℕ) (ks : List ℕ), c % 2 = 1 → 2 ≤ k → (∀ a ∈ ks, 1 ≤ a) → ks.sum ≤ k - 2 →
      let K := ks.sum
      let hits := (oddDyadicShell k).filter (fun x => syrHalvingTupleC c ks.length x = ks)
      (∃! r : ℕ, r < 2 ^ (K + 1) ∧ r % 2 = 1 ∧
        ∀ x ∈ oddDyadicShell k, syrHalvingTupleC c ks.length x = ks ↔ x % 2 ^ (K + 1) = r) ∧
      hits.card = 2 ^ (k - 2 - K) ∧
      (hits.card : ℝ) / ((oddDyadicShell k).card : ℝ) = (2 : ℝ) ^ (-(K : ℝ)) ∧
      |(hits.card : ℝ) / ((oddDyadicShell k).card : ℝ) - (2 : ℝ) ^ (-(K : ℝ))| ≤
        (2 : ℝ) ^ (-((k - 2 : ℕ) : ℝ))) ∧
    (∀ (c N k : ℕ), c % 2 = 1 → c % 3 ≠ 0 → 1 ≤ N → 2 ≤ k →
      ∑ y : ZMod (3 ^ N), |shellSyrDistC c N k y - stationarySyracuseMeasureC (c : ℤ) N y| ≤
        4 * (k : ℝ) ^ N * (2 : ℝ) ^ (-(k : ℝ) / 2)) ∧
    (∀ (c N : ℕ), c % 2 = 1 → c % 3 ≠ 0 → 1 ≤ N →
      syrOddStepC c c = c ∧
        stationarySyracuseMeasureC (c : ℤ) N (c : ZMod (3 ^ N)) ≤ 1 / 3 ∧
        (∀ z : ZMod (3 ^ N), stationarySyracuseMeasureC (c : ℤ) N z ≤ 2 / 3) ∧
        (∀ (T : Finset (ZMod (3 ^ N))) (p : ZMod (3 ^ N) → ℝ) (α : ℝ),
          ∑ y, p y = 1 → α ≤ ∑ y ∈ T, p y →
          2 * (α - ∑ y ∈ T, stationarySyracuseMeasureC (c : ℤ) N y) ≤
            ∑ y : ZMod (3 ^ N), |p y - stationarySyracuseMeasureC (c : ℤ) N y|)) ∧
    (∀ (c N : ℕ) (T Ω : Finset ℕ) (w : ℕ → ℝ),
      c % 3 ≠ 0 → 1 ≤ N → (∀ x ∈ T, syrOddStepC c x ∈ T) →
      (∀ x ∈ Ω, 0 ≤ w x) → ∑ x ∈ Ω, w x = 1 →
      (∀ s y, 0 ≤ stoppedCoupledDistC c N T Ω w s y) ∧
      (∀ s, ∑ y : ZMod (3 ^ N), stoppedCoupledDistC c N T Ω w s y = 1) ∧
      (∀ s, (∀ x ∈ Ω, Nat.iterate (syrOddStepC c) s x ∉ T) →
        ∀ y, stoppedCoupledDistC c N T Ω w s y =
          ∑ x ∈ Ω, if ((Nat.iterate (syrOddStepC c) s x : ℕ) : ZMod (3 ^ N)) = y then w x else 0) ∧
      (∀ s, (∀ x ∈ Ω, Nat.iterate (syrOddStepC c) s x ∈ T) →
        (∀ t, stoppedCoupledDistC c N T Ω w (s + t) =
          (syracuseRenewalOpC (c : ℤ) N)^[t] (stoppedCoupledDistC c N T Ω w s)) ∧
        stoppedCoupledDistC c N T Ω w (s + N) = stationarySyracuseMeasureC (c : ℤ) N) ∧
      (∀ s, ∑ y : ZMod (3 ^ N),
          |stoppedCoupledDistC c N T Ω w (s + N) y - stationarySyracuseMeasureC (c : ℤ) N y| ≤
        2 * (1 - ∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) s x ∈ T then w x else 0))) ∧
    (∀ (c : ℕ), c % 2 = 1 → c % 3 ≠ 0 →
      ∀ (C δ : ℝ) (k₁ : ℕ), 0 < C → 1 < δ →
      (∀ k ≥ k₁,
        (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)).card : ℝ) ≤
          C * (2 : ℝ) ^ ((1 - δ) * (k : ℝ))) →
      (∃ k₀ ≥ k₁, ∀ k ≥ k₀,
        ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)).card = 0) ∧
      HasNatDensityOne
        (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)) ∧
      ∃ S_max X_max : ℕ, ∀ n S : ℕ, 1 ≤ n → 1 ≤ S →
        Nat.iterate (collatzShortcutC c) S n = n →
        minimalShortcutPeriodC c n ≤ S_max ∧ n ≤ X_max) ∧
    (∑ y ∈ fiveTrapSet.image (fun x : ℕ => (x : ZMod (3 ^ 2))),
        stationarySyracuseMeasureC 5 2 y < 1) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ t x₀ N hc hx₀ hodd hNt =>
     syracuse_halving_tuple_locks_three_adic_state_odd_c hc t x₀ N hx₀ hodd hNt,
   fun _ _ ks hc hk hpos hK =>
     dyadic_shell_halving_tuple_uniform_discrepancy_odd_c_full hc hk ks hpos hK,
   fun _ N k hc hc3 hN hk =>
     pre_exhaustion_dyadic_shell_exponential_renewal_convergence_odd_c hc hc3 N hN k hk,
   fun _ _ hc hc3 hN =>
     absorbing_fixed_point_and_trap_set_bias_barrier_odd_c hc hc3 hN,
   fun _ _ T Ω w hc3 hN hT_inv hw_nn hw_sum =>
     stopped_syracuse_carry_regeneration_coupling_odd_c hc3 hN T hT_inv Ω w hw_nn hw_sum,
   lock_b_post_exhaustion_decay_dichotomy_odd_c.2,
   five_trap_coupling_and_bias_witness.2.1,
   ⟨false, rfl⟩⟩

end PostTaoBridge.OddCTwoThreeAdicResonanceDecouplingCore

/- APAF Bioinformatics | OddCTwoThreeAdicResonanceDecouplingCore.lean | Approved | 2026-12-26 -/
