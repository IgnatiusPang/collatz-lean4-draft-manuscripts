/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BallotConeBoxLockAndDeterministicV3ExhaustionBase

/-!
# Upward `3`-Adic Harmonic Moat Contraction (`Track 49A` Part 2)

Provides the `k`-step Doob harmonic slice operator and universal `(W + 4)`-slice contraction on top
of `BallotConeBoxLockAndDeterministicV3ExhaustionBase`:

1. **`tiltedKStepHarmonicSum` & `harmonicSliceMass_add_kstep`:**
   Exact backward-recursive `k`-step Doob harmonic slice operator and monotonicity.
2. **`harmonic_moat_escape_contraction` (`1 - 1 / 30375000`) & `tiltedKStepHarmonicSum_block_pow_le`:**
   Pairs `greedy_three_spaced_harmonic_supermartingale_le`, upward `3`-adic valuation cap along
   all-stubborn paths, negative harmonic drift on `{A_{W+1} ≤ W}`, and
   `binomial_tail_markov_two_fifths` to prove uniform `(W + 4)`-slice contraction.
-/

namespace CollatzAnalytic.UpwardV3HarmonicMoatContractionCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations CollatzAnalytic.ValuationShellCore CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.ThreeBlockSwapFourierCore CollatzAnalytic.MultiStepMeanderConeContractionCore
open CollatzAnalytic.Swap3MeanderTransferOperatorCore CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore
open CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore
open CollatzAnalytic.UniversalNonStubbornAndLyapunovBlockCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.LadderLockPathAndZ3DualityBase
open CollatzAnalytic.LadderLockSupermartingaleAndZ3DualityCore
open CollatzAnalytic.TopologicalMoatAndThreeAdicEscapeCore
open CollatzAnalytic.DiffusiveGamblersRuinBridge1Core
open CollatzAnalytic.GeometricBlockUnconditionalBridge1Core
open CollatzAnalytic.HarmonicMeanderSupermartingaleBridge1Core
open CollatzAnalytic.BallotConeBoxLockAndDeterministicV3ExhaustionBase

/-! ## 1. `k`-Step Doob Harmonic Slice Operator & Path-Space Coupling -/

/-- Backward-recursive `k`-step Doob harmonic slice sum starting at `(r, a)`. -/
noncomputable def tiltedKStepHarmonicSum (L : ℕ) (ξ : ZMod (2 ^ L)) : ℕ → ℕ → ℕ → ℝ
  | r, 0, a => harmonicPot r a
  | r, k + 1, a =>
      ∑ a' ∈ Finset.range (3 * (r + 1) + 1),
        tiltedStepMat L ξ r a a' * tiltedKStepHarmonicSum L ξ (r + 1) k a'

lemma tiltedKStepHarmonicSum_nonneg (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ k r a : ℕ, ((r = 0 ∧ a = 0) ∨ 2 ^ (3 * r) < 3 ^ a) →
      0 ≤ tiltedKStepHarmonicSum L ξ r k a
  | 0, r, a, hval => (harmonicPot_valid_bounds (w := 0) hval).2.2.le
  | k + 1, r, a, _ => by
      rw [tiltedKStepHarmonicSum.eq_2]
      refine Finset.sum_nonneg fun a' _ => ?_
      by_cases h0 : tiltedStepMat L ξ r a a' = 0
      · simp [h0]
      · exact mul_nonneg (tiltedStepMat_nonneg L ξ r a a')
          (tiltedKStepHarmonicSum_nonneg L ξ k (r + 1) a'
            (Or.inr (tiltedStepMat_ne_zero_valid ξ h0).1))

lemma tiltedKStepHarmonicSum_le_harmonicPot (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ k r a : ℕ, a ≤ 3 * r → ((r = 0 ∧ a = 0) ∨ 2 ^ (3 * r) < 3 ^ a) →
      tiltedKStepHarmonicSum L ξ r k a ≤ harmonicPot r a
  | 0, r, a, _, _ => by simp [tiltedKStepHarmonicSum]
  | k + 1, r, a, ha, hval => by
      rw [tiltedKStepHarmonicSum.eq_2, tiltedStepMat_sum_fin4_eq_range ξ ha]
      have hpt : ∀ b : Fin 4,
          tiltedStepMat L ξ r a (a + b.1) * tiltedKStepHarmonicSum L ξ (r + 1) k (a + b.1) ≤
            tiltedStepMat L ξ r a (a + b.1) * harmonicPot (r + 1) (a + b.1) := fun b => by
        by_cases h0 : tiltedStepMat L ξ r a (a + b.1) = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left
            (tiltedKStepHarmonicSum_le_harmonicPot L ξ k (r + 1) (a + b.1)
              (by have := b.2; omega) (Or.inr (tiltedStepMat_ne_zero_valid ξ h0).1))
            (tiltedStepMat_nonneg _ _ _ _ _)
      exact (Finset.sum_le_sum fun b _ => hpt b).trans (tiltedStepMat_harmonic_step_le ξ hval)

lemma harmonicSliceMass_add_kstep (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ k r : ℕ, harmonicSliceMass L ξ (r + k) =
      ∑ a ∈ Finset.range (3 * r + 1), tiltedDPBlock L ξ r a * tiltedKStepHarmonicSum L ξ r k a
  | 0, r => by unfold harmonicSliceMass tiltedKStepHarmonicSum; simp
  | k + 1, r => by
      have ih := harmonicSliceMass_add_kstep L ξ k (r + 1)
      rw [show r + (k + 1) = (r + 1) + k by omega, ih]
      have hexp : ∀ a' ∈ Finset.range (3 * (r + 1) + 1),
          tiltedDPBlock L ξ (r + 1) a' * tiltedKStepHarmonicSum L ξ (r + 1) k a' =
            ∑ a ∈ Finset.range (3 * r + 1),
              tiltedDPBlock L ξ r a * (tiltedStepMat L ξ r a a' * tiltedKStepHarmonicSum L ξ (r + 1) k a') :=
        fun a' _ => by
          change (∑ a ∈ Finset.range (3 * r + 1), tiltedDPBlock L ξ r a * tiltedStepMat L ξ r a a') *
              tiltedKStepHarmonicSum L ξ (r + 1) k a' = _
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [tiltedKStepHarmonicSum.eq_2, Finset.mul_sum]

lemma tiltedKStepHarmonicSum_eq_tailPathSum (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ k r a : ℕ, a ≤ 3 * r →
      tiltedKStepHarmonicSum L ξ r k a =
        tailPathSum L ξ k r a (fun ω => harmonicPot (r + k) (pathA a ω k))
  | 0, r, a, _ => by simp [tiltedKStepHarmonicSum, tailPathSum, pathA]
  | k + 1, r, a, ha => by
      rw [tiltedKStepHarmonicSum.eq_2, tiltedStepMat_sum_fin4_eq_range ξ ha, tailPathSum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [tiltedKStepHarmonicSum_eq_tailPathSum L ξ k (r + 1) (a + b.1) (by have := b.2; omega)]
      congr 1; congr 1; ext ω
      rw [pathA_succ_apply, Fin.cons_zero, Fin.tail_cons, show r + (k + 1) = r + 1 + k by omega]

lemma tiltedKStepHarmonicSum_add_le_const_mul (L : ℕ) (ξ : ZMod (2 ^ L)) (k₂ : ℕ) {C : ℝ}
    (hC_nn : 0 ≤ C) :
    ∀ k₁ r a : ℕ, a ≤ 3 * r → ((r = 0 ∧ a = 0) ∨ 2 ^ (3 * r) < 3 ^ a) →
      (∀ a_end : ℕ, a ≤ a_end → a_end ≤ 3 * (r + k₁) →
        ((r + k₁ = 0 ∧ a_end = 0) ∨ 2 ^ (3 * (r + k₁)) < 3 ^ a_end) →
        tiltedKStepHarmonicSum L ξ (r + k₁) k₂ a_end ≤ C * harmonicPot (r + k₁) a_end) →
      tiltedKStepHarmonicSum L ξ r (k₁ + k₂) a ≤ C * tiltedKStepHarmonicSum L ξ r k₁ a
  | 0, r, a, ha, hval, hbd => by
      rw [Nat.zero_add, tiltedKStepHarmonicSum.eq_1]
      exact hbd a le_rfl ha (by simpa only [Nat.add_zero] using hval)
  | k₁ + 1, r, a, _, _, hbd => by
      rw [show (k₁ + 1) + k₂ = (k₁ + k₂) + 1 by omega, tiltedKStepHarmonicSum.eq_2,
        tiltedKStepHarmonicSum.eq_2, Finset.mul_sum]
      refine Finset.sum_le_sum fun a' ha' => ?_
      have ha'_le : a' ≤ 3 * (r + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha')
      by_cases h0 : tiltedStepMat L ξ r a a' = 0
      · simp [h0]
      · obtain ⟨hpow', ha_le'⟩ := tiltedStepMat_ne_zero_valid ξ h0
        have ih := tiltedKStepHarmonicSum_add_le_const_mul L ξ k₂ hC_nn k₁ (r + 1) a'
          ha'_le (Or.inr hpow') (fun a_end hae1 hae2 hve => by
            rw [show r + 1 + k₁ = r + (k₁ + 1) by omega] at hae2 hve ⊢
            exact hbd a_end (ha_le'.trans hae1) hae2 hve)
        calc tiltedStepMat L ξ r a a' * tiltedKStepHarmonicSum L ξ (r + 1) (k₁ + k₂) a'
            ≤ tiltedStepMat L ξ r a a' * (C * tiltedKStepHarmonicSum L ξ (r + 1) k₁ a') :=
              mul_le_mul_of_nonneg_left ih (tiltedStepMat_nonneg _ _ _ _ _)
          _ = C * (tiltedStepMat L ξ r a a' * tiltedKStepHarmonicSum L ξ (r + 1) k₁ a') := by ring

private lemma uvh_tailPathSum_nonneg_of_valid_path {L : ℕ} (ξ : ZMod (2 ^ L)) :
    ∀ (k r a : ℕ) (f : (Fin k → Fin 4) → ℝ),
      (∀ ω : Fin k → Fin 4,
        (∀ i : Fin k, tiltedStepMat L ξ (r + i.1) (pathA a ω i.1) (pathA a ω (i.1 + 1)) ≠ 0) →
        0 ≤ f ω) →
      0 ≤ tailPathSum L ξ k r a f
  | 0, _, _, f, hf => by
      simp only [tailPathSum]
      exact hf Fin.elim0 (fun i => Fin.elim0 i)
  | k + 1, r, a, f, hf => by
      simp only [tailPathSum]
      refine Finset.sum_nonneg fun b _ => ?_
      by_cases h0 : tiltedStepMat L ξ r a (a + b.1) = 0
      · simp [h0]
      · refine mul_nonneg (tiltedStepMat_nonneg _ _ _ _ _) ?_
        exact uvh_tailPathSum_nonneg_of_valid_path ξ k (r + 1) (a + b.1)
          (fun ω => f (Fin.cons b ω)) (fun ω htail => by
            refine hf (Fin.cons b ω) fun i => ?_
            cases i using Fin.cases with
            | zero => simpa [pathA] using h0
            | succ j =>
                have hj := htail j
                simpa only [Fin.val_succ, show r + (j.1 + 1) = (r + 1) + j.1 by omega,
                  pathA_succ_apply, Fin.cons_zero, Fin.tail_cons] using hj)

private lemma uvh_tailPathSum_sub {L : ℕ} (ξ : ZMod (2 ^ L)) :
    ∀ (k r a : ℕ) (f g : (Fin k → Fin 4) → ℝ),
      tailPathSum L ξ k r a g - tailPathSum L ξ k r a f =
        tailPathSum L ξ k r a (fun ω => g ω - f ω)
  | 0, _, _, _, _ => by simp [tailPathSum]
  | k + 1, r, a, f, g => by
      simp only [tailPathSum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_sub, uvh_tailPathSum_sub ξ k (r + 1) (a + b.1)]

lemma tailPathSum_le_of_valid_path_le {L : ℕ} (ξ : ZMod (2 ^ L)) (k r a : ℕ)
    (f g : (Fin k → Fin 4) → ℝ)
    (hf : ∀ ω : Fin k → Fin 4,
      (∀ i : Fin k, tiltedStepMat L ξ (r + i.1) (pathA a ω i.1) (pathA a ω (i.1 + 1)) ≠ 0) →
      f ω ≤ g ω) :
    tailPathSum L ξ k r a f ≤ tailPathSum L ξ k r a g := by
  have hnn := uvh_tailPathSum_nonneg_of_valid_path ξ k r a (fun ω => g ω - f ω)
    (fun ω hval => sub_nonneg.mpr (hf ω hval))
  rw [← uvh_tailPathSum_sub ξ k r a f g] at hnn
  linarith only [hnn]

private lemma uvh_tailPathSum_cast (L : ℕ) (ξ : ZMod (2 ^ L)) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (r a : ℕ) : ∀ f : (Fin k₁ → Fin 4) → ℝ,
    tailPathSum L ξ k₁ r a f =
      tailPathSum L ξ k₂ r a (fun ω => f (fun i => ω (Fin.cast hk i))) := by
  intro f; subst hk; rfl

private lemma uvh_pathA_cast {k₁ k₂ : ℕ} (hk : k₁ = k₂) (a : ℕ) : ∀ ω : Fin k₂ → Fin 4,
    pathA a (fun i => ω (Fin.cast hk i)) k₁ = pathA a ω k₂ := by
  intro ω; subst hk; rfl

private lemma uvh_tailPathSum_split_mul (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ (k m r a : ℕ) (g : (Fin k → Fin 4) → ℝ) (h : ℕ → ℝ),
      tailPathSum L ξ (k + m) r a
          (fun ω => g (fun i : Fin k => ω ⟨i.1, Nat.lt_add_right m i.isLt⟩) * h (pathA a ω (k + m))) =
        tailPathSum L ξ k r a (fun ω₁ =>
          g ω₁ * tailPathSum L ξ m (r + k) (pathA a ω₁ k) (fun ω₂ => h (pathA (pathA a ω₁ k) ω₂ m)))
  | 0, m, r, a, g, h => by
      have heq : (fun ω : Fin (0 + m) → Fin 4 =>
          g (fun i : Fin 0 => ω ⟨i.1, Nat.lt_add_right m i.isLt⟩) * h (pathA a ω (0 + m))) =
          (fun ω : Fin (0 + m) → Fin 4 => g Fin.elim0 * h (pathA a ω (0 + m))) := by
        ext ω; rw [congrArg g (Subsingleton.elim _ _)]
      have h0 : 0 + m = m := Nat.zero_add m
      rw [heq, tailPathSum_const_mul, uvh_tailPathSum_cast L ξ h0 r a]
      simp only [tailPathSum, Nat.add_zero]
      have hpa : pathA a Fin.elim0 0 = a := rfl
      rw [hpa]
      refine congrArg (g Fin.elim0 * ·) (congrArg (tailPathSum L ξ m r a) (funext fun ω => ?_))
      rw [uvh_pathA_cast h0 a ω]
  | k + 1, m, r, a, g, h => by
      have hsucc : (k + 1) + m = (k + m) + 1 := Nat.succ_add k m
      rw [uvh_tailPathSum_cast L ξ hsucc r a]
      simp only [tailPathSum]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      have hcon : (fun ω' : Fin (k + m) → Fin 4 =>
            g (fun i : Fin (k + 1) =>
                (Fin.cons (α := fun _ => Fin 4) b ω')
                  (Fin.cast hsucc ⟨i.1, Nat.lt_add_right m i.isLt⟩)) *
              h (pathA a (fun i => (Fin.cons (α := fun _ => Fin 4) b ω') (Fin.cast hsucc i)) ((k + 1) + m))) =
          (fun ω' : Fin (k + m) → Fin 4 =>
            g (Fin.cons b (fun i : Fin k => ω' ⟨i.1, Nat.lt_add_right m i.isLt⟩)) *
              h (pathA (a + b.1) ω' (k + m))) := by
        ext ω'
        have hg_arg : (fun i : Fin (k + 1) =>
              (Fin.cons (α := fun _ => Fin 4) b ω')
                (Fin.cast hsucc ⟨i.1, Nat.lt_add_right m i.isLt⟩)) =
            Fin.cons b (fun i : Fin k => ω' ⟨i.1, Nat.lt_add_right m i.isLt⟩) := by
          ext i; cases i using Fin.cases <;> rfl
        have hpa_arg : pathA a (fun i => (Fin.cons (α := fun _ => Fin 4) b ω') (Fin.cast hsucc i))
              ((k + 1) + m) = pathA (a + b.1) ω' (k + m) := by
          rw [uvh_pathA_cast hsucc a (Fin.cons b ω'), pathA_succ_apply, Fin.cons_zero, Fin.tail_cons]
        rw [hg_arg, hpa_arg]
      rw [hcon, uvh_tailPathSum_split_mul L ξ k m (r + 1) (a + b.1) (fun ω₁ => g (Fin.cons b ω₁)) h]
      refine congrArg (tailPathSum L ξ k (r + 1) (a + b.1)) (funext fun ω₁ => ?_)
      rw [show r + 1 + k = r + (k + 1) by omega, ← pathA_final_cons]

/-! ## 2. Upward `3`-Adic Moat Contraction (`1 - 1 / 30375000` over `W + 4` Slices) -/

private lemma uvh_stubborn_path_v3_le {L : ℕ} (ξ : ZMod (2 ^ L)) :
    ∀ B r a : ℕ, ∀ ω : Fin B → Fin 4, 3 * (r + B) ≤ L →
      srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0 →
      (∀ t : ℕ, t ≤ B → IsStubbornState L ξ (r + t) (pathA a ω t)) →
      ∑ i : Fin B, (ω i).1 ≤ padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs
  | 0, _, _, _, _, _, _ => by simp
  | B + 1, r, a, ω, hrL, hne, hall => by
      have h0 : IsStubbornState L ξ r a := by simpa [pathA] using hall 0 (Nat.zero_le _)
      have hb3 : (ω 0).1 ≤ 3 := Nat.lt_succ_iff.mp (ω 0).2
      have hlock := stubborn_next_slice_exact_ladder_lock (by omega : 3 * (r + 1) ≤ L) hb3 ξ h0 hne
      have hall_tail : ∀ t : ℕ, t ≤ B →
          IsStubbornState L ξ ((r + 1) + t) (pathA (a + (ω 0).1) (Fin.tail ω) t) := fun t ht => by
        have h := hall (t + 1) (by omega)
        rwa [show r + (t + 1) = (r + 1) + t by omega, pathA_succ_apply] at h
      have ih := uvh_stubborn_path_v3_le ξ B (r + 1) (a + (ω 0).1) (Fin.tail ω)
        (by omega) hlock.2.1 hall_tail
      rw [Fin.sum_univ_succ]
      have hsum : ∑ i : Fin B, (ω i.succ).1 = ∑ i : Fin B, (Fin.tail ω i).1 := rfl
      have hle_b := hlock.2.2.1
      have hv_eq := hlock.2.2.2.1
      change (ω 0).1 + ∑ i : Fin B, (ω i.succ).1 ≤
        padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs
      change (ω 0).1 ≤ padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs at hle_b
      change padicValNat 3 (srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + (ω 0).1))).natAbs =
        padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs - (ω 0).1 at hv_eq
      omega

private lemma uvh_binomTailBad_nonneg : ∀ T gap : ℕ, 0 ≤ binomTailBad T gap
  | 0, _ => by unfold binomTailBad; norm_num
  | T + 1, gap => by
      unfold binomTailBad
      refine Finset.sum_nonneg fun t _ => mul_nonneg
        (mul_nonneg (pow_nonneg cramerP0_pos.le _) (pow_nonneg cramerQ0_pos.le _))
        (by split_ifs; exacts [uvh_binomTailBad_nonneg T _, le_rfl])

private lemma uvh_tiltedStepMat_fin4_le_cramer {L r a : ℕ} (ξ : ZMod (2 ^ L))
    (G : ℕ → ℝ) (hG : ∀ k, 0 ≤ G k) :
    ∑ b : Fin 4, tiltedStepMat L ξ r a (a + b.1) * G b.1 ≤
      ∑ t : Bool × Bool × Bool,
        cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) *
          G (bitWeight3 t.1 t.2.1 t.2.2) := by
  let wC : Bool × Bool × Bool → ℝ := fun t =>
    cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2)
  let act : Bool × Bool × Bool → ℝ := fun t =>
    if blockValid3 r a t.1 t.2.1 t.2.2 = true then tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 else 0
  have hact_le : ∀ t, act t ≤ wC t := fun t => by
    dsimp [act, wC]; split_ifs
    · unfold tiltedBlockWeight
      exact (mul_le_mul_of_nonneg_left (blockWeight_le_one L ξ r a t.1 t.2.1 t.2.2)
        (mul_nonneg (pow_nonneg cramerP0_pos.le _) (pow_nonneg cramerQ0_pos.le _))).trans_eq (mul_one _)
    · exact mul_nonneg (pow_nonneg cramerP0_pos.le _) (pow_nonneg cramerQ0_pos.le _)
  have hpt : ∀ t : Bool × Bool × Bool,
      ∑ b : Fin 4, (if blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a + b.1
          then tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 else 0) * G b.1 =
        act t * G (bitWeight3 t.1 t.2.1 t.2.2) := fun t => by
    have hbw4 : bitWeight3 t.1 t.2.1 t.2.2 < 4 := by
      unfold bitWeight3; cases t.1 <;> cases t.2.1 <;> cases t.2.2 <;> decide
    let bt : Fin 4 := ⟨bitWeight3 t.1 t.2.1 t.2.2, hbw4⟩
    rw [Finset.sum_eq_single bt]
    · by_cases hv : blockValid3 r a t.1 t.2.1 t.2.2 = true <;> simp [act, bt, hv]
    · intro b _ hne
      have hneq : bitWeight3 t.1 t.2.1 t.2.2 ≠ b.1 := fun h => hne (Fin.ext h.symm)
      simp [hneq]
    · intro h; exact absurd (Finset.mem_univ bt) h
  calc ∑ b : Fin 4, tiltedStepMat L ξ r a (a + b.1) * G b.1
      = ∑ b : Fin 4, ∑ t : Bool × Bool × Bool,
          (if blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a + b.1
            then tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 else 0) * G b.1 := by
          refine Finset.sum_congr rfl fun b _ => ?_; unfold tiltedStepMat; rw [Finset.sum_mul]
    _ = ∑ t : Bool × Bool × Bool, act t * G (bitWeight3 t.1 t.2.1 t.2.2) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ => hpt t
    _ ≤ ∑ t : Bool × Bool × Bool, wC t * G (bitWeight3 t.1 t.2.1 t.2.2) :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hact_le t) (hG _)

private lemma uvh_tailPathSum_le_binomTailBad {L : ℕ} (ξ : ZMod (2 ^ L)) :
    ∀ T r a gap : ℕ, a ≤ 3 * r →
      tailPathSum L ξ T r a (fun ω => if pathA a ω T - a ≤ gap then (1 : ℝ) else 0) ≤
        binomTailBad T gap
  | 0, _, _, _, _ => by
      simp only [tailPathSum, pathA, Nat.sub_self, Nat.zero_le, ↓reduceIte, binomTailBad, le_refl]
  | T + 1, r, a, gap, _ => by
      rw [tailPathSum, binomTailBad]
      have hpt : ∀ b : Fin 4,
          tiltedStepMat L ξ r a (a + b.1) *
              tailPathSum L ξ T (r + 1) (a + b.1)
                (fun ω => if pathA a (Fin.cons b ω) (T + 1) - a ≤ gap then (1 : ℝ) else 0) ≤
            tiltedStepMat L ξ r a (a + b.1) *
              (if b.1 ≤ gap then binomTailBad T (gap - b.1) else 0) := fun b => by
        by_cases hbg : b.1 ≤ gap
        · simp only [hbg, ↓reduceIte]
          have ha_le : a + b.1 ≤ 3 * (r + 1) := by have := b.2; omega
          have hcon : (fun ω : Fin T → Fin 4 =>
                if pathA a (Fin.cons b ω) (T + 1) - a ≤ gap then (1 : ℝ) else 0) =
              (fun ω : Fin T → Fin 4 =>
                if pathA (a + b.1) ω T - (a + b.1) ≤ gap - b.1 then (1 : ℝ) else 0) := by
            ext ω
            rw [pathA_succ_apply, Fin.cons_zero, Fin.tail_cons]
            have hmono := pathA_mono (a + b.1) ω (Nat.zero_le T) le_rfl
            have h0 : pathA (a + b.1) ω 0 = a + b.1 := by cases T <;> rfl
            have hiff : pathA (a + b.1) ω T - a ≤ gap ↔ pathA (a + b.1) ω T - (a + b.1) ≤ gap - b.1 := by omega
            simp only [hiff]
          rw [hcon]
          exact mul_le_mul_of_nonneg_left
            (uvh_tailPathSum_le_binomTailBad ξ T (r + 1) (a + b.1) (gap - b.1) ha_le)
            (tiltedStepMat_nonneg _ _ _ _ _)
        · simp only [hbg, ↓reduceIte, mul_zero]
          have hzero : (fun ω : Fin T → Fin 4 =>
                if pathA a (Fin.cons b ω) (T + 1) - a ≤ gap then (1 : ℝ) else 0) = fun _ => 0 := by
            ext ω
            rw [pathA_succ_apply, Fin.cons_zero, Fin.tail_cons]
            have hmono := pathA_mono (a + b.1) ω (Nat.zero_le T) le_rfl
            have h0 : pathA (a + b.1) ω 0 = a + b.1 := by cases T <;> rfl
            have hnot : ¬ (pathA (a + b.1) ω T - a ≤ gap) := by omega
            simp [hnot]
          rw [hzero]
          have htz : tailPathSum L ξ T (r + 1) (a + b.1) (fun _ => (0 : ℝ)) = 0 := by
            simpa using tailPathSum_const_mul L ξ 0 T (r + 1) (a + b.1) (fun _ => 1)
          rw [htz, mul_zero]
      have h1 : ∑ b : Fin 4, tiltedStepMat L ξ r a (a + b.1) *
              tailPathSum L ξ T (r + 1) (a + b.1)
                (fun ω => if pathA a (Fin.cons b ω) (T + 1) - a ≤ gap then (1 : ℝ) else 0) ≤
            ∑ b : Fin 4, tiltedStepMat L ξ r a (a + b.1) *
              (if b.1 ≤ gap then binomTailBad T (gap - b.1) else 0) :=
        Finset.sum_le_sum fun b _ => hpt b
      have h2 := uvh_tiltedStepMat_fin4_le_cramer (L := L) (r := r) (a := a) ξ
        (fun k => if k ≤ gap then binomTailBad T (gap - k) else 0)
        (fun k => by split_ifs; exacts [uvh_binomTailBad_nonneg T _, le_rfl])
      exact h1.trans h2

private lemma uvh_harmonicPot_negative_upward_drift (r a W : ℕ) :
    harmonicPot (r + (W + 1)) (a + W) ≤ harmonicPot r a := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl : (63 : ℝ) * Real.log 3 ≤ 100 * Real.log 2 := by
    have h := Real.log_le_log (by positivity) (by norm_num : (3 : ℝ) ^ 63 ≤ 2 ^ 100)
    rw [Real.log_pow, Real.log_pow] at h; simpa using h
  have hp63 : (63 / 100 : ℝ) ≤ cramerP0 := by
    unfold cramerP0; rw [div_le_div_iff₀ (by norm_num) hlog3]; linarith
  unfold harmonicPot; push_cast
  have hW_nn : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg W
  nlinarith only [hp63, hW_nn]

private lemma uvh_zero_ns_stubborn_le_three_fifths {L r a W : ℕ} (ξ : ZMod (2 ^ L))
    (hrLW : 3 * (r + W + 4) < L) (ha : a ≤ 3 * r)
    (hval : (r = 0 ∧ a = 0) ∨ 2 ^ (3 * r) < 3 ^ a)
    (hs_ne : srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0)
    (hv_le : padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs ≤ W) :
    tailPathSum L ξ (W + 4) r a (fun ω =>
        if greedyNSCount L ξ (W + 4) r a ω = 0
        then harmonicPot (r + (W + 4)) (pathA a ω (W + 4)) else 0) ≤
      (3 / 5 : ℝ) * harmonicPot r a := by
  have hH_pos : 0 < harmonicPot r a := (harmonicPot_valid_bounds (w := 0) hval).2.2
  have hW_eq : W + 4 = (W + 1) + 3 := by omega
  have hdrop₁ : tailPathSum L ξ (W + 4) r a (fun ω =>
        if greedyNSCount L ξ (W + 4) r a ω = 0
        then harmonicPot (r + (W + 4)) (pathA a ω (W + 4)) else 0) ≤
      tailPathSum L ξ (W + 4) r a (fun ω =>
        (if pathA a (fun i : Fin (W + 1) => ω ⟨i.1, by omega⟩) (W + 1) - a ≤ W
          then (1 : ℝ) else 0) * harmonicPot (r + (W + 4)) (pathA a ω (W + 4))) := by
    refine tailPathSum_le_of_valid_path_le ξ (W + 4) r a _ _ fun ω hsteps => ?_
    by_cases hg0 : greedyNSCount L ξ (W + 4) r a ω = 0
    · simp only [hg0, ↓reduceIte]
      let ω' : Fin (W + 1) → Fin 4 := fun i => ω ⟨i.1, by omega⟩
      have hall : ∀ t : ℕ, t ≤ W + 1 → IsStubbornState L ξ (r + t) (pathA a ω' t) := fun t ht => by
        have htk : pathA a ω' t = pathA a (fun i : Fin (W + 1) => ω ⟨i.1, by omega⟩) t := rfl
        rw [htk, pathA_take_eq (W + 1) t a ω ht]
        exact greedyNSCount_eq_zero_implies_all_stubborn L ξ (W + 1) r a ω hg0 t ht
      have hv := uvh_stubborn_path_v3_le ξ (W + 1) r a ω' (by omega) hs_ne hall
      have hleW : pathA a ω' (W + 1) - a ≤ W := by
        rw [pathA_eq_add_sum]; omega
      simp only [ω', hleW, ↓reduceIte, one_mul, le_refl]
    · simp only [hg0, ↓reduceIte]
      have hbal := v3_step_prod_pos_forces_valid_end ξ (W + 4) r a ω (by omega) hsteps
      have hHw_pos := (harmonicPot_valid_bounds (w := 0) (Or.inr hbal)).2.2
      split_ifs
      · exact mul_nonneg zero_le_one hHw_pos.le
      · simp
  have hdrop_eq : tailPathSum L ξ (W + 4) r a (fun ω =>
        (if pathA a (fun i : Fin (W + 1) => ω ⟨i.1, by omega⟩) (W + 1) - a ≤ W
          then (1 : ℝ) else 0) * harmonicPot (r + (W + 4)) (pathA a ω (W + 4))) =
      tailPathSum L ξ ((W + 1) + 3) r a (fun ω =>
        (if pathA a (fun i : Fin (W + 1) => ω ⟨i.1, Nat.lt_add_right 3 i.isLt⟩) (W + 1) - a ≤ W
          then (1 : ℝ) else 0) * harmonicPot (r + ((W + 1) + 3)) (pathA a ω ((W + 1) + 3))) := by
    rw [uvh_tailPathSum_cast L ξ hW_eq r a]
  have hsplit_eq := uvh_tailPathSum_split_mul L ξ (W + 1) 3 r a
    (fun ω₁ => if pathA a ω₁ (W + 1) - a ≤ W then (1 : ℝ) else 0)
    (harmonicPot (r + ((W + 1) + 3)))
  have hdrop := (hdrop₁.trans_eq hdrop_eq).trans_eq hsplit_eq
  have hprefix : tailPathSum L ξ (W + 1) r a (fun ω₁ =>
        (if pathA a ω₁ (W + 1) - a ≤ W then (1 : ℝ) else 0) *
          tailPathSum L ξ 3 (r + (W + 1)) (pathA a ω₁ (W + 1))
            (fun ω₂ => harmonicPot (r + ((W + 1) + 3)) (pathA (pathA a ω₁ (W + 1)) ω₂ 3))) ≤
      tailPathSum L ξ (W + 1) r a (fun ω₁ =>
        (if pathA a ω₁ (W + 1) - a ≤ W then (1 : ℝ) else 0) * harmonicPot r a) := by
    refine tailPathSum_le_of_valid_path_le ξ (W + 1) r a _ _ fun ω₁ hsteps₁ => ?_
    by_cases hgap : pathA a ω₁ (W + 1) - a ≤ W
    · simp only [hgap, ↓reduceIte, one_mul]
      have hbal₁ := v3_step_prod_pos_forces_valid_end ξ (W + 1) r a ω₁ (by omega) hsteps₁
      have ha₁_le : pathA a ω₁ (W + 1) ≤ 3 * (r + (W + 1)) := by
        have := pathA_le_add_three_mul a ω₁ (W + 1) le_rfl; omega
      have hcon₃ : tailPathSum L ξ 3 (r + (W + 1)) (pathA a ω₁ (W + 1))
            (fun ω₂ => harmonicPot (r + ((W + 1) + 3)) (pathA (pathA a ω₁ (W + 1)) ω₂ 3)) =
          tiltedKStepHarmonicSum L ξ (r + (W + 1)) 3 (pathA a ω₁ (W + 1)) := by
        rw [← Nat.add_assoc r (W + 1) 3,
          tiltedKStepHarmonicSum_eq_tailPathSum L ξ 3 (r + (W + 1)) (pathA a ω₁ (W + 1)) ha₁_le]
      rw [hcon₃]
      have hle3 := tiltedKStepHarmonicSum_le_harmonicPot L ξ 3 (r + (W + 1)) (pathA a ω₁ (W + 1))
        ha₁_le (Or.inr hbal₁)
      have ha₁_up : pathA a ω₁ (W + 1) ≤ a + W := by omega
      have hpot_up : harmonicPot (r + (W + 1)) (pathA a ω₁ (W + 1)) ≤
          harmonicPot (r + (W + 1)) (a + W) := by
        unfold harmonicPot; gcongr
      exact hle3.trans (hpot_up.trans (uvh_harmonicPot_negative_upward_drift r a W))
    · simp [hgap]
  have hbd_end : tailPathSum L ξ (W + 1) r a (fun ω₁ =>
        (if pathA a ω₁ (W + 1) - a ≤ W then (1 : ℝ) else 0) * harmonicPot r a) ≤
      (3 / 5 : ℝ) * harmonicPot r a := by
    have hcm : tailPathSum L ξ (W + 1) r a (fun ω₁ =>
          (if pathA a ω₁ (W + 1) - a ≤ W then (1 : ℝ) else 0) * harmonicPot r a) =
        harmonicPot r a * tailPathSum L ξ (W + 1) r a
          (fun ω₁ => if pathA a ω₁ (W + 1) - a ≤ W then (1 : ℝ) else 0) := by
      have h_eq : (fun ω₁ : Fin (W + 1) → Fin 4 =>
            (if pathA a ω₁ (W + 1) - a ≤ W then (1 : ℝ) else 0) * harmonicPot r a) =
          (fun ω₁ => harmonicPot r a * (if pathA a ω₁ (W + 1) - a ≤ W then (1 : ℝ) else 0)) := by
        ext ω₁; ring
      rw [h_eq, tailPathSum_const_mul]
    rw [hcm]
    have hbt := (uvh_tailPathSum_le_binomTailBad ξ (W + 1) r a W ha).trans
      (binomial_tail_markov_two_fifths W W le_rfl)
    exact (mul_le_mul_of_nonneg_left hbt hH_pos.le).trans_eq (mul_comm _ _)
  exact hdrop.trans (hprefix.trans hbd_end)

/-- **Universal `(W + 4)`-Slice Upward `3`-Adic Harmonic Moat Contraction (`Track 49A`):**
Every non-stubborn or `s_r(a) ≠ 0, v₃(|s_r(a)|) ≤ W` state (`3 * (r + W + 4) < L`, `a ≤ 3 * r`,
valid ballot start) contracts its `(W + 4)`-step Doob harmonic expectation by
`≤ 1 - 1 / 30375000`, purely via upward `3`-adic valuation exhaustion. -/
theorem harmonic_moat_escape_contraction {L r a W : ℕ} (ξ : ZMod (2 ^ L))
    (hrLW : 3 * (r + W + 4) < L) (ha : a ≤ 3 * r)
    (hval : (r = 0 ∧ a = 0) ∨ 2 ^ (3 * r) < 3 ^ a)
    (hesc : ¬ IsStubbornState L ξ r a ∨
      (srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0 ∧
        padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs ≤ W)) :
    tiltedKStepHarmonicSum L ξ r (W + 4) a ≤ (1 - 1 / 30375000 : ℝ) * harmonicPot r a := by
  rw [tiltedKStepHarmonicSum_eq_tailPathSum L ξ (W + 4) r a ha]
  let α : ℝ := harmonicNSFactor
  have hα_pos : 0 < α := harmonicNSFactor_pos
  have hα_lt1 : α < 1 := by dsimp [α, harmonicNSFactor]; norm_num
  have h1a_nn : 0 ≤ 1 - α := by linarith only [hα_lt1]
  have hpt : tailPathSum L ξ (W + 4) r a (fun ω => harmonicPot (r + (W + 4)) (pathA a ω (W + 4))) ≤
      tailPathSum L ξ (W + 4) r a (fun ω =>
        α * (α ^ (-(greedyNSCount L ξ (W + 4) r a ω : ℤ)) * harmonicPot (r + (W + 4)) (pathA a ω (W + 4))) +
        (1 - α) * (if greedyNSCount L ξ (W + 4) r a ω = 0
          then harmonicPot (r + (W + 4)) (pathA a ω (W + 4)) else 0)) := by
    refine tailPathSum_le_of_valid_path_le ξ (W + 4) r a _ _ fun ω hsteps => ?_
    have hbal := v3_step_prod_pos_forces_valid_end ξ (W + 4) r a ω (by omega) hsteps
    have hHw_pos : 0 < harmonicPot (r + (W + 4)) (pathA a ω (W + 4)) :=
      (harmonicPot_valid_bounds (w := 0) (Or.inr hbal)).2.2
    by_cases hg0 : greedyNSCount L ξ (W + 4) r a ω = 0
    · simp only [hg0, ↓reduceIte, Int.ofNat_zero, neg_zero, zpow_zero, one_mul]
      ring_nf; exact le_rfl
    · simp only [hg0, ↓reduceIte, mul_zero, add_zero]
      have hg1 : 1 ≤ greedyNSCount L ξ (W + 4) r a ω := Nat.one_le_iff_ne_zero.mpr hg0
      have hpow_le : α ^ greedyNSCount L ξ (W + 4) r a ω ≤ α :=
        (pow_le_pow_of_le_one hα_pos.le hα_lt1.le hg1).trans_eq (pow_one α)
      have hmul1 : 1 ≤ α * α ^ (-(greedyNSCount L ξ (W + 4) r a ω : ℤ)) := by
        rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, one_le_div (pow_pos hα_pos _)]
        exact hpow_le
      calc harmonicPot (r + (W + 4)) (pathA a ω (W + 4))
          = 1 * harmonicPot (r + (W + 4)) (pathA a ω (W + 4)) := (one_mul _).symm
        _ ≤ α * α ^ (-(greedyNSCount L ξ (W + 4) r a ω : ℤ)) *
              harmonicPot (r + (W + 4)) (pathA a ω (W + 4)) :=
            mul_le_mul_of_nonneg_right hmul1 hHw_pos.le
        _ = α * (α ^ (-(greedyNSCount L ξ (W + 4) r a ω : ℤ)) *
              harmonicPot (r + (W + 4)) (pathA a ω (W + 4))) := by ring
  rw [tailPathSum_add, tailPathSum_const_mul, tailPathSum_const_mul] at hpt
  have hsm := greedy_three_spaced_harmonic_supermartingale_le L ξ (W + 4) r a hrLW ha hval
  have hterm1 : α * tailPathSum L ξ (W + 4) r a (fun ω =>
        α ^ (-(greedyNSCount L ξ (W + 4) r a ω : ℤ)) * harmonicPot (r + (W + 4)) (pathA a ω (W + 4))) ≤
      α * harmonicPot r a := mul_le_mul_of_nonneg_left hsm hα_pos.le
  have hterm2 : tailPathSum L ξ (W + 4) r a (fun ω =>
        if greedyNSCount L ξ (W + 4) r a ω = 0
        then harmonicPot (r + (W + 4)) (pathA a ω (W + 4)) else 0) ≤
      (3 / 5 : ℝ) * harmonicPot r a := by
    by_cases hns : ¬ IsStubbornState L ξ r a
    · have hzero : (fun ω : Fin (W + 4) → Fin 4 =>
          if greedyNSCount L ξ (W + 4) r a ω = 0
          then harmonicPot (r + (W + 4)) (pathA a ω (W + 4)) else 0) = fun _ => 0 := by
        ext ω
        have hg_ne : greedyNSCount L ξ (W + 4) r a ω ≠ 0 := by
          unfold greedyNSCount; simp only [hns, not_false_eq_true, ↓reduceIte]; omega
        simp [hg_ne]
      rw [hzero]
      have htz : tailPathSum L ξ (W + 4) r a (fun _ => (0 : ℝ)) = 0 := by
        simpa using tailPathSum_const_mul L ξ 0 (W + 4) r a (fun _ => 1)
      rw [htz]
      exact mul_nonneg (by norm_num) (harmonicPot_valid_bounds (w := 0) hval).2.2.le
    · rcases hesc with hns' | ⟨hs_ne, hv_le⟩
      · exact absurd hns' hns
      · exact uvh_zero_ns_stubborn_le_three_fifths ξ hrLW ha hval hs_ne hv_le
  have hcomb : α * harmonicPot r a + (1 - α) * ((3 / 5 : ℝ) * harmonicPot r a) =
      (1 - 1 / 30375000 : ℝ) * harmonicPot r a := by
    dsimp [α, harmonicNSFactor]; ring
  calc tailPathSum L ξ (W + 4) r a (fun ω => harmonicPot (r + (W + 4)) (pathA a ω (W + 4)))
      ≤ α * tailPathSum L ξ (W + 4) r a (fun ω =>
            α ^ (-(greedyNSCount L ξ (W + 4) r a ω : ℤ)) * harmonicPot (r + (W + 4)) (pathA a ω (W + 4))) +
          (1 - α) * tailPathSum L ξ (W + 4) r a (fun ω =>
            if greedyNSCount L ξ (W + 4) r a ω = 0
            then harmonicPot (r + (W + 4)) (pathA a ω (W + 4)) else 0) := hpt
    _ ≤ α * harmonicPot r a + (1 - α) * ((3 / 5 : ℝ) * harmonicPot r a) :=
        add_le_add hterm1 (mul_le_mul_of_nonneg_left hterm2 h1a_nn)
    _ = (1 - 1 / 30375000 : ℝ) * harmonicPot r a := hcomb

lemma tiltedKStepHarmonicSum_block_pow_le {L W r₀ R_hi : ℕ} (ξ : ZMod (2 ^ L))
    (hpinch : ∀ r a : ℕ, r₀ ≤ r → r + (W + 4) ≤ R_hi → 3 * (r + W + 4) < L →
      3 * r₀ ≤ 2 * a → a ≤ 3 * r → IsStubbornState L ξ r a →
      srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0 ∧
        padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs ≤ W) :
    ∀ k r a : ℕ, r₀ ≤ r → r + k * (W + 4) ≤ R_hi → 3 * (r + k * (W + 4)) < L →
      3 * r₀ ≤ 2 * a → a ≤ 3 * r → ((r = 0 ∧ a = 0) ∨ 2 ^ (3 * r) < 3 ^ a) →
      tiltedKStepHarmonicSum L ξ r (k * (W + 4)) a ≤
        (1 - 1 / 30375000 : ℝ) ^ k * harmonicPot r a
  | 0, r, a, _, _, _, _, _, _ => by simp [tiltedKStepHarmonicSum]
  | k + 1, r, a, hr0, hr_hi, hrL, h2a, ha, hval => by
      rw [show (k + 1) * (W + 4) = k * (W + 4) + (W + 4) by ring]
      have hk_hi : r + k * (W + 4) + (W + 4) ≤ R_hi := by
        have h1 : (k + 1) * (W + 4) = k * (W + 4) + (W + 4) := by ring
        omega
      have hk_last : 3 * (r + k * (W + 4) + W + 4) < L := by
        have h1 : (k + 1) * (W + 4) = k * (W + 4) + (W + 4) := by ring
        omega
      have hstep : tiltedKStepHarmonicSum L ξ r (k * (W + 4) + (W + 4)) a ≤
          (1 - 1 / 30375000 : ℝ) * tiltedKStepHarmonicSum L ξ r (k * (W + 4)) a := by
        refine tiltedKStepHarmonicSum_add_le_const_mul L ξ (W + 4) (by norm_num)
          (k * (W + 4)) r a ha hval fun a_end ha_end1 ha_end2 hval_end => ?_
        have hr_end : r₀ ≤ r + k * (W + 4) := by omega
        have h2a_end : 3 * r₀ ≤ 2 * a_end := by omega
        have hesc : ¬ IsStubbornState L ξ (r + k * (W + 4)) a_end ∨
            (srem (L - 3 * (r + k * (W + 4))) (proj3Residue L ξ (r + k * (W + 4)) a_end) ≠ 0 ∧
              padicValNat 3 (srem (L - 3 * (r + k * (W + 4)))
                (proj3Residue L ξ (r + k * (W + 4)) a_end)).natAbs ≤ W) := by
          by_cases hns : ¬ IsStubbornState L ξ (r + k * (W + 4)) a_end
          · exact Or.inl hns
          · have hst : IsStubbornState L ξ (r + k * (W + 4)) a_end := not_not.mp hns
            exact Or.inr (hpinch _ a_end hr_end hk_hi hk_last h2a_end ha_end2 hst)
        exact harmonic_moat_escape_contraction ξ hk_last ha_end2 hval_end hesc
      have ih := tiltedKStepHarmonicSum_block_pow_le ξ hpinch k r a hr0 (by omega)
        (by omega) h2a ha hval
      calc tiltedKStepHarmonicSum L ξ r (k * (W + 4) + (W + 4)) a
          ≤ (1 - 1 / 30375000 : ℝ) * tiltedKStepHarmonicSum L ξ r (k * (W + 4)) a := hstep
        _ ≤ (1 - 1 / 30375000 : ℝ) * ((1 - 1 / 30375000 : ℝ) ^ k * harmonicPot r a) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 - 1 / 30375000 : ℝ) ^ (k + 1) * harmonicPot r a := by rw [pow_succ']; ring

end CollatzAnalytic.UpwardV3HarmonicMoatContractionCore

-- APAF Bioinformatics | UpwardV3HarmonicMoatContractionCore.lean | Approved | 2026-12-13
