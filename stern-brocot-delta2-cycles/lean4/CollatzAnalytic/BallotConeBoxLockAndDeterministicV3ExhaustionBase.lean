/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.HarmonicMeanderSupermartingaleBridge1Core
import CollatzAnalytic.OneSidedCramerEscapeAndDualClockBase
import CollatzAnalytic.GeometricBlockUnconditionalBridge1Core

/-!
# `DE-0114` Ballot-Cone Small-`|q|` Box-Lock, Upward `v₃` Extinction, & Harmonic Supermartingale (`Track 49A` Part 1)

Establishes the three foundational components for upward `3`-adic harmonic contraction (`Track 49A`):

1. **`ballot_cone_locks_small_q_inside_160_box` (`DE-0114` Formal Barrier):**
   On any small-`|q|` stubborn ladder (`160 * |2^(L - 3 * r₀) * q + ξ₀| ≤ 3 * 8^(r₀) * 2^(L - 3 * r₀)`),
   every valid ballot state `(r_t, a_t)` (`2^(3 r_t) < 3^(a_t)`, `r₀ ≤ r_t`) obeys `160 * |s_t| < 2^(L - 3 r_t)`
   prior to `3`-adic valuation exhaustion, proving downward escape `{S_B < -(6 r + 2)}` carries
   zero ballot-DP weight and cannot contract `harmonicSliceMass`.
2. **`all_stubborn_ballot_v3_deterministic_extinction`:**
   Whenever `(a₀ + v₃(|s₀|) : ℝ) ≤ 3 * p₀ * (r₀ + B)`, zero valid ballot paths survive `B` steps
   inside `IsStubbornState`, annihilating the `greedyNSCount = 0` harmonic expectation over `B + 3` slices.
3. **`greedy_three_spaced_harmonic_supermartingale_le`:**
   Strong induction establishing `E[(1 - 1 / 12150000)^(-greedyNSCount) * harmonicPot] ≤ harmonicPot`.
-/

namespace CollatzAnalytic.BallotConeBoxLockAndDeterministicV3ExhaustionBase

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
open CollatzAnalytic.DiffusiveGamblersRuinBridge1Core
open CollatzAnalytic.OneSidedCramerEscapeAndDualClockBase
open CollatzAnalytic.GeometricBlockUnconditionalBridge1Core
open CollatzAnalytic.HarmonicMeanderSupermartingaleBridge1Core

/-! ## 1. `DE-0114`: Small-`|q|` Ballot-Cone `160`-Box Absorption Barrier -/

/-- **`DE-0114` Formal Ballot-Cone Box-Lock Barrier (`Track 49A`):**
Prior to `3`-adic valuation exhaustion (`3^(a_t + 1) * s_t = 2^(L - 3 * r₀) * q + ξ₀`), any
small-`|q|` ladder (`160 * |2^(L - 3 * r₀) * q + ξ₀| ≤ 3 * 8^(r₀) * 2^(L - 3 * r₀)`) forces
`160 * |s_t| < 2^(L - 3 * r_t)` at every valid ballot state `2^(3 * r_t) < 3^(a_t)` (`r₀ ≤ r_t`). -/
theorem ballot_cone_locks_small_q_inside_160_box {L r₀ r_t a_t : ℕ}
    (hrt : r₀ ≤ r_t) (hrL : 3 * r_t ≤ L) (hbal : 2 ^ (3 * r_t) < 3 ^ a_t)
    {q ξ₀ s_t : ℤ}
    (hsmall : 160 * |(2 : ℤ) ^ (L - 3 * r₀) * q + ξ₀| ≤ 3 * (8 : ℤ) ^ r₀ * (2 : ℤ) ^ (L - 3 * r₀))
    (hs_eq : (3 : ℤ) ^ (a_t + 1) * s_t = (2 : ℤ) ^ (L - 3 * r₀) * q + ξ₀) :
    160 * |s_t| < (2 : ℤ) ^ (L - 3 * r_t) := by
  have h2Mt_pos : (0 : ℤ) < (2 : ℤ) ^ (L - 3 * r_t) := by positivity
  have h8r_pos : (0 : ℤ) < (8 : ℤ) ^ (r_t - r₀) := by positivity
  have h2_split : (2 : ℤ) ^ (L - 3 * r₀) = (8 : ℤ) ^ (r_t - r₀) * (2 : ℤ) ^ (L - 3 * r_t) := by
    have hexp : 3 * (r_t - r₀) + (L - 3 * r_t) = L - 3 * r₀ := by omega
    calc (2 : ℤ) ^ (L - 3 * r₀) = (2 : ℤ) ^ (3 * (r_t - r₀) + (L - 3 * r_t)) := by rw [hexp]
      _ = ((2 : ℤ) ^ 3) ^ (r_t - r₀) * (2 : ℤ) ^ (L - 3 * r_t) := by rw [pow_add, pow_mul]
      _ = (8 : ℤ) ^ (r_t - r₀) * (2 : ℤ) ^ (L - 3 * r_t) := by norm_num
  let K : ℤ := 3 * (8 : ℤ) ^ r₀ * (8 : ℤ) ^ (r_t - r₀)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have h3_lb : K + 3 ≤ (3 : ℤ) ^ (a_t + 1) := by
    have hnat : 3 * 8 ^ r₀ * 8 ^ (r_t - r₀) + 3 ≤ 3 ^ (a_t + 1) := calc
      3 * 8 ^ r₀ * 8 ^ (r_t - r₀) + 3 = 3 * (8 ^ (r₀ + (r_t - r₀)) + 1) := by rw [pow_add]; ring
      _ = 3 * (2 ^ (3 * r_t) + 1) := by
          rw [Nat.add_sub_cancel' hrt, show 8 = 2 ^ 3 by decide, ← pow_mul]
      _ ≤ 3 * 3 ^ a_t := Nat.mul_le_mul_left 3 (Nat.succ_le_of_lt hbal)
      _ = 3 ^ (a_t + 1) := (pow_succ' 3 a_t).symm
    dsimp [K]
    exact_mod_cast hnat
  have hmul_lb : (K + 3) * (160 * |s_t|) ≤ 160 * |(3 : ℤ) ^ (a_t + 1) * s_t| := by
    calc (K + 3) * (160 * |s_t|) ≤ (3 : ℤ) ^ (a_t + 1) * (160 * |s_t|) :=
          mul_le_mul_of_nonneg_right h3_lb (by positivity)
      _ = 160 * ((3 : ℤ) ^ (a_t + 1) * |s_t|) := by ring
      _ = 160 * |(3 : ℤ) ^ (a_t + 1) * s_t| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (a_t + 1))]
  have hmul_ub : 160 * |(3 : ℤ) ^ (a_t + 1) * s_t| < (K + 3) * (2 : ℤ) ^ (L - 3 * r_t) := by
    rw [hs_eq]
    calc 160 * |(2 : ℤ) ^ (L - 3 * r₀) * q + ξ₀|
        ≤ 3 * (8 : ℤ) ^ r₀ * (2 : ℤ) ^ (L - 3 * r₀) := hsmall
      _ = K * (2 : ℤ) ^ (L - 3 * r_t) := by dsimp [K]; rw [h2_split]; ring
      _ < (K + 3) * (2 : ℤ) ^ (L - 3 * r_t) := by nlinarith only [h2Mt_pos]
  exact lt_of_mul_lt_mul_left (hmul_lb.trans_lt hmul_ub) (by linarith only [hK_pos])

/-- Concrete `r₀ ≥ 2, |q| ≤ 1, 5 * |ξ₀| ≤ 2^(L - 3 * r₀)` specialisation of `DE-0114`. -/
lemma ballot_cone_unit_q_locks_inside_160_box {L r₀ r_t a_t : ℕ}
    (hr0 : 2 ≤ r₀) (hrt : r₀ ≤ r_t) (hrL : 3 * r_t ≤ L) (hbal : 2 ^ (3 * r_t) < 3 ^ a_t)
    {q ξ₀ s_t : ℤ} (hq : |q| ≤ 1) (hxi : 5 * |ξ₀| ≤ (2 : ℤ) ^ (L - 3 * r₀))
    (hs_eq : (3 : ℤ) ^ (a_t + 1) * s_t = (2 : ℤ) ^ (L - 3 * r₀) * q + ξ₀) :
    160 * |s_t| < (2 : ℤ) ^ (L - 3 * r_t) := by
  have h2M_nn : (0 : ℤ) ≤ (2 : ℤ) ^ (L - 3 * r₀) := by positivity
  have h8r : (192 : ℤ) ≤ 3 * (8 : ℤ) ^ r₀ := by
    exact_mod_cast le_trans (by decide : 192 ≤ 3 * 8 ^ 2)
      (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 1 ≤ 8) hr0))
  have htri : |(2 : ℤ) ^ (L - 3 * r₀) * q + ξ₀| ≤ (2 : ℤ) ^ (L - 3 * r₀) + |ξ₀| := by
    calc |(2 : ℤ) ^ (L - 3 * r₀) * q + ξ₀|
        ≤ |(2 : ℤ) ^ (L - 3 * r₀) * q| + |ξ₀| := abs_add_le _ _
      _ = (2 : ℤ) ^ (L - 3 * r₀) * |q| + |ξ₀| := by rw [abs_mul, abs_of_nonneg h2M_nn]
      _ ≤ (2 : ℤ) ^ (L - 3 * r₀) * 1 + |ξ₀| := by gcongr
      _ = (2 : ℤ) ^ (L - 3 * r₀) + |ξ₀| := by ring
  have hsmall : 160 * |(2 : ℤ) ^ (L - 3 * r₀) * q + ξ₀| ≤
      3 * (8 : ℤ) ^ r₀ * (2 : ℤ) ^ (L - 3 * r₀) := by
    have h192 : 160 * ((2 : ℤ) ^ (L - 3 * r₀) + |ξ₀|) ≤ 192 * (2 : ℤ) ^ (L - 3 * r₀) := by
      linarith only [hxi]
    have hmul : 192 * (2 : ℤ) ^ (L - 3 * r₀) ≤ 3 * (8 : ℤ) ^ r₀ * (2 : ℤ) ^ (L - 3 * r₀) :=
      mul_le_mul_of_nonneg_right h8r h2M_nn
    linarith only [htri, h192, hmul]
  exact ballot_cone_locks_small_q_inside_160_box hrt hrL hbal hsmall hs_eq

/-! ## 2. Deterministic Upward `v₃` Exhaustion on Valid Ballot Paths -/

lemma tiltedStepMat_ne_zero_valid {L r a a' : ℕ} (ξ : ZMod (2 ^ L))
    (hne : tiltedStepMat L ξ r a a' ≠ 0) :
    2 ^ (3 * (r + 1)) < 3 ^ a' ∧ a ≤ a' := by
  unfold tiltedStepMat at hne
  by_contra hnot
  apply hne
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases hc : blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a'
  · rcases hc with ⟨hv, rfl⟩
    unfold blockValid3 at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    have hpow : 2 ^ (3 * (r + 1)) < 3 ^ (a + bitWeight3 t.1 t.2.1 t.2.2) := by
      unfold bitWeight3
      simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc] using hv.2
    exact False.elim (hnot ⟨hpow, Nat.le_add_right _ _⟩)
  · simp [hc]

lemma v3_step_prod_pos_forces_valid_end {L : ℕ} (ξ : ZMod (2 ^ L)) :
    ∀ k r a : ℕ, ∀ ω : Fin k → Fin 4, 1 ≤ k →
      (∀ i : Fin k,
        tiltedStepMat L ξ (r + i.1) (pathA a ω i.1) (pathA a ω (i.1 + 1)) ≠ 0) →
      2 ^ (3 * (r + k)) < 3 ^ pathA a ω k
  | 0, _, _, _, hk1, _ => by omega
  | 1, r, a, ω, _, hne => by
      have h0 := hne 0
      simp only [Fin.val_zero, Nat.add_zero] at h0
      have hval := (tiltedStepMat_ne_zero_valid ξ h0).1
      simpa [Nat.add_assoc, pathA] using hval
  | k + 2, r, a, ω, _, hne => by
      have htail : ∀ i : Fin (k + 1),
          tiltedStepMat L ξ ((r + 1) + i.1)
            (pathA (a + (ω 0).1) (Fin.tail ω) i.1)
            (pathA (a + (ω 0).1) (Fin.tail ω) (i.1 + 1)) ≠ 0 := fun i => by
        have hsucc := hne ⟨i.1 + 1, by omega⟩
        simpa only [show (r + 1) + i.1 = r + (i.1 + 1) by omega, pathA_succ_apply] using hsucc
      have ih := v3_step_prod_pos_forces_valid_end ξ (k + 1) (r + 1) (a + (ω 0).1)
        (Fin.tail ω) (by omega) htail
      simpa only [show (r + 1) + (k + 1) = r + (k + 2) by omega, pathA_succ_apply] using ih

private lemma harmonicPot_pos_of_lt_cramer {r a : ℕ} (hpow : 2 ^ (3 * r) < 3 ^ a) :
    3 * cramerP0 * (r : ℝ) < (a : ℝ) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hc : cramerP0 * Real.log 3 = Real.log 2 := by unfold cramerP0; field_simp [hlog3.ne']
  have hl := Real.log_lt_log (by positivity) (by exact_mod_cast hpow : (2 : ℝ) ^ (3 * r) < (3 : ℝ) ^ a)
  rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl
  have h1 : (3 * cramerP0 * (r : ℝ)) * Real.log 3 < (a : ℝ) * Real.log 3 := by
    calc (3 * cramerP0 * (r : ℝ)) * Real.log 3 = 3 * (r : ℝ) * (cramerP0 * Real.log 3) := by ring
      _ = 3 * (r : ℝ) * Real.log 2 := by rw [hc]
      _ < (a : ℝ) * Real.log 3 := hl
  exact (mul_lt_mul_iff_left₀ hlog3).mp h1

lemma pathA_eq_add_sum :
    ∀ {k : ℕ} (a₀ : ℕ) (ω : Fin k → Fin 4),
      pathA a₀ ω k = a₀ + ∑ i : Fin k, (ω i).1
  | 0, a₀, _ => by simp [pathA]
  | k + 1, a₀, ω => by
      rw [pathA_succ_apply, pathA_eq_add_sum (a₀ + (ω 0).1) (Fin.tail ω), Fin.sum_univ_succ]
      have hsum : ∑ i : Fin k, (Fin.tail ω i).1 = ∑ i : Fin k, (ω i.succ).1 := rfl
      rw [hsum]; omega

private lemma tailPathSum_eq_zero_of_path_zero {L : ℕ} (ξ : ZMod (2 ^ L)) :
    ∀ (k r a : ℕ) (f : (Fin k → Fin 4) → ℝ),
      (∀ ω : Fin k → Fin 4,
        (∀ i : Fin k, tiltedStepMat L ξ (r + i.1) (pathA a ω i.1) (pathA a ω (i.1 + 1)) ≠ 0) →
        f ω = 0) →
      tailPathSum L ξ k r a f = 0
  | 0, r, a, f, hf => by
      simp only [tailPathSum]
      exact hf Fin.elim0 (fun i => Fin.elim0 i)
  | k + 1, r, a, f, hf => by
      simp only [tailPathSum]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases h0 : tiltedStepMat L ξ r a (a + b.1) = 0
      · simp [h0]
      · have ih := tailPathSum_eq_zero_of_path_zero ξ k (r + 1) (a + b.1)
          (fun ω => f (Fin.cons b ω)) (fun ω htail => by
            refine hf (Fin.cons b ω) fun i => ?_
            cases i using Fin.cases with
            | zero => simpa [pathA] using h0
            | succ j =>
                have hj := htail j
                simpa only [Fin.val_succ, show r + (j.1 + 1) = (r + 1) + j.1 by omega,
                  pathA_succ_apply, Fin.cons_zero, Fin.tail_cons] using hj)
        rw [ih, mul_zero]

/-- **Deterministic Upward `v₃` Exhaustion on Valid Ballot Paths (`Track 49A`):**
If `a₀ + v₃(|s₀|) ≤ 3 * p₀ * (r₀ + B)`, then:
1. No path `ω : Fin B → Fin 4` reaching a valid ballot endpoint (`2^(3*(r₀ + B)) < 3^(pathA a₀ ω B)`)
   can stay stubborn across `t ≤ B`;
2. Over `B + 3` slices (`r₀ + B + 3 ≤ L / 6`), the `greedyNSCount = 0` harmonic slice expectation
   vanishes identically. -/
theorem all_stubborn_ballot_v3_deterministic_extinction {L B r₀ a₀ : ℕ} (hB : 1 ≤ B)
    (hRB : r₀ + B ≤ L / 6) (ξ : ZMod (2 ^ L)) (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2))
    (hexh : ((a₀ + padicValNat 3 (srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)).natAbs : ℕ) : ℝ) ≤
      3 * cramerP0 * ((r₀ + B : ℕ) : ℝ)) :
    (∀ ω : Fin B → Fin 4, 2 ^ (3 * (r₀ + B)) < 3 ^ pathA a₀ ω B →
      ¬ (∀ t : ℕ, t ≤ B → IsStubbornState L ξ (r₀ + t) (pathA a₀ ω t))) ∧
    tailPathSum L ξ (B + 3) r₀ a₀
      (fun ω => if greedyNSCount L ξ (B + 3) r₀ a₀ ω = 0
        then harmonicPot (r₀ + B + 3) (pathA a₀ ω (B + 3)) else 0) = 0 := by
  have h1 : ∀ ω : Fin B → Fin 4, 2 ^ (3 * (r₀ + B)) < 3 ^ pathA a₀ ω B →
      ¬ (∀ t : ℕ, t ≤ B → IsStubbornState L ξ (r₀ + t) (pathA a₀ ω t)) := by
    intro ω hbal hall
    have hcap := (stubborn_b_step_one_sided_lower_strip_and_v3_cap (T := 0) ξ hξ hdist hRB ω hall).1
    have hlt := harmonicPot_pos_of_lt_cramer hbal
    rw [pathA_eq_add_sum] at hlt
    have hle_R : ((a₀ + ∑ i : Fin B, (ω i).1 : ℕ) : ℝ) ≤
        ((a₀ + padicValNat 3 (srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)).natAbs : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_left hcap a₀
    linarith only [hlt, hle_R, hexh]
  refine ⟨h1, ?_⟩
  refine tailPathSum_eq_zero_of_path_zero ξ (B + 3) r₀ a₀ _ fun ω hsteps => ?_
  by_cases hg0 : greedyNSCount L ξ (B + 3) r₀ a₀ ω = 0
  · exfalso
    let ω' : Fin B → Fin 4 := fun i => ω ⟨i.1, Nat.lt_add_right 3 i.isLt⟩
    have hstepsB : ∀ i : Fin B,
        tiltedStepMat L ξ (r₀ + i.1) (pathA a₀ ω' i.1) (pathA a₀ ω' (i.1 + 1)) ≠ 0 := fun i => by
      have hi := hsteps ⟨i.1, Nat.lt_add_right 3 i.isLt⟩
      have hpi : pathA a₀ ω' i.1 = pathA a₀ ω i.1 := pathA_take_eq B i.1 a₀ ω (by omega)
      have hpi1 : pathA a₀ ω' (i.1 + 1) = pathA a₀ ω (i.1 + 1) := pathA_take_eq B (i.1 + 1) a₀ ω (by omega)
      rwa [hpi, hpi1]
    have hbal : 2 ^ (3 * (r₀ + B)) < 3 ^ pathA a₀ ω' B :=
      v3_step_prod_pos_forces_valid_end ξ B r₀ a₀ ω' hB hstepsB
    have hall : ∀ t : ℕ, t ≤ B → IsStubbornState L ξ (r₀ + t) (pathA a₀ ω' t) := fun t ht => by
      rw [pathA_take_eq B t a₀ ω ht]
      exact greedyNSCount_eq_zero_implies_all_stubborn L ξ B r₀ a₀ ω hg0 t ht
    exact h1 ω' hbal hall
  · simp [hg0]

/-! ## 3. Greedy `3`-Spaced Doob Harmonic Supermartingale (`≤ harmonicPot r a`) -/

/-- Exact `3`-step non-stubborn Doob harmonic contraction factor `1 - 1 / 12150000`. -/
noncomputable def harmonicNSFactor : ℝ := 1 - 1 / 12150000

lemma harmonicNSFactor_pos : 0 < harmonicNSFactor := by unfold harmonicNSFactor; norm_num

lemma harmonicNSFactor_le_one : harmonicNSFactor ≤ 1 := by unfold harmonicNSFactor; norm_num

/-- One-step Doob harmonic supermartingale inequality over `Fin 4` transitions. -/
theorem tiltedStepMat_harmonic_step_le {L r a : ℕ} (ξ : ZMod (2 ^ L))
    (hval : (r = 0 ∧ a = 0) ∨ 2 ^ (3 * r) < 3 ^ a) :
    ∑ b : Fin 4, tiltedStepMat L ξ r a (a + b.1) * harmonicPot (r + 1) (a + b.1) ≤ harmonicPot r a := by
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
  have hp_pos : ∀ t : Bool × Bool × Bool, 0 < harmonicPot (r + 1) (a + bitWeight3 t.1 t.2.1 t.2.2) :=
    fun t => lt_trans (by norm_num)
      ((harmonicPot_valid_bounds (w := bitWeight3 t.1 t.2.1 t.2.2) hval).2.1)
  have hpt_sum : ∀ t : Bool × Bool × Bool,
      ∑ b : Fin 4, (if blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a + b.1
          then tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 else 0) * harmonicPot (r + 1) (a + b.1) =
        act t * harmonicPot (r + 1) (a + bitWeight3 t.1 t.2.1 t.2.2) := fun t => by
    have hbw4 : bitWeight3 t.1 t.2.1 t.2.2 < 4 := by
      unfold bitWeight3; cases t.1 <;> cases t.2.1 <;> cases t.2.2 <;> decide
    let bt : Fin 4 := ⟨bitWeight3 t.1 t.2.1 t.2.2, hbw4⟩
    rw [Finset.sum_eq_single bt]
    · by_cases hv : blockValid3 r a t.1 t.2.1 t.2.2 = true <;> simp [act, bt, hv]
    · intro b _ hne
      have hneq : bitWeight3 t.1 t.2.1 t.2.2 ≠ b.1 := fun h => hne (Fin.ext h.symm)
      simp [hneq]
    · intro h; exact absurd (Finset.mem_univ bt) h
  calc ∑ b : Fin 4, tiltedStepMat L ξ r a (a + b.1) * harmonicPot (r + 1) (a + b.1)
      = ∑ b : Fin 4, ∑ t : Bool × Bool × Bool,
          (if blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a + b.1
            then tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 else 0) * harmonicPot (r + 1) (a + b.1) := by
          refine Finset.sum_congr rfl fun b _ => ?_; unfold tiltedStepMat; rw [Finset.sum_mul]
    _ = ∑ t : Bool × Bool × Bool, act t * harmonicPot (r + 1) (a + bitWeight3 t.1 t.2.1 t.2.2) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ => hpt_sum t
    _ ≤ ∑ t : Bool × Bool × Bool, wC t * harmonicPot (r + 1) (a + bitWeight3 t.1 t.2.1 t.2.2) :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hact_le t) (hp_pos t).le
    _ = harmonicPot r a := cramer_cube_harmonic_martingale r a

private lemma tiltedThreeStepMat_sum_fin4_harmonic {L r a : ℕ} (ξ : ZMod (2 ^ L)) (ha : a ≤ 3 * r) :
    ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1), tiltedThreeStepMat L ξ r a a₃ * harmonicPot (r + 3) a₃ =
      ∑ b₀ : Fin 4, ∑ b₁ : Fin 4, ∑ b₂ : Fin 4,
        tiltedStepMat L ξ r a (a + b₀.1) *
          tiltedStepMat L ξ (r + 1) (a + b₀.1) (a + b₀.1 + b₁.1) *
          tiltedStepMat L ξ (r + 2) (a + b₀.1 + b₁.1) (a + b₀.1 + b₁.1 + b₂.1) *
          harmonicPot (r + 3) (a + b₀.1 + b₁.1 + b₂.1) := by
  unfold tiltedThreeStepMat; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a₁; rw [Finset.sum_comm]
  have h1 : ∀ a₁ ∈ Finset.range (3 * (r + 1) + 1),
      ∑ a₂ ∈ Finset.range (3 * (r + 2) + 1), ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1),
          tiltedStepMat L ξ r a a₁ * tiltedStepMat L ξ (r + 1) a₁ a₂ *
            tiltedStepMat L ξ (r + 2) a₂ a₃ * harmonicPot (r + 3) a₃ =
        tiltedStepMat L ξ r a a₁ *
          ∑ a₂ ∈ Finset.range (3 * (r + 2) + 1), tiltedStepMat L ξ (r + 1) a₁ a₂ *
            ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1), tiltedStepMat L ξ (r + 2) a₂ a₃ * harmonicPot (r + 3) a₃ := by
    intro a₁ _
    calc ∑ a₂ ∈ Finset.range (3 * (r + 2) + 1), ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1),
            tiltedStepMat L ξ r a a₁ * tiltedStepMat L ξ (r + 1) a₁ a₂ *
              tiltedStepMat L ξ (r + 2) a₂ a₃ * harmonicPot (r + 3) a₃
        = ∑ a₂ ∈ Finset.range (3 * (r + 2) + 1),
            (tiltedStepMat L ξ r a a₁ * tiltedStepMat L ξ (r + 1) a₁ a₂) *
              ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1), tiltedStepMat L ξ (r + 2) a₂ a₃ * harmonicPot (r + 3) a₃ := by
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₃ _ => by ring
      _ = tiltedStepMat L ξ r a a₁ *
            ∑ a₂ ∈ Finset.range (3 * (r + 2) + 1), tiltedStepMat L ξ (r + 1) a₁ a₂ *
              ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1), tiltedStepMat L ξ (r + 2) a₂ a₃ * harmonicPot (r + 3) a₃ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => by rw [mul_assoc]
  rw [Finset.sum_congr rfl h1, tiltedStepMat_sum_fin4_eq_range ξ ha]
  refine Finset.sum_congr rfl fun b₀ _ => ?_
  have ha1 : a + b₀.1 ≤ 3 * (r + 1) := by have := b₀.2; omega
  rw [tiltedStepMat_sum_fin4_eq_range ξ ha1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  have ha2 : a + b₀.1 + b₁.1 ≤ 3 * (r + 2) := by have := b₁.2; omega
  rw [tiltedStepMat_sum_fin4_eq_range ξ ha2, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₂ _ => by ring

private lemma tailPathSum_add_three_harm {L k r a : ℕ} (ξ : ZMod (2 ^ L))
    (f : (Fin (k + 3) → Fin 4) → ℝ) :
    tailPathSum L ξ (k + 3) r a f =
      ∑ b₀ : Fin 4, ∑ b₁ : Fin 4, ∑ b₂ : Fin 4,
        tiltedStepMat L ξ r a (a + b₀.1) *
          tiltedStepMat L ξ (r + 1) (a + b₀.1) (a + b₀.1 + b₁.1) *
          tiltedStepMat L ξ (r + 2) (a + b₀.1 + b₁.1) (a + b₀.1 + b₁.1 + b₂.1) *
          tailPathSum L ξ k (r + 3) (a + b₀.1 + b₁.1 + b₂.1)
            (fun ω => f (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω)))) := by
  let _hf := f
  simp only [tailPathSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₀ _ => Finset.sum_congr rfl fun b₁ _ =>
    Finset.sum_congr rfl fun b₂ _ => by ring

private lemma greedyNSCount_stubborn_cons_h {L k r a : ℕ} (ξ : ZMod (2 ^ L))
    (hns : ¬ IsStubbornState L ξ r a) (b₀ b₁ b₂ : Fin 4) (ω : Fin k → Fin 4) :
    greedyNSCount L ξ (k + 3) r a (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω))) =
      1 + greedyNSCount L ξ k (r + 3) (a + b₀.1 + b₁.1 + b₂.1) ω := by
  conv_lhs => unfold greedyNSCount
  simp only [hns, not_false_eq_true, ↓reduceIte]
  have h0 : (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω)) : Fin (k + 3) → Fin 4) 0 = b₀ := rfl
  have h1 : (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω)) : Fin (k + 3) → Fin 4) ⟨1, by omega⟩ = b₁ := rfl
  have h2 : (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω)) : Fin (k + 3) → Fin 4) ⟨2, by omega⟩ = b₂ := rfl
  have h3 : (fun i : Fin k => (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω)) : Fin (k + 3) → Fin 4) ⟨i.1 + 3, by omega⟩) = ω := by
    ext i; rfl
  rw [h0, h1, h2, h3]

/-- **Greedy `3`-Spaced Doob Harmonic Supermartingale (`Track 49A`):**
Across every suffix length `k` (`3 * (r + k) < L + 3` with `3 * (r + k) ≤ L` for `k ≥ 3` and
`a ≤ 3 * r` from a valid ballot start `(r = 0 ∧ a = 0) ∨ 2^(3r) < 3^a`),
`E[(1 - 1 / 12150000)^(-greedyNSCount) * harmonicPot(r + k, A_k)] ≤ harmonicPot r a`. -/
theorem greedy_three_spaced_harmonic_supermartingale_le (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ k r a : ℕ, 3 * (r + k) < L → a ≤ 3 * r →
      ((r = 0 ∧ a = 0) ∨ 2 ^ (3 * r) < 3 ^ a) →
      tailPathSum L ξ k r a (fun ω =>
        harmonicNSFactor ^ (-(greedyNSCount L ξ k r a ω : ℤ)) *
          harmonicPot (r + k) (pathA a ω k)) ≤ harmonicPot r a
  | 0, r, a, _, _, _ => by simp [tailPathSum, greedyNSCount, pathA]
  | 1, r, a, _, _, hval => by
      simp only [tailPathSum, greedyNSCount, Int.ofNat_zero, neg_zero, zpow_zero, one_mul]
      have hcon : ∑ b : Fin 4, tiltedStepMat L ξ r a (a + b.1) *
            harmonicPot (r + 1) (pathA a (Fin.cons b Fin.elim0) 1) =
          ∑ b : Fin 4, tiltedStepMat L ξ r a (a + b.1) * harmonicPot (r + 1) (a + b.1) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        have hpa : pathA a (Fin.cons b Fin.elim0) 1 = a + b.1 := rfl
        rw [hpa]
      rw [hcon]
      exact tiltedStepMat_harmonic_step_le ξ hval
  | 2, r, a, _, _, hval => by
      simp only [tailPathSum, greedyNSCount, Int.ofNat_zero, neg_zero, zpow_zero, one_mul]
      have hinner : ∀ b : Fin 4,
          tiltedStepMat L ξ r a (a + b.1) *
            ∑ b₁ : Fin 4, tiltedStepMat L ξ (r + 1) (a + b.1) (a + b.1 + b₁.1) *
              harmonicPot (r + 2) (pathA a (Fin.cons b (Fin.cons b₁ Fin.elim0)) 2) ≤
          tiltedStepMat L ξ r a (a + b.1) * harmonicPot (r + 1) (a + b.1) := fun b => by
        by_cases h0 : tiltedStepMat L ξ r a (a + b.1) = 0
        · simp [h0]
        · have hv1 := (tiltedStepMat_ne_zero_valid ξ h0).1
          have hs1 : ∑ b₁ : Fin 4, tiltedStepMat L ξ (r + 1) (a + b.1) (a + b.1 + b₁.1) *
                harmonicPot (r + 2) (pathA a (Fin.cons b (Fin.cons b₁ Fin.elim0)) 2) ≤
              harmonicPot (r + 1) (a + b.1) := by
            have hcon : ∑ b₁ : Fin 4, tiltedStepMat L ξ (r + 1) (a + b.1) (a + b.1 + b₁.1) *
                  harmonicPot (r + 2) (pathA a (Fin.cons b (Fin.cons b₁ Fin.elim0)) 2) =
                ∑ b₁ : Fin 4, tiltedStepMat L ξ (r + 1) (a + b.1) (a + b.1 + b₁.1) *
                  harmonicPot (r + 1 + 1) (a + b.1 + b₁.1) := by
              refine Finset.sum_congr rfl fun b₁ _ => ?_
              have hpa : pathA a (Fin.cons b (Fin.cons b₁ Fin.elim0)) 2 = a + b.1 + b₁.1 := rfl
              rw [hpa, show r + 2 = r + 1 + 1 by omega]
            rw [hcon]
            exact tiltedStepMat_harmonic_step_le ξ (Or.inr hv1)
          exact mul_le_mul_of_nonneg_left hs1 (tiltedStepMat_nonneg _ _ _ _ _)
      exact (Finset.sum_le_sum fun b _ => hinner b).trans (tiltedStepMat_harmonic_step_le ξ hval)
  | k + 3, r, a, hkL, ha, hval => by
      by_cases hns : ¬ IsStubbornState L ξ r a
      · rw [tailPathSum_add_three_harm]
        have hstep : ∑ b₀ : Fin 4, ∑ b₁ : Fin 4, ∑ b₂ : Fin 4,
              tiltedStepMat L ξ r a (a + b₀.1) *
                tiltedStepMat L ξ (r + 1) (a + b₀.1) (a + b₀.1 + b₁.1) *
                tiltedStepMat L ξ (r + 2) (a + b₀.1 + b₁.1) (a + b₀.1 + b₁.1 + b₂.1) *
                tailPathSum L ξ k (r + 3) (a + b₀.1 + b₁.1 + b₂.1) (fun ω =>
                  harmonicNSFactor ^ (-(greedyNSCount L ξ (k + 3) r a
                    (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω))) : ℤ)) *
                    harmonicPot (r + (k + 3)) (pathA a (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω))) (k + 3))) ≤
            harmonicNSFactor⁻¹ * ∑ b₀ : Fin 4, ∑ b₁ : Fin 4, ∑ b₂ : Fin 4,
              tiltedStepMat L ξ r a (a + b₀.1) *
                tiltedStepMat L ξ (r + 1) (a + b₀.1) (a + b₀.1 + b₁.1) *
                tiltedStepMat L ξ (r + 2) (a + b₀.1 + b₁.1) (a + b₀.1 + b₁.1 + b₂.1) *
                harmonicPot (r + 3) (a + b₀.1 + b₁.1 + b₂.1) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b₀ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b₂ _ => ?_
          let w₃ := tiltedStepMat L ξ r a (a + b₀.1) *
            tiltedStepMat L ξ (r + 1) (a + b₀.1) (a + b₀.1 + b₁.1) *
            tiltedStepMat L ξ (r + 2) (a + b₀.1 + b₁.1) (a + b₀.1 + b₁.1 + b₂.1)
          by_cases hw0 : tiltedStepMat L ξ (r + 2) (a + b₀.1 + b₁.1) (a + b₀.1 + b₁.1 + b₂.1) = 0
          · have : w₃ = 0 := by dsimp [w₃]; rw [hw0, mul_zero]
            change w₃ * _ ≤ harmonicNSFactor⁻¹ * (w₃ * _); rw [this]; simp
          · have hv3 := (tiltedStepMat_ne_zero_valid ξ hw0).1
            have hw_nn : 0 ≤ w₃ := mul_nonneg (mul_nonneg (tiltedStepMat_nonneg _ _ _ _ _)
              (tiltedStepMat_nonneg _ _ _ _ _)) (tiltedStepMat_nonneg _ _ _ _ _)
            have hcongr : ∀ ω : Fin k → Fin 4,
                harmonicNSFactor ^ (-(greedyNSCount L ξ (k + 3) r a
                  (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω))) : ℤ)) *
                  harmonicPot (r + (k + 3)) (pathA a (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω))) (k + 3)) ≤
                harmonicNSFactor⁻¹ *
                  (harmonicNSFactor ^ (-(greedyNSCount L ξ k (r + 3) (a + b₀.1 + b₁.1 + b₂.1) ω : ℤ)) *
                    harmonicPot (r + 3 + k) (pathA (a + b₀.1 + b₁.1 + b₂.1) ω k)) := fun ω => by
              have hpa : pathA a (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω))) (k + 3) =
                  pathA (a + b₀.1 + b₁.1 + b₂.1) ω k := by
                have h1 := pathA_add_three_apply a (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω))) k
                have htl : (fun i : Fin k => (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω)) : Fin (k + 3) → Fin 4) ⟨i.1 + 3, by omega⟩) = ω := by
                  ext i; rfl
                have h00 : (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω)) : Fin (k + 3) → Fin 4) 0 = b₀ := rfl
                have h01 : (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω)) : Fin (k + 3) → Fin 4) ⟨1, by omega⟩ = b₁ := rfl
                have h02 : (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω)) : Fin (k + 3) → Fin 4) ⟨2, by omega⟩ = b₂ := rfl
                rw [h00, h01, h02, htl] at h1
                simpa only [Nat.add_comm 3 k] using h1
              rw [hpa, greedyNSCount_stubborn_cons_h ξ hns b₀ b₁ b₂ ω, Nat.cast_add, Nat.cast_one, neg_add,
                zpow_add₀ harmonicNSFactor_pos.ne', zpow_neg_one, show r + (k + 3) = r + 3 + k by omega]
              have hmul_le : harmonicNSFactor⁻¹ *
                  (harmonicNSFactor ^ (-(greedyNSCount L ξ k (r + 3) (a + b₀.1 + b₁.1 + b₂.1) ω : ℤ)) *
                    harmonicPot (r + 3 + k) (pathA (a + b₀.1 + b₁.1 + b₂.1) ω k)) =
                  harmonicNSFactor ^ (-(greedyNSCount L ξ k (r + 3) (a + b₀.1 + b₁.1 + b₂.1) ω : ℤ)) *
                    harmonicNSFactor⁻¹ *
                    harmonicPot (r + 3 + k) (pathA (a + b₀.1 + b₁.1 + b₂.1) ω k) := by ring
              linarith only [hmul_le]
            have hle := tailPathSum_le_of_le L ξ k (r + 3) (a + b₀.1 + b₁.1 + b₂.1) _ _ hcongr
            rw [tailPathSum_const_mul] at hle
            have ha3 : a + b₀.1 + b₁.1 + b₂.1 ≤ 3 * (r + 3) := by
              have := b₀.2; have := b₁.2; have := b₂.2; omega
            have ih := greedy_three_spaced_harmonic_supermartingale_le L ξ k (r + 3)
              (a + b₀.1 + b₁.1 + b₂.1) (by omega) ha3 (Or.inr hv3)
            have hsub := hle.trans (mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr harmonicNSFactor_pos.le))
            calc w₃ * _ ≤ w₃ * (harmonicNSFactor⁻¹ * harmonicPot (r + 3) (a + b₀.1 + b₁.1 + b₂.1)) :=
                  mul_le_mul_of_nonneg_left hsub hw_nn
              _ = harmonicNSFactor⁻¹ * (w₃ * harmonicPot (r + 3) (a + b₀.1 + b₁.1 + b₂.1)) := by ring
        rw [← tiltedThreeStepMat_sum_fin4_harmonic ξ ha] at hstep
        have hcontr := non_stubborn_three_step_harmonic_contraction ξ (by omega : 3 * (r + 2) < L) ha hval hns
        have hcancel : harmonicNSFactor⁻¹ * (harmonicNSFactor * harmonicPot r a) = harmonicPot r a := by
          field_simp [harmonicNSFactor_pos.ne']
        exact hstep.trans ((mul_le_mul_of_nonneg_left hcontr (inv_nonneg.mpr harmonicNSFactor_pos.le)).trans_eq hcancel)
      · have hst : IsStubbornState L ξ r a := not_not.mp hns
        rw [tailPathSum]
        have hpt : ∀ b : Fin 4,
            tiltedStepMat L ξ r a (a + b.1) *
              tailPathSum L ξ (k + 2) (r + 1) (a + b.1) (fun ω =>
                harmonicNSFactor ^ (-(greedyNSCount L ξ (k + 3) r a (Fin.cons b ω) : ℤ)) *
                  harmonicPot (r + (k + 3)) (pathA a (Fin.cons b ω) (k + 3))) ≤
            tiltedStepMat L ξ r a (a + b.1) * harmonicPot (r + 1) (a + b.1) := fun b => by
          by_cases h0 : tiltedStepMat L ξ r a (a + b.1) = 0
          · simp [h0]
          · have hv1 := (tiltedStepMat_ne_zero_valid ξ h0).1
            have hcon : tailPathSum L ξ (k + 2) (r + 1) (a + b.1) (fun ω =>
                  harmonicNSFactor ^ (-(greedyNSCount L ξ (k + 3) r a (Fin.cons b ω) : ℤ)) *
                    harmonicPot (r + (k + 3)) (pathA a (Fin.cons b ω) (k + 3))) =
                tailPathSum L ξ (k + 2) (r + 1) (a + b.1) (fun ω =>
                  harmonicNSFactor ^ (-(greedyNSCount L ξ (k + 2) (r + 1) (a + b.1) ω : ℤ)) *
                    harmonicPot (r + 1 + (k + 2)) (pathA (a + b.1) ω (k + 2))) := by
              congr 1; ext ω
              rw [show greedyNSCount L ξ (k + 3) r a (Fin.cons b ω) =
                    greedyNSCount L ξ (k + 2) (r + 1) (a + b.1) ω by
                  conv_lhs => unfold greedyNSCount
                  simp only [hst, not_true_eq_false, ↓reduceIte, Fin.cons_zero, Fin.tail_cons],
                pathA_succ_apply, Fin.cons_zero, Fin.tail_cons,
                show r + (k + 3) = r + 1 + (k + 2) by omega]
            rw [hcon]
            exact mul_le_mul_of_nonneg_left
              (greedy_three_spaced_harmonic_supermartingale_le L ξ (k + 2) (r + 1) (a + b.1)
                (by omega) (by have := b.2; omega) (Or.inr hv1))
              (tiltedStepMat_nonneg _ _ _ _ _)
        exact (Finset.sum_le_sum fun b _ => hpt b).trans (tiltedStepMat_harmonic_step_le ξ hval)
decreasing_by all_goals omega

end CollatzAnalytic.BallotConeBoxLockAndDeterministicV3ExhaustionBase

-- APAF Bioinformatics | BallotConeBoxLockAndDeterministicV3ExhaustionBase.lean | Approved | 2026-12-13
