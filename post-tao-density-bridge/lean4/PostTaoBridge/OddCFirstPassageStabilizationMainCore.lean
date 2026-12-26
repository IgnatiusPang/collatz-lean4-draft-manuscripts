/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.ThreeAdicEntropyCalculusBase
import PostTaoBridge.SuperOrliczStepDecay
import PostTaoBridge.OddCFirstPassageFineOscTailCore

/-!
# Odd-`c` First-Passage Stabilisation Closure (`1A-ii` Phase 4 / `#253`)

Completes Track `1A-ii` by porting `FirstPassageStabilizationMain.lean` into `PostTaoBridge`
for arbitrary odd `c ≥ 1, 3 ∤ c`, deriving `syracIterDist_fine_scale_osc_decay` directly
from `SuperOrliczStepDecay.twisted_liftDiffC_l1_inv_pow_decay` evaluated at `θ = 0` (zero
cross-repo `CollatzAnalytic` imports), and discharging `SyracuseFirstPassageStabilizationC c`
and `TaoTheorem13HarmonicC (c : ℤ)` from `AllLevelTwistedFourierDecay`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCFirstPassageStabilizationMainCore

open scoped BigOperators
open Filter
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.SuperOrliczStepDecay
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCLogAveragingPassOptBase
open PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore
open PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
open PostTaoBridge.OddCFirstPassageShellBadTailCore
open PostTaoBridge.OddCFirstPassageNoneTailCore
open PostTaoBridge.OddCFirstPassageCoarseCouplingCore
open PostTaoBridge.OddCFirstPassageBadTrajAndInteriorCore
open PostTaoBridge.OddCFirstPassageTrajGoodBackwardCore
open PostTaoBridge.OddCFirstPassageFineOscillationCore
open PostTaoBridge.OddCFirstPassageFineOscTailCore

noncomputable section

/-! ## 1. Fine-Scale Oscillation Decay at `θ = 0` (Self-Contained) -/

private theorem syrTwistedDist_zero_eq_syracIterDist (k : ℕ) (w : ZMod (3 ^ k)) :
    syrTwistedDist k 0 w = ((syracIterDist k k w : ℝ) : ℂ) := by
  have := neZero_three_pow k
  unfold syrTwistedDist syracIterDist
  refine (geomTupleExpect_congr_len k _
    (fun l => ((if syracIterOffset (halfMod3Pow k) l = w then (1 : ℝ) else 0 : ℝ) : ℂ))
    fun _ _ _ => by split_ifs <;> simp).trans ?_
  exact geomTupleExpect_ofReal k 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> norm_num

private theorem syracIterDist_step_diff_eq (j : ℕ) (w : ZMod (3 ^ (j + 1))) :
    |syracIterDist (j + 1) (j + 1) w -
        (1 / 3 : ℝ) * syracIterDist j j (projMod3Pow (j + 1) j (Nat.le_succ j) w)| =
      ‖syrTwistedDist (j + 1) 0 w -
        (1 / 3 : ℂ) * twistedStepChar 0 *
          syrTwistedDist j 0 (projMod3Pow (j + 1) j (Nat.le_succ j) w)‖ := by
  rw [syrTwistedDist_zero_eq_syracIterDist, syrTwistedDist_zero_eq_syracIterDist,
    twistedStepChar_zero, mul_one]
  have hcast : (syrTwistedDist (j + 1) 0 w) = ((syracIterDist (j + 1) (j + 1) w : ℝ) : ℂ) :=
    syrTwistedDist_zero_eq_syracIterDist _ _
  clear hcast
  rw [show ((syracIterDist (j + 1) (j + 1) w : ℝ) : ℂ) -
        (1 / 3 : ℂ) * ((syracIterDist j j (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℝ) : ℂ) =
      ((syracIterDist (j + 1) (j + 1) w -
          (1 / 3 : ℝ) * syracIterDist j j (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℝ) : ℂ)
      by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]

private theorem sum_projMod3Pow_fibre {a b : ℕ} (hab : a ≤ b) (f : ZMod (3 ^ a) → ℝ) :
    have := neZero_three_pow b; have := neZero_three_pow a
    ∑ w : ZMod (3 ^ b), f (projMod3Pow b a hab w) = (3 : ℝ) ^ (b - a) * ∑ u : ZMod (3 ^ a), f u := by
  have := neZero_three_pow b; have := neZero_three_pow a
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab; subst ha0
    simp [projMod3Pow]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · simp [projMod3Pow]
    · have hak : a ≤ k := Nat.lt_succ_iff.mp hlt
      have : NeZero (3 ^ k) := neZero_three_pow k
      have hcomp : ∀ w : ZMod (3 ^ (k + 1)),
          projMod3Pow (k + 1) a hab w =
            projMod3Pow k a hak (projMod3Pow (k + 1) k (Nat.le_succ k) w) := fun w => by
        unfold projMod3Pow
        exact (RingHom.congr_fun
          (ZMod.castHom_comp (Nat.pow_dvd_pow 3 hak) (Nat.pow_dvd_pow 3 (Nat.le_succ k))) w).symm
      simp_rw [hcomp]
      have hstep : ∑ w : ZMod (3 ^ (k + 1)), f (projMod3Pow k a hak (projMod3Pow (k + 1) k (Nat.le_succ k) w)) =
          (3 : ℝ) * ∑ v : ZMod (3 ^ k), f (projMod3Pow k a hak v) := by
        rw [PostTaoBridge.ThreeAdicEntropyCalculusBase.sum_zmod_succ_eq_tritLift3 k
          (fun w => f (projMod3Pow k a hak (projMod3Pow (k + 1) k (Nat.le_succ k) w))), Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hproj_lift : ∀ t : Fin 3,
            projMod3Pow (k + 1) k (Nat.le_succ k) (PostTaoBridge.ThreeAdicEntropyCalculusBase.tritLift3 k u t) = u :=
          fun t => by
            apply ZMod.val_injective
            unfold projMod3Pow
            rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast,
              PostTaoBridge.ThreeAdicEntropyCalculusBase.tritLift3_val,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt u)]
        rw [hproj_lift 0, hproj_lift 1, hproj_lift 2]; ring
      rw [hstep, ih hak (neZero_three_pow k), show k + 1 - a = (k - a) + 1 by omega, pow_succ']; ring

private theorem sum_telescoping_inv_sq_le_one {k₀ k₁ : ℕ} (hk0 : 1 ≤ k₀) (hk01 : k₀ ≤ k₁) :
    ∑ j ∈ Finset.Ico k₀ k₁, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
  have hterm : ∀ j ∈ Finset.Ico k₀ k₁,
      (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) ≤ (1 : ℝ) / (j : ℝ) - (1 : ℝ) / ((j + 1 : ℕ) : ℝ) :=
    fun j hj => by
      have hj1 : 1 ≤ j := le_trans hk0 (Finset.mem_Ico.mp hj).1
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
      have heq : (1 : ℝ) / (j : ℝ) - (1 : ℝ) / ((j + 1 : ℕ) : ℝ) =
          1 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
        field_simp [hj_pos.ne', hj1_pos.ne']; push_cast; ring
      rw [heq]; refine one_div_le_one_div_of_le (mul_pos hj_pos hj1_pos) ?_
      rw [sq]; exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hj1_pos.le
  have htel : ∀ n : ℕ, ∑ j ∈ Finset.Ico k₀ (k₀ + n),
      ((1 : ℝ) / (j : ℝ) - (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) =
      (1 : ℝ) / (k₀ : ℝ) - (1 : ℝ) / ((k₀ + n : ℕ) : ℝ) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show k₀ + (n + 1) = (k₀ + n) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : k₀ ≤ k₀ + n), ih]; ring
  calc ∑ j ∈ Finset.Ico k₀ k₁, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2)
      ≤ ∑ j ∈ Finset.Ico k₀ k₁, ((1 : ℝ) / (j : ℝ) - (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (1 : ℝ) / (k₀ : ℝ) - (1 : ℝ) / (k₁ : ℝ) := by
        simpa [Nat.add_sub_cancel' hk01] using htel (k₁ - k₀)
    _ ≤ (1 : ℝ) / (k₀ : ℝ) := by linarith [show (0 : ℝ) ≤ (1 : ℝ) / (k₁ : ℝ) by positivity]
    _ ≤ 1 := div_le_one_of_le₀ (show (1 : ℝ) ≤ (k₀ : ℝ) by exact_mod_cast hk0) (by positivity)

/-- Fine-scale oscillation decay derived directly from `AllLevelTwistedFourierDecay` via
`SuperOrliczStepDecay.twisted_liftDiffC_l1_inv_pow_decay` at `θ = 0`. -/
theorem syracIterDist_fine_scale_osc_decay (hdec_all : AllLevelTwistedFourierDecay) (p_deg : ℕ) :
    ∃ C_osc : ℝ, 0 < C_osc ∧ ∀ k₀ k₁ m : ℕ, 1 ≤ k₀ → ∀ (hk01 : k₀ ≤ k₁), k₁ ≤ m →
      (have := neZero_three_pow k₁; have := neZero_three_pow k₀
       ∑ w : ZMod (3 ^ k₁),
         |syracIterDist m k₁ w - 1 / (3 : ℝ) ^ (k₁ - k₀) *
           syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)| ≤
         C_osc * (k₀ : ℝ) ^ (-(p_deg : ℝ))) := by
  obtain ⟨C_step, hC_pos, hstep⟩ := twisted_liftDiffC_l1_inv_pow_decay hdec_all (p_deg + 2)
  refine ⟨C_step, hC_pos, fun k₀ k₁ m hk0 hk01 hkm => ?_⟩
  have : NeZero (3 ^ k₁) := neZero_three_pow k₁
  have : NeZero (3 ^ k₀) := neZero_three_pow k₀
  have hrew_m1 : ∀ w : ZMod (3 ^ k₁), syracIterDist m k₁ w = syracIterDist k₁ k₁ w :=
    fun w => syracIterDist_eq_of_le hkm w
  have hrew_m0 : ∀ w : ZMod (3 ^ k₁),
      syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w) =
        syracIterDist k₀ k₀ (projMod3Pow k₁ k₀ hk01 w) :=
    fun w => syracIterDist_eq_of_le (hk01.trans hkm) _
  simp_rw [hrew_m1, hrew_m0]
  let projOpt (b a : ℕ) (w : ZMod (3 ^ b)) : ZMod (3 ^ a) :=
    if h : a ≤ b then projMod3Pow b a h w else 0
  have htel_step : ∀ d : ℕ, ∀ (w : ZMod (3 ^ (k₀ + d))),
      |syracIterDist (k₀ + d) (k₀ + d) w -
        1 / (3 : ℝ) ^ d * syracIterDist k₀ k₀ (projMod3Pow (k₀ + d) k₀ (Nat.le_add_right _ _) w)| ≤
      ∑ j ∈ Finset.Ico k₀ (k₀ + d),
        (1 / (3 : ℝ) ^ ((k₀ + d) - (j + 1))) *
          |syracIterDist (j + 1) (j + 1) (projOpt (k₀ + d) (j + 1) w) -
            (1 / 3 : ℝ) * syracIterDist j j (projOpt (k₀ + d) j w)| := fun d => by
    induction d with
    | zero => intro w; simp [projMod3Pow]
    | succ d ih =>
      intro w
      set k := k₀ + d
      have : NeZero (3 ^ (k + 1)) := neZero_three_pow (k + 1)
      have : NeZero (3 ^ k) := neZero_three_pow k
      have hproj_k : projMod3Pow (k + 1) k₀ (Nat.le_trans (Nat.le_add_right k₀ d) (Nat.le_succ _)) w =
          projMod3Pow k k₀ (Nat.le_add_right _ _) (projMod3Pow (k + 1) k (Nat.le_succ k) w) := by
        unfold projMod3Pow
        exact (RingHom.congr_fun
          (ZMod.castHom_comp (Nat.pow_dvd_pow 3 (Nat.le_add_right k₀ d))
            (Nat.pow_dvd_pow 3 (Nat.le_succ k))) w).symm
      have htri : |syracIterDist (k + 1) (k + 1) w -
            1 / (3 : ℝ) ^ (d + 1) * syracIterDist k₀ k₀
              (projMod3Pow (k + 1) k₀ (Nat.le_trans (Nat.le_add_right k₀ d) (Nat.le_succ _)) w)| ≤
          |syracIterDist (k + 1) (k + 1) w -
            (1 / 3 : ℝ) * syracIterDist k k (projMod3Pow (k + 1) k (Nat.le_succ k) w)| +
          (1 / 3 : ℝ) * |syracIterDist k k (projMod3Pow (k + 1) k (Nat.le_succ k) w) -
            1 / (3 : ℝ) ^ d * syracIterDist k₀ k₀
              (projMod3Pow k k₀ (Nat.le_add_right _ _) (projMod3Pow (k + 1) k (Nat.le_succ k) w))| := by
        have h1 : syracIterDist (k + 1) (k + 1) w -
            1 / (3 : ℝ) ^ (d + 1) * syracIterDist k₀ k₀
              (projMod3Pow (k + 1) k₀ (Nat.le_trans (Nat.le_add_right k₀ d) (Nat.le_succ _)) w) =
          (syracIterDist (k + 1) (k + 1) w -
            (1 / 3 : ℝ) * syracIterDist k k (projMod3Pow (k + 1) k (Nat.le_succ k) w)) +
          (1 / 3 : ℝ) * (syracIterDist k k (projMod3Pow (k + 1) k (Nat.le_succ k) w) -
            1 / (3 : ℝ) ^ d * syracIterDist k₀ k₀
              (projMod3Pow k k₀ (Nat.le_add_right _ _) (projMod3Pow (k + 1) k (Nat.le_succ k) w))) := by
          rw [hproj_k, pow_succ']; ring
        rw [h1]
        exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)])
      have hih := ih (projMod3Pow (k + 1) k (Nat.le_succ k) w)
      change |syracIterDist (k + 1) (k + 1) w -
          1 / (3 : ℝ) ^ (d + 1) * syracIterDist k₀ k₀
            (projMod3Pow (k + 1) k₀ (Nat.le_trans (Nat.le_add_right k₀ d) (Nat.le_succ _)) w)| ≤
        ∑ j ∈ Finset.Ico k₀ (k + 1),
          (1 / (3 : ℝ) ^ ((k + 1) - (j + 1))) *
            |syracIterDist (j + 1) (j + 1) (projOpt (k + 1) (j + 1) w) -
              (1 / 3 : ℝ) * syracIterDist j j (projOpt (k + 1) j w)|
      rw [Finset.sum_Ico_succ_top (by omega : k₀ ≤ k)]
      have hself : projOpt (k + 1) (k + 1) w = w := by
        dsimp [projOpt]; rw [dite_eq_left le_rfl]; unfold projMod3Pow; simp
      have hprev : projOpt (k + 1) k w = projMod3Pow (k + 1) k (Nat.le_succ k) w := by
        dsimp [projOpt]; rw [dite_eq_left (Nat.le_succ k)]
      have hsum_eq : ∑ j ∈ Finset.Ico k₀ k, (1 / (3 : ℝ) ^ (k + 1 - (j + 1))) *
            |syracIterDist (j + 1) (j + 1) (projOpt (k + 1) (j + 1) w) -
              (1 / 3 : ℝ) * syracIterDist j j (projOpt (k + 1) j w)| =
          (1 / 3 : ℝ) * ∑ j ∈ Finset.Ico k₀ k, (1 / (3 : ℝ) ^ (k - (j + 1))) *
            |syracIterDist (j + 1) (j + 1) (projOpt k (j + 1) (projMod3Pow (k + 1) k (Nat.le_succ k) w)) -
              (1 / 3 : ℝ) * syracIterDist j j (projOpt k j (projMod3Pow (k + 1) k (Nat.le_succ k) w))| := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j + 1 ≤ k := (Finset.mem_Ico.mp hj).2
        have hp1 : projOpt (k + 1) (j + 1) w =
            projOpt k (j + 1) (projMod3Pow (k + 1) k (Nat.le_succ k) w) := by
          dsimp [projOpt]; rw [dite_eq_left (by omega), dite_eq_left hjk]
          unfold projMod3Pow
          exact (RingHom.congr_fun
            (ZMod.castHom_comp (Nat.pow_dvd_pow 3 hjk) (Nat.pow_dvd_pow 3 (Nat.le_succ k))) w).symm
        have hp0 : projOpt (k + 1) j w =
            projOpt k j (projMod3Pow (k + 1) k (Nat.le_succ k) w) := by
          dsimp [projOpt]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]
          unfold projMod3Pow
          exact (RingHom.congr_fun
            (ZMod.castHom_comp (Nat.pow_dvd_pow 3 (by omega : j ≤ k))
              (Nat.pow_dvd_pow 3 (Nat.le_succ k))) w).symm
        rw [hp1, hp0, show k + 1 - (j + 1) = (k - (j + 1)) + 1 by omega, pow_succ']; ring
      have htop : (1 / (3 : ℝ) ^ (k + 1 - (k + 1))) = 1 := by simp
      rw [hsum_eq, htop, one_mul, hself, hprev]
      linarith [htri, mul_le_mul_of_nonneg_left hih (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have hsum_d : ∀ d : ℕ, ∑ w : ZMod (3 ^ (k₀ + d)),
      |syracIterDist (k₀ + d) (k₀ + d) w -
        1 / (3 : ℝ) ^ d * syracIterDist k₀ k₀ (projMod3Pow (k₀ + d) k₀ (Nat.le_add_right _ _) w)| ≤
      C_step * (k₀ : ℝ) ^ (-(p_deg : ℝ)) := fun d => by
    have h1 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => htel_step d w
    rw [Finset.sum_comm] at h1
    have h2 : ∑ j ∈ Finset.Ico k₀ (k₀ + d), ∑ w : ZMod (3 ^ (k₀ + d)),
        (1 / (3 : ℝ) ^ ((k₀ + d) - (j + 1))) *
          |syracIterDist (j + 1) (j + 1) (projOpt (k₀ + d) (j + 1) w) -
            (1 / 3 : ℝ) * syracIterDist j j (projOpt (k₀ + d) j w)| ≤
        ∑ j ∈ Finset.Ico k₀ (k₀ + d), C_step / (((j + 1 : ℕ) : ℝ) ^ (p_deg + 2)) :=
      Finset.sum_le_sum fun j hj => by
        have hjd : j + 1 ≤ k₀ + d := (Finset.mem_Ico.mp hj).2
        have : NeZero (3 ^ (j + 1)) := neZero_three_pow (j + 1)
        have hp1 : ∀ w : ZMod (3 ^ (k₀ + d)),
            projOpt (k₀ + d) (j + 1) w = projMod3Pow (k₀ + d) (j + 1) hjd w := fun w => by
          dsimp [projOpt]; rw [dite_eq_left hjd]
        have hp0 : ∀ w : ZMod (3 ^ (k₀ + d)),
            projOpt (k₀ + d) j w =
              projMod3Pow (j + 1) j (Nat.le_succ j) (projMod3Pow (k₀ + d) (j + 1) hjd w) := fun w => by
          dsimp [projOpt]; rw [dite_eq_left (by omega)]
          unfold projMod3Pow
          exact (RingHom.congr_fun
            (ZMod.castHom_comp (Nat.pow_dvd_pow 3 (Nat.le_succ j)) (Nat.pow_dvd_pow 3 hjd)) w).symm
        rw [← Finset.mul_sum]; simp_rw [hp1, hp0]
        have hf := sum_projMod3Pow_fibre hjd
          (fun u : ZMod (3 ^ (j + 1)) =>
            |syracIterDist (j + 1) (j + 1) u -
              (1 / 3 : ℝ) * syracIterDist j j (projMod3Pow (j + 1) j (Nat.le_succ j) u)|)
        dsimp only at hf; rw [hf, ← mul_assoc]
        have hcan : (1 / (3 : ℝ) ^ ((k₀ + d) - (j + 1))) * (3 : ℝ) ^ ((k₀ + d) - (j + 1)) = 1 := by
          field_simp [(by positivity : (3 : ℝ) ^ ((k₀ + d) - (j + 1)) ≠ 0)]
        rw [hcan, one_mul]; simp_rw [syracIterDist_step_diff_eq]
        exact hstep 0 j
    have h3 : ∑ j ∈ Finset.Ico k₀ (k₀ + d), C_step / (((j + 1 : ℕ) : ℝ) ^ (p_deg + 2)) ≤
        C_step * (k₀ : ℝ) ^ (-(p_deg : ℝ)) := by
      have hk0_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr hk0
      have hsub : ∀ j ∈ Finset.Ico k₀ (k₀ + d),
          C_step / (((j + 1 : ℕ) : ℝ) ^ (p_deg + 2)) ≤
            (C_step * (k₀ : ℝ) ^ (-(p_deg : ℝ))) * (1 / (((j + 1 : ℕ) : ℝ) ^ 2)) := fun j hj => by
        have hjk0 : k₀ ≤ j := (Finset.mem_Ico.mp hj).1
        have hk0j : (k₀ : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k₀ ≤ j + 1)
        have hp_le : (k₀ : ℝ) ^ p_deg ≤ ((j + 1 : ℕ) : ℝ) ^ p_deg := pow_le_pow_left₀ hk0_pos.le hk0j p_deg
        rw [show ((j + 1 : ℕ) : ℝ) ^ (p_deg + 2) = ((j + 1 : ℕ) : ℝ) ^ p_deg * ((j + 1 : ℕ) : ℝ) ^ 2 by
          rw [pow_add], Real.rpow_neg hk0_pos.le, Real.rpow_natCast]
        calc C_step / (((j + 1 : ℕ) : ℝ) ^ p_deg * ((j + 1 : ℕ) : ℝ) ^ 2)
            ≤ C_step / ((k₀ : ℝ) ^ p_deg * ((j + 1 : ℕ) : ℝ) ^ 2) :=
              div_le_div_of_nonneg_left hC_pos.le (by positivity)
                (mul_le_mul_of_nonneg_right hp_le (by positivity))
          _ = _ := by field_simp [(by positivity : (k₀ : ℝ) ^ p_deg ≠ 0),
              (by positivity : ((j + 1 : ℕ) : ℝ) ^ 2 ≠ 0)]
      calc _ ≤ ∑ j ∈ Finset.Ico k₀ (k₀ + d),
              (C_step * (k₀ : ℝ) ^ (-(p_deg : ℝ))) * (1 / (((j + 1 : ℕ) : ℝ) ^ 2)) :=
            Finset.sum_le_sum hsub
        _ = (C_step * (k₀ : ℝ) ^ (-(p_deg : ℝ))) *
              ∑ j ∈ Finset.Ico k₀ (k₀ + d), (1 / (((j + 1 : ℕ) : ℝ) ^ 2)) := (Finset.mul_sum ..).symm
        _ ≤ (C_step * (k₀ : ℝ) ^ (-(p_deg : ℝ))) * 1 :=
            mul_le_mul_of_nonneg_left (sum_telescoping_inv_sq_le_one hk0 (Nat.le_add_right _ _)) (by positivity)
        _ = _ := mul_one _
    exact le_trans h1 (le_trans h2 h3)
  rcases Nat.exists_eq_add_of_le hk01 with ⟨d, rfl⟩
  simpa [Nat.add_sub_cancel_left] using hsum_d d

private theorem projMod3Pow_mulOddCEquiv_symm {c k₀ k₁ : ℕ} (hc3 : c % 3 ≠ 0) (hk : k₀ ≤ k₁)
    (u : ℕ) :
    have := neZero_three_pow k₁; have := neZero_three_pow k₀
    projMod3Pow k₁ k₀ hk ((mulOddCEquiv (c : ℤ) k₁ (by omega)).symm (u : ZMod (3 ^ k₁))) =
      (mulOddCEquiv (c : ℤ) k₀ (by omega)).symm (u : ZMod (3 ^ k₀)) := by
  have := neZero_three_pow k₁; have := neZero_three_pow k₀
  apply (mulOddCEquiv (c : ℤ) k₀ (by omega)).injective
  rw [Equiv.apply_symm_apply]
  change ((c : ℤ) : ZMod (3 ^ k₀)) *
      projMod3Pow k₁ k₀ hk ((mulOddCEquiv (c : ℤ) k₁ (by omega)).symm (u : ZMod (3 ^ k₁))) =
    (u : ZMod (3 ^ k₀))
  have hc_map : projMod3Pow k₁ k₀ hk ((c : ℤ) : ZMod (3 ^ k₁)) = ((c : ℤ) : ZMod (3 ^ k₀)) := by
    unfold projMod3Pow; exact map_intCast _ _
  have hu_map : projMod3Pow k₁ k₀ hk (u : ZMod (3 ^ k₁)) = (u : ZMod (3 ^ k₀)) := by
    unfold projMod3Pow; exact map_natCast _ _
  rw [← hc_map, ← map_mul]
  change projMod3Pow k₁ k₀ hk
      ((mulOddCEquiv (c : ℤ) k₁ (by omega))
        ((mulOddCEquiv (c : ℤ) k₁ (by omega)).symm (u : ZMod (3 ^ k₁)))) = _
  rw [Equiv.apply_symm_apply, hu_map]

/-! ## 2. Steps 4, 5, 6 & Main Closure -/

open Classical in
private theorem sumCoarseC_step4_le {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {x Y C_osc : ℝ} (hC_osc_pos : 0 < C_osc)
    (hosc : ∀ k₀ k₁ m : ℕ, 1 ≤ k₀ → ∀ (hk01 : k₀ ≤ k₁), k₁ ≤ m →
      (have := neZero_three_pow k₁; have := neZero_three_pow k₀
       ∑ w : ZMod (3 ^ k₁),
         |syracIterDist m k₁ w - 1 / (3 : ℝ) ^ (k₁ - k₀) *
           syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)| ≤
         C_osc * (k₀ : ℝ) ^ (-((40 : ℕ) : ℝ))))
    (hx : X₀_stab_c c ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    let B := ⌊x⌋₊; let L := Nat.log 2 B; let k_c := tk_coarse L
    let a := ⌈Y⌉₊; let b := ⌈Y ^ α_stab⌉₊
    ∑ z ∈ Finset.Icc 0 B,
      |sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab -
        sumCoarseTC_osc c B a b L k_c z hc3 / oddShellWeight Y α_stab| ≤
      ((8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc * 2) * (Real.log x) ^ (-c_stab) := by
  intro B L k_c a b; set M := tM_max L
  have hx0 : X₀_stab ≤ x := le_trans (X₀_stab_le_X₀_stab_c c) hx
  have hf := two_pow_32_shell_facts hx0 hY_lo hY_hi; dsimp only at hf
  obtain ⟨hc_L, hL, _, _⟩ := c_shell_log_facts hx
  have hY2 : 2 ≤ Y := hf.2.2.1; have hgap : a + 4 ≤ b := hf.2.2.2.1
  have hw_pos : 0 < oddShellWeight Y α_stab := oddShellWeight_pos hY2 (by omega)
  have hw_ge1 : 1 ≤ oddShellWeight Y α_stab := by
    have : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith [(oddShellWeight_shell_ge hx0 hY_lo hY_hi).1]
  have hL_r_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by have hLg : 2 ^ 32 ≤ L := hL; omega)
  have hM_le_L : M ≤ L := by dsimp [M, tM_max]; have := Nat.mul_div_le L 33; omega
  have hk_pos : 1 ≤ k_c := by have hLg : 2 ^ 32 ≤ L := hL; dsimp [k_c, tk_coarse]; omega
  have hk_lt_L : L ≤ 201 * k_c := by
    have hLg : 2 ^ 32 ≤ L := hL
    have h1 : L ≤ 200 * k_c + 199 := by
      dsimp [k_c, tk_coarse]; have := Nat.lt_div_mul_add (by decide : 0 < 200) (a := L); omega
    have h2 : 200 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
    omega
  have h2tt_le : (2 : ℝ) ^ tt_log L ≤ 8 * (L : ℝ) := by
    have : 2 ^ Nat.log 2 (L + 2) ≤ L + 2 := Nat.pow_log_le_self 2 (by omega)
    have hnat_eq : 2 ^ tt_log L = 4 * 2 ^ Nat.log 2 (L + 2) := by
      dsimp [tt_log]; rw [pow_add]; ring
    have hL2 : 2 ≤ L := by have hLg : 2 ^ 32 ≤ L := hL; omega
    exact_mod_cast le_trans (by omega : 2 ^ tt_log L ≤ 4 * (L + 2)) (by omega : 4 * (L + 2) ≤ 8 * L)
  have h2D_le : (2 : ℝ) ^ tD_jump L ≤ (8 : ℝ) ^ 20 * (L : ℝ) ^ 20 := by
    dsimp [tD_jump]; rw [mul_comm 20, pow_mul]
    calc ((2 : ℝ) ^ tt_log L) ^ 20 ≤ (8 * (L : ℝ)) ^ 20 := pow_le_pow_left₀ (by positivity) h2tt_le 20
      _ = _ := mul_pow _ _ 20
  have herr_m : ∀ m' ∈ Finset.Icc (k_c + 1) M,
      ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinsetC c B z hc3,
        ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) *
          |(have := neZero_three_pow m';
            syracIterDist m' m' ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')))) -
            (1 / (3 : ℝ) ^ (m' - k_c)) *
              (have := neZero_three_pow k_c;
                syracIterDist k_c k_c ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c))))| ≤
        2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ))) := fun m' hm' => by
    rcases Finset.mem_Icc.mp hm' with ⟨hm_lo, hm_hi⟩
    have hmk : k_c ≤ m' := by omega
    have : NeZero (3 ^ m') := neZero_three_pow m'; have : NeZero (3 ^ k_c) := neZero_three_pow k_c
    let baseErr : ZMod (3 ^ m') → ℝ := fun w =>
      |syracIterDist m' m' w - (1 / (3 : ℝ) ^ (m' - k_c)) *
        syracIterDist m' k_c (projMod3Pow m' k_c hmk w)|
    let errFun : ZMod (3 ^ m') → ℝ := fun u => baseErr ((mulOddCEquiv (c : ℤ) m' (by omega)).symm u)
    have heq_osc : ∀ z l₁,
        |syracIterDist m' m' ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m'))) -
          (1 / (3 : ℝ) ^ (m' - k_c)) *
            syracIterDist k_c k_c ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c)))| =
          errFun ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) := fun z l₁ => by
      dsimp [errFun, baseErr]
      rw [projMod3Pow_mulOddCEquiv_symm hc3 hmk (zMidOfC c L z l₁), syracIterDist_eq_of_le hmk]
    simp_rw [heq_osc]
    have hsz := sum_z_l1_zmid_error_le_odd_c hc_odd hc3 hL hc_L hm_hi errFun (fun _ => abs_nonneg _)
    dsimp only at hsz
    rw [Equiv.sum_comp (mulOddCEquiv (c : ℤ) m' (by omega)).symm baseErr] at hsz
    have hosc_bd := hosc k_c m' m' hk_pos hmk le_rfl; dsimp only at hosc_bd; push_cast at hosc_bd
    exact le_trans hsz (mul_le_mul_of_nonneg_left hosc_bd (by positivity))
  have htri_z : ∀ z ∈ Finset.Icc 0 B,
      |sumCoarseTC_dist c B a b L z hc3 - sumCoarseTC_osc c B a b L k_c z hc3| ≤
        ∑ m' ∈ Finset.Icc (k_c + 1) M, ∑ l₁ ∈ GoodCoarseFinsetC c B z hc3,
          ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) *
            |(have := neZero_three_pow m';
              syracIterDist m' m' ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')))) -
              (1 / (3 : ℝ) ^ (m' - k_c)) *
                (have := neZero_three_pow k_c;
                  syracIterDist k_c k_c ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c))))| :=
    fun z _ => by
      unfold sumCoarseTC_dist sumCoarseTC_osc; rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc ∑ l₁ ∈ GoodCoarseFinsetC c B z hc3, _
          ≤ ∑ l₁ ∈ GoodCoarseFinsetC c B z hc3, ∑ m' ∈ InteriorSteps a b (zMidOfC c L z l₁) L,
              ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) *
                |(have := neZero_three_pow m';
                  syracIterDist m' m' ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')))) -
                  (1 / (3 : ℝ) ^ (m' - k_c)) *
                    (have := neZero_three_pow k_c;
                      syracIterDist k_c k_c ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c))))| :=
            Finset.sum_le_sum fun l₁ hl₁ => by
              rw [← Finset.sum_sub_distrib]
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m' hm' => ?_)
              have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1
              have h3_split : (3 : ℝ) ^ m' = (3 : ℝ) ^ (m' - k_c) * (3 : ℝ) ^ k_c := by
                rw [← pow_add, Nat.sub_add_cancel (by omega)]
              have hzmid_pos : (0 : ℝ) < (zMidOfC c L z l₁ : ℝ) :=
                Nat.cast_pos.mpr (coarseValidC_zMid_props hc_odd hc3 hL hc_L (mem_goodCoarseFinsetC_iff.mp hl₁).2).1
              have heq_t : ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) *
                    (have := neZero_three_pow m';
                      syracIterDist m' m' ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')))) -
                  (have := neZero_three_pow k_c;
                    syracIterDist k_c k_c ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c)))) *
                    ((3 : ℝ) ^ k_c / (zMidOfC c L z l₁ : ℝ)) =
                  ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) *
                    ((have := neZero_three_pow m';
                      syracIterDist m' m' ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')))) -
                      (1 / (3 : ℝ) ^ (m' - k_c)) *
                        (have := neZero_three_pow k_c;
                          syracIterDist k_c k_c ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c))))) := by
                rw [h3_split]; field_simp [(by positivity : (3 : ℝ) ^ (m' - k_c) ≠ 0), hzmid_pos.ne']
              rw [heq_t, abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ ∑ l₁ ∈ GoodCoarseFinsetC c B z hc3, ∑ m' ∈ Finset.Icc (k_c + 1) M, _ :=
            Finset.sum_le_sum fun _ _ =>
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _ |>.trans (Finset.Icc_subset_Icc le_rfl (Nat.sub_le _ _)))
                fun _ _ _ => by positivity
        _ = _ := Finset.sum_comm
  have hsum_z_bd : ∑ z ∈ Finset.Icc 0 B,
      |sumCoarseTC_dist c B a b L z hc3 - sumCoarseTC_osc c B a b L k_c z hc3| ≤
      (M : ℝ) * (2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ)))) :=
    calc _ ≤ ∑ z ∈ Finset.Icc 0 B, ∑ m' ∈ Finset.Icc (k_c + 1) M, _ := Finset.sum_le_sum htri_z
      _ = ∑ m' ∈ Finset.Icc (k_c + 1) M, ∑ z ∈ Finset.Icc 0 B, _ := Finset.sum_comm
      _ ≤ ∑ _m' ∈ Finset.Icc (k_c + 1) M, _ := Finset.sum_le_sum herr_m
      _ = ((Finset.Icc (k_c + 1) M).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * _ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc (k_c + 1) M).card ≤ M)) (by positivity)
  have hkc_pow40 : (k_c : ℝ) ^ (-(40 : ℝ)) ≤ (201 : ℝ) ^ 40 * (L : ℝ) ^ (-(40 : ℝ)) := by
    have hLk : (L : ℝ) / 201 ≤ (k_c : ℝ) := by
      have h1 : (L : ℝ) ≤ 201 * (k_c : ℝ) := by exact_mod_cast hk_lt_L
      linarith
    calc (k_c : ℝ) ^ (-(40 : ℝ)) ≤ ((L : ℝ) / 201) ^ (-(40 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hLk (by norm_num)
      _ = (201 : ℝ) ^ (40 : ℝ) * (L : ℝ) ^ (-(40 : ℝ)) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by norm_num),
            ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
      _ = (201 : ℝ) ^ 40 * (L : ℝ) ^ (-(40 : ℝ)) := by rw [← Real.rpow_natCast (201 : ℝ) 40]; rfl
  have hL_alg : (M : ℝ) * (2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ)))) ≤
      (8 ^ 21 * (201 : ℝ) ^ 40 * C_osc) * (L : ℝ)⁻¹ := by
    have hM_r : (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hM_le_L
    have hL20_40 : (L : ℝ) * ((L : ℝ) ^ 20 * (L : ℝ) ^ (-(40 : ℝ))) ≤ (L : ℝ)⁻¹ := by
      have h20 : (L : ℝ) ^ 20 = (L : ℝ) ^ (20 : ℝ) := (Real.rpow_natCast _ 20).symm
      have h1 : (L : ℝ) = (L : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      rw [h20]; conv_lhs => lhs; rw [h1]
      rw [← Real.rpow_add hL_r_pos, ← Real.rpow_add hL_r_pos, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by have hLg : 2 ^ 32 ≤ L := hL; exact_mod_cast (by omega : 1 ≤ L)) (by norm_num)
    calc _ ≤ (L : ℝ) * (2 * ((8 : ℝ) ^ 20 * (L : ℝ) ^ 20) * (C_osc * ((201 : ℝ) ^ 40 * (L : ℝ) ^ (-(40 : ℝ))))) :=
          mul_le_mul hM_r (mul_le_mul (mul_le_mul_of_nonneg_left h2D_le (by norm_num))
            (mul_le_mul_of_nonneg_left hkc_pow40 hC_osc_pos.le) (by positivity) (by positivity))
            (by positivity) hL_r_pos.le
      _ = (2 * (8 : ℝ) ^ 20 * (201 : ℝ) ^ 40 * C_osc) * ((L : ℝ) * ((L : ℝ) ^ 20 * (L : ℝ) ^ (-(40 : ℝ)))) := by ring
      _ ≤ (2 * (8 : ℝ) ^ 20 * (201 : ℝ) ^ 40 * C_osc) * (L : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hL20_40 (by positivity)
      _ ≤ ((8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc) * (L : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (by rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8) 20]) (by positivity))
              hC_osc_pos.le) (inv_nonneg.mpr hL_r_pos.le)
  have heq_div : ∑ z ∈ Finset.Icc 0 B,
      |sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab -
        sumCoarseTC_osc c B a b L k_c z hc3 / oddShellWeight Y α_stab| =
      (∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_dist c B a b L z hc3 - sumCoarseTC_osc c B a b L k_c z hc3|) /
        oddShellWeight Y α_stab := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by rw [← sub_div, abs_div, abs_of_pos hw_pos]
  have hinvL := inv_L_le_log_pow_neg hx0; dsimp only at hinvL
  rw [heq_div]
  calc _ ≤ ((8 ^ 21 * (201 : ℝ) ^ 40 * C_osc) * (L : ℝ)⁻¹) / 1 :=
        div_le_div₀ (by positivity) (le_trans hsum_z_bd hL_alg) (by norm_num) hw_ge1
    _ = (8 ^ 21 * (201 : ℝ) ^ 40 * C_osc) * (L : ℝ)⁻¹ := div_one _
    _ ≤ (8 ^ 21 * (201 : ℝ) ^ 40 * C_osc) * (2 * (Real.log x) ^ (-c_stab)) :=
        mul_le_mul_of_nonneg_left hinvL (by positivity)
    _ = _ := by ring

open Classical in
private theorem sumCoarseC_step5_le {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {x Y : ℝ} (hx : X₀_stab_c c ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    let B := ⌊x⌋₊; let L := Nat.log 2 B; let k_c := tk_coarse L
    let a := ⌈Y⌉₊; let b := ⌈Y ^ α_stab⌉₊
    ∑ z ∈ Finset.Icc 0 B,
      |sumCoarseTC_osc c B a b L k_c z hc3 / oddShellWeight Y α_stab -
        sumCoarseTC_card c B a b z hc3 / oddShellWeight Y α_stab| ≤
      2000000000 * (Real.log x) ^ (-c_stab) := by
  intro B L k_c a b
  have hx0 : X₀_stab ≤ x := le_trans (X₀_stab_le_X₀_stab_c c) hx
  have hf := two_pow_32_shell_facts hx0 hY_lo hY_hi; dsimp only at hf
  obtain ⟨hc_L, hL, _, _⟩ := c_shell_log_facts hx
  have hY2 : 2 ≤ Y := hf.2.2.1
  have hw_pos : 0 < oddShellWeight Y α_stab := oddShellWeight_pos hY2 (by omega)
  have hw_ge_L400 : (1 / 400 : ℝ) * (L : ℝ) ≤ oddShellWeight Y α_stab :=
    (oddShellWeight_shell_ge hx0 hY_lo hY_hi).1
  have hKc_sum : ∑ z ∈ Finset.Icc 0 B, K_coarseC c B z hc3 ≤ 50 * (tt_log L : ℝ) :=
    sum_K_coarseC_le hc_odd hc3 hL hc_L
  have hterm : ∀ z ∈ Finset.Icc 0 B,
      |sumCoarseTC_osc c B a b L k_c z hc3 - sumCoarseTC_card c B a b z hc3| ≤
        (6 * (tDelta_S L : ℝ) + 5) * K_coarseC c B z hc3 := fun z _ => by
    have heq_osc : sumCoarseTC_osc c B a b L k_c z hc3 = ∑ l₁ ∈ GoodCoarseFinsetC c B z hc3,
        ((InteriorSteps a b (zMidOfC c L z l₁) L).card : ℝ) *
          ((have := neZero_three_pow k_c;
            syracIterDist k_c k_c ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c)))) *
            ((3 : ℝ) ^ k_c / (zMidOfC c L z l₁ : ℝ))) := by
      unfold sumCoarseTC_osc; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_const, nsmul_eq_mul]
    have heq_card : sumCoarseTC_card c B a b z hc3 = ∑ l₁ ∈ GoodCoarseFinsetC c B z hc3,
        (Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3)) *
          ((have := neZero_three_pow k_c;
            syracIterDist k_c k_c ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c)))) *
            ((3 : ℝ) ^ k_c / (zMidOfC c L z l₁ : ℝ))) := by
      unfold sumCoarseTC_card K_coarseC; rw [Finset.mul_sum]
    rw [heq_osc, heq_card, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [K_coarseC, Finset.mul_sum]
    refine Finset.sum_le_sum fun l₁ hl₁ => ?_
    have hsd_nn : 0 ≤ (have := neZero_three_pow k_c;
        syracIterDist k_c k_c ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c)))) *
        ((3 : ℝ) ^ k_c / (zMidOfC c L z l₁ : ℝ)) := mul_nonneg (syracIterDist_nonneg _ _ _) (by positivity)
    rw [← sub_mul, abs_mul, abs_of_nonneg hsd_nn]
    exact mul_le_mul_of_nonneg_right
      (interiorSteps_card_approx_odd_c hc_odd hc3 hx hY_lo hY_hi (mem_goodCoarseFinsetC_iff.mp hl₁).2) hsd_nn
  have htt2 := tt_log_sq_mul_tq_sqrt_div_le hx0; dsimp only at htt2
  have hnum_bd : (6 * (tDelta_S L : ℝ) + 5) * (50 * (tt_log L : ℝ)) ≤
      3000 * ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) := by
    have htt := tt_log_ge_34 hL
    have hsq : 1 ≤ tq_sqrt L := by have hLg : 2 ^ 32 ≤ L := hL; dsimp [tq_sqrt]; exact Nat.le_sqrt.mpr (by omega)
    exact_mod_cast (by dsimp [tDelta_S]; nlinarith only [htt, hsq] :
      (6 * tDelta_S L + 5) * (50 * tt_log L) ≤ 3000 * (tt_log L ^ 2 * tq_sqrt L))
  have heq_div : ∑ z ∈ Finset.Icc 0 B,
      |sumCoarseTC_osc c B a b L k_c z hc3 / oddShellWeight Y α_stab -
        sumCoarseTC_card c B a b z hc3 / oddShellWeight Y α_stab| =
      (∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_osc c B a b L k_c z hc3 - sumCoarseTC_card c B a b z hc3|) /
        oddShellWeight Y α_stab := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by rw [← sub_div, abs_div, abs_of_pos hw_pos]
  rw [heq_div]
  have h4 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hlogx_neg_nn : 0 ≤ (Real.log x) ^ (-c_stab) := Real.rpow_nonneg (Real.log_pos (by linarith)).le _
  calc _ ≤ ((6 * (tDelta_S L : ℝ) + 5) * ∑ z ∈ Finset.Icc 0 B, K_coarseC c B z hc3) / oddShellWeight Y α_stab :=
        div_le_div_of_nonneg_right (by rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm) hw_pos.le
    _ ≤ ((6 * (tDelta_S L : ℝ) + 5) * (50 * (tt_log L : ℝ))) / ((1 / 400 : ℝ) * (L : ℝ)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hKc_sum (by positivity)) (by positivity) hw_ge_L400
    _ ≤ (3000 * ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ))) / ((1 / 400 : ℝ) * (L : ℝ)) :=
        div_le_div_of_nonneg_right hnum_bd (by positivity)
    _ = 1200000 * (((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ)) := by ring
    _ ≤ 1200000 * (1024 * (Real.log x) ^ (-c_stab)) := mul_le_mul_of_nonneg_left htt2 (by norm_num)
    _ ≤ 2000000000 * (Real.log x) ^ (-c_stab) := by linarith

open Classical in
private theorem sumCoarseC_step6_le {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {x Y : ℝ} (hx : X₀_stab_c c ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    let B := ⌊x⌋₊; let a := ⌈Y⌉₊; let b := ⌈Y ^ α_stab⌉₊
    ∑ z ∈ Finset.Icc 0 B,
      |sumCoarseTC_card c B a b z hc3 / oddShellWeight Y α_stab -
        (2 / Real.log (4 / 3)) * K_coarseC c B z hc3| ≤
      1200000 * (Real.log x) ^ (-c_stab) := by
  intro B a b; set L := Nat.log 2 B
  have hx0 : X₀_stab ≤ x := le_trans (X₀_stab_le_X₀_stab_c c) hx
  have hf := two_pow_32_shell_facts hx0 hY_lo hY_hi; dsimp only at hf
  obtain ⟨hc_L, hL, _, _⟩ := c_shell_log_facts hx
  have hY2 : 2 ≤ Y := hf.2.2.1; have hgap : a + 4 ≤ b := hf.2.2.2.1
  have hw_pos : 0 < oddShellWeight Y α_stab := oddShellWeight_pos hY2 (by omega)
  have hw_ge_L400 : (1 / 400 : ℝ) * (L : ℝ) ≤ oddShellWeight Y α_stab :=
    (oddShellWeight_shell_ge hx0 hY_lo hY_hi).1
  have hL_r_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by have hLg : 2 ^ 32 ≤ L := hL; omega)
  have hKc_sum : ∑ z ∈ Finset.Icc 0 B, K_coarseC c B z hc3 ≤ 50 * (tt_log L : ℝ) :=
    sum_K_coarseC_le hc_odd hc3 hL hc_L
  have hc43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hc43_6 : (1 / 6 : ℝ) ≤ Real.log (4 / 3) := by
    have hlog := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ (4 / 3 : ℝ) ^ 3 by norm_num)
    rw [Real.log_pow] at hlog; linarith [half_le_log_two]
  have hwb := oddShellWeight_bounds hY2 (by norm_num [α_stab]) hgap
  have hY_pos : 0 < Y := by linarith
  have hYa_pos : 0 < Y ^ α_stab := Real.rpow_pos_of_pos hY_pos _
  have hba_diff : |Real.log ((b : ℝ) / (a : ℝ)) - 2 * oddShellWeight Y α_stab| ≤ 5 := by
    have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith [Nat.le_ceil Y]
    have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith [Nat.le_ceil (Y ^ α_stab)]
    have hlog_eq : Real.log (Y ^ α_stab / Y) = (α_stab - 1) * Real.log Y := by
      rw [Real.log_div hYa_pos.ne' hY_pos.ne', Real.log_rpow hY_pos]; ring
    have hhi_log : Real.log ((b : ℝ) / (a : ℝ)) ≤ (α_stab - 1) * Real.log Y + 1 / Y := by
      have hba_le : (b : ℝ) / (a : ℝ) ≤ (Y ^ α_stab / Y) * (1 + 1 / Y ^ α_stab) := by
        calc (b : ℝ) / (a : ℝ) ≤ (Y ^ α_stab + 1) / Y :=
              div_le_div₀ (by positivity) (Nat.ceil_lt_add_one hYa_pos.le).le hY_pos (Nat.le_ceil Y)
          _ = _ := by field_simp [hY_pos.ne', hYa_pos.ne']
      have hlog1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / Y ^ α_stab)
      have hYa_ge_Y : Y ≤ Y ^ α_stab :=
        (Real.rpow_one Y).symm.le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab]))
      calc _ ≤ Real.log ((Y ^ α_stab / Y) * (1 + 1 / Y ^ α_stab)) :=
            Real.log_le_log (div_pos hb_pos ha_pos) hba_le
        _ = Real.log (Y ^ α_stab / Y) + Real.log (1 + 1 / Y ^ α_stab) :=
            Real.log_mul (div_pos hYa_pos hY_pos).ne' (by positivity)
        _ ≤ _ := by linarith [hlog_eq, hlog1, one_div_le_one_div_of_le hY_pos hYa_ge_Y]
    have hlo_log : (α_stab - 1) * Real.log Y - 1 / Y ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
      have hba_ge : (Y ^ α_stab / Y) / (1 + 1 / Y) ≤ (b : ℝ) / (a : ℝ) := by
        calc (Y ^ α_stab / Y) / (1 + 1 / Y) = Y ^ α_stab / (Y + 1) := by field_simp [hY_pos.ne']
          _ ≤ (b : ℝ) / (a : ℝ) :=
              div_le_div₀ hb_pos.le (Nat.le_ceil _) ha_pos (Nat.ceil_lt_add_one hY_pos.le).le
      have hlog1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / Y)
      calc _ ≤ Real.log (Y ^ α_stab / Y) - Real.log (1 + 1 / Y) := by linarith only [hlog_eq, hlog1]
        _ = Real.log ((Y ^ α_stab / Y) / (1 + 1 / Y)) := (Real.log_div (div_pos hYa_pos hY_pos).ne' (by positivity)).symm
        _ ≤ _ := Real.log_le_log (by positivity) hba_ge
    have hinvY : 1 / Y ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hY2
    have h4Y : 4 / Y ≤ 2 := by rw [show 4 / Y = 4 * (1 / Y) by ring]; linarith only [hinvY]
    rw [abs_le]; constructor <;> linarith only [hlo_log, hhi_log, hinvY, h4Y, hwb.1, hwb.2]
  have hcoeff_bd : |Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) / oddShellWeight Y α_stab -
      2 / Real.log (4 / 3)| ≤ 12000 / (L : ℝ) := by
    rw [show Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) / oddShellWeight Y α_stab - 2 / Real.log (4 / 3) =
        (Real.log ((b : ℝ) / (a : ℝ)) - 2 * oddShellWeight Y α_stab) / (Real.log (4 / 3) * oddShellWeight Y α_stab)
        by field_simp [hc43.ne', hw_pos.ne'], abs_div, abs_of_pos (mul_pos hc43 hw_pos)]
    have hden : (1 / 2400 : ℝ) * (L : ℝ) ≤ Real.log (4 / 3) * oddShellWeight Y α_stab := by
      calc _ = (1 / 6 : ℝ) * ((1 / 400 : ℝ) * (L : ℝ)) := by ring
        _ ≤ _ := mul_le_mul hc43_6 hw_ge_L400 (by positivity) (by positivity)
    exact (div_le_div₀ (by positivity) hba_diff (by positivity) hden).trans_eq (by ring)
  have htt_le_2L : (50 * (tt_log L : ℝ)) / (L : ℝ) ≤ 50 * ((tt_log L : ℝ) * (tq_sqrt L : ℝ) / (L : ℝ)) := by
    have hsq : (1 : ℝ) ≤ (tq_sqrt L : ℝ) := by
      have hLg : 2 ^ 32 ≤ L := hL; dsimp [tq_sqrt]; exact_mod_cast (Nat.le_sqrt.mpr (by omega) : 1 ≤ Nat.sqrt L)
    calc (50 * (tt_log L : ℝ)) / (L : ℝ) = 50 * ((tt_log L : ℝ) / (L : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) hsq) hL_r_pos.le) (by norm_num)
  have heq_sum : ∑ z ∈ Finset.Icc 0 B,
      |sumCoarseTC_card c B a b z hc3 / oddShellWeight Y α_stab - (2 / Real.log (4 / 3)) * K_coarseC c B z hc3| =
      |Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) / oddShellWeight Y α_stab - 2 / Real.log (4 / 3)| *
        ∑ z ∈ Finset.Icc 0 B, K_coarseC c B z hc3 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
    rw [show sumCoarseTC_card c B a b z hc3 / oddShellWeight Y α_stab - (2 / Real.log (4 / 3)) * K_coarseC c B z hc3 =
        (Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) / oddShellWeight Y α_stab - 2 / Real.log (4 / 3)) *
          K_coarseC c B z hc3 by unfold sumCoarseTC_card; ring,
      abs_mul, abs_of_nonneg (K_coarseC_nonneg c B z hc3)]
  rw [heq_sum]
  calc _ ≤ (12000 / (L : ℝ)) * (50 * (tt_log L : ℝ)) :=
        mul_le_mul hcoeff_bd hKc_sum (Finset.sum_nonneg fun z _ => K_coarseC_nonneg c B z hc3) (by positivity)
    _ = 12000 * ((50 * (tt_log L : ℝ)) / (L : ℝ)) := by ring
    _ ≤ 12000 * (50 * ((tt_log L : ℝ) * (tq_sqrt L : ℝ) / (L : ℝ))) := mul_le_mul_of_nonneg_left htt_le_2L (by norm_num)
    _ ≤ 12000 * (50 * (2 * (Real.log x) ^ (-c_stab))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (tt_log_mul_tq_sqrt_div_le hx0) (by norm_num)) (by norm_num)
    _ = _ := by ring

open Classical in
private theorem sum_abs_passDistC_sub_K_coarseC_le (hdec_all : AllLevelTwistedFourierDecay)
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ∃ C_some : ℝ, 0 < C_some ∧ ∀ x Y : ℝ, X₀_stab_c c ≤ x → x ^ α_stab ≤ Y → Y ≤ x ^ (α_stab ^ 2) →
      ∑ z ∈ Finset.Icc 0 ⌊x⌋₊,
        |passDistC c ⌊x⌋₊ (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) -
          (2 / Real.log (4 / 3)) * K_coarseC c ⌊x⌋₊ z hc3| ≤
        C_some * (Real.log x) ^ (-c_stab) := by
  obtain ⟨C_osc, hC_osc_pos, hosc⟩ := syracIterDist_fine_scale_osc_decay hdec_all 40
  let C_some : ℝ := 2000000000 + 2 * (8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc + 1400000
  refine ⟨C_some, by positivity, fun x Y hx hY_lo hY_hi => ?_⟩
  set B := ⌊x⌋₊; set L := Nat.log 2 B; set k_c := tk_coarse L
  set a := ⌈Y⌉₊; set b := ⌈Y ^ α_stab⌉₊
  have h4 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hlogx_neg_nn : 0 ≤ (Real.log x) ^ (-c_stab) :=
    Real.rpow_nonneg (Real.log_pos (by linarith [X₀_stab_le_X₀_stab_c c])).le _
  have h1 := sumCoarseC_step1_le hc_odd hc3 hx hY_lo hY_hi
  have h2 := sumCoarseC_step2_le hc_odd hc3 hx hY_lo hY_hi
  have h3 := sumCoarseC_step3_le hc_odd hc3 hx hY_lo hY_hi
  have h4s := sumCoarseC_step4_le hc_odd hc3 hC_osc_pos hosc hx hY_lo hY_hi
  have h5 := sumCoarseC_step5_le hc_odd hc3 hx hY_lo hY_hi
  have h6 := sumCoarseC_step6_le hc_odd hc3 hx hY_lo hY_hi
  have htri_z : ∀ z ∈ Finset.Icc 0 B,
      |passDistC c B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) -
          (2 / Real.log (4 / 3)) * K_coarseC c B z hc3| ≤
        |passDistC c B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) -
            sumCoarseTC_int c B a b L z hc3 / oddShellWeight Y α_stab| +
        |sumCoarseTC_int c B a b L z hc3 / oddShellWeight Y α_stab -
            sumCoarseTC_geom c B a b L z hc3 / oddShellWeight Y α_stab| +
        |sumCoarseTC_geom c B a b L z hc3 / oddShellWeight Y α_stab -
            sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab| +
        |sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab -
            sumCoarseTC_osc c B a b L k_c z hc3 / oddShellWeight Y α_stab| +
        |sumCoarseTC_osc c B a b L k_c z hc3 / oddShellWeight Y α_stab -
            sumCoarseTC_card c B a b z hc3 / oddShellWeight Y α_stab| +
        |sumCoarseTC_card c B a b z hc3 / oddShellWeight Y α_stab -
            (2 / Real.log (4 / 3)) * K_coarseC c B z hc3| := fun z _ => by
    have := abs_sub_le (passDistC c B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z))
      (sumCoarseTC_int c B a b L z hc3 / oddShellWeight Y α_stab) ((2 / Real.log (4 / 3)) * K_coarseC c B z hc3)
    have := abs_sub_le (sumCoarseTC_int c B a b L z hc3 / oddShellWeight Y α_stab)
      (sumCoarseTC_geom c B a b L z hc3 / oddShellWeight Y α_stab) ((2 / Real.log (4 / 3)) * K_coarseC c B z hc3)
    have := abs_sub_le (sumCoarseTC_geom c B a b L z hc3 / oddShellWeight Y α_stab)
      (sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab) ((2 / Real.log (4 / 3)) * K_coarseC c B z hc3)
    have := abs_sub_le (sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab)
      (sumCoarseTC_osc c B a b L k_c z hc3 / oddShellWeight Y α_stab) ((2 / Real.log (4 / 3)) * K_coarseC c B z hc3)
    have := abs_sub_le (sumCoarseTC_osc c B a b L k_c z hc3 / oddShellWeight Y α_stab)
      (sumCoarseTC_card c B a b z hc3 / oddShellWeight Y α_stab) ((2 / Real.log (4 / 3)) * K_coarseC c B z hc3)
    linarith
  calc _ ≤ ∑ z ∈ Finset.Icc 0 B, _ := Finset.sum_le_sum htri_z
    _ ≤ C_some * (Real.log x) ^ (-c_stab) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_add_distrib]
        refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4s) h5) h6) ?_
        have hsum_eq : (25 + 160000 : ℝ) * (Real.log x) ^ (-c_stab) + (Real.log x) ^ (-c_stab) +
            (Real.log x) ^ (-c_stab) + (8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc * 2 * (Real.log x) ^ (-c_stab) +
            2000000000 * (Real.log x) ^ (-c_stab) + 1200000 * (Real.log x) ^ (-c_stab) =
            (2001360027 + 2 * (8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc) * (Real.log x) ^ (-c_stab) := by ring
        rw [hsum_eq]
        refine mul_le_mul_of_nonneg_right ?_ hlogx_neg_nn
        dsimp [C_some]; linarith

/-- **Principal Declaration (`PT #253`, Track `1A-ii` Phase 4 Closure):**
Assuming `AllLevelTwistedFourierDecay`, every odd `c ≥ 1` with `3 ∤ c` satisfies both
`SyracuseFirstPassageStabilizationC c` and `TaoTheorem13HarmonicC (c : ℤ)`. -/
theorem odd_c_syracuse_first_passage_stabilization_core (hdec_all : AllLevelTwistedFourierDecay)
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    SyracuseFirstPassageStabilizationC c ∧ TaoTheorem13HarmonicC (c : ℤ) := by
  have hStab : SyracuseFirstPassageStabilizationC c := by
    obtain ⟨C_some, hC_some_pos, hsome⟩ := sum_abs_passDistC_sub_K_coarseC_le hdec_all hc_odd hc3
    let C_tot : ℝ := 4000 + 2 * C_some
    have h4 : 4 ≤ X₀_stab_c c := le_trans (by
      dsimp [X₀_stab]
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
      (X₀_stab_le_X₀_stab_c c)
    refine ⟨α_stab, c_stab, C_tot, X₀_stab_c c, by norm_num [α_stab], by norm_num [c_stab],
      by positivity, h4, fun x hx => ?_⟩
    have hY1_hi : x ^ α_stab ≤ x ^ (α_stab ^ 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab])
    have hnone1 := passDistC_none_le_of_shell hc_odd hx (le_rfl : x ^ α_stab ≤ x ^ α_stab) hY1_hi
    have hnone2 := passDistC_none_le_of_shell hc_odd hx hY1_hi (le_rfl : x ^ (α_stab ^ 2) ≤ x ^ (α_stab ^ 2))
    have hsome1 := hsome x (x ^ α_stab) hx le_rfl hY1_hi
    have hsome2 := hsome x (x ^ (α_stab ^ 2)) hx hY1_hi le_rfl
    have hlog_nn : 0 ≤ (Real.log x) ^ (-c_stab) := Real.rpow_nonneg (Real.log_pos (by linarith)).le _
    refine ⟨le_trans hnone1 (mul_le_mul_of_nonneg_right (by dsimp [C_tot]; linarith) hlog_nn), ?_⟩
    unfold optTvDist
    have hnn_pass : ∀ Y : ℝ,
        0 ≤ passDistC c ⌊x⌋₊ (oddShellPMF Y α_stab) (oddShell Y α_stab) none := fun Y => by
      unfold passDistC oddShellPMF oddShellWeight
      exact Finset.sum_nonneg fun _ _ => by
        split_ifs
        · exact div_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
        · exact le_rfl
    have hnone_diff :
        |passDistC c ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) none -
          passDistC c ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab) none| ≤
        4000 * (Real.log x) ^ (-c_stab) := by
      rw [abs_le]; constructor <;> linarith [hnn_pass (x ^ α_stab), hnn_pass (x ^ (α_stab ^ 2))]
    have hsome_diff :
        ∑ z ∈ Finset.Icc 0 ⌊x⌋₊,
          |passDistC c ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) (some z) -
            passDistC c ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab) (some z)| ≤
        2 * C_some * (Real.log x) ^ (-c_stab) := by
      calc _ ≤ ∑ z ∈ Finset.Icc 0 ⌊x⌋₊,
              (|passDistC c ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) (some z) -
                  (2 / Real.log (4 / 3)) * K_coarseC c ⌊x⌋₊ z hc3| +
               |passDistC c ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab) (some z) -
                  (2 / Real.log (4 / 3)) * K_coarseC c ⌊x⌋₊ z hc3|) :=
            Finset.sum_le_sum fun z _ => by
              have := abs_sub_le
                (passDistC c ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) (some z))
                ((2 / Real.log (4 / 3)) * K_coarseC c ⌊x⌋₊ z hc3)
                (passDistC c ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab) (some z))
              rw [abs_sub_comm ((2 / Real.log (4 / 3)) * K_coarseC c ⌊x⌋₊ z hc3)] at this
              exact this
        _ = _ + _ := Finset.sum_add_distrib
        _ ≤ C_some * (Real.log x) ^ (-c_stab) + C_some * (Real.log x) ^ (-c_stab) := add_le_add hsome1 hsome2
        _ = _ := by ring
    dsimp [C_tot]; linarith
  exact ⟨hStab, firstPassageStabilizationC_implies_taoTheorem13HarmonicC hc_odd hStab⟩

end
end PostTaoBridge.OddCFirstPassageStabilizationMainCore

/- APAF Bioinformatics | OddCFirstPassageStabilizationMainCore.lean | Approved | 2026-12-26 -/
