/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PostTaoBridge.OddCWienerHopfRecordRenewalCore
import PostTaoBridge.OddCWienerHopfMultiLadderOvershoot

/-!
# Actual-Orbit Geometric Descent, Dual Foils, & Bundled Theorem (`PT #321` Core)

Principal module for `PT-NEXT-MULTI-RECORD-LADDER-CONCENTRATION-AND-DUAL-DICHOTOMY` (`PT #321`):
1. `oddShell_p3_actual_orbit_geometric_descent_exp_tail` (`γ = 1 / 32`,
   `≤ (49 / 50)^K + 3 * (8 / 9)^(K / 32)`) and `γ = 1 / 64` corollary (`≤ 4 * (99 / 100)^K`).
2. Dual foil separation (`3x - 1@5`, `5x + 1@13, 17`), explicit non-vacuity shell witnesses, and
   principal bundled theorem
   `odd_c_wiener_hopf_multi_record_ladder_concentration_and_dual_dichotomy_core`.

**Scope limit:** Governs universal all-odd `p ≥ 3`, all-odd `c ≥ 1` multi-record ladder epochs,
`2`-adic Chernoff tails, dual exponential record concentration, `NegBin(r, 1/2)` cumulative overshoot
MGF, and finite-horizon actual-orbit geometric descent on `dyadicOddShell M`. Does not exclude
zero-density divergent orbits or nontrivial cycles of `3x + 1`, and does not close the Collatz
conjecture or Wall 3 Q1.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCWienerHopfMultiLadderDescentCore

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCLundbergRuinSharpness
open PostTaoBridge.OddCTwoBarrierOvershootBase
open PostTaoBridge.OddCWienerHopfBase
open PostTaoBridge.OddCWienerHopfCramerSharpening
open PostTaoBridge.OddCWienerHopfDownwardSharpening
open PostTaoBridge.OddCWienerHopfP3Renewal
open PostTaoBridge.OddCWienerHopfRecordRenewalCore
open PostTaoBridge.OddCWienerHopfSpitzerBase
open PostTaoBridge.OddCWienerHopfSpitzerMoments
open PostTaoBridge.OddCWienerHopfMultiLadderBase
open PostTaoBridge.OddCWienerHopfMultiLadderP3GF
open PostTaoBridge.OddCWienerHopfMultiLadderPge5GF
open PostTaoBridge.OddCWienerHopfMultiLadderConc
open PostTaoBridge.OddCWienerHopfMultiLadderOvershoot

/-! ## 3. Actual-Orbit Geometric Descent Carry Transfer (`p = 3`, `dyadicOddShell M`) -/

private lemma p3_valsum_ge_horizon {c x : ℕ} (hc : c % 2 = 1) (hx : x % 2 = 1) :
    ∀ t : ℕ, t ≤ syrValSumP 3 c x t
  | 0 => by simp [syrValSumP]
  | t + 1 => by
      have hsp := syrOddStepP_spec (p := 3) (by decide) hc hx
      simp only [syrValSumP]; linarith [hsp.1, p3_valsum_ge_horizon hc hsp.2.2 t]

private lemma p3_carry_ratio_ub {c x : ℕ} (hc : c % 2 = 1) (hx : x % 2 = 1) :
    ∀ t : ℕ, (syrTupleCP 3 c x t : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t ≤ (c : ℝ) * (((3 : ℝ) / 2) ^ t - 1)
  | 0 => by simp [syrTupleCP, syrValSumP]
  | t + 1 => by
      have hsp := syrOddStepP_spec (p := 3) (by decide) hc hx
      have hih := p3_carry_ratio_ub hc hsp.2.2 t
      have h2v : (2 : ℝ) ≤ (2 : ℝ) ^ padicValNat 2 (3 * x + c) :=
        le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1) (pow_le_pow_right₀ (by norm_num) hsp.1)
      have haff1 : (2 : ℝ) ^ padicValNat 2 (3 * x + c) * (syrOddStepP 3 c x : ℝ) = 3 * (x : ℝ) + (c : ℝ) := by
        exact_mod_cast hsp.2.1
      have haff_t : (2 : ℝ) ^ syrValSumP 3 c (syrOddStepP 3 c x) t * ((syrOddStepP 3 c)^[t] (syrOddStepP 3 c x) : ℝ) =
          (3 : ℝ) ^ t * (syrOddStepP 3 c x : ℝ) + (syrTupleCP 3 c (syrOddStepP 3 c x) t : ℝ) := by
        exact_mod_cast syr_affine_identity_general_p 3 c t (syrOddStepP 3 c x) (by decide) hc hsp.2.2
      have haff_all : (2 : ℝ) ^ syrValSumP 3 c x (t + 1) * ((syrOddStepP 3 c)^[t + 1] x : ℝ) =
          (3 : ℝ) ^ (t + 1) * (x : ℝ) + (syrTupleCP 3 c x (t + 1) : ℝ) := by
        exact_mod_cast syr_affine_identity_general_p 3 c (t + 1) x (by decide) hc hx
      have hS_eq : syrValSumP 3 c x (t + 1) =
          padicValNat 2 (3 * x + c) + syrValSumP 3 c (syrOddStepP 3 c x) t := by simp [syrValSumP]
      have hstep_c : (syrTupleCP 3 c x (t + 1) : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x (t + 1) =
          (3 : ℝ) ^ t * (c : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x (t + 1) +
          (syrTupleCP 3 c (syrOddStepP 3 c x) t : ℝ) / (2 : ℝ) ^ syrValSumP 3 c (syrOddStepP 3 c x) t := by
        have hc_eq : (syrTupleCP 3 c x (t + 1) : ℝ) =
            (3 : ℝ) ^ t * (c : ℝ) + (2 : ℝ) ^ padicValNat 2 (3 * x + c) * (syrTupleCP 3 c (syrOddStepP 3 c x) t : ℝ) := by
          rw [Function.iterate_succ_apply] at haff_all; rw [hS_eq, pow_add] at haff_all
          have hpow1 := congrArg (fun z : ℝ => (2 : ℝ) ^ padicValNat 2 (3 * x + c) * z) haff_t
          rw [pow_succ'] at haff_all
          have h1 : (2 : ℝ) ^ padicValNat 2 (3 * x + c) * (3 ^ t * (syrOddStepP 3 c x : ℝ)) =
              3 ^ t * (3 * (x : ℝ) + (c : ℝ)) := by rw [← haff1]; ring
          linarith [haff_all, hpow1, h1]
        rw [hc_eq, add_div, hS_eq, pow_add]
        congr 1; field_simp [(by positivity : (2 : ℝ) ^ padicValNat 2 (3 * x + c) ≠ 0)]
      have h1 : (3 : ℝ) ^ t * (c : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x (t + 1) ≤ (c : ℝ) / 2 * ((3 : ℝ) / 2) ^ t := by
        calc _ ≤ (3 : ℝ) ^ t * (c : ℝ) / (2 : ℝ) ^ (t + 1) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_right₀ (by norm_num) (p3_valsum_ge_horizon hc hx (t + 1)))
          _ = (c : ℝ) / 2 * ((3 : ℝ) / 2) ^ t := by rw [pow_succ', div_pow]; field_simp
      rw [hstep_c, pow_succ']; linarith [h1, hih]

/-- Parametric actual-orbit geometric descent bound on `dyadicOddShell M` (`p = 3`,
`γ ∈ (0, 1 / 32]`, `3 * K ≤ M - 1`, exact carry condition
`2 * c * (3 / 2)^K * 2^(γ * K) ≤ 2^M`). -/
lemma oddShell_p3_actual_orbit_geom_descent_param {c M K : ℕ} {γ : ℝ}
    (hc : c % 2 = 1) (hM : 1 ≤ M) (hK : 1 ≤ K) (h3K : 3 * K ≤ M - 1)
    (hγ0 : 0 < γ) (hγ_le : γ ≤ 1 / 32)
    (hcarry : 2 * (c : ℝ) * ((3 : ℝ) / 2) ^ K * (2 : ℝ) ^ (γ * (K : ℝ)) ≤ (2 : ℝ) ^ M) :
    (((dyadicOddShell M).filter (fun x : ℕ => ∀ t : ℕ, 1 ≤ t → t ≤ K →
      (2 : ℝ) ^ (-γ * (K : ℝ)) * (x : ℝ) < ((syrOddStepP 3 c)^[t] x : ℝ))).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤
      (49 / 50 : ℝ) ^ K + 3 * ((2 : ℝ) ^ γ * ((2 : ℝ) / 3) ^ (1 / 16 : ℝ)) ^ K := by
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM)
  by_cases hK16 : K < 16
  · have hprob_le1 : (((dyadicOddShell M).filter (fun x : ℕ => ∀ t : ℕ, 1 ≤ t → t ≤ K →
        (2 : ℝ) ^ (-γ * (K : ℝ)) * (x : ℝ) < ((syrOddStepP 3 c)^[t] x : ℝ))).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ 1 :=
      (div_le_one hS_pos).mpr (by exact_mod_cast Finset.card_filter_le (dyadicOddShell M) _)
    have hbase_ge : (1 : ℝ) ≤ 3 * ((2 : ℝ) ^ γ * ((2 : ℝ) / 3) ^ (1 / 16 : ℝ)) ^ K := by
      have h1 : ((2 : ℝ) / 3) ^ (1 / 16 : ℝ) ≤ (2 : ℝ) ^ γ * ((2 : ℝ) / 3) ^ (1 / 16 : ℝ) :=
        le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) hγ0.le)
      have h2 : (2 / 3 : ℝ) ≤ (((2 : ℝ) / 3) ^ (1 / 16 : ℝ)) ^ K := by
        rw [← Real.rpow_natCast _ K, ← Real.rpow_mul (by norm_num)]
        have hle := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 2 / 3)
          (by norm_num : (2 / 3 : ℝ) ≤ 1)
          (show (1 / 16 : ℝ) * (K : ℝ) ≤ 1 by
            have hK16r : (K : ℝ) ≤ 16 := by exact_mod_cast hK16.le
            linarith)
        rwa [Real.rpow_one] at hle
      have h3 : (((2 : ℝ) / 3) ^ (1 / 16 : ℝ)) ^ K ≤ ((2 : ℝ) ^ γ * ((2 : ℝ) / 3) ^ (1 / 16 : ℝ)) ^ K :=
        pow_le_pow_left₀ (by positivity) h1 K
      linarith
    linarith [show (0 : ℝ) ≤ (49 / 50 : ℝ) ^ K by positivity]
  have hK_ge16 : 16 ≤ K := by omega
  set r := K / 16
  have hr1 : 1 ≤ r := by omega
  have h2γ_lt : (2 : ℝ) ^ γ < 4 / 3 := by
    have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hγ_le
    have h32 : (2 : ℝ) ^ (1 / 32 : ℝ) < 4 / 3 := by
      have h := Real.rpow_lt_rpow (by positivity) (by norm_num : (2 : ℝ) < (4 / 3 : ℝ) ^ 32)
        (by norm_num : (0 : ℝ) < 1 / 32)
      rw [← Real.rpow_natCast (4 / 3 : ℝ) 32, ← Real.rpow_mul (by norm_num)] at h
      norm_num at h; exact h
    exact lt_of_le_of_lt hp h32
  have hsub : (dyadicOddShell M).filter (fun x : ℕ => ∀ t : ℕ, 1 ≤ t → t ≤ K →
        (2 : ℝ) ^ (-γ * (K : ℝ)) * (x : ℝ) < ((syrOddStepP 3 c)^[t] x : ℝ)) ⊆
      (dyadicOddShell M).filter (fun x => numDescRec 3 c x K < r ∧ syrValSumP 3 c x K ≤ M - 1) ∪
      (dyadicOddShell M).filter (fun x => r ≤ numDescRec 3 c x K ∧ syrValSumP 3 c x K ≤ M - 1 ∧
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-γ * (K : ℝ)) < cumMinDropFrom 3 c x 1 K) := by
    intro x hx; obtain ⟨hxS, hno⟩ := Finset.mem_filter.mp hx
    have hmem := Finset.mem_filter.mp hxS
    have hx_lo : (2 : ℝ) ^ M ≤ (x : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hmem.1).1
    have hx_pos : (0 : ℝ) < (x : ℝ) := by linarith [show (0 : ℝ) < (2 : ℝ) ^ M by positivity]
    have hR_gt : ∀ t : ℕ, 1 ≤ t → t ≤ K →
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-γ * (K : ℝ)) < (3 : ℝ) ^ t / (2 : ℝ) ^ syrValSumP 3 c x t :=
      fun t ht1 htK => by
        have haff : (2 : ℝ) ^ syrValSumP 3 c x t * ((syrOddStepP 3 c)^[t] x : ℝ) =
            (3 : ℝ) ^ t * (x : ℝ) + (syrTupleCP 3 c x t : ℝ) := by
          exact_mod_cast syr_affine_identity_general_p 3 c t x (by decide) hc hmem.2
        have hcb := p3_carry_ratio_ub hc hmem.2 t
        have h32 : ((3 : ℝ) / 2) ^ t ≤ ((3 : ℝ) / 2) ^ K := pow_le_pow_right₀ (by norm_num) htK
        have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
        have hinv_2g : (2 : ℝ) ^ (-γ * (K : ℝ)) * (2 : ℝ) ^ (γ * (K : ℝ)) = 1 := by
          rw [← Real.rpow_add (by norm_num)]; simp
        have hcarry_x : (syrTupleCP 3 c x t : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t ≤
            (1 / 2 : ℝ) * (2 : ℝ) ^ (-γ * (K : ℝ)) * (x : ℝ) := by
          have hc_mul : (c : ℝ) * ((3 : ℝ) / 2) ^ K ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-γ * (K : ℝ)) * (2 : ℝ) ^ M := by
            have hm := mul_le_mul_of_nonneg_left hcarry
              (show (0 : ℝ) ≤ (1 / 2) * (2 : ℝ) ^ (-γ * (K : ℝ)) by positivity)
            have hl : (1 / 2 : ℝ) * (2 : ℝ) ^ (-γ * (K : ℝ)) *
                (2 * (c : ℝ) * ((3 : ℝ) / 2) ^ K * (2 : ℝ) ^ (γ * (K : ℝ))) =
                (c : ℝ) * ((3 : ℝ) / 2) ^ K := by
              calc _ = (1 / 2 * 2) * ((2 : ℝ) ^ (-γ * (K : ℝ)) * (2 : ℝ) ^ (γ * (K : ℝ))) *
                    ((c : ℝ) * ((3 : ℝ) / 2) ^ K) := by ring
                _ = _ := by rw [hinv_2g]; ring
            rwa [hl] at hm
          have h1 : (c : ℝ) * (((3 : ℝ) / 2) ^ t - 1) ≤ (c : ℝ) * ((3 : ℝ) / 2) ^ K := by nlinarith
          have h2 : (1 / 2 : ℝ) * (2 : ℝ) ^ (-γ * (K : ℝ)) * (2 : ℝ) ^ M ≤
              (1 / 2 : ℝ) * (2 : ℝ) ^ (-γ * (K : ℝ)) * (x : ℝ) :=
            mul_le_mul_of_nonneg_left hx_lo (by positivity)
          linarith
        have hEq : ((syrOddStepP 3 c)^[t] x : ℝ) =
            (x : ℝ) * ((3 : ℝ) ^ t / (2 : ℝ) ^ syrValSumP 3 c x t) +
            (syrTupleCP 3 c x t : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t := by
          field_simp [(by positivity : (2 : ℝ) ^ syrValSumP 3 c x t ≠ 0)]; linarith
        have hgt := hno t ht1 htK
        nlinarith
    have hSK_le : syrValSumP 3 c x K ≤ M - 1 := by
      by_contra hgt; push Not at hgt
      have hRK := hR_gt K hK le_rfl
      have h2_gt : (2 : ℝ) ^ (3 * K) < (2 : ℝ) ^ syrValSumP 3 c x K :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      have hR_lt : (3 : ℝ) ^ K / (2 : ℝ) ^ syrValSumP 3 c x K < ((3 : ℝ) / 8) ^ K := by
        rw [show ((3 : ℝ) / 8) ^ K = (3 : ℝ) ^ K / (2 : ℝ) ^ (3 * K) by
          rw [pow_mul, ← div_pow]; norm_num]
        exact div_lt_div_of_pos_left (by positivity) (by positivity) h2_gt
      have h38_le : ((3 : ℝ) / 8) ^ K ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-γ * (K : ℝ)) := by
        have hprod : ((3 : ℝ) / 8) ^ K * (2 : ℝ) ^ (γ * (K : ℝ)) ≤ 1 / 2 := by
          have heq : (2 : ℝ) ^ (γ * (K : ℝ)) = ((2 : ℝ) ^ γ) ^ K := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          rw [heq, ← mul_pow]
          have hbase : (3 / 8 : ℝ) * (2 : ℝ) ^ γ ≤ 1 / 2 := by linarith
          calc ((3 / 8 : ℝ) * (2 : ℝ) ^ γ) ^ K ≤ (1 / 2 : ℝ) ^ K :=
                pow_le_pow_left₀ (by positivity) hbase K
            _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
            _ = 1 / 2 := by norm_num
        have hinv_2g : (2 : ℝ) ^ (-γ * (K : ℝ)) * (2 : ℝ) ^ (γ * (K : ℝ)) = 1 := by
          rw [← Real.rpow_add (by norm_num)]; simp
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-γ * (K : ℝ)) by positivity]
      linarith
    by_cases hdr : numDescRec 3 c x K < r
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS, hdr, hSK_le⟩)
    · push Not at hdr
      have hmin_gt : (1 / 2 : ℝ) * (2 : ℝ) ^ (-γ * (K : ℝ)) < cumMinDropFrom 3 c x 1 K := by
        -- Show cumMinDropFrom equals either 1 or p^t / 2^{S_t} for some t ∈ [1, K]
        have hmem_min : ∀ (n y : ℕ) (lam : ℝ), 0 < lam → lam ≤ 1 →
            cumMinDropFrom 3 c y lam n = 1 ∨
            ∃ t : ℕ, 1 ≤ t ∧ t ≤ n ∧
              cumMinDropFrom 3 c y lam n = (1 / lam) * ((3 : ℝ) ^ t / (2 : ℝ) ^ syrValSumP 3 c y t) := by
          intro n; induction n with
          | zero => intro _ _ _ _; exact Or.inl rfl
          | succ n ihn =>
              intro y lam hl0 hl1
              set v := padicValNat 2 (3 * y + c)
              set lam' := lam * (2 : ℝ) ^ v / 3
              have hinv1 : 1 / lam' = (1 / lam) * ((3 : ℝ) / (2 : ℝ) ^ v) := by
                dsimp [lam']; field_simp [hl0.ne', (by positivity : (2 : ℝ) ^ v ≠ 0)]
              by_cases hrec : 1 < lam'
              · have hd : cumMinDropFrom 3 c y lam (n + 1) =
                    (1 / lam') * cumMinDropFrom 3 c (syrOddStepP 3 c y) 1 n := by
                  simp [cumMinDropFrom, v, lam', hrec]
                rcases ihn (syrOddStepP 3 c y) 1 one_pos le_rfl with h1 | ⟨t', ht1, htn, heq⟩
                · refine Or.inr ⟨1, le_rfl, by omega, ?_⟩
                  rw [hd, h1, mul_one, hinv1]; simp [syrValSumP, v]
                · refine Or.inr ⟨t' + 1, by omega, by omega, ?_⟩
                  rw [hd, heq, one_div_one, one_mul]; simp only [syrValSumP]
                  rw [hinv1, pow_add, pow_succ']; ring
              · have hd : cumMinDropFrom 3 c y lam (n + 1) =
                    cumMinDropFrom 3 c (syrOddStepP 3 c y) lam' n := by
                  simp [cumMinDropFrom, v, lam', hrec]
                rcases ihn (syrOddStepP 3 c y) lam' (by dsimp [lam']; positivity) (not_lt.mp hrec) with h1 | ⟨t', ht1, htn, heq⟩
                · exact Or.inl (by rw [hd, h1])
                · refine Or.inr ⟨t' + 1, by omega, by omega, ?_⟩
                  rw [hd, heq]; simp only [syrValSumP]
                  rw [hinv1, pow_add, pow_succ']; ring
        rcases hmem_min K x 1 one_pos le_rfl with h1 | ⟨t, ht1, htK, heq⟩
        · rw [h1]
          have hle1 : (2 : ℝ) ^ (-γ * (K : ℝ)) ≤ 1 := by
            have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
              (show -γ * (K : ℝ) ≤ 0 by nlinarith [show (0 : ℝ) ≤ (K : ℝ) by positivity])
            rwa [Real.rpow_zero] at this
          linarith
        · rw [heq, one_div_one, one_mul]; exact hR_gt t ht1 htK
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxS, hdr, hSK_le, hmin_gt⟩)
  have hs_le : (19 : ℝ) / 18 ≤ sStarP 3 := p3_rho_star_lt_eighteen_nineteenths.2.1.le
  obtain ⟨_, _, hC_lt⟩ := p3_C3_eq_s_mul_three_rpow (by norm_num : (1 : ℝ) ≤ 19 / 18) hs_le
  have hE2_bd : (((dyadicOddShell M).filter
      (fun x => numDescRec 3 c x K < r ∧ syrValSumP 3 c x K ≤ M - 1)).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤ (49 / 50 : ℝ) ^ K := by
    rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM, Nat.cast_pow, Nat.cast_ofNat]
    have hmarkov : ((19 : ℝ) / 18) ^ K * (((Finset.range (2 ^ (M - 1))).filter
        (fun j => numDescRec 3 c (2 ^ M + 1 + 2 * j) K < r ∧
          syrValSumP 3 c (2 ^ M + 1 + 2 * j) K ≤ M - 1)).card : ℝ) ≤
        ∑ j ∈ Finset.range (2 ^ (M - 1)),
          if syrValSumP 3 c (2 ^ M + 1 + 2 * 1 * j) K ≤ M - 1 then
            ((19 : ℝ) / 18) ^ rthDescTruncTau 3 c (2 ^ M + 1 + 2 * 1 * j) r 1 K else 0 := by
      have hl : ((19 : ℝ) / 18) ^ K * (((Finset.range (2 ^ (M - 1))).filter
          (fun j => numDescRec 3 c (2 ^ M + 1 + 2 * j) K < r ∧
            syrValSumP 3 c (2 ^ M + 1 + 2 * j) K ≤ M - 1)).card : ℝ) =
          ∑ j ∈ Finset.range (2 ^ (M - 1)),
            if numDescRec 3 c (2 ^ M + 1 + 2 * j) K < r ∧
                syrValSumP 3 c (2 ^ M + 1 + 2 * j) K ≤ M - 1 then ((19 : ℝ) / 18) ^ K else 0 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hl]; refine Finset.sum_le_sum fun j _ => ?_; simp only [mul_one]
      split_ifs with h1 h2
      · have h0 : rthDescStep 3 c (2 ^ M + 1 + 2 * j) r 1 K = 0 := by
          by_contra hne
          have hle : r ≤ numDescRec 3 c (2 ^ M + 1 + 2 * j) K :=
            (rthDescStep_pos_iff_le_descRecFrom (p := 3) (by decide) hr1).mp (by omega)
          omega
        have ht : rthDescTruncTau 3 c (2 ^ M + 1 + 2 * j) r 1 K = K := by
          unfold rthDescTruncTau; simp [show r ≠ 0 by omega, h0]
        rw [ht]
      · exact absurd h1.2 h2
      · positivity
      · rfl
    have hgf := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (M - 1))).mp
      (p3_cyl_desc_rth_superunit_gf (c := c) (K := K) (R := M - 1) (x0 := 2 ^ M + 1) (a := 1)
        (r := r) (lam := 1) (s := 19 / 18) hc
        (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) one_pos le_rfl (by norm_num) hs_le)
    simp only [Real.one_rpow, mul_one] at hgf
    have h16r : 16 * r ≤ K := Nat.mul_div_le K 16
    have hc_pow : ((2 : ℝ) ^ (1 + theta1P 3 (19 / 18)) - 1) ^ r ≤ (12 / 7 : ℝ) ^ r :=
      pow_le_pow_left₀ (by linarith [(p3_C3_eq_s_mul_three_rpow (by norm_num) hs_le).2.1]) hC_lt.le r
    have hbase : (12 / 7 : ℝ) * (18 / 19 : ℝ) ^ 16 ≤ (49 / 50 : ℝ) ^ 16 := by norm_num
    have h18_eq : (12 / 7 : ℝ) ^ r * (18 / 19 : ℝ) ^ K ≤ (49 / 50 : ℝ) ^ K := by
      have hsp : (18 / 19 : ℝ) ^ K = (18 / 19 : ℝ) ^ (16 * r) * (18 / 19 : ℝ) ^ (K - 16 * r) := by
        rw [← pow_add, Nat.add_sub_of_le h16r]
      rw [hsp, ← mul_assoc, pow_mul (18 / 19 : ℝ), ← mul_pow]
      have hl := pow_le_pow_left₀ (by positivity) hbase r
      rw [← pow_mul] at hl
      have hr' : (18 / 19 : ℝ) ^ (K - 16 * r) ≤ (49 / 50 : ℝ) ^ (K - 16 * r) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      calc _ ≤ (49 / 50 : ℝ) ^ (16 * r) * (49 / 50 : ℝ) ^ (K - 16 * r) :=
            mul_le_mul hl hr' (by positivity) (by positivity)
        _ = (49 / 50 : ℝ) ^ K := by rw [← pow_add, Nat.add_sub_of_le h16r]
    have hgf' : ∑ j ∈ Finset.range (2 ^ (M - 1)),
        (if syrValSumP 3 c (2 ^ M + 1 + 2 * 1 * j) K ≤ M - 1 then
          ((19 : ℝ) / 18) ^ rthDescTruncTau 3 c (2 ^ M + 1 + 2 * 1 * j) r 1 K else 0) ≤
        ((2 : ℝ) ^ (1 + theta1P 3 (19 / 18)) - 1) ^ r * (2 : ℝ) ^ (M - 1) := by
      simpa only [mul_one] using hgf
    have hcomb := le_trans hmarkov hgf'
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ (18 / 19 : ℝ) ^ K)
    have hinv : (18 / 19 : ℝ) ^ K * ((19 : ℝ) / 18) ^ K = 1 := by rw [← mul_pow]; norm_num
    rw [← mul_assoc, hinv, one_mul] at hmul
    have hd : (((Finset.range (2 ^ (M - 1))).filter
        (fun j => numDescRec 3 c (2 ^ M + 1 + 2 * j) K < r ∧
          syrValSumP 3 c (2 ^ M + 1 + 2 * j) K ≤ M - 1)).card : ℝ) / (2 : ℝ) ^ (M - 1) ≤
        ((2 : ℝ) ^ (1 + theta1P 3 (19 / 18)) - 1) ^ r * (18 / 19 : ℝ) ^ K := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (M - 1))]; linarith
    exact le_trans hd (le_trans (mul_le_mul_of_nonneg_right hc_pow (by positivity)) h18_eq)
  have hE3_bd : (((dyadicOddShell M).filter
      (fun x => r ≤ numDescRec 3 c x K ∧ syrValSumP 3 c x K ≤ M - 1 ∧
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-γ * (K : ℝ)) < cumMinDropFrom 3 c x 1 K)).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤
      3 * ((2 : ℝ) ^ γ * ((2 : ℝ) / 3) ^ (1 / 16 : ℝ)) ^ K := by
    rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM, Nat.cast_pow, Nat.cast_ofNat]
    have hnb := (negbin_overshoot_mgf_exact_and_cyl_bound (c := c) (K := K) (R := M - 1)
      (x0 := 2 ^ M + 1) (a := 1) (r := r) (β := 1) hc
      (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) one_pos).1
    have hq1 : (1 / (2 - (2 : ℝ) ^ (-1 : ℝ))) ^ r = ((2 : ℝ) / 3) ^ r := by norm_num
    rw [hq1] at hnb
    let E3 := (Finset.range (2 ^ (M - 1))).filter
      (fun j => r ≤ numDescRec 3 c (2 ^ M + 1 + 2 * j) K ∧
        syrValSumP 3 c (2 ^ M + 1 + 2 * j) K ≤ M - 1 ∧
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-γ * (K : ℝ)) <
          cumMinDropFrom 3 c (2 ^ M + 1 + 2 * j) 1 K)
    have hmarkov : ((1 / 2 : ℝ) * (2 : ℝ) ^ (-γ * (K : ℝ))) * (E3.card : ℝ) / (2 : ℝ) ^ (M - 1) ≤
        ((2 : ℝ) / 3) ^ r := by
      have hl : ((1 / 2 : ℝ) * (2 : ℝ) ^ (-γ * (K : ℝ))) * (E3.card : ℝ) ≤
          ∑ j ∈ Finset.range (2 ^ (M - 1)),
            if r ≤ numDescRec 3 c (2 ^ M + 1 + 2 * 1 * j) K ∧
                syrValSumP 3 c (2 ^ M + 1 + 2 * 1 * j) K ≤ M - 1 then
              (cumMinDropFrom 3 c (2 ^ M + 1 + 2 * 1 * j) 1 K) ^ (1 : ℝ) else 0 := by
        have hsum_eq : ((1 / 2 : ℝ) * (2 : ℝ) ^ (-γ * (K : ℝ))) * (E3.card : ℝ) =
            ∑ j ∈ Finset.range (2 ^ (M - 1)),
              if r ≤ numDescRec 3 c (2 ^ M + 1 + 2 * j) K ∧
                  syrValSumP 3 c (2 ^ M + 1 + 2 * j) K ≤ M - 1 ∧
                  (1 / 2 : ℝ) * (2 : ℝ) ^ (-γ * (K : ℝ)) <
                    cumMinDropFrom 3 c (2 ^ M + 1 + 2 * j) 1 K then
                (1 / 2 : ℝ) * (2 : ℝ) ^ (-γ * (K : ℝ)) else 0 := by
          dsimp [E3]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hsum_eq]; refine Finset.sum_le_sum fun j _ => ?_; simp only [Real.rpow_one]
        split_ifs with h1 h2
        · exact h1.2.2.le
        · exact absurd ⟨h1.1, h1.2.1⟩ h2
        · exact (cumMinDropFrom_bounds (p := 3) (c := c) (by decide) K _ 1 one_pos le_rfl).1.le
        · rfl
      have hdiv := div_le_div_of_nonneg_right hl (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (M - 1))
      exact le_trans hdiv hnb
    have hinv_2g : (2 : ℝ) ^ (γ * (K : ℝ)) * (2 : ℝ) ^ (-γ * (K : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    have hstep1 : (E3.card : ℝ) / (2 : ℝ) ^ (M - 1) ≤
        2 * (2 : ℝ) ^ (γ * (K : ℝ)) * ((2 : ℝ) / 3) ^ r := by
      have hm := mul_le_mul_of_nonneg_left hmarkov (by positivity : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ (γ * (K : ℝ)))
      have hl : 2 * (2 : ℝ) ^ (γ * (K : ℝ)) *
          (((1 / 2 : ℝ) * (2 : ℝ) ^ (-γ * (K : ℝ))) * (E3.card : ℝ) / (2 : ℝ) ^ (M - 1)) =
          (E3.card : ℝ) / (2 : ℝ) ^ (M - 1) := by
        calc _ = (2 * (1 / 2)) * ((2 : ℝ) ^ (γ * (K : ℝ)) * (2 : ℝ) ^ (-γ * (K : ℝ))) *
              ((E3.card : ℝ) / (2 : ℝ) ^ (M - 1)) := by ring
          _ = _ := by rw [hinv_2g]; ring
      rwa [hl] at hm
    have hr_lb : (K : ℝ) / 16 - 1 ≤ (r : ℝ) := by
      have : K ≤ 16 * r + 15 := by
        have := Nat.div_add_mod K 16; have := Nat.mod_lt K (by decide : 0 < 16); omega
      have hK_r : (K : ℝ) ≤ 16 * (r : ℝ) + 15 := by exact_mod_cast this
      linarith
    have h23_bd : ((2 : ℝ) / 3) ^ r ≤ (3 / 2 : ℝ) * (((2 : ℝ) / 3) ^ (1 / 16 : ℝ)) ^ K := by
      rw [← Real.rpow_natCast ((2 : ℝ) / 3) r, ← Real.rpow_natCast (((2 : ℝ) / 3) ^ (1 / 16 : ℝ)) K,
        ← Real.rpow_mul (by norm_num)]
      have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num) hr_lb
      calc (2 / 3 : ℝ) ^ (r : ℝ) ≤ (2 / 3 : ℝ) ^ ((K : ℝ) / 16 - 1) := h
        _ = (2 / 3 : ℝ) ^ (-1 : ℝ) * (2 / 3 : ℝ) ^ (1 / 16 * (K : ℝ)) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ = (3 / 2 : ℝ) * (2 / 3 : ℝ) ^ (1 / 16 * (K : ℝ)) := by norm_num
    have h2g_pow : (2 : ℝ) ^ (γ * (K : ℝ)) = ((2 : ℝ) ^ γ) ^ K := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    calc _ ≤ 2 * (2 : ℝ) ^ (γ * (K : ℝ)) * ((2 : ℝ) / 3) ^ r := hstep1
      _ ≤ 2 * (2 : ℝ) ^ (γ * (K : ℝ)) * ((3 / 2 : ℝ) * (((2 : ℝ) / 3) ^ (1 / 16 : ℝ)) ^ K) :=
          mul_le_mul_of_nonneg_left h23_bd (by positivity)
      _ = 3 * ((2 : ℝ) ^ γ * ((2 : ℝ) / 3) ^ (1 / 16 : ℝ)) ^ K := by
          rw [h2g_pow, mul_pow]; ring
  have hun : (((dyadicOddShell M).filter (fun x : ℕ => ∀ t : ℕ, 1 ≤ t → t ≤ K →
        (2 : ℝ) ^ (-γ * (K : ℝ)) * (x : ℝ) < ((syrOddStepP 3 c)^[t] x : ℝ))).card : ℝ) ≤
      (((dyadicOddShell M).filter (fun x => numDescRec 3 c x K < r ∧ syrValSumP 3 c x K ≤ M - 1)).card : ℝ) +
      (((dyadicOddShell M).filter (fun x => r ≤ numDescRec 3 c x K ∧ syrValSumP 3 c x K ≤ M - 1 ∧
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-γ * (K : ℝ)) < cumMinDropFrom 3 c x 1 K)).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hdiv := div_le_div_of_nonneg_right hun hS_pos.le
  rw [add_div] at hdiv; linarith

/-- Actual-orbit geometric descent exponential tail on `dyadicOddShell M` at `γ = 1 / 32`. -/
theorem oddShell_p3_actual_orbit_geometric_descent_exp_tail {c M K : ℕ}
    (hc : c % 2 = 1) (hM : 1 ≤ M) (hK : 1 ≤ K) (h3K : 3 * K ≤ M - 1)
    (hcarry : 2 * (c : ℝ) * ((3 : ℝ) / 2) ^ K * (2 : ℝ) ^ ((K : ℝ) / 32) ≤ (2 : ℝ) ^ M) :
    (((dyadicOddShell M).filter (fun x : ℕ => ∀ t : ℕ, 1 ≤ t → t ≤ K →
      (2 : ℝ) ^ (-(K : ℝ) / 32) * (x : ℝ) < ((syrOddStepP 3 c)^[t] x : ℝ))).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤
      (49 / 50 : ℝ) ^ K + 3 * ((8 : ℝ) / 9) ^ ((K : ℝ) / 32) := by
  have h := oddShell_p3_actual_orbit_geom_descent_param (γ := 1 / 32) hc hM hK h3K
    (by norm_num) le_rfl (by rwa [show (1 / 32 : ℝ) * (K : ℝ) = (K : ℝ) / 32 by ring])
  have hbase : ((2 : ℝ) ^ (1 / 32 : ℝ) * ((2 : ℝ) / 3) ^ (1 / 16 : ℝ)) ^ K =
      ((8 : ℝ) / 9) ^ ((K : ℝ) / 32) := by
    have h23 : ((2 : ℝ) / 3) ^ (1 / 16 : ℝ) = ((4 : ℝ) / 9) ^ (1 / 32 : ℝ) := by
      rw [show (4 : ℝ) / 9 = ((2 : ℝ) / 3) ^ 2 by norm_num, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h23, ← Real.mul_rpow (by norm_num) (by norm_num),
      show (2 : ℝ) * (4 / 9) = 8 / 9 by norm_num, ← Real.rpow_natCast _ K,
      ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have heq_f : ∀ x : ℕ, (∀ t : ℕ, 1 ≤ t → t ≤ K → (2 : ℝ) ^ (-(K : ℝ) / 32) * (x : ℝ) < ((syrOddStepP 3 c)^[t] x : ℝ)) ↔
      (∀ t : ℕ, 1 ≤ t → t ≤ K → (2 : ℝ) ^ (-(1 / 32 : ℝ) * (K : ℝ)) * (x : ℝ) < ((syrOddStepP 3 c)^[t] x : ℝ)) := fun _ => by
    rw [show -(1 / 32 : ℝ) * (K : ℝ) = -(K : ℝ) / 32 by ring]
  simp_rw [heq_f]; rwa [hbase] at h

/-- Sharper rational corollary at `γ = 1 / 64`: `≤ 4 * (99 / 100)^K`. -/
theorem oddShell_p3_actual_orbit_geometric_descent_exp_tail_1_64 {c M K : ℕ}
    (hc : c % 2 = 1) (hM : 1 ≤ M) (hK : 1 ≤ K) (h3K : 3 * K ≤ M - 1)
    (hcarry : 2 * (c : ℝ) * ((3 : ℝ) / 2) ^ K * (2 : ℝ) ^ ((K : ℝ) / 64) ≤ (2 : ℝ) ^ M) :
    (((dyadicOddShell M).filter (fun x : ℕ => ∀ t : ℕ, 1 ≤ t → t ≤ K →
      (2 : ℝ) ^ (-(K : ℝ) / 64) * (x : ℝ) < ((syrOddStepP 3 c)^[t] x : ℝ))).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤ 4 * (99 / 100 : ℝ) ^ K := by
  have h := oddShell_p3_actual_orbit_geom_descent_param (γ := 1 / 64) hc hM hK h3K
    (by norm_num) (by norm_num) (by rwa [show (1 / 64 : ℝ) * (K : ℝ) = (K : ℝ) / 64 by ring])
  have hbase_le : (2 : ℝ) ^ (1 / 64 : ℝ) * ((2 : ℝ) / 3) ^ (1 / 16 : ℝ) ≤ 99 / 100 := by
    have h23 : ((2 : ℝ) / 3) ^ (1 / 16 : ℝ) = ((16 : ℝ) / 81) ^ (1 / 64 : ℝ) := by
      rw [show (16 : ℝ) / 81 = ((2 : ℝ) / 3) ^ 4 by norm_num, ← Real.rpow_natCast _ 4,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h23, ← Real.mul_rpow (by norm_num) (by norm_num),
      show (2 : ℝ) * (16 / 81) = 32 / 81 by norm_num]
    have hp := Real.rpow_le_rpow (by positivity) (by norm_num : (32 / 81 : ℝ) ≤ (99 / 100 : ℝ) ^ 64)
      (by norm_num : (0 : ℝ) ≤ 1 / 64)
    rw [← Real.rpow_natCast (99 / 100 : ℝ) 64, ← Real.rpow_mul (by norm_num)] at hp
    norm_num at hp; exact hp
  have hp1 : (49 / 50 : ℝ) ^ K ≤ (99 / 100 : ℝ) ^ K := pow_le_pow_left₀ (by norm_num) (by norm_num) K
  have hp2 : ((2 : ℝ) ^ (1 / 64 : ℝ) * ((2 : ℝ) / 3) ^ (1 / 16 : ℝ)) ^ K ≤ (99 / 100 : ℝ) ^ K :=
    pow_le_pow_left₀ (by positivity) hbase_le K
  have heq_f : ∀ x : ℕ, (∀ t : ℕ, 1 ≤ t → t ≤ K → (2 : ℝ) ^ (-(K : ℝ) / 64) * (x : ℝ) < ((syrOddStepP 3 c)^[t] x : ℝ)) ↔
      (∀ t : ℕ, 1 ≤ t → t ≤ K → (2 : ℝ) ^ (-(1 / 64 : ℝ) * (K : ℝ)) * (x : ℝ) < ((syrOddStepP 3 c)^[t] x : ℝ)) := fun _ => by
    rw [show -(1 / 64 : ℝ) * (K : ℝ) = -(K : ℝ) / 64 by ring]
  simp_rw [heq_f]; linarith

/-! ## 4. Principal `PT #321` Bundled Theorem -/

/-- Principal `PT #321` theorem bundle: universal `2`-adic valuation-sum Chernoff tail, exact
`r`-th strict ladder-epoch equivalences, `p = 3` and all-odd `p ≥ 5` multi-record super-unit
generating functions (with rational certificates `C_3(sStarP 3) < 12 / 7` and `50 / 49 < sStarP 5`),
unconditional finite-shell dual exponential record concentration and linear descending mean
(`K / 32 - 35 / 32`), all-order `p = 3` ascending-record and `p ≥ 5` `α`-slack descending-record
moment hierarchies, all-order `r`-record ladder-time moments, exact `NegBin(r, 1/2)` cumulative
downward overshoot MGF, actual-orbit geometric descent carry transfer (`γ = 1 / 32` and
`γ = 1 / 64`), dual foil separation (`3x - 1@5`, `5x + 1@13, 17`), and explicit non-vacuity
shell witnesses. -/
theorem odd_c_wiener_hopf_multi_record_ladder_concentration_and_dual_dichotomy_core :
    (∀ p c K R x0 a : ℕ, p % 2 = 1 → 3 ≤ p → c % 2 = 1 → x0 % 2 = 1 → a % 2 = 1 →
      (((Finset.range (2 ^ R)).filter
        (fun j => R < syrValSumP p c (x0 + 2 * a * j) K)).card : ℝ) / (2 : ℝ) ^ R ≤
        (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ R) ∧
    (∀ p c x r K : ℕ, ∀ lam : ℝ, 1 ≤ p → 1 ≤ r →
      (1 ≤ rthDescStep p c x r lam K ↔ r ≤ descRecFrom p c x lam K) ∧
      (1 ≤ rthAscStep p c x r lam K ↔ r ≤ ascRecFrom p c x lam K)) ∧
    ((2 : ℝ) ^ (1 + thetaStarP 3) - 1 < 12 / 7 ∧ (50 : ℝ) / 49 < sStarP 5 ∧
      (2 : ℕ) ^ 7 * 2 ^ 12 = 524288 ∧ (3 : ℕ) ^ 12 = 531441) ∧
    (∀ c K R x0 a r : ℕ, ∀ lam s : ℝ, c % 2 = 1 → x0 % 2 = 1 → a % 2 = 1 →
      0 < lam → lam ≤ 1 → 1 ≤ s → s ≤ sStarP 3 →
      cylDescRthTruncGF 3 c K R x0 a r lam s ≤
        ((2 : ℝ) ^ (1 + theta1P 3 s) - 1) ^ r * lam ^ (-(theta1P 3 s))) ∧
    (∀ p c K R x0 a r : ℕ, ∀ lam s : ℝ, p % 2 = 1 → 5 ≤ p → c % 2 = 1 → x0 % 2 = 1 → a % 2 = 1 →
      1 ≤ r → 1 ≤ lam → 1 ≤ s → s ≤ sStarP p → (p : ℝ) ^ K ≤ lam * (2 : ℝ) ^ R →
      cylAscRthGF p c K R x0 a r lam s ≤
        ((p : ℝ) / 2) ^ (-(r : ℝ) * theta1P p s) * lam ^ (-(theta1P p s))) ∧
    (∀ c M K r : ℕ, c % 2 = 1 → 1 ≤ M → 3 * K ≤ M - 1 →
      (1 ≤ r → r ≤ K / 16 →
        (((dyadicOddShell M).filter (fun x => numDescRec 3 c x K < r)).card : ℝ) /
          ((dyadicOddShell M).card : ℝ) ≤ 2 * (49 / 50 : ℝ) ^ K) ∧
      (K : ℝ) / 32 - 35 / 32 ≤
        (∑ x ∈ dyadicOddShell M, (numDescRec 3 c x K : ℝ)) / ((dyadicOddShell M).card : ℝ)) ∧
    (∀ c M K k : ℕ, c % 2 = 1 → 1 ≤ M → 1 ≤ k → (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) →
      (∑ x ∈ dyadicOddShell M, (numAscRec 3 c x K : ℝ) ^ k) / ((dyadicOddShell M).card : ℝ) ≤
        (k.factorial : ℝ) / (1 - 107 / 146 : ℝ) ^ k) ∧
    (∀ p : ℕ, p % 2 = 1 → 5 ≤ p → 0 < deltaPlusP p) ∧
    (∀ p c M K r : ℕ, ∀ s : ℝ, p % 2 = 1 → 5 ≤ p → c % 2 = 1 → 1 ≤ M → 1 ≤ r →
      1 ≤ s → s ≤ sStarP p →
      (((dyadicOddShell M).filter (fun x => numAscRec p c x K < r)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤
        ((p : ℝ) / 2) ^ (-(r : ℝ) * theta1P p s) * s ^ (-(K : ℤ)) +
          (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (M - 1)) ∧
    (∀ p c M K k : ℕ, ∀ α : ℝ, p % 2 = 1 → 5 ≤ p → c % 2 = 1 → 1 ≤ M → 1 ≤ k →
      0 < α → α < 1 → (p : ℝ) ^ K ≤ α * (2 : ℝ) ^ (M - 1) →
      shellDescRecMomentCond p c M K k α ≤ (k.factorial : ℝ) / (1 - uDownP p) ^ k) ∧
    (∀ c M K r k : ℕ, c % 2 = 1 → 1 ≤ M → 1 ≤ r → 1 ≤ k → 3 * K ≤ M - 1 →
      shellDescRthMoment 3 c M K r k ≤
        (((2 : ℝ) ^ (1 + theta1P 3 (19 / 18)) - 1) ^ r + 1) * (k.factorial : ℝ) * (19 : ℝ) ^ k) ∧
    (∀ c K R x0 a r : ℕ, ∀ β : ℝ, c % 2 = 1 → x0 % 2 = 1 → a % 2 = 1 → 0 < β →
      cylMinRatioPowCond 3 c K R x0 a r β ≤ (1 / (2 - (2 : ℝ) ^ (-β))) ^ r) ∧
    (∀ c M K : ℕ, c % 2 = 1 → 1 ≤ M → 1 ≤ K → 3 * K ≤ M - 1 →
      2 * (c : ℝ) * ((3 : ℝ) / 2) ^ K * (2 : ℝ) ^ ((K : ℝ) / 32) ≤ (2 : ℝ) ^ M →
      (((dyadicOddShell M).filter (fun x : ℕ => ∀ t : ℕ, 1 ≤ t → t ≤ K →
        (2 : ℝ) ^ (-(K : ℝ) / 32) * (x : ℝ) < ((syrOddStepP 3 c)^[t] x : ℝ))).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤
        (49 / 50 : ℝ) ^ K + 3 * ((8 : ℝ) / 9) ^ ((K : ℝ) / 32)) ∧
    ((∀ K : ℕ, orbitDescRecCount syrNegStep31 5 K = 0) ∧
      (∀ K : ℕ, orbitDescRecCount (syrOddStepP 5 1) 13 K = 0) ∧
      (∀ K : ℕ, orbitDescRecCount (syrOddStepP 5 1) 17 K = 0) ∧
      (3 * 5 ≤ 15 ∧ 3 * 4 ≤ 12 ∧ 2 * 1 * 3 ^ 5 ≤ 2 ^ 16 ∧ 2 * 5 * 3 ^ 4 ≤ 2 ^ 13 ∧
        5 ^ 3 ≤ 2 ^ 7 ∧ 7 ^ 2 ≤ 2 ^ 6)) := by
  have hf := dual_foil_neg31_and_pos51_separation
  exact ⟨fun _ _ _ _ _ _ hp hp3 hc hx0 ha => cyl_valsum_gt_R_chernoff hp hp3 hc hx0 ha,
    fun _ _ _ _ _ _ hp hr => ⟨rthDescStep_pos_iff_le_descRecFrom hp hr,
      rthAscStep_pos_iff_le_ascRecFrom hp hr⟩,
    ⟨p3_C3_s_star_lt_twelve_sevenths.2.1, p5_s_star_gt_fifty_fortyninths.2,
      p3_C3_s_star_lt_twelve_sevenths.2.2.1, p3_C3_s_star_lt_twelve_sevenths.2.2.2⟩,
    fun _ _ _ _ _ _ _ _ hc hx0 ha hl0 hl1 hs1 hs =>
      p3_cyl_desc_rth_superunit_gf hc hx0 ha hl0 hl1 hs1 hs,
    fun _ _ _ _ _ _ _ _ _ hp hp5 hc hx0 ha hr hl hs1 hs hcond =>
      p_ge5_cyl_asc_rth_superunit_gf hp hp5 hc hx0 ha hr hl hs1 hs hcond,
    fun _ _ _ _ hc hM h3K => oddShell_p3_desc_rec_exp_lower_tail_and_linear_mean hc hM h3K,
    fun _ _ _ _ hc hM hk hcond => (oddShell_p3_asc_rec_all_order_moment_hierarchy hc hM hk hcond).1,
    fun _ hp hp5 => (deltaPlusP_pos_and_exp_decay hp hp5).1,
    fun _ _ _ _ _ _ hp hp5 hc hM hr hs1 hs =>
      oddShell_p_ge5_asc_rec_exp_lower_tail_and_delta hp hp5 hc hM hr hs1 hs,
    fun _ _ _ _ _ _ hp hp5 hc hM hk hα0 hα1 hcond =>
      (oddShell_p_ge5_desc_rec_alpha_slack_moment_hierarchy hp hp5 hc hM hk hα0 hα1 hcond).1,
    fun _ _ _ _ _ hc hM hr hk h3K => oddShell_p3_rth_desc_time_moment_hierarchy hc hM hr hk h3K,
    fun _ _ _ _ _ _ _ hc hx0 ha hβ => (negbin_overshoot_mgf_exact_and_cyl_bound hc hx0 ha hβ).1,
    fun _ _ _ hc hM hK h3K hcarry =>
      oddShell_p3_actual_orbit_geometric_descent_exp_tail hc hM hK h3K hcarry,
    ⟨hf.2.1, hf.2.2.2.1.2.2, hf.2.2.2.2.1.2.2,
      by decide, by decide, by decide, by decide, by decide, by decide⟩⟩

end PostTaoBridge.OddCWienerHopfMultiLadderDescentCore

/- APAF Bioinformatics | OddCWienerHopfMultiLadderDescentCore.lean | Approved | 2026-12-28 -/
