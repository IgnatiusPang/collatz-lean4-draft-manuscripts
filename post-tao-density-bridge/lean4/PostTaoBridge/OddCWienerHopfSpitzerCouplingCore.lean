/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PostTaoBridge.OddCWienerHopfRecordRenewalCore
import PostTaoBridge.OddCWienerHopfSpitzerMoments
import PostTaoBridge.OddCWienerHopfSpitzerWald

/-!
# Peak-Duration Excursion Coupling, Carry Transfers, & Dual Foils (`PT #320` Core)

Principal module for `PT-NEXT-WIENER-HOPF-SPITZER-GENERATING-MOMENTS-AND-EXCURSION-COUPLING` (`PT #320`):

1. **Actual-orbit `dyadicOddShell M` carry transfers**:
   - `oddShell_p3_actual_orbit_drop_moment_hierarchy` (`2 * c * (3/2)^K ≤ 2^M`, `3^K ≤ 2^(M-1)`);
   - `oddShell_p_ge5_actual_orbit_defective_survival` (`p^K ≤ 2^(M-1)`, `≥ 1 - uDownP p > 0`).
2. **Joint peak-before-drop and duration excursion coupling (`p = 3`, `dyadicOddShell M`)**:
   - `tLam lam = Nat.ceil (Real.log lam / Real.log (3 / 2))` exact step-count lower bound;
   - `oddShell_p3_joint_peak_duration_coupling`: `≤ min (72 / (73 * lam)) ((rhoStarP 3)^T)`;
   - `oddShell_p3_peak_before_drop_coupling`: `≤ if tLam lam < K then min (72/(73*lam)) ((rhoStarP 3)^(tLam lam)) else 0`;
   - `oddShell_p3_actual_orbit_peak_duration_coupling`: factor-`2` actual-orbit transfer.
3. **Dual foil separation & explicit non-vacuity shell witnesses**:
   `3x - 1` at `x = 5`, `5x + 1` at `x = 13` and `x = 17` (all with `τ_drop > K` for all `K : ℕ`).
4. **Principal bundled theorem**:
   `odd_c_wiener_hopf_spitzer_generating_moments_and_excursion_coupling_core`.

**Scope limit:** Governs exact `2`-adic branching singularity `s_*(p)`, joint generating functions,
finite-shell moment hierarchies, Wald brackets, excursion couplings, and carry transfers on
`dyadicOddShell M`. Does not exclude zero-density divergent orbits or nontrivial cycles of `3x + 1`,
and does not close the Collatz conjecture or Wall 3 Q1.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCWienerHopfSpitzerCouplingCore

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCLundbergRuinSharpness
open PostTaoBridge.OddCTwoBarrierRuinAndWald
open PostTaoBridge.OddCWienerHopfBase
open PostTaoBridge.OddCWienerHopfCramerSharpening
open PostTaoBridge.OddCWienerHopfDownwardSharpening
open PostTaoBridge.OddCWienerHopfRecordRenewalCore
open PostTaoBridge.OddCWienerHopfSpitzerBase
open PostTaoBridge.OddCWienerHopfSpitzerMoments
open PostTaoBridge.OddCWienerHopfSpitzerWald

/-! ## 1. Actual-Orbit `dyadicOddShell M` Carry Transfers -/

/-- Exact actual-orbit drop time `τ_drop ∧ K` on `dyadicOddShell M`. -/
noncomputable def truncActualDrop (p c x K : ℕ) : ℕ :=
  if h : ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧ ((syrOddStepP p c)^[t] x : ℝ) < (x : ℝ)
  then Nat.find h else K

/-- `k`-th actual-orbit drop-time moment `E_shell[(τ_drop ∧ K)^k]` on `dyadicOddShell M`. -/
noncomputable def shellActualDropMoment (p c M K k : ℕ) : ℝ :=
  (∑ x ∈ dyadicOddShell M, ((truncActualDrop p c x K : ℕ) : ℝ) ^ k) / ((dyadicOddShell M).card : ℝ)

private lemma p3_valsum_ge_steps {c x : ℕ} (hc : c % 2 = 1) (hx : x % 2 = 1) :
    ∀ t : ℕ, t ≤ syrValSumP 3 c x t
  | 0 => by simp [syrValSumP]
  | t + 1 => by
      have hsp := syrOddStepP_spec (p := 3) (by decide) hc hx
      simp only [syrValSumP]; linarith [hsp.1, p3_valsum_ge_steps hc hsp.2.2 t]

private lemma p3_carry_div_le {c x : ℕ} (hc : c % 2 = 1) (hx : x % 2 = 1) :
    ∀ t : ℕ, (syrTupleCP 3 c x t : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t ≤ (c : ℝ) * (((3 : ℝ) / 2) ^ t - 1)
  | 0 => by simp [syrTupleCP, syrValSumP]
  | t + 1 => by
      have hsp := syrOddStepP_spec (p := 3) (by decide) hc hx
      have hih := p3_carry_div_le hc hsp.2.2 t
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
          rw [Function.iterate_succ_apply] at haff_all
          rw [hS_eq, pow_add] at haff_all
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
                (pow_le_pow_right₀ (by norm_num) (p3_valsum_ge_steps hc hx (t + 1)))
          _ = (c : ℝ) / 2 * ((3 : ℝ) / 2) ^ t := by rw [pow_succ', div_pow]; field_simp
      rw [hstep_c, pow_succ']; linarith [h1, hih]

/-- Helper: under `2 * c * (3/2)^K ≤ 2^M`, `x ≤ T_{3,c}^j(x)` implies `2^{S_j(x)} < 2 * 3^j`. -/
private lemma p3_ge_x_implies_ratio_gt_half {c M K j x : ℕ}
    (hc : c % 2 = 1) (hcarry : 2 * (c : ℝ) * ((3 : ℝ) / 2) ^ K ≤ (2 : ℝ) ^ M)
    (hx : x ∈ dyadicOddShell M) (hjK : j ≤ K) (hge_x : (x : ℝ) ≤ ((syrOddStepP 3 c)^[j] x : ℝ)) :
    (2 : ℝ) ^ syrValSumP 3 c x j < 2 * (3 : ℝ) ^ j := by
  have hmem := Finset.mem_filter.mp hx
  have hx_lo : (2 : ℝ) ^ M ≤ (x : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hmem.1).1
  have hx_pos : (0 : ℝ) < (x : ℝ) := by linarith [show (0 : ℝ) < (2 : ℝ) ^ M by positivity]
  have haff : (2 : ℝ) ^ syrValSumP 3 c x j * ((syrOddStepP 3 c)^[j] x : ℝ) =
      (3 : ℝ) ^ j * (x : ℝ) + (syrTupleCP 3 c x j : ℝ) := by
    exact_mod_cast syr_affine_identity_general_p 3 c j x (by decide) hc hmem.2
  have hcb := p3_carry_div_le hc hmem.2 j
  have h32 : ((3 : ℝ) / 2) ^ j ≤ ((3 : ℝ) / 2) ^ K := pow_le_pow_right₀ (by norm_num) hjK
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hc_half : (syrTupleCP 3 c x j : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x j < (x : ℝ) / 2 := by nlinarith
  have hEq : ((syrOddStepP 3 c)^[j] x : ℝ) =
      (x : ℝ) * ((3 : ℝ) ^ j / (2 : ℝ) ^ syrValSumP 3 c x j) +
      (syrTupleCP 3 c x j : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x j := by
    field_simp [(by positivity : (2 : ℝ) ^ syrValSumP 3 c x j ≠ 0)]; linarith
  have hhalf : (1 / 2 : ℝ) < (3 : ℝ) ^ j / (2 : ℝ) ^ syrValSumP 3 c x j := by nlinarith
  rw [lt_div_iff₀ (by positivity)] at hhalf; linarith

/-- Helper: `2 * 3^t < 2^((M - 1) + 1)` under `t < K` and `3^K ≤ 2^(M - 1)`. -/
private lemma two_mul_three_pow_lt {M K t : ℕ}
    (hcond : (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1)) (hM2 : 2 ≤ M) (ht : t < K) :
    (2 : ℝ) * (3 : ℝ) ^ t < (2 : ℝ) ^ ((M - 1) + 1) := by
  have hle : (3 : ℝ) ^ t ≤ (2 : ℝ) ^ (M - 1) := le_trans (pow_le_pow_right₀ (by norm_num) ht.le) hcond
  have hne : (3 : ℝ) ^ t ≠ (2 : ℝ) ^ (M - 1) := by
    cases t with
    | zero => simp only [pow_zero]; exact ne_of_lt (one_lt_pow₀ (by norm_num) (by omega))
    | succ t' =>
        intro heq
        exact (odd_pow_ne_two_pow (p := 3) (by decide) (by decide) (by omega : 1 ≤ t' + 1)).1
          (by exact_mod_cast heq)
  rw [pow_succ']; linarith [lt_of_le_of_ne hle hne]

/-- Actual-orbit `p = 3` all-order drop-time moment hierarchy on `dyadicOddShell M`. -/
theorem oddShell_p3_actual_orbit_drop_moment_hierarchy {c M K k : ℕ}
    (hc : c % 2 = 1) (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hcarry : 2 * (c : ℝ) * ((3 : ℝ) / 2) ^ K ≤ (2 : ℝ) ^ M)
    (hcond : (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1)) :
    shellActualDropMoment 3 c M K k ≤ (2 : ℝ) ^ (thetaStarP 3) * (k.factorial : ℝ) / (1 - 18 / 19 : ℝ) ^ k := by
  have hρ_lt : rhoStarP 3 < 18 / 19 := p3_rho_star_lt_eighteen_nineteenths.1
  have hρ_pos : 0 < rhoStarP 3 := (thetaStarP_basic (p := 3) (by decide)).2.2.2.2.1
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM)
  by_cases hK0 : K = 0
  · subst hK0; unfold shellActualDropMoment
    have hz : ∀ x ∈ dyadicOddShell M, ((truncActualDrop 3 c x 0 : ℕ) : ℝ) ^ k = 0 := fun x _ => by
      have : truncActualDrop 3 c x 0 = 0 := by
        unfold truncActualDrop
        split_ifs with h
        · obtain ⟨_, h1, h0, _⟩ := Nat.find_spec h; omega
        · rfl
      rw [this, Nat.cast_zero, zero_pow (by omega : k ≠ 0)]
    rw [Finset.sum_eq_zero hz, zero_div]; positivity
  have hM2 : 2 ≤ M := by
    by_contra hm1; have : M = 1 := by omega
    subst this; norm_num at hcond
    have : (3 : ℝ) ≤ (3 : ℝ) ^ K := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : 1 ≤ K)
    linarith
  have htail_bd : ∀ t < K,
      (((dyadicOddShell M).filter (fun x => t < truncActualDrop 3 c x K)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ (2 : ℝ) ^ (thetaStarP 3) * (18 / 19 : ℝ) ^ t := fun t ht => by
    have hsub : (dyadicOddShell M).filter (fun x => t < truncActualDrop 3 c x K) ⊆
        (dyadicOddShell M).filter (fun x => firstDownStep 3 c x 2 t = 0) := fun x hx => by
      obtain ⟨hxS, htl⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hxS, (firstDownStep_eq_zero_iff (by decide) t x 2).mpr fun j hj1 hjt => ?_⟩
      have hge_x : (x : ℝ) ≤ ((syrOddStepP 3 c)^[j] x : ℝ) := by
        by_contra hlt; push Not at hlt
        unfold truncActualDrop at htl
        have hex : ∃ s : ℕ, 1 ≤ s ∧ s ≤ K ∧ ((syrOddStepP 3 c)^[s] x : ℝ) < (x : ℝ) := ⟨j, hj1, by omega, hlt⟩
        simp only [hex, ↓reduceDIte] at htl
        have := Nat.find_min' hex ⟨hj1, by omega, hlt⟩; omega
      exact p3_ge_x_implies_ratio_gt_half hc hcarry hxS (by omega) hge_x
    have hcard_rhs : (((dyadicOddShell M).filter (fun x => firstDownStep 3 c x 2 t = 0)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) = cylSurvProb 3 c t (M - 1) (2 ^ M + 1) 1 2 := by
      unfold cylSurvProb
      rw [oddShell_card_eq_range_filter (M := M) (P := fun x => firstDownStep 3 c x 2 t = 0) hM,
        dyadicOddShell_card hM, Nat.cast_pow, Nat.cast_ofNat]
    have hc_le : (((dyadicOddShell M).filter (fun x => t < truncActualDrop 3 c x K)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ cylSurvProb 3 c t (M - 1) (2 ^ M + 1) 1 2 :=
      hcard_rhs ▸ div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hS_pos.le
    have h2_3t := two_mul_three_pow_lt hcond hM2 ht
    exact le_trans hc_le (le_trans (cylSurvProb_p3_le_rho_pow hc t (M - 1) (2 ^ M + 1) 1 2
      (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) (by norm_num) h2_3t)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_pos.le hρ_lt.le t) (by positivity)))
  unfold shellActualDropMoment
  have htel : ∑ x ∈ dyadicOddShell M, ((truncActualDrop 3 c x K : ℕ) : ℝ) ^ k =
      ∑ t ∈ Finset.range K, (((t + 1 : ℕ) : ℝ) ^ k - (t : ℝ) ^ k) *
        (((dyadicOddShell M).filter (fun x => t < truncActualDrop 3 c x K)).card : ℝ) := by
    have hi : ∀ x ∈ dyadicOddShell M, ((truncActualDrop 3 c x K : ℕ) : ℝ) ^ k =
        ∑ t ∈ Finset.range K, if t < truncActualDrop 3 c x K then
          ((t + 1 : ℕ) : ℝ) ^ k - (t : ℝ) ^ k else 0 := fun x _ => by
      have hle : truncActualDrop 3 c x K ≤ K := by
        unfold truncActualDrop; split_ifs with h; exact (Nat.find_spec h).2.1; exact le_rfl
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
        show (Finset.range K).filter (fun t => t < truncActualDrop 3 c x K) =
          Finset.range (truncActualDrop 3 c x K) by
            ext t; simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h hle, h⟩⟩,
        Finset.sum_range_sub (fun t => (t : ℝ) ^ k)]
      simp [zero_pow (by omega : k ≠ 0)]
    rw [Finset.sum_congr rfl hi, Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; ring
  rw [htel, Finset.sum_div]
  calc ∑ t ∈ Finset.range K, (((t + 1 : ℕ) : ℝ) ^ k - (t : ℝ) ^ k) * _ / ((dyadicOddShell M).card : ℝ)
      = ∑ t ∈ Finset.range K, (((t + 1 : ℕ) : ℝ) ^ k - (t : ℝ) ^ k) *
          ((((dyadicOddShell M).filter (fun x => t < truncActualDrop 3 c x K)).card : ℝ) / ((dyadicOddShell M).card : ℝ)) :=
        Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ t ∈ Finset.range K, ((k.factorial : ℝ) * (Nat.choose (t + k - 1) (k - 1) : ℝ)) *
          ((2 : ℝ) ^ (thetaStarP 3) * (18 / 19 : ℝ) ^ t) :=
        Finset.sum_le_sum fun t ht => mul_le_mul (pow_succ_sub_le_fact_choose t k hk)
          (htail_bd t (Finset.mem_range.mp ht)) (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (thetaStarP 3) * (k.factorial : ℝ) * ∑ t ∈ Finset.range K,
          (Nat.choose (t + (k - 1)) (k - 1) : ℝ) * (18 / 19 : ℝ) ^ t := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
        rw [show t + k - 1 = t + (k - 1) by omega]; ring
    _ ≤ (2 : ℝ) ^ (thetaStarP 3) * (k.factorial : ℝ) * (1 / (1 - 18 / 19 : ℝ) ^ ((k - 1) + 1)) :=
        mul_le_mul_of_nonneg_left (sum_choose_mul_pow_le (by norm_num) (by norm_num) (k - 1) K) (by positivity)
    _ = (2 : ℝ) ^ (thetaStarP 3) * (k.factorial : ℝ) / (1 - 18 / 19 : ℝ) ^ k := by
        rw [Nat.sub_add_cancel hk]; ring

/-- Zero-carry-loss actual-orbit defective survival on `dyadicOddShell M` for all odd `p ≥ 5`. -/
theorem oddShell_p_ge5_actual_orbit_defective_survival {p c M K : ℕ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1) (hM : 1 ≤ M)
    (hcond : (p : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1)) :
    1 - uDownP p ≤ (((dyadicOddShell M).filter
      (fun x : ℕ => ∀ t : ℕ, 1 ≤ t → t ≤ K → (x : ℝ) < ((syrOddStepP p c)^[t] x : ℝ))).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ∧ 0 < 1 - uDownP p := by
  have hu_b := uDownP_sum_id_and_strict_bounds hp hp5
  have hsub : (Finset.range (2 ^ (M - 1))).filter
        (fun j => firstDownStep p c (2 ^ M + 1 + 2 * 1 * j) 1 K = 0) ⊆
      (Finset.range (2 ^ (M - 1))).filter
        (fun j => ∀ t : ℕ, 1 ≤ t → t ≤ K →
          ((2 ^ M + 1 + 2 * 1 * j : ℕ) : ℝ) < ((syrOddStepP p c)^[t] (2 ^ M + 1 + 2 * 1 * j) : ℝ)) := by
    intro j hj; obtain ⟨hjR, h0⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hjR, fun t ht1 htK => ?_⟩
    set x := 2 ^ M + 1 + 2 * 1 * j
    have hlt := (firstDownStep_eq_zero_iff (by omega) K x 1).mp h0 t ht1 htK
    have hodd : x % 2 = 1 := by dsimp [x]; have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega
    have haff : (2 : ℝ) ^ syrValSumP p c x t * ((syrOddStepP p c)^[t] x : ℝ) =
        (p : ℝ) ^ t * (x : ℝ) + (syrTupleCP p c x t : ℝ) := by
      exact_mod_cast syr_affine_identity_general_p p c t x hp hc hodd
    have h2 : (2 : ℝ) ^ syrValSumP p c x t * (x : ℝ) < (p : ℝ) ^ t * (x : ℝ) := by
      rw [one_mul] at hlt; exact mul_lt_mul_of_pos_right hlt (by dsimp [x]; positivity)
    exact lt_of_mul_lt_mul_left (a := (2 : ℝ) ^ syrValSumP p c x t)
      (by linarith [Nat.cast_nonneg (α := ℝ) (syrTupleCP p c x t)]) (by positivity)
  have hcard_le : shellSurvProb p c K M ≤
      (((dyadicOddShell M).filter (fun x : ℕ => ∀ t : ℕ, 1 ≤ t → t ≤ K →
        (x : ℝ) < ((syrOddStepP p c)^[t] x : ℝ))).card : ℝ) / ((dyadicOddShell M).card : ℝ) := by
    unfold shellSurvProb cylSurvProb
    rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM, Nat.cast_pow, Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)
  have hsurv := (p_ge5_finite_shell_superunit_gf_and_defective_survival hp hp5 hc hM le_rfl
    (wiener_hopf_branching_singularity_and_root_continuation hp (by omega)).1.le hcond).2.1
  exact ⟨le_trans hsurv hcard_le, by linarith [hu_b.2.2.1, hu_b.2.2.2]⟩

/-! ## 2. Joint Peak-Before-Drop & Duration Excursion Coupling (`p = 3`) -/

/-- Minimum number of `p = 3` steps `⌈log_{3/2}(λ)⌉` required to reach height `λ`. -/
noncomputable def tLam (lam : ℝ) : ℕ :=
  Nat.ceil (Real.log lam / Real.log (3 / 2))

lemma p3_tLam_le_of_ratio_ge {c x t : ℕ} {lam : ℝ}
    (hc : c % 2 = 1) (hx : x % 2 = 1) (hlam : 1 < lam)
    (hreach : lam * (2 : ℝ) ^ syrValSumP 3 c x t ≤ (3 : ℝ) ^ t) :
    tLam lam ≤ t := by
  have hlog32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hpow : lam ≤ ((3 : ℝ) / 2) ^ t := by
    have h2 : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ syrValSumP 3 c x t :=
      pow_le_pow_right₀ (by norm_num) (p3_valsum_ge_steps hc hx t)
    have h1 : lam * (2 : ℝ) ^ t ≤ (3 : ℝ) ^ t := le_trans (mul_le_mul_of_nonneg_left h2 (by linarith)) hreach
    rw [div_pow, le_div_iff₀ (by positivity)]; exact h1
  have hl := Real.log_le_log (by linarith) hpow
  rw [Real.log_pow] at hl
  exact Nat.ceil_le.mpr ((div_le_iff₀ hlog32).mpr hl)

/-- Ratio-walk joint peak-duration probability `P(M_{τ_-} ≥ λ, T ≤ τ_- ≤ K)` on `dyadicOddShell M`. -/
noncomputable def shellJointPeakDurProb (p c M K T : ℕ) (lam : ℝ) : ℝ :=
  (((dyadicOddShell M).filter (fun x =>
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧ T ≤ t ∧
      lam * (2 : ℝ) ^ syrValSumP p c x t ≤ (p : ℝ) ^ t ∧
      (∀ j : ℕ, 1 ≤ j → j < t → (2 : ℝ) ^ syrValSumP p c x j ≤ (p : ℝ) ^ j))).card : ℝ) /
    ((dyadicOddShell M).card : ℝ)

/-- Exact `p = 3` joint peak-duration excursion coupling on `dyadicOddShell M`. -/
theorem oddShell_p3_joint_peak_duration_coupling {c M K T : ℕ} {lam : ℝ}
    (hc : c % 2 = 1) (hM : max 13 (2 * Nat.log 2 c + 6) ≤ M) (hK : K ≤ M / 2 + 1) (hlam : 1 < lam) :
    shellJointPeakDurProb 3 c M K T lam ≤ min (72 / (73 * lam)) ((rhoStarP 3) ^ T) := by
  have hM13 : 13 ≤ M := le_trans (le_max_left _ _) hM
  have hM1 : 1 ≤ M := by omega
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM1)
  have h3K : (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) := by
    exact_mod_cast le_trans (Nat.pow_le_pow_right (by decide) hK) (three_pow_kcap_le_two_pow_pred hM13)
  refine le_min ?_ ?_
  · have hsub : (dyadicOddShell M).filter (fun x =>
        ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧ T ≤ t ∧ lam * (2 : ℝ) ^ syrValSumP 3 c x t ≤ (3 : ℝ) ^ t ∧
          (∀ j : ℕ, 1 ≤ j → j < t → (2 : ℝ) ^ syrValSumP 3 c x j ≤ (3 : ℝ) ^ j)) ⊆
        (dyadicOddShell M).filter (fun x => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
          lam * (2 : ℝ) ^ syrValSumP 3 c x t ≤ (3 : ℝ) ^ t) := fun x hx => by
      obtain ⟨hxS, t, ht1, htK, _, hreach, _⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxS, t, ht1, htK, hreach⟩
    have h3Kl : (3 : ℝ) ^ K ≤ lam * (2 : ℝ) ^ (M - 1) := by nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (M - 1) by positivity]
    exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hS_pos.le)
      (oddShell_p3_cramer_lundberg_72_73 hc hM1 hlam h3Kl)
  · by_cases hTK : T ≤ K
    · have hsub : (dyadicOddShell M).filter (fun x =>
          ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧ T ≤ t ∧ lam * (2 : ℝ) ^ syrValSumP 3 c x t ≤ (3 : ℝ) ^ t ∧
            (∀ j : ℕ, 1 ≤ j → j < t → (2 : ℝ) ^ syrValSumP 3 c x j ≤ (3 : ℝ) ^ j)) ⊆
          (dyadicOddShell M).filter (fun x => firstDownStep 3 c x 1 T = 0) := fun x hx => by
        obtain ⟨hxS, t, _, _, hTt, hreach, hall⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨hxS, (firstDownStep_one_eq_zero_iff_le (by decide) (by decide)).mpr fun j hj1 hjT => ?_⟩
        rcases eq_or_lt_of_le (le_trans hjT hTt) with rfl | hlt
        · norm_num; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ syrValSumP 3 c x j by positivity]
        · exact_mod_cast hall j hj1 hlt
      have hcard_rhs : (((dyadicOddShell M).filter (fun x => firstDownStep 3 c x 1 T = 0)).card : ℝ) /
          ((dyadicOddShell M).card : ℝ) = cylSurvProb 3 c T (M - 1) (2 ^ M + 1) 1 1 := by
        unfold cylSurvProb
        rw [oddShell_card_eq_range_filter (M := M) (P := fun x => firstDownStep 3 c x 1 T = 0) hM1,
          dyadicOddShell_card hM1, Nat.cast_pow, Nat.cast_ofNat]
      have hc_le : shellJointPeakDurProb 3 c M K T lam ≤ cylSurvProb 3 c T (M - 1) (2 ^ M + 1) 1 1 := by
        unfold shellJointPeakDurProb; push_cast
        exact hcard_rhs ▸ div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hS_pos.le
      have h3T : (1 : ℝ) * ((3 : ℕ) : ℝ) ^ T < (2 : ℝ) ^ ((M - 1) + 1) := by
        rw [one_mul, show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num]
        exact lt_of_le_of_lt (le_trans (pow_le_pow_right₀ (by norm_num) hTK) h3K)
          (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (Nat.lt_succ_self (M - 1)))
      have hs := cylSurvProb_p3_le_rho_pow hc T (M - 1) (2 ^ M + 1) 1 1
        (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) le_rfl h3T
      rw [Real.one_rpow, one_mul] at hs; exact le_trans hc_le hs
    · have hemp : (dyadicOddShell M).filter (fun x =>
          ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧ T ≤ t ∧ lam * (2 : ℝ) ^ syrValSumP 3 c x t ≤ ((3 : ℕ) : ℝ) ^ t ∧
            (∀ j : ℕ, 1 ≤ j → j < t → (2 : ℝ) ^ syrValSumP 3 c x j ≤ ((3 : ℕ) : ℝ) ^ j)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ _ ⟨_, _, htK, hTt, _, _⟩ => by omega
      unfold shellJointPeakDurProb; rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
      exact pow_nonneg (thetaStarP_basic (p := 3) (by decide)).2.2.2.2.1.le T

/-- Exact `p = 3` peak-before-drop coupling combining `tLam lam` and `72 / (73 * lam)`. -/
theorem oddShell_p3_peak_before_drop_coupling {c M K : ℕ} {lam : ℝ}
    (hc : c % 2 = 1) (hM : max 13 (2 * Nat.log 2 c + 6) ≤ M) (hK : K ≤ M / 2 + 1) (hlam : 1 < lam) :
    (((dyadicOddShell M).filter (fun x =>
      ∃ t : ℕ, 1 ≤ t ∧ t < K ∧ lam * (2 : ℝ) ^ syrValSumP 3 c x t ≤ (3 : ℝ) ^ t ∧
        (∀ j : ℕ, 1 ≤ j → j < t → (2 : ℝ) ^ syrValSumP 3 c x j ≤ (3 : ℝ) ^ j))).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤
      if tLam lam < K then min (72 / (73 * lam)) ((rhoStarP 3) ^ tLam lam) else 0 := by
  have hsub : (dyadicOddShell M).filter (fun x =>
      ∃ t : ℕ, 1 ≤ t ∧ t < K ∧ lam * (2 : ℝ) ^ syrValSumP 3 c x t ≤ (3 : ℝ) ^ t ∧
        (∀ j : ℕ, 1 ≤ j → j < t → (2 : ℝ) ^ syrValSumP 3 c x j ≤ (3 : ℝ) ^ j)) ⊆
      (dyadicOddShell M).filter (fun x =>
        ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧ tLam lam ≤ t ∧ lam * (2 : ℝ) ^ syrValSumP 3 c x t ≤ (3 : ℝ) ^ t ∧
          (∀ j : ℕ, 1 ≤ j → j < t → (2 : ℝ) ^ syrValSumP 3 c x j ≤ (3 : ℝ) ^ j)) := fun x hx => by
    obtain ⟨hxS, t, ht1, htK, hreach, hall⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxS, t, ht1, htK.le,
      p3_tLam_le_of_ratio_ge hc (Finset.mem_filter.mp hxS).2 hlam hreach, hreach, hall⟩
  by_cases hlt : tLam lam < K
  · simp only [hlt, ↓reduceIte]
    have hM1 : 1 ≤ M := by have := le_trans (le_max_left _ _) hM; omega
    have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM1)
    exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hS_pos.le)
      (oddShell_p3_joint_peak_duration_coupling hc hM hK hlam)
  · simp only [hlt, ↓reduceIte]
    have hemp : (dyadicOddShell M).filter (fun x =>
        ∃ t : ℕ, 1 ≤ t ∧ t < K ∧ lam * (2 : ℝ) ^ syrValSumP 3 c x t ≤ (3 : ℝ) ^ t ∧
          (∀ j : ℕ, 1 ≤ j → j < t → (2 : ℝ) ^ syrValSumP 3 c x j ≤ (3 : ℝ) ^ j)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x hx ⟨t, _, htK, hreach, _⟩ => by
        have := p3_tLam_le_of_ratio_ge hc (Finset.mem_filter.mp hx).2 hlam hreach; omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Factor-`2` actual-orbit peak-duration coupling on `dyadicOddShell M`. -/
theorem oddShell_p3_actual_orbit_peak_duration_coupling {c M K T : ℕ} {lam : ℝ}
    (hc : c % 2 = 1) (hM : max 13 (2 * Nat.log 2 c + 6) ≤ M) (hK : K ≤ M / 2 + 1) (hlam : 1 < lam)
    (hcarry : 2 * (c : ℝ) * ((3 : ℝ) / 2) ^ K ≤ (2 : ℝ) ^ M) :
    (((dyadicOddShell M).filter (fun x : ℕ =>
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧ T ≤ t ∧
        2 * lam * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ) ∧
        (∀ j : ℕ, 1 ≤ j → j < t → (x : ℝ) ≤ ((syrOddStepP 3 c)^[j] x : ℝ)))).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤
      min (72 / (73 * lam)) ((2 : ℝ) ^ (thetaStarP 3) * (rhoStarP 3) ^ T) := by
  have hM13 : 13 ≤ M := le_trans (le_max_left _ _) hM
  have hM1 : 1 ≤ M := by omega
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM1)
  have h3K : (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) := by
    exact_mod_cast le_trans (Nat.pow_le_pow_right (by decide) hK) (three_pow_kcap_le_two_pow_pred hM13)
  refine le_min ?_ ?_
  · have hsub : (dyadicOddShell M).filter (fun x : ℕ =>
        ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧ T ≤ t ∧ 2 * lam * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ) ∧
          (∀ j : ℕ, 1 ≤ j → j < t → (x : ℝ) ≤ ((syrOddStepP 3 c)^[j] x : ℝ))) ⊆
        (dyadicOddShell M).filter (fun x : ℕ => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
          2 * lam * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ)) := fun x hx => by
      obtain ⟨hxS, t, ht1, htK, _, hup, _⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxS, t, ht1, htK, hup⟩
    exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hS_pos.le)
      (oddShell_p3_actual_orbit_cl_72_73 hc hM hK hlam)
  · by_cases hT0 : T = 0
    · subst hT0; rw [pow_zero, mul_one]
      have h1 : (((dyadicOddShell M).filter (fun x : ℕ =>
          ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧ 0 ≤ t ∧ 2 * lam * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ) ∧
            (∀ j : ℕ, 1 ≤ j → j < t → (x : ℝ) ≤ ((syrOddStepP 3 c)^[j] x : ℝ)))).card : ℝ) /
          ((dyadicOddShell M).card : ℝ) ≤ 1 :=
        (div_le_one hS_pos).mpr (by exact_mod_cast Finset.card_filter_le (dyadicOddShell M) _)
      have h2 : 1 ≤ (2 : ℝ) ^ (thetaStarP 3) :=
        Real.one_le_rpow (by norm_num) ((thetaStarP_sign_dichotomy (by decide)).1 rfl).le
      linarith
    · by_cases hTK : T ≤ K
      · have hsub : (dyadicOddShell M).filter (fun x : ℕ =>
            ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧ T ≤ t ∧ 2 * lam * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ) ∧
              (∀ j : ℕ, 1 ≤ j → j < t → (x : ℝ) ≤ ((syrOddStepP 3 c)^[j] x : ℝ))) ⊆
            (dyadicOddShell M).filter (fun x => firstDownStep 3 c x 2 T = 0) := fun x hx => by
          obtain ⟨hxS, t, _, _, hTt, hup, hall⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨hxS, (firstDownStep_eq_zero_iff (by decide) T x 2).mpr fun j hj1 hjT => ?_⟩
          have hge_x : (x : ℝ) ≤ ((syrOddStepP 3 c)^[j] x : ℝ) := by
            rcases eq_or_lt_of_le (le_trans hjT hTt) with rfl | hlt
            · nlinarith [show (0 : ℝ) ≤ (x : ℝ) by positivity]
            · exact hall j hj1 hlt
          exact p3_ge_x_implies_ratio_gt_half hc hcarry hxS (le_trans hjT hTK) hge_x
        have hcard_rhs : (((dyadicOddShell M).filter (fun x => firstDownStep 3 c x 2 T = 0)).card : ℝ) /
            ((dyadicOddShell M).card : ℝ) = cylSurvProb 3 c T (M - 1) (2 ^ M + 1) 1 2 := by
          unfold cylSurvProb
          rw [oddShell_card_eq_range_filter (M := M) (P := fun x => firstDownStep 3 c x 2 T = 0) hM1,
            dyadicOddShell_card hM1, Nat.cast_pow, Nat.cast_ofNat]
        have hc_le : (((dyadicOddShell M).filter (fun x : ℕ =>
            ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧ T ≤ t ∧ 2 * lam * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ) ∧
              (∀ j : ℕ, 1 ≤ j → j < t → (x : ℝ) ≤ ((syrOddStepP 3 c)^[j] x : ℝ)))).card : ℝ) /
            ((dyadicOddShell M).card : ℝ) ≤ cylSurvProb 3 c T (M - 1) (2 ^ M + 1) 1 2 :=
          hcard_rhs ▸ div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hS_pos.le
        have h2_3T : (2 : ℝ) * (3 : ℝ) ^ T < (2 : ℝ) ^ ((M - 1) + 1) := by
          have hle : (3 : ℝ) ^ T ≤ (2 : ℝ) ^ (M - 1) := le_trans (pow_le_pow_right₀ (by norm_num) hTK) h3K
          have hne : (3 : ℝ) ^ T ≠ (2 : ℝ) ^ (M - 1) := fun heq =>
            (odd_pow_ne_two_pow (p := 3) (by decide) (by decide) (by omega : 1 ≤ T)).1 (by exact_mod_cast heq)
          rw [pow_succ']; linarith [lt_of_le_of_ne hle hne]
        exact le_trans hc_le (cylSurvProb_p3_le_rho_pow hc T (M - 1) (2 ^ M + 1) 1 2
          (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) (by norm_num) h2_3T)
      · have hemp : (dyadicOddShell M).filter (fun x : ℕ =>
            ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧ T ≤ t ∧ 2 * lam * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ) ∧
              (∀ j : ℕ, 1 ≤ j → j < t → (x : ℝ) ≤ ((syrOddStepP 3 c)^[j] x : ℝ))) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun _ _ ⟨_, _, htK, hTt, _, _⟩ => by omega
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
        have := (thetaStarP_basic (p := 3) (by decide)).2.2.2.2.1; positivity

/-! ## 3. Principal `PT #320` Bundled Theorem -/

/-- Principal `PT #320` theorem bundle: branching singularity `s_*(p) > 1` and sign dichotomy,
rational certificate `rhoStarP 3 < 18 / 19`, exact finite-depth `Geom_0(1/2)` excess MGF,
joint `(τ_-, w_{τ_-})` GF factorisation and sub-unit sandwich, zero-overflow-loss super-unit
finite-shell GF bounds (`≤ log 2 / log (3 / 2)` on `p = 3` vs `< 1` and defective survival on
all odd `p ≥ 5`), all-order moment hierarchy (`k! / (1 - 18 / 19)^k`, `≤ 19, 703, 41154`),
sharp Wald brackets (`12/5 < E[τ_-] < 5`, `E[τ_-^2] < 375/4`, `Var(τ_-) < 88`), actual-orbit
`dyadicOddShell M` carry transfers, peak-duration excursion couplings, dual foil separation
(`3x - 1@5`, `5x + 1@13, 17`), and explicit non-vacuity shell witnesses. -/
theorem odd_c_wiener_hopf_spitzer_generating_moments_and_excursion_coupling_core :
    (∀ p : ℕ, p % 2 = 1 → 3 ≤ p →
      1 < sStarP p ∧ rhoStarP p < 1 ∧ (p = 3 → 0 < thetaStarP p) ∧ (5 ≤ p → thetaStarP p < 0) ∧
      (∀ s : ℝ, 0 < s → s < sStarP p →
        ∃ θ1 θ2 : ℝ, -1 < θ1 ∧ θ1 < thetaStarP p ∧ thetaStarP p < θ2 ∧
          hChar p s θ1 = 0 ∧ hChar p s θ2 = 0)) ∧
    (rhoStarP 3 < 18 / 19 ∧ 19 / 18 < sStarP 3 ∧
      (228 : ℕ) ^ 2 * 3 = 155952 ∧ (395 : ℕ) ^ 2 = 156025 ∧
      (2 : ℝ) ^ (1 + thetaStarP 3) - 1 = Real.log 2 / Real.log (3 / 2)) ∧
    (∀ β : ℝ, ∀ D : ℕ, -1 < β →
      truncGeom0Mgf β D =
        (1 + (1 - (2 : ℝ) ^ (-β)) * (2 : ℝ) ^ (-(β + 1) * (D : ℝ))) / (2 - (2 : ℝ) ^ (-β))) ∧
    (∀ p : ℕ, ∀ s β : ℝ, 3 ≤ p → 0 < s → s < 1 → -1 < β →
      jointTauOvershootGF p s β = tauGFInf p s / (2 - (2 : ℝ) ^ (-β)) ∧
      (2 : ℝ) ^ (-(alphaMinus p s)) * (2 - (2 : ℝ) ^ (alphaMinus p s)) / (2 - (2 : ℝ) ^ (-β)) ≤
        jointTauOvershootGF p s β ∧
      jointTauOvershootGF p s β ≤ (2 - (2 : ℝ) ^ (alphaMinus p s)) / (2 - (2 : ℝ) ^ (-β))) ∧
    (∀ c K M : ℕ, ∀ s : ℝ, c % 2 = 1 → 1 ≤ M → 1 ≤ s → s ≤ sStarP 3 →
      (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) → shellTauGF 3 c K M s ≤ Real.log 2 / Real.log (3 / 2)) ∧
    (∀ p c K M : ℕ, ∀ s : ℝ, p % 2 = 1 → 5 ≤ p → c % 2 = 1 → 1 ≤ M → 1 ≤ s → s ≤ sStarP p →
      (p : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) →
      shellTauGF p c K M s < 1 ∧ 1 - uDownP p ≤ shellSurvProb p c K M ∧ 0 < 1 - uDownP p) ∧
    (∀ c K M k : ℕ, c % 2 = 1 → 1 ≤ M → 1 ≤ k → (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) →
      shellTauMoment 3 c K M k ≤ (k.factorial : ℝ) / (1 - 18 / 19 : ℝ) ^ k) ∧
    ((12 : ℝ) / 5 < waldMeanTau3 ∧ waldMeanTau3 < 5 ∧
      waldSecondMomentTau3 < 375 / 4 ∧ waldVarTau3 < 88) ∧
    (∀ c M K k : ℕ, c % 2 = 1 → 1 ≤ M → 1 ≤ k →
      2 * (c : ℝ) * ((3 : ℝ) / 2) ^ K ≤ (2 : ℝ) ^ M → (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) →
      shellActualDropMoment 3 c M K k ≤ (2 : ℝ) ^ (thetaStarP 3) * (k.factorial : ℝ) / (1 - 18 / 19 : ℝ) ^ k) ∧
    (∀ p c M K : ℕ, p % 2 = 1 → 5 ≤ p → c % 2 = 1 → 1 ≤ M → (p : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) →
      1 - uDownP p ≤ (((dyadicOddShell M).filter
        (fun x : ℕ => ∀ t : ℕ, 1 ≤ t → t ≤ K → (x : ℝ) < ((syrOddStepP p c)^[t] x : ℝ))).card : ℝ) /
          ((dyadicOddShell M).card : ℝ) ∧ 0 < 1 - uDownP p) ∧
    (∀ c M K T : ℕ, ∀ lam : ℝ, c % 2 = 1 → max 13 (2 * Nat.log 2 c + 6) ≤ M →
      K ≤ M / 2 + 1 → 1 < lam →
      shellJointPeakDurProb 3 c M K T lam ≤ min (72 / (73 * lam)) ((rhoStarP 3) ^ T)) ∧
    ((∀ K : ℕ, orbitDescRecCount syrNegStep31 5 K = 0) ∧
      (∀ K : ℕ, orbitDescRecCount (syrOddStepP 5 1) 13 K = 0) ∧
      (∀ K : ℕ, orbitDescRecCount (syrOddStepP 5 1) 17 K = 0) ∧
      (3 ^ 7 ≤ 2 ^ 12 ∧ 2 * 5 * (3 : ℝ) ^ 5 ≤ (2 : ℝ) ^ 13 ∧ 5 ^ 3 ≤ 2 ^ 7 ∧ 7 ^ 2 ≤ 2 ^ 6)) := by
  have hf := dual_foil_neg31_and_pos51_separation
  exact ⟨fun _ hp hp3 => wiener_hopf_branching_singularity_and_root_continuation hp hp3,
    p3_rho_star_lt_eighteen_nineteenths,
    fun _ D hβ => geom0_trunc_mgf_exact_closed_form hβ D,
    fun _ _ _ hp3 hs0 hs1 hβ => wiener_hopf_joint_tau_overshoot_gf_factorisation hp3 hs0 hs1 hβ,
    fun _ _ _ _ hc hM hs1 hs hcond => (p3_finite_shell_superunit_gf_bound hc hM hs1 hs hcond).2,
    fun _ _ _ _ _ hp hp5 hc hM hs1 hs hcond =>
      p_ge5_finite_shell_superunit_gf_and_defective_survival hp hp5 hc hM hs1 hs hcond,
    fun _ _ _ _ hc hM hk hcond => (p3_all_order_stopping_time_moment_hierarchy hc hM hk hcond).1,
    p3_wald_mean_second_moment_and_variance_brackets,
    fun _ _ _ _ hc hM hk hcarry hcond => oddShell_p3_actual_orbit_drop_moment_hierarchy hc hM hk hcarry hcond,
    fun _ _ _ _ hp hp5 hc hM hcond => oddShell_p_ge5_actual_orbit_defective_survival hp hp5 hc hM hcond,
    fun _ _ _ _ _ hc hM hK hlam => oddShell_p3_joint_peak_duration_coupling hc hM hK hlam,
    ⟨hf.2.1, hf.2.2.2.1.2.2, hf.2.2.2.2.1.2.2, by decide, by norm_num, by decide, by decide⟩⟩

end PostTaoBridge.OddCWienerHopfSpitzerCouplingCore

/- APAF Bioinformatics | OddCWienerHopfSpitzerCouplingCore.lean | Approved | 2026-12-28 -/
