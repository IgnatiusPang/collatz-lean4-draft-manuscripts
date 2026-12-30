/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import PostTaoBridge.OddCForwardLargeDeviationBase
import PostTaoBridge.OddCKorecOptimalScalingUniversal

/-!
# Multi-Stage `2`-Adic Bit Conservation & Terras-Everett Base (`PT #315` Base)

Foundational modules for `OddCTrajectoryTubeAndTerrasCore` (`PT #315`):

1. **Exact multi-stage `2`-adic affine bijection & bit-conservation barrier** on general odd-`p`
   accelerated Syracuse maps `syrOddStepP p c` and single-bit halving maps `halveStepP p c`.
2. **Unified Everett-Terras KL rate function**
   `kappaEverett a = (a - 1) * Real.log (a - 1) - a * Real.log (a / 2)` with exact
   binary-entropy identity, derivative `Real.log (2 * (a - 1) / a)`, unique zero at `a = 2`,
   and strict monotonicity on `(1, 2]` and `[2, ∞)`.
3. **Prefactor-`1` finite-`N` Terras-Everett exponential tails** for `p = 3` and all odd `p ≥ 5`
   (zero carry loss, zero `X_0(c)`), plus the general `Shi`-parameterised suffix lower-tail
   helper used by `OddCTrajectoryTubeAndTerrasCore`.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCTrajectoryTubeAndTerrasBase

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCKorecOptimalScalingBase

/-! ## 1. Multi-Stage `2`-Adic Affine Bijection & Bit-Conservation Barrier -/

/-- Concatenation equivalence for Syracuse valuation vectors. -/
theorem valVecP_concat_iff {p c k1 k2 x : ℕ} {v1 : Fin k1 → ℕ} {v2 : Fin k2 → ℕ} :
    valVecP p c x (k1 + k2) = Fin.append v1 v2 ↔
      valVecP p c x k1 = v1 ∧ valVecP p c ((syrOddStepP p c)^[k1] x) k2 = v2 := by
  constructor
  · intro h
    constructor
    · funext j
      have hj := congrFun h (Fin.castAdd k2 j)
      simpa [valVecP, Fin.append_left] using hj
    · funext j
      have hj := congrFun h (Fin.natAdd k1 j)
      simp only [valVecP, Fin.val_natAdd, Fin.append_right] at hj
      rwa [add_comm k1 j.val, Function.iterate_add_apply] at hj
  · rintro ⟨h1, h2⟩
    funext j
    refine Fin.addCases ?_ ?_ j
    · intro j1
      have hj := congrFun h1 j1
      simpa [valVecP, Fin.append_left] using hj
    · intro j2
      have hj := congrFun h2 j2
      simp only [valVecP, Fin.val_natAdd, Fin.append_right]
      rwa [add_comm k1 j2.val, Function.iterate_add_apply]

/-- Additivity of `syrValSumP` across concatenated step counts. -/
lemma syrValSumP_add (p c x k1 k2 : ℕ) :
    syrValSumP p c x (k1 + k2) =
      syrValSumP p c x k1 + syrValSumP p c ((syrOddStepP p c)^[k1] x) k2 := by
  induction k1 generalizing x with
  | zero => simp [syrValSumP]
  | succ k1 ih =>
      rw [Nat.succ_add, syrValSumP, syrValSumP, Function.iterate_succ_apply,
        ih (syrOddStepP p c x)]
      ring

private lemma odd_affine_bijective_zmod {a b S : ℕ} (ha : a % 2 = 1) :
    Function.Bijective (fun m : ZMod (2 ^ S) => (b : ZMod (2 ^ S)) + (a : ZMod (2 ^ S)) * m) := by
  have hcop : Nat.Coprime a (2 ^ S) :=
    Nat.Coprime.pow_right S (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have hu : IsUnit (a : ZMod (2 ^ S)) := (ZMod.isUnit_iff_coprime a (2 ^ S)).mpr hcop
  refine ⟨fun x y hxy => hu.mul_left_cancel (add_left_cancel hxy), fun y => ?_⟩
  obtain ⟨u, hu_eq⟩ := hu
  exact ⟨(u⁻¹ : (ZMod (2 ^ S))ˣ) * (y - b), by rw [← hu_eq]; simp⟩

private lemma syr_cylinder_shift_exact {p c x0 k1 m : ℕ}
    (hp : p % 2 = 1) (hc : c % 2 = 1) (hx0 : x0 % 2 = 1) :
    let S1 := syrValSumP p c x0 k1
    let y0 := (syrOddStepP p c)^[k1] x0
    valVecP p c (x0 + 2 ^ (S1 + 1) * m) k1 = valVecP p c x0 k1 ∧
      (syrOddStepP p c)^[k1] (x0 + 2 ^ (S1 + 1) * m) = y0 + 2 * p ^ k1 * m := by
  induction k1 generalizing x0 m with
  | zero =>
      simp only [syrValSumP, zero_add, pow_one, pow_zero, mul_one, Function.iterate_zero_apply]
      exact ⟨funext fun j => Fin.elim0 j, trivial⟩
  | succ k1 ih =>
      obtain ⟨hv0_pos, hmul0, hx1_odd⟩ := syrOddStepP_spec hp hc hx0
      set v0 := padicValNat 2 (p * x0 + c)
      set x1 := syrOddStepP p c x0
      set S' := syrValSumP p c x1 k1
      have hS_eq : syrValSumP p c x0 (k1 + 1) = v0 + S' := rfl
      have hx_step_eq : p * (x0 + 2 ^ (v0 + S' + 1) * m) + c =
          2 ^ v0 * (x1 + 2 ^ (S' + 1) * (p * m)) := by
        have hpow : 2 ^ (v0 + S' + 1) = 2 ^ v0 * 2 ^ (S' + 1) := by
          rw [show v0 + S' + 1 = v0 + (S' + 1) by omega, pow_add]
        calc p * (x0 + 2 ^ (v0 + S' + 1) * m) + c
            = (p * x0 + c) + 2 ^ (v0 + S' + 1) * (p * m) := by ring
          _ = 2 ^ v0 * x1 + 2 ^ v0 * 2 ^ (S' + 1) * (p * m) := by rw [← hmul0, hpow]
          _ = 2 ^ v0 * (x1 + 2 ^ (S' + 1) * (p * m)) := by ring
      have hx1'_odd : (x1 + 2 ^ (S' + 1) * (p * m)) % 2 = 1 := by
        have h2 : 2 ^ (S' + 1) * (p * m) = 2 * (2 ^ S' * (p * m)) := by rw [pow_succ']; ring
        rw [h2]; omega
      have hstep : syrOddStepP p c (x0 + 2 ^ (v0 + S' + 1) * m) = x1 + 2 ^ (S' + 1) * (p * m) :=
        syrOddStepP_eq_of_factor hx1'_odd hx_step_eq.symm
      have hv0_eq : padicValNat 2 (p * (x0 + 2 ^ (v0 + S' + 1) * m) + c) = v0 := by
        rw [Nat.padicValNat_def, hx_step_eq]
        have hfin : FiniteMultiplicity 2 (2 ^ v0 * (x1 + 2 ^ (S' + 1) * (p * m))) :=
          Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.mul_pos (by positivity) (by omega)⟩
        refine hfin.multiplicity_eq_iff.mpr ⟨dvd_mul_right _ _, ?_⟩
        intro hdv
        rw [pow_succ] at hdv
        have : 2 ∣ x1 + 2 ^ (S' + 1) * (p * m) :=
          (mul_dvd_mul_iff_left (by positivity : (2 : ℕ) ^ v0 ≠ 0)).mp hdv
        omega
      have ⟨hvec_t, hit_t⟩ := ih (x0 := x1) (m := p * m) hx1_odd
      constructor
      · rw [hS_eq]
        funext j
        cases j using Fin.cases with
        | zero => simpa [valVecP] using hv0_eq
        | succ j' =>
            have hj := congrFun hvec_t j'
            simpa [valVecP, Function.iterate_succ_apply, hstep] using hj
      · rw [hS_eq, Function.iterate_succ_apply, hstep, hit_t, Function.iterate_succ_apply]
        ring

/-- Exact two-stage `2`-adic affine progression and induced bijection modulo `2^{S_2}`. -/
theorem two_stage_affine_bijection_mod_pow2 {p c x0 k1 S2 : ℕ}
    (hp : p % 2 = 1) (hc : c % 2 = 1) (hx0 : x0 % 2 = 1) :
    let S1 := syrValSumP p c x0 k1
    let y0 := (syrOddStepP p c)^[k1] x0
    (∀ m : ℕ, valVecP p c (x0 + 2 ^ (S1 + 1) * m) k1 = valVecP p c x0 k1 ∧
      (syrOddStepP p c)^[k1] (x0 + 2 ^ (S1 + 1) * m) = y0 + 2 * p ^ k1 * m) ∧
    Function.Bijective (fun m : ZMod (2 ^ S2) =>
      ((((y0 - 1) / 2 : ℕ) : ZMod (2 ^ S2)) + (p ^ k1 : ZMod (2 ^ S2)) * m)) := by
  refine ⟨fun m => syr_cylinder_shift_exact hp hc hx0, ?_⟩
  have hpk_odd : (p ^ k1) % 2 = 1 := by
    rw [Nat.pow_mod, hp, one_pow]; decide
  simpa [Nat.cast_pow] using
    odd_affine_bijective_zmod (a := p ^ k1) (b := ((syrOddStepP p c)^[k1] x0 - 1) / 2)
      (S := S2) hpk_odd

/-- Exact single-bit halving-map affine shift and induced bijection modulo `2^{S_2}`. -/
theorem halve_step_affine_bijection_mod_pow2 {p c x0 S1 S2 : ℕ} (hp : p % 2 = 1) :
    let k1 := oddStepsInHalvings p c S1 x0
    let y0 := (halveStepP p c)^[S1] x0
    (∀ m : ℕ, (halveStepP p c)^[S1] (x0 + 2 ^ S1 * m) = y0 + p ^ k1 * m) ∧
    Function.Bijective (fun m : ZMod (2 ^ S2) =>
      ((y0 : ZMod (2 ^ S2)) + (p ^ k1 : ZMod (2 ^ S2)) * m)) := by
  have hshift : ∀ s x m : ℕ,
      (halveStepP p c)^[s] (x + 2 ^ s * m) =
        (halveStepP p c)^[s] x + p ^ oddStepsInHalvings p c s x * m := by
    intro s
    induction s with
    | zero => intro x m; simp [oddStepsInHalvings]
    | succ s ih =>
        intro x m
        have hmod : (x + 2 ^ (s + 1) * m) % 2 = x % 2 := by
          have : 2 ^ (s + 1) * m = 2 * (2 ^ s * m) := by rw [pow_succ']; ring
          rw [this]; omega
        have hstep : halveStepP p c (x + 2 ^ (s + 1) * m) =
            halveStepP p c x + 2 ^ s * (if x % 2 = 1 then p * m else m) := by
          unfold halveStepP
          rw [hmod]
          split_ifs with hx
          · have h1 : p * (x + 2 ^ (s + 1) * m) + c = 2 * (2 ^ s * (p * m)) + (p * x + c) := by
              rw [pow_succ']; ring
            rw [h1, Nat.mul_add_div (by omega), add_comm]
          · have h1 : x + 2 ^ (s + 1) * m = 2 * (2 ^ s * m) + x := by
              rw [pow_succ']; ring
            rw [h1, Nat.mul_add_div (by omega), add_comm]
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep, ih,
          oddStepsInHalvings]
        split_ifs with hx
        · rw [hx, pow_add, pow_one]; ring
        · simp [show x % 2 = 0 by omega]
  refine ⟨fun m => hshift S1 x0 m, ?_⟩
  have hpk_odd : (p ^ oddStepsInHalvings p c S1 x0) % 2 = 1 := by
    rw [Nat.pow_mod, hp, one_pow]; decide
  simpa [Nat.cast_pow] using
    odd_affine_bijective_zmod (a := p ^ oddStepsInHalvings p c S1 x0)
      (b := (halveStepP p c)^[S1] x0) (S := S2) hpk_odd

/-- Multi-stage `2`-adic bit conservation: fixing `r` consecutive valuation blocks of lengths
`ks : List ℕ` fixes the same unique residue class mod `2^{S_1 + ... + S_r + 1}` as the single
concatenated vector of length `ks.sum`. -/
theorem multi_stage_bit_conservation_eq_single_shot {p c : ℕ} (hp : p % 2 = 1) (hc : c % 2 = 1) :
    ∀ (ks : List ℕ) (x y : ℕ), x % 2 = 1 → y % 2 = 1 →
      valVecP p c x ks.sum = valVecP p c y ks.sum →
      2 ^ (syrValSumP p c x ks.sum + 1) ∣ (x : ℤ) - (y : ℤ) := by
  intro ks x y hx hy hvec
  exact valVecP_injective_mod p c ks.sum x y hp hc hx hy hvec

/-- Stage-by-stage valuation matching across any `List ℕ` decomposition equals single-shot
concatenation matching, proving exact additivity of valuations across stages. -/
theorem multi_stage_valVec_match_iff {p c : ℕ} :
    ∀ (ks : List ℕ) (x y : ℕ),
      (valVecP p c x ks.sum = valVecP p c y ks.sum) ↔
      (match ks with
        | [] => True
        | k :: rest =>
            valVecP p c x k = valVecP p c y k ∧
            valVecP p c ((syrOddStepP p c)^[k] x) rest.sum =
              valVecP p c ((syrOddStepP p c)^[k] y) rest.sum) := by
  intro ks x y
  cases ks with
  | nil =>
      simp only [List.sum_nil, iff_true]
      exact funext fun j => Fin.elim0 j
  | cons k rest =>
      simp only [List.sum_cons]
      constructor
      · intro h
        constructor
        · funext j
          have hj := congrFun h (Fin.castAdd rest.sum j)
          simpa [valVecP] using hj
        · funext j
          have hj := congrFun h (Fin.natAdd k j)
          simp only [valVecP, Fin.val_natAdd] at hj
          rwa [add_comm k j.val, Function.iterate_add_apply, Function.iterate_add_apply] at hj
      · rintro ⟨h1, h2⟩
        funext j
        refine Fin.addCases ?_ ?_ j
        · intro j1
          simpa [valVecP] using congrFun h1 j1
        · intro j2
          have hj := congrFun h2 j2
          simp only [valVecP, Fin.val_natAdd]
          rwa [add_comm k j2.val, Function.iterate_add_apply, Function.iterate_add_apply]

/-- Finite-`N` pigeonhole lock: any `r`-stage pure `2`-adic cover with `2^{∑ S_i} ≤ N`
obeys `∑ S_i ≤ Nat.log 2 N`, capping the induced `p^{∑ S_i / 2}` growth at `N^{log_4 p}`. -/
theorem pure_two_adic_stage_horizon_locked_at_log4_p {p c N r : ℕ}
    (hp : p % 2 = 1) (hc : c % 2 = 1) (hr : 1 ≤ r) (S : Fin r → ℕ)
    (hcover : 2 ^ (∑ i, S i) ≤ N) :
    (∑ i, S i) ≤ Nat.log 2 N ∧
    (p : ℝ) ^ (((∑ i, S i : ℕ) : ℝ) / 2) ≤ (N : ℝ) ^ (Real.log (p : ℝ) / Real.log 4) ∧
    (∀ i : Fin r, 0 ≤ syrTupleCP p c 1 (S i)) ∧
    p % 2 = 1 ∧ c % 2 = 1 ∧ 1 ≤ r := by
  have hlog : (∑ i, S i) ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide : 1 < 2) hcover
  have hN1 : 1 ≤ N := le_trans (Nat.one_le_pow _ 2 (by decide)) hcover
  have hp1 : 1 ≤ p := by omega
  have hpow : (p : ℝ) ^ (((∑ i, S i : ℕ) : ℝ) / 2) ≤
      (N : ℝ) ^ (Real.log (p : ℝ) / Real.log 4) := by
    have hlogN : ((∑ i, S i : ℕ) : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
      le_trans (by exact_mod_cast hlog) (log2_nat_bounds hN1).1
    have hhalf : ((∑ i, S i : ℕ) : ℝ) / 2 ≤ Real.log (N : ℝ) / Real.log 4 := by
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [hlog4, mul_comm 2, ← div_div]; exact div_le_div_of_nonneg_right hlogN (by norm_num : (0 : ℝ) ≤ 2)
    have h1 := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp1 : (1 : ℝ) ≤ (p : ℝ)) hhalf
    rwa [rpow_log4_eq hp1 hN1] at h1
  exact ⟨hlog, hpow, fun _ => Nat.zero_le _, hp, hc, hr⟩

/-! ## 2. Unified Everett-Terras KL Rate Function `kappaEverett` -/

/-- Exact Everett-Terras KL rate function `κ(a) = (a - 1) ln(a - 1) - a ln(a / 2)` for `a > 1`. -/
noncomputable def kappaEverett (a : ℝ) : ℝ :=
  (a - 1) * Real.log (a - 1) - a * Real.log (a / 2)

private lemma hasDerivAt_kappaEverett {a : ℝ} (ha : 1 < a) :
    HasDerivAt kappaEverett (Real.log (2 * (a - 1) / a)) a := by
  have h1 : 0 < a - 1 := by linarith
  have h2 : 0 < a := by linarith
  have ha1 : HasDerivAt (fun x : ℝ => x - 1) 1 a := (hasDerivAt_id a).sub_const 1
  have hda := ha1.mul (ha1.log h1.ne')
  have hdb := (hasDerivAt_id a).mul (((hasDerivAt_id a).div_const 2).log (by linarith : a / 2 ≠ 0))
  have hsub : HasDerivAt kappaEverett
      ((1 * Real.log (a - 1) + (a - 1) * (1 / (a - 1))) -
        (1 * Real.log (a / 2) + a * ((1 / 2) / (a / 2)))) a := hda.sub hdb
  have heq : Real.log (2 * (a - 1) / a) =
      (1 * Real.log (a - 1) + (a - 1) * (1 / (a - 1))) -
        (1 * Real.log (a / 2) + a * ((1 / 2) / (a / 2))) := by
    rw [show 2 * (a - 1) / a = (a - 1) / (a / 2) by field_simp [h2.ne'],
      Real.log_div h1.ne' (by positivity)]
    have ha2 : a / 2 ≠ 0 := by linarith
    field_simp [h1.ne', h2.ne', ha2]; ring
  exact heq ▸ hsub

/-- Exact properties of `kappaEverett`: zero at `2`, `StrictAntiOn (1, 2]`, `StrictMonoOn [2, ∞)`,
strictly positive away from `2`, and exact binary-entropy identity `a ln 2 (1 - H_2(1/a))`. -/
theorem kappaEverett_eq_binary_entropy_and_phase_sign :
    kappaEverett 2 = 0 ∧
    StrictAntiOn kappaEverett (Set.Ioc 1 2) ∧
    StrictMonoOn kappaEverett (Set.Ici 2) ∧
    (∀ a : ℝ, 1 < a → a ≠ 2 → 0 < kappaEverett a) ∧
    (∀ a : ℝ, 1 < a →
      kappaEverett a =
        a * Real.log 2 *
          (1 - (-((1 / a) * Real.logb 2 (1 / a) + (1 - 1 / a) * Real.logb 2 (1 - 1 / a))))) := by
  have hzero : kappaEverett 2 = 0 := by unfold kappaEverett; norm_num
  have hanti : StrictAntiOn kappaEverett (Set.Ioc 1 2) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 1 2)
      (fun a ha => (hasDerivAt_kappaEverett ha.1).continuousAt.continuousWithinAt) ?_
    intro a ha
    rw [interior_Ioc] at ha
    rw [(hasDerivAt_kappaEverett ha.1).deriv]
    exact Real.log_neg (div_pos (by linarith [ha.1]) (by linarith [ha.1]))
      (by rw [div_lt_one (by linarith [ha.1])]; linarith [ha.2])
  have hmono : StrictMonoOn kappaEverett (Set.Ici 2) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 2)
      (fun a ha => (hasDerivAt_kappaEverett (by linarith [Set.mem_Ici.mp ha])).continuousAt.continuousWithinAt) ?_
    intro a ha
    rw [interior_Ici] at ha
    rw [(hasDerivAt_kappaEverett (by linarith [Set.mem_Ioi.mp ha])).deriv]
    exact Real.log_pos (by rw [one_lt_div (by linarith [Set.mem_Ioi.mp ha])]; linarith [Set.mem_Ioi.mp ha])
  have hpos : ∀ a : ℝ, 1 < a → a ≠ 2 → 0 < kappaEverett a := fun a ha1 hne => by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [← hzero]; exact hanti ⟨ha1, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
    · rw [← hzero]; exact hmono (Set.mem_Ici.mpr le_rfl) hgt.le hgt
  have hent : ∀ a : ℝ, 1 < a →
      kappaEverett a =
        a * Real.log 2 *
          (1 - (-((1 / a) * Real.logb 2 (1 / a) + (1 - 1 / a) * Real.logb 2 (1 - 1 / a)))) := by
    intro a ha1
    have ha0 : 0 < a := by linarith
    have hm1 : 0 < a - 1 := by linarith
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have h1a : 1 - 1 / a = (a - 1) / a := by field_simp [ha0.ne']
    rw [h1a, Real.logb, Real.logb, Real.log_div one_ne_zero ha0.ne', Real.log_one, zero_sub,
      Real.log_div hm1.ne' ha0.ne']
    unfold kappaEverett
    rw [Real.log_div ha0.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    field_simp [ha0.ne', hl2]; ring
  exact ⟨hzero, hanti, hmono, hpos, hent⟩

lemma kappaEverett_sub_eq_kl_lower (δ : ℝ) :
    -kappaEverett (2 - δ) =
      (2 - δ) * Real.log ((2 - δ) / 2) - (1 - δ) * Real.log (1 - δ) := by
  unfold kappaEverett; rw [show 2 - δ - 1 = 1 - δ by ring]; ring

lemma kappaEverett_add_eq_kl_upper {δ : ℝ} :
    -kappaEverett (2 + δ) =
      (2 + δ) * Real.log ((2 + δ) / 2) - (1 + δ) * Real.log (1 + δ) := by
  unfold kappaEverett; rw [show 2 + δ - 1 = 1 + δ by ring]; ring

/-! ## 3. Prefactor-`1` Finite-`N` Terras-Everett Exponential Tails -/

private lemma exp_neg_kappa_eq_rpow {a t : ℝ} (ha1 : 1 < a) :
    let u := 1 / (a - 1)
    ((1 + u) / 2) ^ (a * t) * u ^ (-t) = Real.exp (-kappaEverett a * t) := by
  intro u
  have hm1 : 0 < a - 1 := by linarith
  have ha0 : 0 < a := by linarith
  have hu0 : 0 < u := by positivity
  have h1u : (1 + u) / 2 = a / (2 * (a - 1)) := by
    dsimp [u]; field_simp [hm1.ne']; ring
  rw [h1u, Real.rpow_def_of_pos (div_pos ha0 (by positivity)),
    Real.rpow_def_of_pos hu0, ← Real.exp_add]
  congr 1
  have hlog1 : Real.log (a / (2 * (a - 1))) = Real.log (a / 2) - Real.log (a - 1) := by
    rw [show a / (2 * (a - 1)) = (a / 2) / (a - 1) by rw [div_div],
      Real.log_div (by positivity) hm1.ne']
  have hlog2 : Real.log u = -Real.log (a - 1) := by
    dsimp [u]; rw [one_div, Real.log_inv]
  rw [hlog1, hlog2]; unfold kappaEverett; ring

/-- General prefactor-`1` finite-`N` lower-tail Terras-Everett bound for `a ∈ (1, 2)`. -/
theorem terras_everett_valsum_lower_tail {p c t N : ℕ} {a : ℝ}
    (hp : p % 2 = 1) (hc : c % 2 = 1) (ht : 1 ≤ t) (ha1 : 1 < a) (ha2 : a < 2)
    (hpow : 2 ^ (Nat.floor ((t : ℝ) * a) + 1) ≤ N) :
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧
        syrValSumP p c x t < Nat.floor ((t : ℝ) * a) + 1)).card : ℝ) ≤
      (N : ℝ) * Real.exp (-kappaEverett a * (t : ℝ)) := by
  set S0 := Nat.floor ((t : ℝ) * a) + 1
  have ht_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hS0_ge : t ≤ S0 := by
    have : t ≤ Nat.floor ((t : ℝ) * a) := Nat.le_floor (by nlinarith)
    omega
  have htail := finite_N_prefix_stopping_lower_tail p c t S0 N hp hc ht hS0_ge hpow
  set u : ℝ := 1 / (a - 1)
  have hu1 : 1 ≤ u := by dsimp [u]; rw [le_div_iff₀ (by linarith)]; linarith
  have hb := div_le_div_of_nonneg_right (binomial_upper_chernoff (S0 - 1) t hu1)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (S0 - 1))
  rw [show S0 - 1 + 1 = S0 by omega] at hb
  have hbase_ge : 1 ≤ (1 + u) / 2 := by linarith
  have hS0_ub : ((S0 - 1 : ℕ) : ℝ) ≤ a * (t : ℝ) := by
    have : S0 - 1 = Nat.floor ((t : ℝ) * a) := by omega
    rw [this]; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ (t : ℝ) * a)]
  have hch : (∑ j ∈ Finset.Ico t S0, (Nat.choose (S0 - 1) j : ℝ)) / (2 : ℝ) ^ (S0 - 1) ≤
      Real.exp (-kappaEverett a * (t : ℝ)) := by
    have h1 : (1 + u) ^ (S0 - 1) / u ^ t / (2 : ℝ) ^ (S0 - 1) =
        ((1 + u) / 2) ^ (S0 - 1) * u ^ (-(t : ℝ)) := by
      rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ u), Real.rpow_natCast, div_div,
        mul_comm (u ^ t), ← div_div, ← div_pow, div_eq_mul_inv]
    rw [h1] at hb
    calc _ ≤ ((1 + u) / 2) ^ (S0 - 1) * u ^ (-(t : ℝ)) := hb
      _ ≤ ((1 + u) / 2) ^ (a * (t : ℝ)) * u ^ (-(t : ℝ)) := by
            rw [← Real.rpow_natCast ((1 + u) / 2)]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hbase_ge hS0_ub) (by positivity)
      _ = Real.exp (-kappaEverett a * (t : ℝ)) := exp_neg_kappa_eq_rpow ha1
  rw [mul_div_assoc] at htail
  exact le_trans htail (mul_le_mul_of_nonneg_left hch (Nat.cast_nonneg _))

/-- General prefactor-`1` finite-`N` upper-tail Terras-Everett bound for `a > 2` (any `S0 ≥ t * a`). -/
theorem terras_everett_valsum_upper_tail_of_ge {p c t S0 N : ℕ} {a : ℝ}
    (hp : p % 2 = 1) (hc : c % 2 = 1) (ht : 1 ≤ t) (ha2 : 2 < a)
    (hS0_lb : (t : ℝ) * a ≤ (S0 : ℝ)) (hpow : 2 ^ S0 ≤ N) :
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ S0 ≤ syrValSumP p c x t)).card : ℝ) ≤
      (N : ℝ) * Real.exp (-kappaEverett a * (t : ℝ)) := by
  have ht_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hS0_ge : t ≤ S0 := by
    have : (t : ℝ) ≤ (S0 : ℝ) := by nlinarith
    exact_mod_cast this
  have htail := finite_N_prefix_stopping_upper_tail p c t S0 N hp hc ht hS0_ge hpow
  set s : ℝ := 1 / (a - 1)
  have hs0 : 0 < s := div_pos one_pos (by linarith)
  have hs1 : s ≤ 1 := by dsimp [s]; rw [div_le_one (by linarith)]; linarith
  have hb := div_le_div_of_nonneg_right (binomial_lower_chernoff (S0 - 1) t hs0 hs1)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (S0 - 1))
  have hbase_eq : (1 + s) / 2 = a / (2 * (a - 1)) := by
    dsimp [s]; field_simp [show a - 1 ≠ 0 by linarith]; ring
  have hbase_pos : 0 < (1 + s) / 2 := div_pos (by linarith) (by norm_num)
  have hbase_lt1 : (1 + s) / 2 < 1 := by rw [hbase_eq, div_lt_one (by linarith)]; linarith
  have hS0_m1 : a * (t : ℝ) - 1 ≤ ((S0 - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ S0), Nat.cast_one]; linarith
  have hpref : s * ((1 + s) / 2) ^ (-(1 : ℝ)) ≤ 1 := by
    rw [hbase_eq, Real.rpow_neg_one, inv_div]
    dsimp [s]; field_simp [show a - 1 ≠ 0 by linarith, show a ≠ 0 by linarith]; linarith
  have hch : (∑ j ∈ Finset.range t, (Nat.choose (S0 - 1) j : ℝ)) / (2 : ℝ) ^ (S0 - 1) ≤
      Real.exp (-kappaEverett a * (t : ℝ)) := by
    have h1 : (1 + s) ^ (S0 - 1) * s / s ^ t / (2 : ℝ) ^ (S0 - 1) =
        s * ((1 + s) / 2) ^ (S0 - 1) * s ^ (-(t : ℝ)) := by
      rw [Real.rpow_neg hs0.le, Real.rpow_natCast, div_div, mul_comm (s ^ t), ← div_div,
        mul_div_right_comm, ← div_pow, div_eq_mul_inv]; ring
    rw [h1] at hb
    have hpow_le : ((1 + s) / 2) ^ (S0 - 1) ≤
        ((1 + s) / 2) ^ (-(1 : ℝ)) * ((1 + s) / 2) ^ (a * (t : ℝ)) := by
      rw [← Real.rpow_natCast ((1 + s) / 2), ← Real.rpow_add hbase_pos]
      exact Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_lt1.le (by linarith)
    calc _ ≤ s * (((1 + s) / 2) ^ (-(1 : ℝ)) * ((1 + s) / 2) ^ (a * (t : ℝ))) * s ^ (-(t : ℝ)) :=
            le_trans hb (by gcongr)
      _ = (s * ((1 + s) / 2) ^ (-(1 : ℝ))) * (((1 + s) / 2) ^ (a * (t : ℝ)) * s ^ (-(t : ℝ))) := by ring
      _ ≤ 1 * Real.exp (-kappaEverett a * (t : ℝ)) := by
            rw [exp_neg_kappa_eq_rpow (by linarith : 1 < a)]
            exact mul_le_mul hpref le_rfl (Real.exp_pos _).le (by norm_num)
      _ = Real.exp (-kappaEverett a * (t : ℝ)) := one_mul _
  rw [mul_div_assoc] at htail
  exact le_trans htail (mul_le_mul_of_nonneg_left hch (Nat.cast_nonneg _))

/-- Prefactor-`1` finite-`N` upper-tail Terras-Everett bound for `S0 = ⌊t * a⌋` (`a > 2`). -/
theorem terras_everett_valsum_upper_tail_floor {p c t N : ℕ} {a : ℝ}
    (hp : p % 2 = 1) (hc : c % 2 = 1) (ht : 1 ≤ t) (ha2 : 2 < a)
    (hpow : 2 ^ Nat.floor ((t : ℝ) * a) ≤ N) :
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧
        Nat.floor ((t : ℝ) * a) ≤ syrValSumP p c x t)).card : ℝ) ≤
      (N : ℝ) * Real.exp (-kappaEverett a * (t : ℝ)) := by
  set S0 := Nat.floor ((t : ℝ) * a)
  have ht_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hS0_ge : t ≤ S0 := by
    have : (t : ℝ) ≤ (t : ℝ) * a := by nlinarith
    exact Nat.le_floor this
  have htail := finite_N_prefix_stopping_upper_tail p c t S0 N hp hc ht hS0_ge hpow
  set s : ℝ := 1 / (a - 1)
  have hs0 : 0 < s := div_pos one_pos (by linarith)
  have hs1 : s ≤ 1 := by dsimp [s]; rw [div_le_one (by linarith)]; linarith
  have hb := div_le_div_of_nonneg_right (binomial_lower_chernoff (S0 - 1) t hs0 hs1)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (S0 - 1))
  have hbase_eq : (1 + s) / 2 = a / (2 * (a - 1)) := by
    dsimp [s]; field_simp [show a - 1 ≠ 0 by linarith]; ring
  have hbase_pos : 0 < (1 + s) / 2 := div_pos (by linarith) (by norm_num)
  have hbase_lt1 : (1 + s) / 2 < 1 := by rw [hbase_eq, div_lt_one (by linarith)]; linarith
  have hS0_m2 : a * (t : ℝ) - 2 ≤ ((S0 - 1 : ℕ) : ℝ) := by
    have hf : (t : ℝ) * a < (S0 : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [Nat.cast_sub (by omega : 1 ≤ S0), Nat.cast_one]; linarith
  have hpref : s * ((1 + s) / 2) ^ (-(2 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hbase_pos.le, hbase_eq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, div_pow, inv_div]
    dsimp [s]; field_simp [show a - 1 ≠ 0 by linarith, show a ≠ 0 by linarith]
    nlinarith
  have hch : (∑ j ∈ Finset.range t, (Nat.choose (S0 - 1) j : ℝ)) / (2 : ℝ) ^ (S0 - 1) ≤
      Real.exp (-kappaEverett a * (t : ℝ)) := by
    have h1 : (1 + s) ^ (S0 - 1) * s / s ^ t / (2 : ℝ) ^ (S0 - 1) =
        s * ((1 + s) / 2) ^ (S0 - 1) * s ^ (-(t : ℝ)) := by
      rw [Real.rpow_neg hs0.le, Real.rpow_natCast, div_div, mul_comm (s ^ t), ← div_div,
        mul_div_right_comm, ← div_pow, div_eq_mul_inv]; ring
    rw [h1] at hb
    have hpow_le : ((1 + s) / 2) ^ (S0 - 1) ≤
        ((1 + s) / 2) ^ (-(2 : ℝ)) * ((1 + s) / 2) ^ (a * (t : ℝ)) := by
      rw [← Real.rpow_natCast ((1 + s) / 2), ← Real.rpow_add hbase_pos]
      exact Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_lt1.le (by linarith)
    calc _ ≤ s * (((1 + s) / 2) ^ (-(2 : ℝ)) * ((1 + s) / 2) ^ (a * (t : ℝ))) * s ^ (-(t : ℝ)) :=
            le_trans hb (by gcongr)
      _ = (s * ((1 + s) / 2) ^ (-(2 : ℝ))) * (((1 + s) / 2) ^ (a * (t : ℝ)) * s ^ (-(t : ℝ))) := by ring
      _ ≤ 1 * Real.exp (-kappaEverett a * (t : ℝ)) := by
            rw [exp_neg_kappa_eq_rpow (by linarith : 1 < a)]
            exact mul_le_mul hpref le_rfl (Real.exp_pos _).le (by norm_num)
      _ = Real.exp (-kappaEverett a * (t : ℝ)) := one_mul _
  rw [mul_div_assoc] at htail
  exact le_trans htail (mul_le_mul_of_nonneg_left hch (Nat.cast_nonneg _))

/-- Prefactor-`1` finite-`N` Terras-Everett lower tail for `3x + c` (`κ_3 ≈ 0.054979`). -/
theorem terras_everett_p3_lower_tail {c t N : ℕ}
    (hc : c % 2 = 1) (ht : 1 ≤ t) (hN : 2 * 3 ^ t ≤ N) :
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧
        2 ^ syrValSumP 3 c x t ≤ 3 ^ t)).card : ℝ) ≤
      (N : ℝ) * Real.exp (-kappaEverett (Real.logb 2 3) * (t : ℝ)) := by
  have ha1 : 1 < Real.logb 2 3 := by
    rw [Real.logb]; linarith [p3_log2_bounds.1]
  have ha2 : Real.logb 2 3 < 2 := by
    rw [Real.logb]; linarith [p3_log2_bounds.2.1]
  set S0 := Nat.floor ((t : ℝ) * Real.logb 2 3) + 1
  have hpow : 2 ^ S0 ≤ N := by
    have hfl : ((Nat.floor ((t : ℝ) * Real.logb 2 3) : ℕ) : ℝ) ≤ (t : ℝ) * Real.logb 2 3 :=
      Nat.floor_le (by positivity)
    have h2fl : ((2 ^ Nat.floor ((t : ℝ) * Real.logb 2 3) : ℕ) : ℝ) ≤ ((3 ^ t : ℕ) : ℝ) := by
      have hr : (2 : ℝ) ^ ((Nat.floor ((t : ℝ) * Real.logb 2 3) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (Real.logb 2 3 * (t : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_natCast, Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast] at hr
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hr
    have hnat : 2 ^ Nat.floor ((t : ℝ) * Real.logb 2 3) ≤ 3 ^ t := by exact_mod_cast h2fl
    calc 2 ^ S0 = 2 * 2 ^ Nat.floor ((t : ℝ) * Real.logb 2 3) := by dsimp [S0]; rw [pow_succ']
      _ ≤ 2 * 3 ^ t := Nat.mul_le_mul_left 2 hnat
      _ ≤ N := hN
  have hsub : (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ 2 ^ syrValSumP 3 c x t ≤ 3 ^ t) ⊆
      (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ syrValSumP 3 c x t < S0) := by
    intro x hx; simp only [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, hx.2.1, ?_⟩
    by_contra hge
    have hlt_r : (t : ℝ) * Real.logb 2 3 < (syrValSumP 3 c x t : ℝ) := by
      have h1 : (t : ℝ) * Real.logb 2 3 < (S0 : ℝ) := by
        dsimp [S0]; push_cast; exact Nat.lt_floor_add_one _
      exact lt_of_lt_of_le h1 (by exact_mod_cast not_lt.mp hge)
    have h2gt : ((3 ^ t : ℕ) : ℝ) < ((2 ^ syrValSumP 3 c x t : ℕ) : ℝ) := by
      have hr : (2 : ℝ) ^ ((t : ℝ) * Real.logb 2 3) < (2 : ℝ) ^ (syrValSumP 3 c x t : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt_r
      rw [mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast,
        Real.rpow_natCast] at hr
      exact_mod_cast hr
    have hle_r : ((2 ^ syrValSumP 3 c x t : ℕ) : ℝ) ≤ ((3 ^ t : ℕ) : ℝ) := by
      exact_mod_cast hx.2.2
    linarith
  exact le_trans (by exact_mod_cast Finset.card_le_card hsub)
    (terras_everett_valsum_lower_tail (by decide) hc ht ha1 ha2 hpow)

/-- Prefactor-`1` finite-`N` Terras-Everett upper-escape tail for all odd `p ≥ 5` and all odd
`c ≥ 1` (zero carry loss, zero `X_0(c)`). -/
theorem terras_everett_all_odd_p_ge5_upper_escape_tail {p c t N : ℕ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1) (ht : 1 ≤ t) (hN : 2 * p ^ t ≤ N) :
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ (syrOddStepP p c)^[t] x ≤ x)).card : ℝ) ≤
      (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ p ^ t ≤ 2 ^ syrValSumP p c x t)).card : ℝ) ∧
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ p ^ t ≤ 2 ^ syrValSumP p c x t)).card : ℝ) ≤
      (N : ℝ) * Real.exp (-kappaEverett (Real.logb 2 (p : ℝ)) * (t : ℝ)) := by
  have hsub1 : (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ (syrOddStepP p c)^[t] x ≤ x) ⊆
      (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ p ^ t ≤ 2 ^ syrValSumP p c x t) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    refine ⟨hx.1, hx.2.1, ?_⟩
    by_contra hlt
    have haff := syr_affine_identity_general_p p c t x hp hc hx.2.1
    have hx_pos : 0 < x := by omega
    have h1 : 2 ^ syrValSumP p c x t * (syrOddStepP p c)^[t] x ≤ 2 ^ syrValSumP p c x t * x :=
      Nat.mul_le_mul_left _ hx.2.2
    have h2 : 2 ^ syrValSumP p c x t * x < p ^ t * x :=
      Nat.mul_lt_mul_of_pos_right (not_le.mp hlt) hx_pos
    omega
  have ha2 : 2 < Real.logb 2 (p : ℝ) := by
    rw [Real.logb]; linarith [(p5_log2_gt_nine_fourths hp5).1]
  set S0 := Nat.ceil ((t : ℝ) * Real.logb 2 (p : ℝ))
  have hpow : 2 ^ S0 ≤ N := by
    have hce : (S0 : ℝ) < (t : ℝ) * Real.logb 2 (p : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2lt : ((2 ^ S0 : ℕ) : ℝ) < ((2 * p ^ t : ℕ) : ℝ) := by
      have hr : (2 : ℝ) ^ (S0 : ℝ) < (2 : ℝ) ^ ((t : ℝ) * Real.logb 2 (p : ℝ) + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hce
      rw [Real.rpow_natCast, Real.rpow_add (by norm_num), Real.rpow_one, mul_comm (t : ℝ),
        Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at hr
      push_cast; linarith
    have hnat : 2 ^ S0 ≤ 2 * p ^ t := le_of_lt (by exact_mod_cast h2lt)
    exact le_trans hnat hN
  have hsub2 : (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ p ^ t ≤ 2 ^ syrValSumP p c x t) ⊆
      (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ S0 ≤ syrValSumP p c x t) := by
    intro x hx; simp only [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, hx.2.1, Nat.ceil_le.mpr ?_⟩
    have hlog := Real.log_le_log (by positivity)
      (by exact_mod_cast hx.2.2 : ((p ^ t : ℕ) : ℝ) ≤ ((2 ^ syrValSumP p c x t : ℕ) : ℝ))
    push_cast at hlog
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [Real.logb]
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc (t : ℝ) * (Real.log (p : ℝ) / Real.log 2)
        = (t : ℝ) * Real.log (p : ℝ) / Real.log 2 := by ring
      _ ≤ (syrValSumP p c x t : ℝ) * Real.log 2 / Real.log 2 := div_le_div_of_nonneg_right hlog hl2.le
      _ = (syrValSumP p c x t : ℝ) := by field_simp [hl2.ne']
  exact ⟨by exact_mod_cast Finset.card_le_card hsub1,
    le_trans (by exact_mod_cast Finset.card_le_card hsub2)
      (terras_everett_valsum_upper_tail_of_ge hp hc ht ha2 (Nat.le_ceil _) hpow)⟩

/-- General `Shi`-parameterised suffix lower-tail bound for all `δ ∈ (0, 1)` and `β > 0`,
directly invoking `finite_N_suffix_tail_bound` with no restriction `t = k` or `δ ≤ 1/4`. -/
theorem all_odd_p_suffix_lower_tail_of_shi {p c t r Shi N : ℕ} {δ β : ℝ}
    (hp_odd : p % 2 = 1) (hc_odd : c % 2 = 1) (hr : r ≤ t)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hβ0 : 0 < β) (hN : 1 ≤ N) (hShi : 2 ^ Shi ≤ N) :
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ syrValSumP p c x t < Shi ∧
        ((syrValSumP p c x t - syrValSumP p c x (t - r) : ℕ) : ℝ) <
          (2 - δ) * (r : ℝ) - β * (Real.log (N : ℝ) / Real.log 2))).card : ℝ) ≤
      (N : ℝ) * (N : ℝ) ^ (-(δ * β / 2)) := by
  set u : ℝ := (2 - δ) / (2 * (1 - δ))
  have hu1 : 1 < u := by dsimp [u]; rw [one_lt_div (by linarith)]; linarith
  have hu0 : 0 < u := by linarith
  have h2u : 2 * u - 1 = 1 / (1 - δ) := by
    dsimp [u]; field_simp [show (1 - δ : ℝ) ≠ 0 by linarith]; ring
  set L : ℝ := Real.log (N : ℝ) / Real.log 2
  have hL0 : 0 ≤ L := div_nonneg (Real.log_nonneg (by exact_mod_cast hN))
    (Real.log_pos (by norm_num)).le
  have hbd := finite_N_suffix_tail_bound (p := p) (c := c) (k := t) (r := r) (Shi := Shi) (N := N)
    (u := u) (M := (2 - δ) * (r : ℝ) - β * L) hp_odd hc_odd hr hShi hu1
  have hu_kl : u ^ ((2 - δ) * (r : ℝ)) * (2 * u - 1)⁻¹ ^ r ≤ 1 := by
    rw [h2u, one_div, inv_inv, ← Real.rpow_natCast (1 - δ) r,
      Real.rpow_def_of_pos hu0, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 1 - δ),
      ← Real.exp_add]
    have hg := kl_lower_le_neg_sq_div_four hδ0.le hδ1
    have hlog : Real.log u = Real.log ((2 - δ) / 2) - Real.log (1 - δ) := by
      dsimp [u]; rw [show (2 - δ) / (2 * (1 - δ)) = ((2 - δ) / 2) / (1 - δ) by rw [div_div],
        Real.log_div (div_pos (by linarith) (by norm_num)).ne' (by linarith)]
    rw [hlog]
    exact Real.exp_le_one_iff.mpr (by
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hsq : -(δ ^ 2) / 4 ≤ 0 := by nlinarith [sq_nonneg δ]
      nlinarith)
  have hu_lb : (2 : ℝ) ^ (δ / 2) ≤ u := by
    have h1 := two_rpow_le_one_add (by linarith : 0 ≤ δ / 2) (by linarith : δ / 2 ≤ 1)
    have h2 : 1 + δ / 2 ≤ u := by dsimp [u]; rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  have hu_neg : u ^ (-(β * L)) ≤ (N : ℝ) ^ (-(δ * β / 2)) := by
    calc u ^ (-(β * L))
        ≤ ((2 : ℝ) ^ (δ / 2)) ^ (-(β * L)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hu_lb (by nlinarith)
      _ = ((2 : ℝ) ^ L) ^ (-(δ * β / 2)) := by
          rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ = (N : ℝ) ^ (-(δ * β / 2)) := by rw [two_rpow_log2_eq hN]
  have hsplit : u ^ ((2 - δ) * (r : ℝ) - β * L) * (2 * u - 1)⁻¹ ^ r =
      (u ^ ((2 - δ) * (r : ℝ)) * (2 * u - 1)⁻¹ ^ r) * u ^ (-(β * L)) := by
    rw [sub_eq_add_neg, Real.rpow_add hu0]; ring
  calc _ ≤ (N : ℝ) * (u ^ ((2 - δ) * (r : ℝ) - β * L) * (2 * u - 1)⁻¹ ^ r) := by linarith
    _ = (N : ℝ) * ((u ^ ((2 - δ) * (r : ℝ)) * (2 * u - 1)⁻¹ ^ r) * u ^ (-(β * L))) := by
          rw [hsplit]
    _ ≤ (N : ℝ) * (1 * (N : ℝ) ^ (-(δ * β / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hu_kl hu_neg (by positivity) (by norm_num))
            (Nat.cast_nonneg _)
    _ = (N : ℝ) * (N : ℝ) ^ (-(δ * β / 2)) := by ring

end PostTaoBridge.OddCTrajectoryTubeAndTerrasBase

/- APAF Bioinformatics | OddCTrajectoryTubeAndTerrasBase.lean | Approved | 2026-12-28 -/
