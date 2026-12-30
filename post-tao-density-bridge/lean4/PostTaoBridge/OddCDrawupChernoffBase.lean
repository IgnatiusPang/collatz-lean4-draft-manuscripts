/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PostTaoBridge.OddCWienerHopfMultiLadderDescentCore

/-!
# Unified Two-Sided `2`-Adic Chernoff Bounds & Truncated Martingales (`PT #322` Part 1)

Foundational module for `OddCDrawupDichotomy` and `OddCCycleNonreturnAndDualCore` (`PT #322`):

1. **Shared public helpers** (zero `private` clone stems): `valsum_ge_step_count`,
   `syrValSumP_add_steps`, `p3_syr_carry_ratio_le`, `geom_half_ratio_sum_le`,
   `geom_half_ratio_tail_sum_le`, `cyl_fiber_step_le`, and `cyl_val_gt_R0_card_le`.
2. **Unified two-sided `2`-adic exponential Chernoff bounds** on `Finset.range (2 ^ R)`
   for all `R0 ≤ R`:
   - `cyl_valsum_gt_R0_chernoff` (`b ∈ [1, 2)`): `P_cyl(S_K > R0) ≤ (b / (2 - b))^K * b^(-R0)`;
   - `cyl_valsum_le_R0_chernoff` (`α ∈ (0, 1]`): `P_cyl(S_K ≤ R0) ≤ (α / (2 - α))^K * α^(-R0)`.
3. **Markov shift lemma** `cyl_shifted_event_le_sup` conditioned on `S_{s+H} ≤ R`.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCDrawupChernoffBase

open scoped BigOperators Classical
open Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCTwoBarrierOvershootBase
open PostTaoBridge.OddCWienerHopfBase
open PostTaoBridge.OddCWienerHopfDownwardSharpening
open PostTaoBridge.OddCWienerHopfMultiLadderBase

/-! ## 1. Shared Public Trajectory, Geometric-Sum, & Cylinder Helpers -/

/-- Each Syracuse odd step contributes at least `1` to `syrValSumP`. -/
lemma valsum_ge_step_count {p c x : ℕ} (hp : p % 2 = 1) (hc : c % 2 = 1) (hx : x % 2 = 1) :
    ∀ t : ℕ, t ≤ syrValSumP p c x t
  | 0 => by simp [syrValSumP]
  | t + 1 => by
      have hsp := syrOddStepP_spec hp hc hx
      simp only [syrValSumP]
      have := valsum_ge_step_count hp hc hsp.2.2 t
      omega

/-- Additivity of `syrValSumP` along orbit iteration. -/
lemma syrValSumP_add_steps {p c x : ℕ} :
    ∀ s h : ℕ, syrValSumP p c x (s + h) =
      syrValSumP p c x s + syrValSumP p c ((syrOddStepP p c)^[s] x) h
  | 0, h => by simp [syrValSumP]
  | s + 1, h => by
      rw [show s + 1 + h = (s + h) + 1 by omega, syrValSumP,
        syrValSumP_add_steps (x := syrOddStepP p c x) s h,
        Function.iterate_succ_apply, syrValSumP]
      omega

/-- Exact upper bound on the normalized carry term `C_t(x) / 2^{S_t(x)}` for `p = 3`. -/
lemma p3_syr_carry_ratio_le {c x : ℕ} (hc : c % 2 = 1) (hx : x % 2 = 1) :
    ∀ t : ℕ, (syrTupleCP 3 c x t : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t ≤
      (c : ℝ) * (((3 : ℝ) / 2) ^ t - 1)
  | 0 => by simp [syrTupleCP, syrValSumP]
  | t + 1 => by
      have hsp := syrOddStepP_spec (p := 3) (by decide) hc hx
      have hih := p3_syr_carry_ratio_le hc hsp.2.2 t
      have haff1 : (2 : ℝ) ^ padicValNat 2 (3 * x + c) * (syrOddStepP 3 c x : ℝ) =
          3 * (x : ℝ) + (c : ℝ) := by exact_mod_cast hsp.2.1
      have haff_t : (2 : ℝ) ^ syrValSumP 3 c (syrOddStepP 3 c x) t *
            ((syrOddStepP 3 c)^[t] (syrOddStepP 3 c x) : ℝ) =
          (3 : ℝ) ^ t * (syrOddStepP 3 c x : ℝ) +
            (syrTupleCP 3 c (syrOddStepP 3 c x) t : ℝ) := by
        exact_mod_cast syr_affine_identity_general_p 3 c t (syrOddStepP 3 c x)
          (by decide) hc hsp.2.2
      have haff_all : (2 : ℝ) ^ syrValSumP 3 c x (t + 1) *
            ((syrOddStepP 3 c)^[t + 1] x : ℝ) =
          (3 : ℝ) ^ (t + 1) * (x : ℝ) + (syrTupleCP 3 c x (t + 1) : ℝ) := by
        exact_mod_cast syr_affine_identity_general_p 3 c (t + 1) x (by decide) hc hx
      have hS_eq : syrValSumP 3 c x (t + 1) =
          padicValNat 2 (3 * x + c) + syrValSumP 3 c (syrOddStepP 3 c x) t := by
        simp [syrValSumP]
      have hstep_c : (syrTupleCP 3 c x (t + 1) : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x (t + 1) =
          (3 : ℝ) ^ t * (c : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x (t + 1) +
          (syrTupleCP 3 c (syrOddStepP 3 c x) t : ℝ) /
            (2 : ℝ) ^ syrValSumP 3 c (syrOddStepP 3 c x) t := by
        have hc_eq : (syrTupleCP 3 c x (t + 1) : ℝ) =
            (3 : ℝ) ^ t * (c : ℝ) +
              (2 : ℝ) ^ padicValNat 2 (3 * x + c) *
                (syrTupleCP 3 c (syrOddStepP 3 c x) t : ℝ) := by
          rw [Function.iterate_succ_apply] at haff_all
          rw [hS_eq, pow_add] at haff_all
          have hpow1 := congrArg (fun z : ℝ => (2 : ℝ) ^ padicValNat 2 (3 * x + c) * z) haff_t
          rw [pow_succ'] at haff_all
          have h1 : (2 : ℝ) ^ padicValNat 2 (3 * x + c) * (3 ^ t * (syrOddStepP 3 c x : ℝ)) =
              3 ^ t * (3 * (x : ℝ) + (c : ℝ)) := by rw [← haff1]; ring
          linarith
        rw [hc_eq, add_div, hS_eq, pow_add]
        congr 1; field_simp [(by positivity : (2 : ℝ) ^ padicValNat 2 (3 * x + c) ≠ 0)]
      have h1 : (3 : ℝ) ^ t * (c : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x (t + 1) ≤
          (c : ℝ) / 2 * ((3 : ℝ) / 2) ^ t := by
        calc _ ≤ (3 : ℝ) ^ t * (c : ℝ) / (2 : ℝ) ^ (t + 1) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_right₀ (by norm_num) (valsum_ge_step_count (by decide) hc hx (t + 1)))
          _ = (c : ℝ) / 2 * ((3 : ℝ) / 2) ^ t := by rw [pow_succ', div_pow]; field_simp
      rw [hstep_c, pow_succ']; linarith

/-- Geometric sum identity `∑_{v=1}^{R0} (r / 2)^v = (r / (2 - r)) * (1 - (r / 2)^R0)`. -/
lemma geom_half_ratio_sum_eq {r : ℝ} (hr2 : r < 2) :
    ∀ R0 : ℕ, ∑ v ∈ Finset.Icc 1 R0, (r / 2) ^ v = (r / (2 - r)) * (1 - (r / 2) ^ R0)
  | 0 => by simp
  | n + 1 => by
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), geom_half_ratio_sum_eq hr2 n, pow_succ]
      field_simp [show 2 - r ≠ 0 by linarith]; ring

/-- Geometric sum inequality `∑_{v=1}^{R0} (r / 2)^v ≤ r / (2 - r)` for `r ∈ [0, 2)`. -/
lemma geom_half_ratio_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) (R0 : ℕ) :
    ∑ v ∈ Finset.Icc 1 R0, (r / 2) ^ v ≤ r / (2 - r) := by
  rw [geom_half_ratio_sum_eq hr2 R0]
  have hcoef : 0 ≤ r / (2 - r) := div_nonneg hr0 (by linarith)
  have hpow : 0 ≤ (r / 2) ^ R0 := pow_nonneg (by linarith) R0
  nlinarith

/-- Geometric sum inequality `∑_{v=1}^{R0} (b / 2)^v + (b / 2)^R0 ≤ b / (2 - b)` for `b ∈ [1, 2)`. -/
lemma geom_half_ratio_tail_sum_le {b : ℝ} (hb1 : 1 ≤ b) (hb2 : b < 2) (R0 : ℕ) :
    (∑ v ∈ Finset.Icc 1 R0, (b / 2) ^ v) + (b / 2) ^ R0 ≤ b / (2 - b) := by
  rw [geom_half_ratio_sum_eq hb2 R0]
  have hcoef : 1 ≤ b / (2 - b) := (one_le_div (by linarith)).mpr (by linarith)
  have hpow : 0 ≤ (b / 2) ^ R0 := pow_nonneg (by linarith) R0
  nlinarith

/-- Specialized valuation-fibre step bound for cylinder inductions. -/
lemma cyl_fiber_step_le {p c R x0 a v : ℕ} {P : ℕ → Prop} {Q : ℕ → ℕ → ℕ → Prop}
    {B : ℝ} (hp : p % 2 = 1) (hc : c % 2 = 1) (hx0 : x0 % 2 = 1) (ha : a % 2 = 1)
    (hv1 : 1 ≤ v) (hvR : v ≤ R)
    (himp : ∀ j < 2 ^ R, padicValNat 2 (p * (x0 + 2 * a * j) + c) = v →
      P (x0 + 2 * a * j) → Q (syrOddStepP p c (x0 + 2 * a * j)) (R - v) v)
    (hih : ∀ yv a' : ℕ, yv % 2 = 1 → a' % 2 = 1 →
      (((Finset.range (2 ^ (R - v))).filter (fun q => Q (yv + 2 * a' * q) (R - v) v)).card : ℝ) ≤ B) :
    (((Finset.range (2 ^ R)).filter
      (fun j => P (x0 + 2 * a * j) ∧ padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ) ≤ B := by
  obtain ⟨hfib, _⟩ := two_adic_step_partition (p := p) (c := c) (x0 := x0) (a := a)
    (R := R) hp hc hx0 ha
  obtain ⟨yv, hyv, f, hf_map, hf_surj⟩ := hfib v (Finset.mem_Icc.mpr ⟨hv1, hvR⟩)
  have hsub : (Finset.range (2 ^ R)).filter
      (fun j => P (x0 + 2 * a * j) ∧ padicValNat 2 (p * (x0 + 2 * a * j) + c) = v) ⊆
      ((Finset.range (2 ^ (R - v))).filter
        (fun q => Q (yv + 2 * (p * a) * q) (R - v) v)).image f := by
    intro j hj
    obtain ⟨hjR, hPj, hvj⟩ := Finset.mem_filter.mp hj
    obtain ⟨q, hq, hfq⟩ := hf_surj j (Finset.mem_range.mp hjR) hvj
    obtain ⟨_, _, hstep⟩ := hf_map q hq
    rw [hfq] at hstep
    refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, ?_⟩, hfq⟩
    have := himp j (Finset.mem_range.mp hjR) hvj hPj
    rwa [hstep] at this
  have hcard : (((Finset.range (2 ^ R)).filter
      (fun j => P (x0 + 2 * a * j) ∧ padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ) ≤
      (((Finset.range (2 ^ (R - v))).filter
        (fun q => Q (yv + 2 * (p * a) * q) (R - v) v)).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_image_le
  exact le_trans hcard (hih yv (p * a) hyv (by rw [Nat.mul_mod, hp, ha]))

/-- Exact upper bound on elements in `Finset.range (2 ^ R)` with valuation `> R0` (`R0 ≤ R`). -/
lemma cyl_val_gt_R0_card_le {p c R R0 x0 a : ℕ}
    (hp : p % 2 = 1) (hc : c % 2 = 1) (hx0 : x0 % 2 = 1) (ha : a % 2 = 1) (hR0 : R0 ≤ R) :
    (((Finset.range (2 ^ R)).filter
      (fun j => R0 < padicValNat 2 (p * (x0 + 2 * a * j) + c))).card : ℝ) ≤
      (2 : ℝ) ^ (R - R0) := by
  obtain ⟨_, hov_le⟩ := two_adic_step_partition (p := p) (c := c) (x0 := x0) (a := a)
    (R := R) hp hc hx0 ha
  have hsub : (Finset.range (2 ^ R)).filter
      (fun j => R0 < padicValNat 2 (p * (x0 + 2 * a * j) + c)) ⊆
      ((Finset.Icc (R0 + 1) R).biUnion (fun v => (Finset.range (2 ^ R)).filter
        (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v))) ∪
      (Finset.range (2 ^ R)).filter
        (fun j => R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c)) := by
    intro j hj
    obtain ⟨hjR, hgt⟩ := Finset.mem_filter.mp hj
    by_cases hle : padicValNat 2 (p * (x0 + 2 * a * j) + c) ≤ R
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨_, Finset.mem_Icc.mpr ⟨by omega, hle⟩, Finset.mem_filter.mpr ⟨hjR, rfl⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjR, by omega⟩)
  have hreal_sum : ∀ d : ℕ,
      (∑ v ∈ Finset.Icc (R0 + 1) (R0 + d), (2 : ℝ) ^ (R0 + d) / (2 : ℝ) ^ v) + 1 = (2 : ℝ) ^ d :=
    fun d => by
      induction d with
      | zero => simp
      | succ d ih =>
          have hIcc : Finset.Icc (R0 + 1) (R0 + (d + 1)) =
              insert (R0 + 1) (Finset.Icc (R0 + 2) (R0 + (d + 1))) := by
            ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hhead : (2 : ℝ) ^ (R0 + (d + 1)) / (2 : ℝ) ^ (R0 + 1) = (2 : ℝ) ^ d := by
            rw [show R0 + (d + 1) = (R0 + 1) + d by omega, pow_add]
            field_simp [(by positivity : (2 : ℝ) ^ (R0 + 1) ≠ 0)]
          have hshift : ∑ v ∈ Finset.Icc (R0 + 2) (R0 + (d + 1)),
                (2 : ℝ) ^ (R0 + (d + 1)) / (2 : ℝ) ^ v =
              ∑ w ∈ Finset.Icc (R0 + 1) (R0 + d), (2 : ℝ) ^ (R0 + d) / (2 : ℝ) ^ w :=
            Finset.sum_bij (fun v _ => v - 1)
              (fun v hv => by simp only [Finset.mem_Icc] at hv ⊢; omega)
              (fun v1 h1 v2 h2 _ => by simp only [Finset.mem_Icc] at h1 h2; omega)
              (fun w hw => ⟨w + 1, by simp only [Finset.mem_Icc] at hw ⊢; omega, by omega⟩)
              (fun v hv => by
                have hv1 : 1 ≤ v := by simp only [Finset.mem_Icc] at hv; omega
                have hs : (2 : ℝ) ^ v = (2 : ℝ) ^ (v - 1) * 2 := by
                  conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ]
                rw [show R0 + (d + 1) = (R0 + d) + 1 by omega, pow_succ, hs]
                field_simp [(by positivity : (2 : ℝ) ^ (v - 1) ≠ 0)])
          rw [hhead, hshift, pow_succ]; linarith
  have hle_sum : (((Finset.range (2 ^ R)).filter
      (fun j => R0 < padicValNat 2 (p * (x0 + 2 * a * j) + c))).card : ℝ) ≤
      (∑ v ∈ Finset.Icc (R0 + 1) R,
        (((Finset.range (2 ^ R)).filter
          (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ)) + 1 := by
    exact_mod_cast le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add Finset.card_biUnion_le hov_le))
  have hfib_eq : ∑ v ∈ Finset.Icc (R0 + 1) R,
      (((Finset.range (2 ^ R)).filter
        (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ) =
      ∑ v ∈ Finset.Icc (R0 + 1) (R0 + (R - R0)), (2 : ℝ) ^ (R0 + (R - R0)) / (2 : ℝ) ^ v := by
    rw [show R0 + (R - R0) = R by omega]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨hvlo, hvhi⟩ := Finset.mem_Icc.mp hv
    exact val_fiber_card_real_eq hp hc hx0 ha (by omega) hvhi
  rw [hfib_eq] at hle_sum
  linarith [hreal_sum (R - R0)]

/-! ## 2. Unified Two-Sided `2`-Adic Exponential Chernoff Bounds -/

/-- Unified upper-tail `2`-adic valuation-sum Chernoff bound (`b ∈ [1, 2)`, all `R0 ≤ R`). -/
theorem cyl_valsum_gt_R0_chernoff {p c K R R0 x0 a : ℕ} {b : ℝ}
    (hp : p % 2 = 1) (hp3 : 3 ≤ p) (hc : c % 2 = 1) (hx0 : x0 % 2 = 1) (ha : a % 2 = 1)
    (hR0 : R0 ≤ R) (hb1 : 1 ≤ b) (hb2 : b < 2) :
    (((Finset.range (2 ^ R)).filter
      (fun j => R0 < syrValSumP p c (x0 + 2 * a * j) K)).card : ℝ) / (2 : ℝ) ^ R ≤
      (b / (2 - b)) ^ K * b ^ (-(R0 : ℤ)) := by
  have _ := hp3
  have hb_pos : 0 < b := by linarith
  have hfac_ge1 : 1 ≤ b / (2 - b) := (one_le_div (by linarith)).mpr (by linarith)
  revert R R0 x0 a
  induction K with
  | zero =>
      intro R R0 x0 a _ _ _
      simp only [syrValSumP, Nat.not_lt_zero, Finset.filter_false, Finset.card_empty,
        Nat.cast_zero, zero_div, pow_zero, one_mul]
      positivity
  | succ K ih =>
      intro R R0 x0 a hx0 ha hR0
      have hS_sub : (Finset.range (2 ^ R)).filter
            (fun j => R0 < syrValSumP p c (x0 + 2 * a * j) (K + 1)) ⊆
          ((Finset.Icc 1 R0).biUnion (fun v => (Finset.range (2 ^ R)).filter
            (fun j => R0 < syrValSumP p c (x0 + 2 * a * j) (K + 1) ∧
              padicValNat 2 (p * (x0 + 2 * a * j) + c) = v))) ∪
          (Finset.range (2 ^ R)).filter
            (fun j => R0 < padicValNat 2 (p * (x0 + 2 * a * j) + c)) := by
        intro j hj
        obtain ⟨hjR, hgt⟩ := Finset.mem_filter.mp hj
        have hodd : (x0 + 2 * a * j) % 2 = 1 := by
          rw [Nat.add_mod, show 2 * a * j = 2 * (a * j) by ring, Nat.mul_mod_right, hx0]
        have hv1 := (syrOddStepP_spec hp hc hodd).1
        by_cases hle : padicValNat 2 (p * (x0 + 2 * a * j) + c) ≤ R0
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨_, Finset.mem_Icc.mpr ⟨hv1, hle⟩, Finset.mem_filter.mpr ⟨hjR, hgt, rfl⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjR, by omega⟩)
      have hfib_bd : ∀ v ∈ Finset.Icc 1 R0,
          (((Finset.range (2 ^ R)).filter
            (fun j => R0 < syrValSumP p c (x0 + 2 * a * j) (K + 1) ∧
              padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ) ≤
            (2 : ℝ) ^ R * (b / (2 - b)) ^ K * b ^ (-(R0 : ℤ)) * (b / 2) ^ v := fun v hv => by
        obtain ⟨hv1, hvR0⟩ := Finset.mem_Icc.mp hv
        convert cyl_fiber_step_le (p := p) (c := c) (R := R) (x0 := x0) (a := a) (v := v)
          (P := fun y => R0 < syrValSumP p c y (K + 1))
          (Q := fun y' _ v' => R0 - v' < syrValSumP p c y' K)
          (B := (2 : ℝ) ^ R * (b / (2 - b)) ^ K * b ^ (-(R0 : ℤ)) * (b / 2) ^ v)
          hp hc hx0 ha hv1 (le_trans hvR0 hR0)
          (fun j _ hvj hgt => by simp only [syrValSumP, hvj] at hgt; omega)
          (fun yv a' hyv ha' => by
            have hih := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (R - v))).mp
              (ih (R := R - v) (R0 := R0 - v) hyv ha' (by omega))
            have h2R : (2 : ℝ) ^ R = (2 : ℝ) ^ (R - v) * (2 : ℝ) ^ v := by
              rw [← pow_add, Nat.sub_add_cancel (le_trans hvR0 hR0)]
            have hbR0 : b ^ (-((R0 - v : ℕ) : ℤ)) = b ^ (-(R0 : ℤ)) * b ^ v := by
              rw [show -((R0 - v : ℕ) : ℤ) = -(R0 : ℤ) + (v : ℤ) by omega,
                zpow_add₀ hb_pos.ne', zpow_natCast]
            have hprod : (2 : ℝ) ^ v * (b / 2) ^ v = b ^ v := by
              rw [← mul_pow]; field_simp
            have halg : (b / (2 - b)) ^ K * b ^ (-((R0 - v : ℕ) : ℤ)) * (2 : ℝ) ^ (R - v) =
                (2 : ℝ) ^ R * (b / (2 - b)) ^ K * b ^ (-(R0 : ℤ)) * (b / 2) ^ v := by
              rw [h2R, hbR0]
              calc (b / (2 - b)) ^ K * (b ^ (-(R0 : ℤ)) * b ^ v) * (2 : ℝ) ^ (R - v)
                  = (2 : ℝ) ^ (R - v) * (b / (2 - b)) ^ K * b ^ (-(R0 : ℤ)) * b ^ v := by ring
                _ = (2 : ℝ) ^ (R - v) * (b / (2 - b)) ^ K * b ^ (-(R0 : ℤ)) *
                      ((2 : ℝ) ^ v * (b / 2) ^ v) := by rw [hprod]
                _ = _ := by ring
            convert le_of_le_of_eq hih halg)
      have hov_bd : (((Finset.range (2 ^ R)).filter
          (fun j => R0 < padicValNat 2 (p * (x0 + 2 * a * j) + c))).card : ℝ) ≤
          (2 : ℝ) ^ R * (b / (2 - b)) ^ K * b ^ (-(R0 : ℤ)) * (b / 2) ^ R0 := by
        have h1 := cyl_val_gt_R0_card_le hp hc hx0 ha hR0
        have h2R : (2 : ℝ) ^ (R - R0) = (2 : ℝ) ^ R * b ^ (-(R0 : ℤ)) * (b / 2) ^ R0 := by
          have hs : (2 : ℝ) ^ R = (2 : ℝ) ^ (R - R0) * (2 : ℝ) ^ R0 := by
            rw [← pow_add, Nat.sub_add_cancel hR0]
          have hb1' : b ^ (-(R0 : ℤ)) * b ^ R0 = 1 := by
            rw [← zpow_natCast b R0, ← zpow_add₀ hb_pos.ne']; simp
          have hprod : (2 : ℝ) ^ R0 * (b / 2) ^ R0 = b ^ R0 := by
            rw [← mul_pow]; field_simp
          rw [hs]
          calc (2 : ℝ) ^ (R - R0)
              = (2 : ℝ) ^ (R - R0) * (b ^ (-(R0 : ℤ)) * b ^ R0) := by rw [hb1', mul_one]
            _ = (2 : ℝ) ^ (R - R0) * b ^ (-(R0 : ℤ)) * ((2 : ℝ) ^ R0 * (b / 2) ^ R0) := by
                  rw [hprod]; ring
            _ = _ := by ring
        have hK1 : (1 : ℝ) ≤ (b / (2 - b)) ^ K := one_le_pow₀ hfac_ge1
        rw [h2R] at h1
        have hnn : 0 ≤ (2 : ℝ) ^ R * b ^ (-(R0 : ℤ)) * (b / 2) ^ R0 := by positivity
        nlinarith
      have hcard_le : (((Finset.range (2 ^ R)).filter
          (fun j => R0 < syrValSumP p c (x0 + 2 * a * j) (K + 1))).card : ℝ) ≤
          (∑ v ∈ Finset.Icc 1 R0,
            (((Finset.range (2 ^ R)).filter
              (fun j => R0 < syrValSumP p c (x0 + 2 * a * j) (K + 1) ∧
                padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ)) +
          (((Finset.range (2 ^ R)).filter
            (fun j => R0 < padicValNat 2 (p * (x0 + 2 * a * j) + c))).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hS_sub)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right Finset.card_biUnion_le _))
      have hsum1 := Finset.sum_le_sum hfib_bd
      rw [← Finset.mul_sum] at hsum1
      have hgeom := geom_half_ratio_tail_sum_le hb1 hb2 R0
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ R)]
      have hpre_nn : 0 ≤ (2 : ℝ) ^ R * (b / (2 - b)) ^ K * b ^ (-(R0 : ℤ)) := by positivity
      calc _ ≤ (2 : ℝ) ^ R * (b / (2 - b)) ^ K * b ^ (-(R0 : ℤ)) *
              ((∑ v ∈ Finset.Icc 1 R0, (b / 2) ^ v) + (b / 2) ^ R0) := by linarith
        _ ≤ (2 : ℝ) ^ R * (b / (2 - b)) ^ K * b ^ (-(R0 : ℤ)) * (b / (2 - b)) :=
              mul_le_mul_of_nonneg_left hgeom hpre_nn
        _ = (b / (2 - b)) ^ (K + 1) * b ^ (-(R0 : ℤ)) * (2 : ℝ) ^ R := by rw [pow_succ]; ring

/-- Unified lower-tail `2`-adic valuation-sum Chernoff bound (`α ∈ (0, 1]`, all `R0 ≤ R`). -/
theorem cyl_valsum_le_R0_chernoff {p c K R R0 x0 a : ℕ} {α : ℝ}
    (hp : p % 2 = 1) (hp3 : 3 ≤ p) (hc : c % 2 = 1) (hx0 : x0 % 2 = 1) (ha : a % 2 = 1)
    (hR0 : R0 ≤ R) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (((Finset.range (2 ^ R)).filter
      (fun j => syrValSumP p c (x0 + 2 * a * j) K ≤ R0)).card : ℝ) / (2 : ℝ) ^ R ≤
      (α / (2 - α)) ^ K * α ^ (-(R0 : ℤ)) := by
  have _ := hp3
  revert R R0 x0 a
  induction K with
  | zero =>
      intro R R0 x0 a _ _ _
      simp only [syrValSumP, Nat.zero_le, Finset.filter_true, Finset.card_range,
        Nat.cast_pow, Nat.cast_ofNat, pow_zero, one_mul]
      rw [div_self (by positivity : (2 : ℝ) ^ R ≠ 0), zpow_neg, zpow_natCast]
      exact (one_le_inv₀ (pow_pos hα0 R0)).mpr (pow_le_one₀ hα0.le hα1)
  | succ K ih =>
      intro R R0 x0 a hx0 ha hR0
      have hS_sub : (Finset.range (2 ^ R)).filter
            (fun j => syrValSumP p c (x0 + 2 * a * j) (K + 1) ≤ R0) ⊆
          (Finset.Icc 1 R0).biUnion (fun v => (Finset.range (2 ^ R)).filter
            (fun j => syrValSumP p c (x0 + 2 * a * j) (K + 1) ≤ R0 ∧
              padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)) := by
        intro j hj
        obtain ⟨hjR, hle⟩ := Finset.mem_filter.mp hj
        have hodd : (x0 + 2 * a * j) % 2 = 1 := by
          rw [Nat.add_mod, show 2 * a * j = 2 * (a * j) by ring, Nat.mul_mod_right, hx0]
        have hv1 := (syrOddStepP_spec hp hc hodd).1
        have hvR0 : padicValNat 2 (p * (x0 + 2 * a * j) + c) ≤ R0 := by
          simp only [syrValSumP] at hle; omega
        exact Finset.mem_biUnion.mpr
          ⟨_, Finset.mem_Icc.mpr ⟨hv1, hvR0⟩, Finset.mem_filter.mpr ⟨hjR, hle, rfl⟩⟩
      have hfib_bd : ∀ v ∈ Finset.Icc 1 R0,
          (((Finset.range (2 ^ R)).filter
            (fun j => syrValSumP p c (x0 + 2 * a * j) (K + 1) ≤ R0 ∧
              padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ) ≤
            (2 : ℝ) ^ R * (α / (2 - α)) ^ K * α ^ (-(R0 : ℤ)) * (α / 2) ^ v := fun v hv => by
        obtain ⟨hv1, hvR0⟩ := Finset.mem_Icc.mp hv
        convert cyl_fiber_step_le (p := p) (c := c) (R := R) (x0 := x0) (a := a) (v := v)
          (P := fun y => syrValSumP p c y (K + 1) ≤ R0)
          (Q := fun y' _ v' => syrValSumP p c y' K ≤ R0 - v')
          (B := (2 : ℝ) ^ R * (α / (2 - α)) ^ K * α ^ (-(R0 : ℤ)) * (α / 2) ^ v)
          hp hc hx0 ha hv1 (le_trans hvR0 hR0)
          (fun j _ hvj hle => by simp only [syrValSumP, hvj] at hle; omega)
          (fun yv a' hyv ha' => by
            have hih := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (R - v))).mp
              (ih (R := R - v) (R0 := R0 - v) hyv ha' (by omega))
            have h2R : (2 : ℝ) ^ R = (2 : ℝ) ^ (R - v) * (2 : ℝ) ^ v := by
              rw [← pow_add, Nat.sub_add_cancel (le_trans hvR0 hR0)]
            have haR0 : α ^ (-((R0 - v : ℕ) : ℤ)) = α ^ (-(R0 : ℤ)) * α ^ v := by
              rw [show -((R0 - v : ℕ) : ℤ) = -(R0 : ℤ) + (v : ℤ) by omega,
                zpow_add₀ hα0.ne', zpow_natCast]
            have hprod : (2 : ℝ) ^ v * (α / 2) ^ v = α ^ v := by
              rw [← mul_pow]; field_simp
            have halg : (α / (2 - α)) ^ K * α ^ (-((R0 - v : ℕ) : ℤ)) * (2 : ℝ) ^ (R - v) =
                (2 : ℝ) ^ R * (α / (2 - α)) ^ K * α ^ (-(R0 : ℤ)) * (α / 2) ^ v := by
              rw [h2R, haR0]
              calc (α / (2 - α)) ^ K * (α ^ (-(R0 : ℤ)) * α ^ v) * (2 : ℝ) ^ (R - v)
                  = (2 : ℝ) ^ (R - v) * (α / (2 - α)) ^ K * α ^ (-(R0 : ℤ)) * α ^ v := by ring
                _ = (2 : ℝ) ^ (R - v) * (α / (2 - α)) ^ K * α ^ (-(R0 : ℤ)) *
                      ((2 : ℝ) ^ v * (α / 2) ^ v) := by rw [hprod]
                _ = _ := by ring
            convert le_of_le_of_eq hih halg)
      have hcard_le : (((Finset.range (2 ^ R)).filter
          (fun j => syrValSumP p c (x0 + 2 * a * j) (K + 1) ≤ R0)).card : ℝ) ≤
          ∑ v ∈ Finset.Icc 1 R0,
            (((Finset.range (2 ^ R)).filter
              (fun j => syrValSumP p c (x0 + 2 * a * j) (K + 1) ≤ R0 ∧
                padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hS_sub) Finset.card_biUnion_le
      have hsum1 := Finset.sum_le_sum hfib_bd
      rw [← Finset.mul_sum] at hsum1
      have hgeom := geom_half_ratio_sum_le hα0.le (by linarith) R0
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ R)]
      calc _ ≤ (2 : ℝ) ^ R * (α / (2 - α)) ^ K * α ^ (-(R0 : ℤ)) *
              ∑ v ∈ Finset.Icc 1 R0, (α / 2) ^ v := le_trans hcard_le hsum1
        _ ≤ (2 : ℝ) ^ R * (α / (2 - α)) ^ K * α ^ (-(R0 : ℤ)) * (α / (2 - α)) :=
              mul_le_mul_of_nonneg_left hgeom (mul_nonneg (mul_nonneg (by positivity)
                (pow_nonneg (div_nonneg hα0.le (by linarith)) K)) (zpow_nonneg hα0.le _))
        _ = (α / (2 - α)) ^ (K + 1) * α ^ (-(R0 : ℤ)) * (2 : ℝ) ^ R := by rw [pow_succ]; ring

/-! ## 3. Markov Shift Lemma -/

/-- Exact `2`-adic Markov shift lemma conditioned on `S_{s+H} ≤ R`. -/
theorem cyl_shifted_event_le_sup {p c s H R x0 a : ℕ} {B : ℝ} {P : ℕ → ℕ → Prop}
    (hp : p % 2 = 1) (hc : c % 2 = 1) (hx0 : x0 % 2 = 1) (ha : a % 2 = 1) (hB : 0 ≤ B)
    (hsup : ∀ x' a' R' : ℕ, x' % 2 = 1 → a' % 2 = 1 →
      (((Finset.range (2 ^ R')).filter
        (fun j' => P (x' + 2 * a' * j') H ∧
          syrValSumP p c (x' + 2 * a' * j') H ≤ R')).card : ℝ) ≤ B * (2 : ℝ) ^ R') :
    (((Finset.range (2 ^ R)).filter
      (fun j => P ((syrOddStepP p c)^[s] (x0 + 2 * a * j)) H ∧
        syrValSumP p c (x0 + 2 * a * j) (s + H) ≤ R)).card : ℝ) ≤ B * (2 : ℝ) ^ R := by
  revert R x0 a
  induction s with
  | zero => intro R x0 a hx0 ha; simpa using hsup x0 a R hx0 ha
  | succ s ih =>
      intro R x0 a hx0 ha
      have hS_sub : (Finset.range (2 ^ R)).filter
            (fun j => P ((syrOddStepP p c)^[s + 1] (x0 + 2 * a * j)) H ∧
              syrValSumP p c (x0 + 2 * a * j) (s + 1 + H) ≤ R) ⊆
          (Finset.Icc 1 R).biUnion (fun v => (Finset.range (2 ^ R)).filter
            (fun j => (P ((syrOddStepP p c)^[s + 1] (x0 + 2 * a * j)) H ∧
              syrValSumP p c (x0 + 2 * a * j) (s + 1 + H) ≤ R) ∧
              padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)) := by
        intro j hj
        obtain ⟨hjR, hPj, hle⟩ := Finset.mem_filter.mp hj
        have hodd : (x0 + 2 * a * j) % 2 = 1 := by
          rw [Nat.add_mod, show 2 * a * j = 2 * (a * j) by ring, Nat.mul_mod_right, hx0]
        have hv1 := (syrOddStepP_spec hp hc hodd).1
        have hvR : padicValNat 2 (p * (x0 + 2 * a * j) + c) ≤ R := by
          rw [show s + 1 + H = (s + H) + 1 by omega, syrValSumP] at hle; omega
        exact Finset.mem_biUnion.mpr
          ⟨_, Finset.mem_Icc.mpr ⟨hv1, hvR⟩, Finset.mem_filter.mpr ⟨hjR, ⟨hPj, hle⟩, rfl⟩⟩
      have hfib_bd : ∀ v ∈ Finset.Icc 1 R,
          (((Finset.range (2 ^ R)).filter
            (fun j => (P ((syrOddStepP p c)^[s + 1] (x0 + 2 * a * j)) H ∧
              syrValSumP p c (x0 + 2 * a * j) (s + 1 + H) ≤ R) ∧
              padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ) ≤
            B * (2 : ℝ) ^ R * ((1 : ℝ) / 2) ^ v := fun v hv => by
        obtain ⟨hv1, hvR⟩ := Finset.mem_Icc.mp hv
        convert cyl_fiber_step_le (p := p) (c := c) (R := R) (x0 := x0) (a := a) (v := v)
          (P := fun y => P ((syrOddStepP p c)^[s + 1] y) H ∧ syrValSumP p c y (s + 1 + H) ≤ R)
          (Q := fun y' R' _ => P ((syrOddStepP p c)^[s] y') H ∧ syrValSumP p c y' (s + H) ≤ R')
          (B := B * (2 : ℝ) ^ R * ((1 : ℝ) / 2) ^ v)
          hp hc hx0 ha hv1 hvR
          (fun j _ hvj ⟨hP', hle'⟩ => by
            refine ⟨by rwa [Function.iterate_succ_apply] at hP', ?_⟩
            rw [show s + 1 + H = (s + H) + 1 by omega, syrValSumP, hvj] at hle'; omega)
          (fun yv a' hyv ha' => by
            have h1 := ih (R := R - v) hyv ha'
            have h2R : (2 : ℝ) ^ (R - v) = (2 : ℝ) ^ R * ((1 : ℝ) / 2) ^ v := by
              have hs : (2 : ℝ) ^ R = (2 : ℝ) ^ (R - v) * (2 : ℝ) ^ v := by
                rw [← pow_add, Nat.sub_add_cancel hvR]
              rw [hs, one_div_pow]; field_simp [(by positivity : (2 : ℝ) ^ v ≠ 0)]
            rw [h2R, ← mul_assoc] at h1
            exact le_of_eq_of_le (by congr 2; exact Finset.filter_congr_decidable _ _ _) h1)
      have hcard_le : (((Finset.range (2 ^ R)).filter
          (fun j => P ((syrOddStepP p c)^[s + 1] (x0 + 2 * a * j)) H ∧
            syrValSumP p c (x0 + 2 * a * j) (s + 1 + H) ≤ R)).card : ℝ) ≤
          ∑ v ∈ Finset.Icc 1 R, B * (2 : ℝ) ^ R * ((1 : ℝ) / 2) ^ v :=
        le_trans (by exact_mod_cast le_trans (Finset.card_le_card hS_sub) Finset.card_biUnion_le)
          (Finset.sum_le_sum hfib_bd)
      rw [← Finset.mul_sum] at hcard_le
      have hgeom : ∑ v ∈ Finset.Icc 1 R, ((1 : ℝ) / 2) ^ v ≤ 1 := by
        have h := geom_half_ratio_sum_le (r := 1) (by norm_num) (by norm_num) R
        norm_num at h ⊢; exact h
      calc _ ≤ B * (2 : ℝ) ^ R * ∑ v ∈ Finset.Icc 1 R, ((1 : ℝ) / 2) ^ v := hcard_le
        _ ≤ B * (2 : ℝ) ^ R * 1 := mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = B * (2 : ℝ) ^ R := mul_one _

end PostTaoBridge.OddCDrawupChernoffBase

/- APAF Bioinformatics | OddCDrawupChernoffBase.lean | Approved | 2026-12-28 -/
