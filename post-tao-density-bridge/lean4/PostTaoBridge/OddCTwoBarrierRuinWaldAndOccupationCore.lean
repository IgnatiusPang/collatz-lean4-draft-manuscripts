/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.OddCTwoBarrierRuinAndWald

/-!
# Geometric Last-Exit Tails, Occupation Bounds, & `3x - 1` Foil (`PT #318` Core Part 2)

Principal module for `PT-NEXT-TWO-BARRIER-RUIN-WALD-AND-OCCUPATION` (`PT #318`):

1. **Uniform-in-`K`, uniform-in-`M` geometric last-exit tails and occupation bounds**
   directly on `Finset.range (2 ^ R)` and `dyadicOddShell M` (zero `MeasureTheory`, zero
   overflow loss, zero legacy hubs):
   - `p = 3` (`3x + c`, `3^K ≤ 2^(M - 1)`):
     `P(L_K^+ ≥ t) ≤ rhoStarUp3 ^ t` and `E[N_K^+] ≤ rhoStarUp3 / (1 - rhoStarUp3)`
     (plus actual-orbit corollary for `T_{3,c}^t(x) ≥ 2 * x` when `K ≤ M / 2 + 1`).
   - All odd `p ≥ 5` (`p x + c`, `p^K ≤ 2^(M - 1)`):
     `P(L_K^- ≥ t) ≤ rhoStarDown p ^ t` and `E[N_K^-] ≤ rhoStarDown p / (1 - rhoStarDown p)`
     (plus zero-carry-loss actual-orbit corollary for `T_{p,c}^t(x) ≤ x`).
2. **Exact `3x - 1` oscillation foil separation**: on `3x - 1`, `x = 5` alternates `5 ↔ 7`,
   trapping its ratio inside `[1, 7 / 5] ⊂ (1 / 4, 2)` for all `t : ℕ` (`τ_{1/4, 2}(5) = ∞`)
   and giving `N_K^+(5) = K`, strictly exceeding `rhoStarUp3 / (1 - rhoStarUp3)` for large `K`.
3. **Explicit non-vacuity witnesses** for `p = 3`, `p = 5`, `p = 7`, and `3x - 1`.
4. Principal declaration: **`odd_c_two_barrier_ruin_wald_and_occupation_core`**.

**Scope limit:** Governs finite-shell multiplicative ratio walks, exact `Geom(1/2)` two-barrier
exit/Wald laws, and affine carry transfers on `dyadicOddShell M`. Does not exclude zero-density
divergent orbits or nontrivial cycles of `3x + 1`, and does not close the Collatz conjecture
or Wall 3 Q1.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCTwoBarrierRuinWaldAndOccupationCore

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCLundbergRuinSharpness
open PostTaoBridge.OddCLundbergRuinAndExcursionDualityCore
open PostTaoBridge.OddCTwoBarrierOvershootBase
open PostTaoBridge.OddCTwoBarrierIterBase
open PostTaoBridge.OddCTwoBarrierRuinAndWald

/-! ## 1. Reusable Infimum-Power and Geometric-Sum Helpers -/

private lemma le_sInf_pow_of_forall_le {S : Set ℝ} {x : ℝ} {t : ℕ}
    (hne : S.Nonempty) (hpos : ∀ y ∈ S, 0 < y) (hx : 0 ≤ x)
    (h : ∀ y ∈ S, x ≤ y ^ t) : x ≤ (sInf S) ^ t := by
  cases t with
  | zero =>
      obtain ⟨y, hy⟩ := hne
      simpa using h y hy
  | succ n =>
      have ht_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hroot_le : x ^ (1 / ((n + 1 : ℕ) : ℝ)) ≤ sInf S := by
        refine le_csInf hne fun y hy => ?_
        have h1 := Real.rpow_le_rpow hx (h y hy) (by positivity : 0 ≤ 1 / ((n + 1 : ℕ) : ℝ))
        have h2 : (y ^ (n + 1)) ^ (1 / ((n + 1 : ℕ) : ℝ)) = y := by
          rw [← Real.rpow_natCast y (n + 1), ← Real.rpow_mul (hpos y hy).le,
            mul_one_div_cancel ht_pos.ne', Real.rpow_one]
        rwa [h2] at h1
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hx _) hroot_le ht_pos.le
      rw [← Real.rpow_mul hx, one_div_mul_cancel ht_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at hpow
      exact hpow

private lemma sum_Icc_pow_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (K : ℕ) :
    ∑ t ∈ Finset.Icc 1 K, ρ ^ t ≤ ρ / (1 - ρ) := by
  have heq : ∑ t ∈ Finset.Icc 1 K, ρ ^ t = ρ * ∑ j ∈ Finset.range K, ρ ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun t _ => t - 1)
      (fun t ht => by simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢; omega)
      (fun t1 h1' t2 h2' _ => by simp only [Finset.mem_Icc] at h1' h2'; omega)
      (fun j hj => ⟨j + 1, by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega, by omega⟩)
      (fun t ht => by
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        rw [← pow_succ', Nat.sub_add_cancel ht1])
  rw [heq, geom_sum_eq h1.ne,
    show (ρ ^ K - 1) / (ρ - 1) = (1 - ρ ^ K) / (1 - ρ) by
      field_simp [show 1 - ρ ≠ 0 by linarith, show ρ - 1 ≠ 0 by linarith]; ring]
  have : 1 - ρ ^ K ≤ 1 := by linarith [pow_nonneg h0 K]
  calc ρ * ((1 - ρ ^ K) / (1 - ρ))
      ≤ ρ * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right this (by linarith)) h0
    _ = ρ / (1 - ρ) := by ring

private lemma finite_down_phi_sum {p R : ℕ} (_hp5 : 5 ≤ p) {α : ℝ} (_h0 : 0 < α) (h1 : α < 1) :
    ∑ v ∈ Finset.Icc 1 R, (p : ℝ) ^ (-α) * (2 : ℝ) ^ (-(1 - α) * (v : ℝ)) =
      phiDown p α * (1 - (2 : ℝ) ^ (-(1 - α) * (R : ℝ))) := by
  have hden_pos : 0 < (2 : ℝ) ^ (1 - α) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (1 - α) := by
      simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by linarith : (0 : ℝ) < 1 - α)
    linarith
  have htel : ∑ v ∈ Finset.Icc 1 R, ((2 : ℝ) ^ (1 - α) - 1) * (2 : ℝ) ^ (-(1 - α) * (v : ℝ)) =
      1 - (2 : ℝ) ^ (-(1 - α) * (R : ℝ)) := by
    induction R with
    | zero => simp
    | succ n ih =>
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih, sub_mul, one_mul,
          ← Real.rpow_add (by norm_num),
          show (1 - α) + -(1 - α) * ((n + 1 : ℕ) : ℝ) = -(1 - α) * (n : ℝ) by
            push_cast; ring]
        ring
  unfold phiDown
  have hpull : ∑ v ∈ Finset.Icc 1 R, (p : ℝ) ^ (-α) * (2 : ℝ) ^ (-(1 - α) * (v : ℝ)) =
      ((p : ℝ) ^ (-α) / ((2 : ℝ) ^ (1 - α) - 1)) *
        ∑ v ∈ Finset.Icc 1 R, ((2 : ℝ) ^ (1 - α) - 1) * (2 : ℝ) ^ (-(1 - α) * (v : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
    field_simp [hden_pos.ne']
  rw [hpull, htel]

/-! ## 2. Exact `p = 3` Geometric Last-Exit Tail & Above-Origin Occupation Bounds -/

/-- Exact finite-induction geometric last-exit bound for `p = 3` on `Finset.range (2 ^ R)`:
for all `α ∈ (0, 1)`, `t0 ≤ K`, odd `x0, a`, and `r * 3^K ≤ 2^R`,
`P(∃ t ∈ [t0, K], R_t ≥ 1) ≤ r^α * phiUp 3 α ^ t0`. -/
theorem p3_last_exit_cylinder_bound {c : ℕ} (hc : c % 2 = 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ (t0 K R x0 a : ℕ) (r : ℝ), t0 ≤ K → x0 % 2 = 1 → a % 2 = 1 → 0 < r →
      r * (3 : ℝ) ^ K ≤ (2 : ℝ) ^ R →
      (((Finset.range (2 ^ R)).filter
        (fun j => ∃ t, t0 ≤ t ∧ t ≤ K ∧
          (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t ≤ r * (3 : ℝ) ^ t)).card : ℝ) ≤
        (2 : ℝ) ^ R * r ^ α * phiUp 3 α ^ t0 := by
  intro t0
  induction t0 with
  | zero =>
      intro K R x0 a r _ hx0 ha hr hcond
      rw [pow_zero, mul_one]
      by_cases h1 : 1 ≤ r
      · calc (((Finset.range (2 ^ R)).filter _).card : ℝ)
            ≤ ((Finset.range (2 ^ R)).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
          _ = (2 : ℝ) ^ R := by simp
          _ ≤ (2 : ℝ) ^ R * r ^ α := by
                have := Real.one_le_rpow h1 hα0.le
                nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) R]
      · push Not at h1
        have hsub : (Finset.range (2 ^ R)).filter
              (fun j => ∃ t, 0 ≤ t ∧ t ≤ K ∧
                (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t ≤ r * (3 : ℝ) ^ t) ⊆
            (Finset.range (2 ^ R)).filter
              (fun j => ∃ t ≤ K, r⁻¹ * (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t ≤ (3 : ℝ) ^ t) := by
          intro j hj; obtain ⟨hjR, t, _, htK, hle⟩ := Finset.mem_filter.mp hj
          refine Finset.mem_filter.mpr ⟨hjR, t, htK, ?_⟩
          rw [inv_mul_le_iff₀ hr]; linarith
        have hbd := upward_martingale_cylinder_bound hc K R x0 a r⁻¹ hx0 ha (inv_pos.mpr hr)
          (by rw [inv_mul_eq_div, le_div_iff₀ hr]; linarith)
        rw [div_inv_eq_mul] at hbd
        have hr_le : r ≤ r ^ α := by
          calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
            _ ≤ r ^ α := Real.rpow_le_rpow_of_exponent_ge hr h1.le hα1.le
        exact le_trans (by exact_mod_cast Finset.card_le_card hsub)
          (le_trans hbd (mul_le_mul_of_nonneg_left hr_le (by positivity)))
  | succ t0 ih =>
      intro K R x0 a r htK hx0 ha hr hcond
      have hK1 : 1 ≤ K := by omega
      set S := (Finset.range (2 ^ R)).filter
        (fun j => ∃ t, t0 + 1 ≤ t ∧ t ≤ K ∧
          (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t ≤ r * (3 : ℝ) ^ t)
      have hpart_sub : S ⊆ (Finset.Icc 1 R).biUnion
          (fun v => S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)) := by
        intro j hj
        have hv_pos := (syrOddStepP_spec (p := 3) (by decide) hc (show (x0 + 2 * a * j) % 2 = 1 by
          rw [Nat.add_mod, show 2 * a * j = 2 * (a * j) by ring, Nat.mul_mod_right, hx0])).1
        have hv_le : padicValNat 2 (3 * (x0 + 2 * a * j) + c) ≤ R := by
          by_contra hgt
          obtain ⟨_, t, ht_lo, ht_hi, hle⟩ := Finset.mem_filter.mp hj
          have hS_ge : R + t ≤ syrValSumP 3 c (x0 + 2 * a * j) t := by
            have hstep : ∀ (s y : ℕ), y % 2 = 1 → 1 ≤ s →
                padicValNat 2 (3 * y + c) + (s - 1) ≤ syrValSumP 3 c y s := fun s => by
              induction s with
              | zero => intro _ _ hs; omega
              | succ s ihs =>
                  intro y hy _
                  cases s with
                  | zero => simp [syrValSumP]
                  | succ s' =>
                      have hsp := syrOddStepP_spec (p := 3) (by decide) hc hy
                      have hnext := syrOddStepP_spec (p := 3) (by decide) hc hsp.2.2
                      have ih' := ihs (syrOddStepP 3 c y) hsp.2.2 (by omega)
                      simp only [syrValSumP] at ih' ⊢; omega
            have hodd0 : (x0 + 2 * a * j) % 2 = 1 := by
              rw [Nat.add_mod, show 2 * a * j = 2 * (a * j) by ring, Nat.mul_mod_right, hx0]
            have := hstep t (x0 + 2 * a * j) hodd0 (by omega); omega
          have h2_gt : (2 : ℝ) ^ R < (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t :=
            pow_lt_pow_right₀ (by norm_num) (by omega)
          have h3_le : (3 : ℝ) ^ t ≤ (3 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) ht_hi
          nlinarith
        exact Finset.mem_biUnion.mpr
          ⟨padicValNat 2 (3 * (x0 + 2 * a * j) + c), Finset.mem_Icc.mpr ⟨hv_pos, hv_le⟩,
            Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
      obtain ⟨hfib, _⟩ := two_adic_step_partition (p := 3) (c := c) (x0 := x0) (a := a) (R := R)
        (by decide) hc hx0 ha
      have hfib_bd : ∀ v ∈ Finset.Icc 1 R,
          ((S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)).card : ℝ) ≤
            (2 : ℝ) ^ R * r ^ α * phiUp 3 α ^ t0 *
              ((1 / 2 : ℝ) ^ v * ((3 : ℝ) / (2 : ℝ) ^ v) ^ α) := fun v hv => by
        obtain ⟨hv1, hvR⟩ := Finset.mem_Icc.mp hv
        obtain ⟨yv, hyv_odd, f, hf_map, hf_surj⟩ := hfib v hv
        set r' : ℝ := r * 3 / (2 : ℝ) ^ v
        have hcond' : r' * (3 : ℝ) ^ (K - 1) ≤ (2 : ℝ) ^ (R - v) := by
          have h2R : (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) = (2 : ℝ) ^ R := by
            rw [← pow_add, Nat.add_sub_of_le hvR]
          have h3K : (3 : ℝ) * (3 : ℝ) ^ (K - 1) = (3 : ℝ) ^ K := by
            conv_rhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
          dsimp [r']; rw [div_mul_eq_mul_div, mul_assoc, h3K, div_le_iff₀ (by positivity)]
          linarith
        have hsub_f : S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v) ⊆
            ((Finset.range (2 ^ (R - v))).filter (fun q =>
              ∃ t', t0 ≤ t' ∧ t' ≤ K - 1 ∧
                (2 : ℝ) ^ syrValSumP 3 c (yv + 2 * (3 * a) * q) t' ≤ r' * (3 : ℝ) ^ t')).image f := by
          intro j hj
          obtain ⟨hjS, hvj⟩ := Finset.mem_filter.mp hj
          obtain ⟨hjR, t, ht_lo, ht_hi, hle⟩ := Finset.mem_filter.mp hjS
          obtain ⟨q, hq, hfq⟩ := hf_surj j (Finset.mem_range.mp hjR) hvj
          obtain ⟨_, _, hstep⟩ := hf_map q hq; rw [hfq] at hstep
          refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq,
            t - 1, by omega, by omega, ?_⟩, hfq⟩
          have hS_split : syrValSumP 3 c (x0 + 2 * a * j) t =
              v + syrValSumP 3 c (yv + 2 * (3 * a) * q) (t - 1) := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega, syrValSumP]
            rw [hvj, hstep]
          rw [hS_split, pow_add] at hle
          conv_rhs at hle => rw [show t = (t - 1) + 1 by omega, pow_succ']
          dsimp [r']; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
        have hih := ih (K - 1) (R - v) yv (3 * a) r' (by omega) hyv_odd
          (by rw [Nat.mul_mod, ha]) (by positivity) hcond'
        have halg : (2 : ℝ) ^ (R - v) * r' ^ α * phiUp 3 α ^ t0 =
            (2 : ℝ) ^ R * r ^ α * phiUp 3 α ^ t0 *
              ((1 / 2 : ℝ) ^ v * ((3 : ℝ) / (2 : ℝ) ^ v) ^ α) := by
          have h2R : (2 : ℝ) ^ R = (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) := by
            rw [← pow_add, Nat.add_sub_of_le hvR]
          dsimp [r']
          rw [show r * 3 / (2 : ℝ) ^ v = r * (3 / (2 : ℝ) ^ v) by ring,
            Real.mul_rpow hr.le (by positivity), h2R, one_div_pow]
          field_simp [(by positivity : (2 : ℝ) ^ v ≠ 0)]
        exact le_trans (by exact_mod_cast le_trans (Finset.card_le_card hsub_f) Finset.card_image_le)
          (le_of_le_of_eq hih halg)
      have hsum_phi : ∑ v ∈ Finset.Icc 1 R, (1 / 2 : ℝ) ^ v * ((3 : ℝ) / (2 : ℝ) ^ v) ^ α ≤
          phiUp 3 α := by
        have hs := summable_up_char_term (p := 3) (by decide) hα0
        have hfin : ∑ v ∈ Finset.Icc 1 R, (1 / 2 : ℝ) ^ v * ((3 : ℝ) / (2 : ℝ) ^ v) ^ α =
            ∑ w ∈ Finset.range R, (1 / 2 : ℝ) ^ (w + 1) * ((3 : ℝ) / (2 : ℝ) ^ (w + 1)) ^ α :=
          Finset.sum_bij (fun v _ => v - 1)
            (fun v hv => by simp only [Finset.mem_Icc, Finset.mem_range] at hv ⊢; omega)
            (fun v1 h1 v2 h2 _ => by simp only [Finset.mem_Icc] at h1 h2; omega)
            (fun w hw => ⟨w + 1, by simp only [Finset.mem_Icc, Finset.mem_range] at hw ⊢; omega, by omega⟩)
            (fun v hv => by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hv).1])
        rw [hfin, ← (geom_half_char_and_mean_tsums (p := 3) (by decide)).2.2.1 α hα0]
        exact hs.sum_le_tsum _ fun _ _ => by positivity
      calc (S.card : ℝ)
          ≤ ∑ v ∈ Finset.Icc 1 R,
              ((S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)).card : ℝ) := by
                exact_mod_cast le_trans (Finset.card_le_card hpart_sub) Finset.card_biUnion_le
        _ ≤ ∑ v ∈ Finset.Icc 1 R, (2 : ℝ) ^ R * r ^ α * phiUp 3 α ^ t0 *
              ((1 / 2 : ℝ) ^ v * ((3 : ℝ) / (2 : ℝ) ^ v) ^ α) := Finset.sum_le_sum hfib_bd
        _ = (2 : ℝ) ^ R * r ^ α * phiUp 3 α ^ t0 *
              ∑ v ∈ Finset.Icc 1 R, (1 / 2 : ℝ) ^ v * ((3 : ℝ) / (2 : ℝ) ^ v) ^ α := by
              rw [Finset.mul_sum]
        _ ≤ (2 : ℝ) ^ R * r ^ α * phiUp 3 α ^ t0 * phiUp 3 α :=
              mul_le_mul_of_nonneg_left hsum_phi (mul_nonneg (mul_nonneg (by positivity)
                (Real.rpow_nonneg hr.le α)) (pow_nonneg (phiUp_three_rhoStar_bounds.1 α hα0 hα1).1.le t0))
        _ = (2 : ℝ) ^ R * r ^ α * phiUp 3 α ^ (t0 + 1) := by rw [pow_succ]; ring

/-- Uniform-in-`K`, uniform-in-`M` geometric last-exit tail and expected above-origin
occupation bounds for `3x + c` on `dyadicOddShell M` (pure ratio and actual orbit). -/
theorem oddShell_p3_last_exit_and_occupation {c M K : ℕ}
    (hc : c % 2 = 1) (hM : 1 ≤ M) (hcond : (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1)) :
    (∀ t : ℕ, t ≤ K →
      (((dyadicOddShell M).filter
        (fun x => ∃ s, t ≤ s ∧ s ≤ K ∧
          (2 : ℝ) ^ syrValSumP 3 c x s ≤ (3 : ℝ) ^ s)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ rhoStarUp3 ^ t) ∧
    ((∑ x ∈ dyadicOddShell M,
        (((Finset.Icc 1 K).filter (fun s => (2 : ℝ) ^ syrValSumP 3 c x s ≤ (3 : ℝ) ^ s)).card : ℝ)) /
        ((dyadicOddShell M).card : ℝ) ≤ rhoStarUp3 / (1 - rhoStarUp3)) ∧
    (max 13 (2 * Nat.log 2 c + 6) ≤ M → K ≤ M / 2 + 1 →
      (∀ t : ℕ, t ≤ K →
        (((dyadicOddShell M).filter
          (fun x : ℕ => ∃ s, t ≤ s ∧ s ≤ K ∧
            2 * (x : ℝ) ≤ ((syrOddStepP 3 c)^[s] x : ℝ))).card : ℝ) /
          ((dyadicOddShell M).card : ℝ) ≤ rhoStarUp3 ^ t) ∧
      ((∑ x ∈ dyadicOddShell M,
          (((Finset.Icc 1 K).filter
            (fun s => 2 * (x : ℝ) ≤ ((syrOddStepP 3 c)^[s] x : ℝ))).card : ℝ)) /
          ((dyadicOddShell M).card : ℝ) ≤ rhoStarUp3 / (1 - rhoStarUp3))) := by
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM)
  have htail : ∀ t : ℕ, t ≤ K →
      (((dyadicOddShell M).filter
        (fun x => ∃ s, t ≤ s ∧ s ≤ K ∧
          (2 : ℝ) ^ syrValSumP 3 c x s ≤ (3 : ℝ) ^ s)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ rhoStarUp3 ^ t := fun t htK => by
    refine le_sInf_pow_of_forall_le
      ⟨phiUp 3 (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
      (by rintro _ ⟨α, hα, rfl⟩; exact (phiUp_three_rhoStar_bounds.1 α hα.1 hα.2).1)
      (by positivity) ?_
    rintro _ ⟨α, ⟨h0, h1⟩, rfl⟩
    rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM]; push_cast
    rw [div_le_iff₀ (by positivity)]
    have hbd := p3_last_exit_cylinder_bound hc h0 h1 t K (M - 1) (2 ^ M + 1) 1 1 htK
      (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) one_pos (by linarith)
    simpa [Real.one_rpow, mul_one, mul_comm] using hbd
  have hocc : (∑ x ∈ dyadicOddShell M,
        (((Finset.Icc 1 K).filter (fun s => (2 : ℝ) ^ syrValSumP 3 c x s ≤ (3 : ℝ) ^ s)).card : ℝ)) /
        ((dyadicOddShell M).card : ℝ) ≤ rhoStarUp3 / (1 - rhoStarUp3) := by
    have hswap : ∑ x ∈ dyadicOddShell M,
          (((Finset.Icc 1 K).filter (fun s => (2 : ℝ) ^ syrValSumP 3 c x s ≤ (3 : ℝ) ^ s)).card : ℝ) =
        ∑ s ∈ Finset.Icc 1 K,
          (((dyadicOddShell M).filter (fun x => (2 : ℝ) ^ syrValSumP 3 c x s ≤ (3 : ℝ) ^ s)).card : ℝ) := by
      have hi : ∀ x : ℕ, (((Finset.Icc 1 K).filter
          (fun s => (2 : ℝ) ^ syrValSumP 3 c x s ≤ (3 : ℝ) ^ s)).card : ℝ) =
          ∑ s ∈ Finset.Icc 1 K, if (2 : ℝ) ^ syrValSumP 3 c x s ≤ (3 : ℝ) ^ s then (1 : ℝ) else 0 :=
        fun x => by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl fun x _ => hi x, Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hswap, Finset.sum_div]
    calc ∑ s ∈ Finset.Icc 1 K,
            (((dyadicOddShell M).filter (fun x => (2 : ℝ) ^ syrValSumP 3 c x s ≤ (3 : ℝ) ^ s)).card : ℝ) /
              ((dyadicOddShell M).card : ℝ)
        ≤ ∑ s ∈ Finset.Icc 1 K, rhoStarUp3 ^ s := Finset.sum_le_sum fun s hs => by
            obtain ⟨_, hsK⟩ := Finset.mem_Icc.mp hs
            have hsub : (dyadicOddShell M).filter (fun x => (2 : ℝ) ^ syrValSumP 3 c x s ≤ (3 : ℝ) ^ s) ⊆
                (dyadicOddShell M).filter (fun x => ∃ u, s ≤ u ∧ u ≤ K ∧
                  (2 : ℝ) ^ syrValSumP 3 c x u ≤ (3 : ℝ) ^ u) := fun x hx => by
              obtain ⟨hxS, hle⟩ := Finset.mem_filter.mp hx
              exact Finset.mem_filter.mpr ⟨hxS, s, le_rfl, hsK, hle⟩
            exact le_trans (div_le_div_of_nonneg_right
              (by exact_mod_cast Finset.card_le_card hsub) hS_pos.le) (htail s hsK)
      _ ≤ rhoStarUp3 / (1 - rhoStarUp3) := sum_Icc_pow_le
            phiUp_three_rhoStar_bounds.2.2.1.le phiUp_three_rhoStar_bounds.2.2.2.2 K
  refine ⟨htail, hocc, fun hM13 hKcap => ?_⟩
  have htr : ∀ x ∈ dyadicOddShell M, ∀ s : ℕ, s ≤ K →
      2 * (x : ℝ) ≤ ((syrOddStepP 3 c)^[s] x : ℝ) →
      (2 : ℝ) ^ syrValSumP 3 c x s ≤ (3 : ℝ) ^ s := fun x hx s hs hup => by
    have := oddShell_p3_upward_carry_transfer (B := 1) hc hM13 (le_trans hs hKcap) hx le_rfl
      (by linarith)
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ syrValSumP 3 c x s)).mp this |>
      fun h => by linarith
  refine ⟨fun t htK => ?_, ?_⟩
  · have hsub : (dyadicOddShell M).filter
          (fun x : ℕ => ∃ s, t ≤ s ∧ s ≤ K ∧ 2 * (x : ℝ) ≤ ((syrOddStepP 3 c)^[s] x : ℝ)) ⊆
        (dyadicOddShell M).filter
          (fun x => ∃ s, t ≤ s ∧ s ≤ K ∧ (2 : ℝ) ^ syrValSumP 3 c x s ≤ (3 : ℝ) ^ s) := fun x hx => by
      obtain ⟨hxS, s, h1, h2, hup⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxS, s, h1, h2, htr x hxS s h2 hup⟩
    exact le_trans (div_le_div_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card hsub) hS_pos.le) (htail t htK)
  · have hle : ∑ x ∈ dyadicOddShell M,
          (((Finset.Icc 1 K).filter (fun s => 2 * (x : ℝ) ≤ ((syrOddStepP 3 c)^[s] x : ℝ))).card : ℝ) ≤
        ∑ x ∈ dyadicOddShell M,
          (((Finset.Icc 1 K).filter (fun s => (2 : ℝ) ^ syrValSumP 3 c x s ≤ (3 : ℝ) ^ s)).card : ℝ) :=
      Finset.sum_le_sum fun x hx => Nat.cast_le.mpr (Finset.card_le_card fun s hs =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, by
          exact_mod_cast htr x hx s (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2 (Finset.mem_filter.mp hs).2⟩)
    exact le_trans (div_le_div_of_nonneg_right hle hS_pos.le) hocc

/-! ## 3. Exact All-Odd `p ≥ 5` Geometric Last-Exit Tail & Below-Origin Occupation Bounds -/

/-- Exact finite-induction geometric last-exit bound for all odd `p ≥ 5` on `Finset.range (2 ^ R)`. -/
theorem p_ge5_last_exit_cylinder_bound {p c : ℕ} (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1)
    {α : ℝ} (hα0 : 0 < α) (hαθ : α < thetaMinusP p) :
    ∀ (t0 K R x0 a : ℕ) (r : ℝ), t0 ≤ K → x0 % 2 = 1 → a % 2 = 1 → 0 < r →
      r * (p : ℝ) ^ K ≤ (2 : ℝ) ^ R →
      (((Finset.range (2 ^ R)).filter
        (fun j => ∃ t, t0 ≤ t ∧ t ≤ K ∧
          r * (p : ℝ) ^ t ≤ (2 : ℝ) ^ syrValSumP p c (x0 + 2 * a * j) t)).card : ℝ) ≤
        (2 : ℝ) ^ R * r ^ (-α) * phiDown p α ^ t0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hθ1 : thetaMinusP p < 1 := (qDown_sign_of_root hp5).2.1
  have hα1 : α < 1 := lt_trans hαθ hθ1
  intro t0
  induction t0 with
  | zero =>
      intro K R x0 a r _ hx0 ha hr hcond
      rw [pow_zero, mul_one]
      by_cases h1 : r ≤ 1
      · calc (((Finset.range (2 ^ R)).filter _).card : ℝ)
            ≤ ((Finset.range (2 ^ R)).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
          _ = (2 : ℝ) ^ R := by simp
          _ ≤ (2 : ℝ) ^ R * r ^ (-α) := by
                have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr h1 (by linarith : -α ≤ 0)
                nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) R]
      · push Not at h1
        have hsub : (Finset.range (2 ^ R)).filter
              (fun j => ∃ t, 0 ≤ t ∧ t ≤ K ∧
                r * (p : ℝ) ^ t ≤ (2 : ℝ) ^ syrValSumP p c (x0 + 2 * a * j) t) ⊆
            (Finset.range (2 ^ R)).filter
              (fun j => ∃ t ≤ K, (p : ℝ) ^ t ≤ r⁻¹ * (2 : ℝ) ^ syrValSumP p c (x0 + 2 * a * j) t) := by
          intro j hj; obtain ⟨hjR, t, _, htK, hle⟩ := Finset.mem_filter.mp hj
          refine Finset.mem_filter.mpr ⟨hjR, t, htK, ?_⟩
          rw [le_inv_mul_iff₀ hr]; linarith
        have hbd := downward_martingale_cylinder_bound hp hp5 hc K R x0 a r⁻¹ hx0 ha (inv_pos.mpr hr)
          (by rw [inv_mul_eq_div, le_div_iff₀ hr]; linarith)
        rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le] at hbd
        have hle_pow : r ^ (-thetaMinusP p) ≤ r ^ (-α) :=
          Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
        exact le_trans (by exact_mod_cast Finset.card_le_card hsub)
          (le_trans hbd (mul_le_mul_of_nonneg_left hle_pow (by positivity)))
  | succ t0 ih =>
      intro K R x0 a r htK hx0 ha hr hcond
      set S := (Finset.range (2 ^ R)).filter
        (fun j => ∃ t, t0 + 1 ≤ t ∧ t ≤ K ∧
          r * (p : ℝ) ^ t ≤ (2 : ℝ) ^ syrValSumP p c (x0 + 2 * a * j) t)
      set Sov := S.filter (fun j => R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c))
      have hpart_sub : S ⊆
          ((Finset.Icc 1 R).biUnion
            (fun v => S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v))) ∪ Sov := by
        intro j hj
        have hv_pos := (syrOddStepP_spec hp hc (show (x0 + 2 * a * j) % 2 = 1 by
          rw [Nat.add_mod, show 2 * a * j = 2 * (a * j) by ring, Nat.mul_mod_right, hx0])).1
        by_cases hleR : padicValNat 2 (p * (x0 + 2 * a * j) + c) ≤ R
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨padicValNat 2 (p * (x0 + 2 * a * j) + c), Finset.mem_Icc.mpr ⟨hv_pos, hleR⟩,
              Finset.mem_filter.mpr ⟨hj, rfl⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, by omega⟩)
      obtain ⟨hfib, hov_le⟩ := two_adic_step_partition (p := p) (c := c) (x0 := x0) (a := a)
        (R := R) hp hc hx0 ha
      have hfib_bd : ∀ v ∈ Finset.Icc 1 R,
          ((S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ) ≤
            (2 : ℝ) ^ R * r ^ (-α) * phiDown p α ^ t0 *
              ((p : ℝ) ^ (-α) * (2 : ℝ) ^ (-(1 - α) * (v : ℝ))) := fun v hv => by
        obtain ⟨_, hvR⟩ := Finset.mem_Icc.mp hv
        obtain ⟨yv, hyv_odd, f, hf_map, hf_surj⟩ := hfib v hv
        set r' : ℝ := r * (p : ℝ) / (2 : ℝ) ^ v
        have hcond' : r' * (p : ℝ) ^ (K - 1) ≤ (2 : ℝ) ^ (R - v) := by
          have h2R : (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) = (2 : ℝ) ^ R := by
            rw [← pow_add, Nat.add_sub_of_le hvR]
          have hpK : (p : ℝ) * (p : ℝ) ^ (K - 1) = (p : ℝ) ^ K := by
            conv_rhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
          dsimp [r']; rw [div_mul_eq_mul_div, mul_assoc, hpK, div_le_iff₀ (by positivity)]
          linarith
        have hsub_f : S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v) ⊆
            ((Finset.range (2 ^ (R - v))).filter (fun q =>
              ∃ t', t0 ≤ t' ∧ t' ≤ K - 1 ∧
                r' * (p : ℝ) ^ t' ≤ (2 : ℝ) ^ syrValSumP p c (yv + 2 * (p * a) * q) t')).image f := by
          intro j hj
          obtain ⟨hjS, hvj⟩ := Finset.mem_filter.mp hj
          obtain ⟨hjR, t, ht_lo, ht_hi, hle⟩ := Finset.mem_filter.mp hjS
          obtain ⟨q, hq, hfq⟩ := hf_surj j (Finset.mem_range.mp hjR) hvj
          obtain ⟨_, _, hstep⟩ := hf_map q hq; rw [hfq] at hstep
          refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq,
            t - 1, by omega, by omega, ?_⟩, hfq⟩
          have hS_split : syrValSumP p c (x0 + 2 * a * j) t =
              v + syrValSumP p c (yv + 2 * (p * a) * q) (t - 1) := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega, syrValSumP]
            rw [hvj, hstep]
          rw [hS_split, pow_add] at hle
          conv_lhs at hle => rw [show t = (t - 1) + 1 by omega, pow_succ']
          dsimp [r']; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
        have hih := ih (K - 1) (R - v) yv (p * a) r' (by omega) hyv_odd
          (by rw [Nat.mul_mod, hp, ha]) (by positivity) hcond'
        have halg : (2 : ℝ) ^ (R - v) * r' ^ (-α) * phiDown p α ^ t0 =
            (2 : ℝ) ^ R * r ^ (-α) * phiDown p α ^ t0 *
              ((p : ℝ) ^ (-α) * (2 : ℝ) ^ (-(1 - α) * (v : ℝ))) := by
          have h2R : (2 : ℝ) ^ R = (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) := by
            rw [← pow_add, Nat.add_sub_of_le hvR]
          dsimp [r']
          rw [show r * (p : ℝ) / (2 : ℝ) ^ v = r * ((p : ℝ) / (2 : ℝ) ^ v) by ring,
            Real.mul_rpow hr.le (by positivity), Real.div_rpow hp_pos.le (by positivity) (-α),
            h2R, ← Real.rpow_natCast (2 : ℝ) v, ← Real.rpow_mul (by norm_num),
            div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
          have h2comb : (2 : ℝ) ^ (v : ℝ) * (2 : ℝ) ^ (-(1 - α) * (v : ℝ)) =
              (2 : ℝ) ^ (-((v : ℝ) * -α)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          calc (2 : ℝ) ^ (R - v) * (r ^ (-α) * ((p : ℝ) ^ (-α) * (2 : ℝ) ^ (-((v : ℝ) * -α)))) *
                phiDown p α ^ t0
              = (2 : ℝ) ^ (R - v) * r ^ (-α) * phiDown p α ^ t0 * (p : ℝ) ^ (-α) *
                  ((2 : ℝ) ^ (v : ℝ) * (2 : ℝ) ^ (-(1 - α) * (v : ℝ))) := by rw [h2comb]; ring
            _ = (2 : ℝ) ^ (v : ℝ) * (2 : ℝ) ^ (R - v) * r ^ (-α) * phiDown p α ^ t0 *
                  ((p : ℝ) ^ (-α) * (2 : ℝ) ^ (-(1 - α) * (v : ℝ))) := by ring
        exact le_trans (by exact_mod_cast le_trans (Finset.card_le_card hsub_f) Finset.card_image_le)
          (le_of_le_of_eq hih halg)
      have hov_bd : (Sov.card : ℝ) ≤
          (2 : ℝ) ^ R * r ^ (-α) * phiDown p α ^ (t0 + 1) * (2 : ℝ) ^ (-(1 - α) * (R : ℝ)) := by
        have hSov_le1 : (Sov.card : ℝ) ≤ 1 := by
          have hsub_ov : Sov ⊆ (Finset.range (2 ^ R)).filter
              (fun j => R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c)) := fun j hj =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1,
              (Finset.mem_filter.mp hj).2⟩
          exact_mod_cast le_trans (Finset.card_le_card hsub_ov) hov_le
        have hratio_lb : (p : ℝ) ^ (t0 + 1) ≤ (2 : ℝ) ^ R / r := by
          rw [le_div_iff₀ hr, mul_comm]
          exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
            (by exact_mod_cast (by omega : 1 ≤ p)) htK) hr.le) hcond
        have hrhs_ge1 : (1 : ℝ) ≤
            (2 : ℝ) ^ R * r ^ (-α) * phiDown p α ^ (t0 + 1) * (2 : ℝ) ^ (-(1 - α) * (R : ℝ)) := by
          have h2comb : (2 : ℝ) ^ R * (2 : ℝ) ^ (-(1 - α) * (R : ℝ)) = (2 : ℝ) ^ ((R : ℝ) * α) := by
            rw [← Real.rpow_natCast (2 : ℝ) R, ← Real.rpow_add (by norm_num)]; congr 1; ring
          have hdiv_rpow : (2 : ℝ) ^ ((R : ℝ) * α) * r ^ (-α) = ((2 : ℝ) ^ R / r) ^ α := by
            rw [Real.div_rpow (by positivity) hr.le α, ← Real.rpow_natCast (2 : ℝ) R,
              ← Real.rpow_mul (by norm_num), div_eq_mul_inv, ← Real.rpow_neg hr.le]
          have hpd_nn : 0 ≤ phiDown p α ^ (t0 + 1) :=
            pow_nonneg ((phiDown_lt_one_and_rhoStar_bounds hp5).1 α hα0 hαθ).1.le _
          calc (1 : ℝ) ≤ ((p : ℝ) ^ α * phiDown p α) ^ (t0 + 1) :=
                one_le_pow₀ (p_rpow_mul_phiDown_gt_one hp5 hα0 hα1).le
            _ = ((p : ℝ) ^ (t0 + 1)) ^ α * phiDown p α ^ (t0 + 1) := by
                  rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ α), ← Real.rpow_mul hp_pos.le,
                    mul_comm α, Real.rpow_mul hp_pos.le, Real.rpow_natCast]
            _ ≤ ((2 : ℝ) ^ R / r) ^ α * phiDown p α ^ (t0 + 1) :=
                  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hratio_lb hα0.le) hpd_nn
            _ = (2 : ℝ) ^ R * r ^ (-α) * phiDown p α ^ (t0 + 1) * (2 : ℝ) ^ (-(1 - α) * (R : ℝ)) := by
                  rw [← hdiv_rpow, ← h2comb]; ring
        linarith
      have hbi : (S.card : ℝ) ≤
          (∑ v ∈ Finset.Icc 1 R,
            ((S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ)) +
          (Sov.card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hpart_sub)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right Finset.card_biUnion_le _))
      have hsum_bd := Finset.sum_le_sum hfib_bd
      rw [← Finset.mul_sum, finite_down_phi_sum hp5 hα0 hα1] at hsum_bd
      have hcomb : (2 : ℝ) ^ R * r ^ (-α) * phiDown p α ^ t0 *
            (phiDown p α * (1 - (2 : ℝ) ^ (-(1 - α) * (R : ℝ)))) +
          (2 : ℝ) ^ R * r ^ (-α) * phiDown p α ^ (t0 + 1) * (2 : ℝ) ^ (-(1 - α) * (R : ℝ)) =
          (2 : ℝ) ^ R * r ^ (-α) * phiDown p α ^ (t0 + 1) := by
        rw [pow_succ]; ring
      linarith

/-- Uniform-in-`K`, uniform-in-`M` geometric last-exit tail and expected below-origin
occupation bounds for all odd `p ≥ 5` and odd `c ≥ 1` on `dyadicOddShell M` (zero carry loss). -/
theorem oddShell_p_ge5_last_exit_and_occupation {p c M K : ℕ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1) (hM : 1 ≤ M)
    (hcond : (p : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1)) :
    (∀ t : ℕ, t ≤ K →
      (((dyadicOddShell M).filter
        (fun x => ∃ s, t ≤ s ∧ s ≤ K ∧
          (p : ℝ) ^ s ≤ (2 : ℝ) ^ syrValSumP p c x s)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ rhoStarDown p ^ t) ∧
    ((∑ x ∈ dyadicOddShell M,
        (((Finset.Icc 1 K).filter (fun s => (p : ℝ) ^ s ≤ (2 : ℝ) ^ syrValSumP p c x s)).card : ℝ)) /
        ((dyadicOddShell M).card : ℝ) ≤ rhoStarDown p / (1 - rhoStarDown p)) ∧
    (∀ t : ℕ, t ≤ K →
      (((dyadicOddShell M).filter
        (fun x : ℕ => ∃ s, t ≤ s ∧ s ≤ K ∧
          ((syrOddStepP p c)^[s] x : ℝ) ≤ (x : ℝ))).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ rhoStarDown p ^ t) ∧
    ((∑ x ∈ dyadicOddShell M,
        (((Finset.Icc 1 K).filter (fun s => ((syrOddStepP p c)^[s] x : ℝ) ≤ (x : ℝ))).card : ℝ)) /
        ((dyadicOddShell M).card : ℝ) ≤ rhoStarDown p / (1 - rhoStarDown p)) := by
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM)
  have hθ0 : 0 < thetaMinusP p := (qDown_sign_of_root hp5).1
  have hrho := phiDown_lt_one_and_rhoStar_bounds hp5
  have htail : ∀ t : ℕ, t ≤ K →
      (((dyadicOddShell M).filter
        (fun x => ∃ s, t ≤ s ∧ s ≤ K ∧
          (p : ℝ) ^ s ≤ (2 : ℝ) ^ syrValSumP p c x s)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ rhoStarDown p ^ t := fun t htK => by
    refine le_sInf_pow_of_forall_le
      ⟨phiDown p (thetaMinusP p / 2), thetaMinusP p / 2, ⟨by linarith, by linarith⟩, rfl⟩
      (by rintro _ ⟨α, hα, rfl⟩; exact (hrho.1 α hα.1 hα.2).1)
      (by positivity) ?_
    rintro _ ⟨α, ⟨h0, hlt⟩, rfl⟩
    rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM]; push_cast
    rw [div_le_iff₀ (by positivity)]
    have hbd := p_ge5_last_exit_cylinder_bound hp hp5 hc h0 hlt t K (M - 1) (2 ^ M + 1) 1 1 htK
      (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) one_pos (by linarith)
    simpa [Real.one_rpow, mul_one, mul_comm] using hbd
  have hocc : (∑ x ∈ dyadicOddShell M,
        (((Finset.Icc 1 K).filter (fun s => (p : ℝ) ^ s ≤ (2 : ℝ) ^ syrValSumP p c x s)).card : ℝ)) /
        ((dyadicOddShell M).card : ℝ) ≤ rhoStarDown p / (1 - rhoStarDown p) := by
    have hswap : ∑ x ∈ dyadicOddShell M,
          (((Finset.Icc 1 K).filter (fun s => (p : ℝ) ^ s ≤ (2 : ℝ) ^ syrValSumP p c x s)).card : ℝ) =
        ∑ s ∈ Finset.Icc 1 K,
          (((dyadicOddShell M).filter (fun x => (p : ℝ) ^ s ≤ (2 : ℝ) ^ syrValSumP p c x s)).card : ℝ) := by
      have hi : ∀ x : ℕ, (((Finset.Icc 1 K).filter
          (fun s => (p : ℝ) ^ s ≤ (2 : ℝ) ^ syrValSumP p c x s)).card : ℝ) =
          ∑ s ∈ Finset.Icc 1 K, if (p : ℝ) ^ s ≤ (2 : ℝ) ^ syrValSumP p c x s then (1 : ℝ) else 0 :=
        fun x => by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl fun x _ => hi x, Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hswap, Finset.sum_div]
    calc ∑ s ∈ Finset.Icc 1 K,
            (((dyadicOddShell M).filter (fun x => (p : ℝ) ^ s ≤ (2 : ℝ) ^ syrValSumP p c x s)).card : ℝ) /
              ((dyadicOddShell M).card : ℝ)
        ≤ ∑ s ∈ Finset.Icc 1 K, rhoStarDown p ^ s := Finset.sum_le_sum fun s hs => by
            obtain ⟨_, hsK⟩ := Finset.mem_Icc.mp hs
            have hsub : (dyadicOddShell M).filter (fun x => (p : ℝ) ^ s ≤ (2 : ℝ) ^ syrValSumP p c x s) ⊆
                (dyadicOddShell M).filter (fun x => ∃ u, s ≤ u ∧ u ≤ K ∧
                  (p : ℝ) ^ u ≤ (2 : ℝ) ^ syrValSumP p c x u) := fun x hx => by
              obtain ⟨hxS, hle⟩ := Finset.mem_filter.mp hx
              exact Finset.mem_filter.mpr ⟨hxS, s, le_rfl, hsK, hle⟩
            exact le_trans (div_le_div_of_nonneg_right
              (by exact_mod_cast Finset.card_le_card hsub) hS_pos.le) (htail s hsK)
      _ ≤ rhoStarDown p / (1 - rhoStarDown p) := sum_Icc_pow_le hrho.2.2.1.le hrho.2.2.2 K
  have htr : ∀ x ∈ dyadicOddShell M, ∀ s : ℕ,
      ((syrOddStepP p c)^[s] x : ℝ) ≤ (x : ℝ) →
      (p : ℝ) ^ s ≤ (2 : ℝ) ^ syrValSumP p c x s := fun x hx s hdn => by
    have := oddShell_downward_carry_transfer (A := 1) hp hc hx (by linarith)
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ syrValSumP p c x s)).mp this |>
      fun h => by linarith
  refine ⟨htail, hocc, fun t htK => ?_, ?_⟩
  · have hsub : (dyadicOddShell M).filter
          (fun x : ℕ => ∃ s, t ≤ s ∧ s ≤ K ∧ ((syrOddStepP p c)^[s] x : ℝ) ≤ (x : ℝ)) ⊆
        (dyadicOddShell M).filter
          (fun x => ∃ s, t ≤ s ∧ s ≤ K ∧ (p : ℝ) ^ s ≤ (2 : ℝ) ^ syrValSumP p c x s) := fun x hx => by
      obtain ⟨hxS, s, h1, h2, hdn⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxS, s, h1, h2, htr x hxS s hdn⟩
    exact le_trans (div_le_div_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card hsub) hS_pos.le) (htail t htK)
  · have hle : ∑ x ∈ dyadicOddShell M,
          (((Finset.Icc 1 K).filter (fun s => ((syrOddStepP p c)^[s] x : ℝ) ≤ (x : ℝ))).card : ℝ) ≤
        ∑ x ∈ dyadicOddShell M,
          (((Finset.Icc 1 K).filter (fun s => (p : ℝ) ^ s ≤ (2 : ℝ) ^ syrValSumP p c x s)).card : ℝ) :=
      Finset.sum_le_sum fun x hx => Nat.cast_le.mpr (Finset.card_le_card fun s hs =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, by
          exact_mod_cast htr x hx s (Finset.mem_filter.mp hs).2⟩)
    exact le_trans (div_le_div_of_nonneg_right hle hS_pos.le) hocc

/-! ## 4. Exact `3x - 1` Oscillation Foil Separation & Non-Vacuity Witnesses -/

/-- Exact `3x - 1` oscillation foil separation: `x = 5` alternates `5 ↔ 7`, remaining inside
`[1, 7 / 5] ⊂ (1 / 4, 2)` for all `t : ℕ` (`τ_{1/4, 2}(5) = ∞`) and giving `N_K^+(5) = K`,
which strictly exceeds `rhoStarUp3 / (1 - rhoStarUp3)` for all sufficiently large `K`. -/
theorem neg_31_oscillation_foil_separation :
    (∀ t : ℕ, (syrNegStep31^[t] 5) = if t % 2 = 0 then 5 else 7) ∧
    (∀ t : ℕ, (1 : ℝ) / 4 < ((syrNegStep31^[t] 5 : ℕ) : ℝ) / 5 ∧
      ((syrNegStep31^[t] 5 : ℕ) : ℝ) / 5 < 2 ∧
      (1 : ℝ) ≤ ((syrNegStep31^[t] 5 : ℕ) : ℝ) / 5) ∧
    (∀ K : ℕ, ((Finset.Icc 1 K).filter
      (fun t => (1 : ℝ) ≤ ((syrNegStep31^[t] 5 : ℕ) : ℝ) / 5)).card = K) ∧
    (∃ K : ℕ, rhoStarUp3 / (1 - rhoStarUp3) <
      (((Finset.Icc 1 K).filter
        (fun t => (1 : ℝ) ≤ ((syrNegStep31^[t] 5 : ℕ) : ℝ) / 5)).card : ℝ)) := by
  have h57 := pt317_cycle_and_threshold_witnesses.2.2.1
  have h75 := pt317_cycle_and_threshold_witnesses.2.2.2.1
  have hiter : ∀ t : ℕ, (syrNegStep31^[t] 5) = if t % 2 = 0 then 5 else 7 := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
        rw [Function.iterate_succ_apply', ih]
        by_cases hev : t % 2 = 0
        · simp [hev, show (t + 1) % 2 ≠ 0 by omega, h57]
        · simp [hev, show (t + 1) % 2 = 0 by omega, h75]
  have htrap : ∀ t : ℕ, (1 : ℝ) / 4 < ((syrNegStep31^[t] 5 : ℕ) : ℝ) / 5 ∧
      ((syrNegStep31^[t] 5 : ℕ) : ℝ) / 5 < 2 ∧
      (1 : ℝ) ≤ ((syrNegStep31^[t] 5 : ℕ) : ℝ) / 5 := fun t => by
    rw [hiter t]; split_ifs <;> norm_num
  have hocc : ∀ K : ℕ, ((Finset.Icc 1 K).filter
      (fun t => (1 : ℝ) ≤ ((syrNegStep31^[t] 5 : ℕ) : ℝ) / 5)).card = K := fun K => by
    rw [Finset.filter_eq_self.mpr fun t _ => (htrap t).2.2, Nat.card_Icc]; omega
  obtain ⟨K, hK⟩ := exists_nat_gt (rhoStarUp3 / (1 - rhoStarUp3))
  exact ⟨hiter, htrap, hocc, K, by rw [hocc K]; exact hK⟩

/-! ## 5. Principal `PT #318` Core Theorem Bundle -/

/-- Principal `PT #318` bundle: exact upward/downward discrete overshoot identities (infinite
and finite depth), exact rational drift bracket `2 / 5 < 2 - log_2 3 < 5 / 12`, optimal Chernoff
contraction factors `rhoStarUp3 < 1` and `rhoStarDown p < 1`, exact two-barrier gambler's ruin
and Wald expected exit-time bounds (including strict `(p / 2)^(-θ_-(p))` sharpening over
`PT #317`), uniform-in-`K` uniform-in-`M` geometric last-exit tails and occupation bounds on
`dyadicOddShell M` (pure ratio and actual orbit), and exact `3x - 1` oscillation foil
separation. -/
theorem odd_c_two_barrier_ruin_wald_and_occupation_core :
    ((2 : ℝ) / 5 < negMu3 ∧ negMu3 < 5 / 12 ∧
      0 < rhoStarUp3 ∧ rhoStarUp3 ≤ phiUp 3 (1 / 2) ∧ rhoStarUp3 < 1 ∧
      (947 : ℝ) / 1000 < phiUp 3 (1 / 2) ∧ phiUp 3 (1 / 2) < 948 / 1000) ∧
    (∀ p : ℕ, 5 ≤ p →
      0 < muP p ∧ 0 < rhoStarDown p ∧ rhoStarDown p < 1 ∧
      1 / (2 - (2 : ℝ) ^ thetaMinusP p) = ((p : ℝ) / 2) ^ thetaMinusP p) ∧
    (∀ D : ℕ, 1 ≤ D →
      (∑ w ∈ Finset.range D, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * ((1 : ℝ) / (2 : ℝ) ^ w)) /
        (∑ w ∈ Finset.range D, (1 : ℝ) / (2 : ℝ) ^ (w + 1)) =
        (2 / 3 : ℝ) * (1 + 1 / (2 : ℝ) ^ D)) ∧
    (∀ A B : ℝ, 0 < A → A < 1 → 1 < B → ∀ K : ℕ,
      let st := twoBarrierIter 3 1 A B K 1
      let a := -Real.logb 2 A
      let b := Real.logb 2 B
      (6 - 4 * A - (6 * B - 4 * A) * st.q) / (9 * B - 4 * A) ≤ st.pB ∧
      st.pB ≤ (3 - A) / (3 * B - A) ∧
      st.q ≤ A ^ (-(1 / 2 : ℝ)) * phiUp 3 (1 / 2) ^ K ∧
      (st.pA * (a + 1) - st.pB * (b + Real.logb 2 (3 / 2)) - b * st.q) / negMu3 ≤ st.eTau ∧
      st.eTau ≤ (a + 2) / negMu3) ∧
    (∀ p : ℕ, 5 ≤ p → ∀ A B : ℝ, 0 < A → A < 1 → 1 < B → ∀ K : ℕ,
      let θ := thetaMinusP p
      let st := twoBarrierIter p θ A B K 1
      let b := Real.logb 2 B
      (A ^ θ * (B ^ θ - 1) - (B ^ θ - A ^ θ) * st.q) / ((p : ℝ) ^ θ * B ^ θ - A ^ θ) ≤ st.pA ∧
      st.pA ≤ (A ^ θ * (B ^ θ - ((p : ℝ) / 2) ^ (-θ))) /
        (((p : ℝ) / 2) ^ θ * B ^ θ - ((p : ℝ) / 2) ^ (-θ) * A ^ θ) ∧
      ((p : ℝ) / 2) ^ (-θ) * A ^ θ < A ^ θ ∧
      st.eTau ≤ (b + Real.logb 2 ((p : ℝ) / 2)) / muP p) ∧
    (∀ c M K : ℕ, c % 2 = 1 → 1 ≤ M → (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) →
      (∀ t : ℕ, t ≤ K →
        (((dyadicOddShell M).filter
          (fun x => ∃ s, t ≤ s ∧ s ≤ K ∧
            (2 : ℝ) ^ syrValSumP 3 c x s ≤ (3 : ℝ) ^ s)).card : ℝ) /
          ((dyadicOddShell M).card : ℝ) ≤ rhoStarUp3 ^ t) ∧
      ((∑ x ∈ dyadicOddShell M,
          (((Finset.Icc 1 K).filter (fun s => (2 : ℝ) ^ syrValSumP 3 c x s ≤ (3 : ℝ) ^ s)).card : ℝ)) /
          ((dyadicOddShell M).card : ℝ) ≤ rhoStarUp3 / (1 - rhoStarUp3))) ∧
    (∀ p c M K : ℕ, p % 2 = 1 → 5 ≤ p → c % 2 = 1 → 1 ≤ M → (p : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) →
      (∀ t : ℕ, t ≤ K →
        (((dyadicOddShell M).filter
          (fun x : ℕ => ∃ s, t ≤ s ∧ s ≤ K ∧
            ((syrOddStepP p c)^[s] x : ℝ) ≤ (x : ℝ))).card : ℝ) /
          ((dyadicOddShell M).card : ℝ) ≤ rhoStarDown p ^ t) ∧
      ((∑ x ∈ dyadicOddShell M,
          (((Finset.Icc 1 K).filter (fun s => ((syrOddStepP p c)^[s] x : ℝ) ≤ (x : ℝ))).card : ℝ)) /
          ((dyadicOddShell M).card : ℝ) ≤ rhoStarDown p / (1 - rhoStarDown p))) ∧
    ((∀ t : ℕ, (1 : ℝ) / 4 < ((syrNegStep31^[t] 5 : ℕ) : ℝ) / 5 ∧
        ((syrNegStep31^[t] 5 : ℕ) : ℝ) / 5 < 2) ∧
      (∃ K : ℕ, rhoStarUp3 / (1 - rhoStarUp3) <
        (((Finset.Icc 1 K).filter
          (fun t => (1 : ℝ) ≤ ((syrNegStep31^[t] 5 : ℕ) : ℝ) / 5)).card : ℝ))) := by
  refine ⟨⟨p3_neg_mu_rational_bracket.1, p3_neg_mu_rational_bracket.2,
      phiUp_three_rhoStar_bounds.2.2.1, phiUp_three_rhoStar_bounds.2.2.2.1,
      phiUp_three_rhoStar_bounds.2.2.2.2, phiUp_three_half_exact_and_bracket.2.1,
      phiUp_three_half_exact_and_bracket.2.2⟩,
    fun p hp5 => ⟨muP_pos hp5, (phiDown_lt_one_and_rhoStar_bounds hp5).2.2.1,
      (phiDown_lt_one_and_rhoStar_bounds hp5).2.2.2,
      (p_ge5_lundberg_overshoot_exact hp5 0).1⟩,
    fun D hD => (p3_finite_depth_overshoot_exact hD).2.2.1,
    fun A B hA hA1 h1B K =>
      let h := two_barrier_p3_exit_and_wald hA hA1 h1B K
      ⟨h.1, h.2.1, h.2.2.1 (1 / 2) (by norm_num) (by norm_num), h.2.2.2.1, h.2.2.2.2.2⟩,
    fun p hp5 A B hA hA1 h1B K =>
      let h := two_barrier_p_ge5_exit_and_wald hp5 hA hA1 h1B K
      ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2⟩,
    fun c M K hc hM hcond =>
      let h := oddShell_p3_last_exit_and_occupation hc hM hcond
      ⟨h.1, h.2.1⟩,
    fun p c M K hp hp5 hc hM hcond =>
      let h := oddShell_p_ge5_last_exit_and_occupation hp hp5 hc hM hcond
      ⟨h.2.2.1, h.2.2.2⟩,
    ⟨fun t => ⟨(neg_31_oscillation_foil_separation.2.1 t).1,
        (neg_31_oscillation_foil_separation.2.1 t).2.1⟩,
      neg_31_oscillation_foil_separation.2.2.2⟩⟩

end PostTaoBridge.OddCTwoBarrierRuinWaldAndOccupationCore

/- APAF Bioinformatics | OddCTwoBarrierRuinWaldAndOccupationCore.lean | Approved | 2026-12-28 -/
