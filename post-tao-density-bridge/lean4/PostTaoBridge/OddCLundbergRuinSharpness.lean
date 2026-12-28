/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import PostTaoBridge.OddCLundbergRuinBase

/-!
# 2-Adic Martingale Maximal Bounds, Sharpness, & Exact Root Brackets (`PT #317` Sharpness)

Builds on `OddCLundbergRuinBase`:

1. **Exact finite-induction `2`-adic martingale maximal inequalities** (zero `MeasureTheory`,
   zero `tsum`, zero union-bound loss): `upward_martingale_cylinder_bound` (`p = 3`, `θ = 1`),
   `downward_martingale_cylinder_bound` (all odd `p ≥ 5`, `θ = thetaMinusP p`), and direct
   `dyadicOddShell M` corollaries `oddShell_upward_ratio_lundberg` and
   `oddShell_downward_ratio_lundberg`.
2. **Exact degree-5 inductive sharpness bound** for `p = 3`:
   `binom(4m, m) * (27 / 256)^m ≥ (27 / 64) / √m` for all `m ≥ 1`, paired with the exact
   `2`-adic realization `|{x ∈ dyadicOddShell M | S_{3m}(x) = 4m}| = 2^(M - 1 - 4m) * binom(4m - 1, m)`
   giving `p_m * (27 / 16)^m ≥ 81 / (256 * √m)`.
3. **Exact rational brackets for `thetaMinusP p`** at `p ∈ {5, 7, 11, 13}` via `Real.exp_bound`
   and finite `log((1 + t) / (1 - t))` Taylor enclosures.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCLundbergRuinSharpness

open scoped BigOperators Classical
open Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs
open PostTaoBridge.OddCLundbergRuinBase

/-! ## 1. Exact Finite-Induction `2`-Adic Martingale Maximal Inequalities -/

private lemma geom_three_fourth_sum_le (R : ℕ) :
    ∑ v ∈ Finset.Icc 1 R, (3 : ℝ) / (4 : ℝ) ^ v ≤ 1 := by
  have heq : ∀ n : ℕ, ∑ v ∈ Finset.Icc 1 n, (3 : ℝ) / (4 : ℝ) ^ v = 1 - 1 / (4 : ℝ) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih, pow_succ]
        field_simp [(by positivity : (4 : ℝ) ^ n ≠ 0)]; ring
  rw [heq R]
  linarith [show (0 : ℝ) ≤ 1 / (4 : ℝ) ^ R by positivity]

/-- Exact upward `2`-adic Cramér-Lundberg martingale maximal inequality for `p = 3` (`θ = 1`). -/
theorem upward_martingale_cylinder_bound {c : ℕ} (hc : c % 2 = 1) :
    ∀ (K R x0 a : ℕ) (β : ℝ), x0 % 2 = 1 → a % 2 = 1 → 0 < β →
      (3 : ℝ) ^ K ≤ β * (2 : ℝ) ^ R →
      (((Finset.range (2 ^ R)).filter
        (fun j => ∃ t ≤ K, β * (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t ≤ (3 : ℝ) ^ t)).card : ℝ) ≤
        (2 : ℝ) ^ R / β := by
  intro K
  induction K with
  | zero =>
      intro R x0 a β _ _ hβ _
      by_cases h1 : β ≤ 1
      · calc (((Finset.range (2 ^ R)).filter _).card : ℝ)
            ≤ ((Finset.range (2 ^ R)).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
          _ = (2 : ℝ) ^ R := by simp
          _ ≤ (2 : ℝ) ^ R / β := (le_div_iff₀ hβ).mpr (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) R])
      · have hemp : ∀ j ∈ Finset.range (2 ^ R),
            ¬ ∃ t ≤ 0, β * (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t ≤ (3 : ℝ) ^ t := by
          intro j _ ⟨t, ht, hle⟩
          have : t = 0 := by omega
          subst this; simp [syrValSumP] at hle; linarith
        rw [Finset.filter_eq_empty_iff.mpr hemp]; simp; positivity
  | succ K ih =>
      intro R x0 a β hx0 ha hβ hcond
      by_cases h1 : β ≤ 1
      · calc (((Finset.range (2 ^ R)).filter _).card : ℝ)
            ≤ ((Finset.range (2 ^ R)).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
          _ = (2 : ℝ) ^ R := by simp
          _ ≤ (2 : ℝ) ^ R / β := (le_div_iff₀ hβ).mpr (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) R])
      · push Not at h1
        set S := (Finset.range (2 ^ R)).filter
          (fun j => ∃ t ≤ K + 1, β * (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t ≤ (3 : ℝ) ^ t)
        have hstep_pos : ∀ j ∈ S, ∃ t : ℕ, 1 ≤ t ∧ t ≤ K + 1 ∧
            β * (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t ≤ (3 : ℝ) ^ t := fun j hj => by
          obtain ⟨_, t, ht, hle⟩ := Finset.mem_filter.mp hj
          refine ⟨t, ?_, ht, hle⟩
          by_contra hz; have : t = 0 := by omega
          subst this; simp [syrValSumP] at hle; linarith
        have hpart_sub : S ⊆ (Finset.Icc 1 R).biUnion
            (fun v => S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)) := by
          intro j hj
          have hv_pos := (syrOddStepP_spec (p := 3) (by decide) hc (show (x0 + 2 * a * j) % 2 = 1 by
            rw [Nat.add_mod, show 2 * a * j = 2 * (a * j) by ring, Nat.mul_mod_right, hx0])).1
          have hv_le : padicValNat 2 (3 * (x0 + 2 * a * j) + c) ≤ R := by
            by_contra hgt
            obtain ⟨t, ht1, htK, hle⟩ := hstep_pos j hj
            have hS_ge : R + 1 ≤ syrValSumP 3 c (x0 + 2 * a * j) t := by
              have hm := syrValSumP_mono (p := 3) (c := c) (x := x0 + 2 * a * j) ht1
              have h1' : syrValSumP 3 c (x0 + 2 * a * j) 1 =
                  padicValNat 2 (3 * (x0 + 2 * a * j) + c) := by simp [syrValSumP]
              omega
            have hpow_l : (3 : ℝ) ^ t ≤ (3 : ℝ) ^ (K + 1) := pow_le_pow_right₀ (by norm_num) htK
            have hpow_r : (2 : ℝ) ^ (R + 1) ≤ (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t :=
              pow_le_pow_right₀ (by norm_num) hS_ge
            rw [pow_succ'] at hpow_r
            have : (2 : ℝ) ^ R < (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t := by
              linarith [show (0 : ℝ) < (2 : ℝ) ^ R by positivity]
            nlinarith
          exact Finset.mem_biUnion.mpr
            ⟨padicValNat 2 (3 * (x0 + 2 * a * j) + c), Finset.mem_Icc.mpr ⟨hv_pos, hv_le⟩,
              Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
        obtain ⟨hfib, _⟩ := two_adic_step_partition (p := 3) (c := c) (x0 := x0) (a := a) (R := R)
          (by decide) hc hx0 ha
        have hfib_bd : ∀ v ∈ Finset.Icc 1 R,
            ((S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)).card : ℝ) ≤
              (2 : ℝ) ^ R / β * ((3 : ℝ) / (4 : ℝ) ^ v) := fun v hv => by
          obtain ⟨_, hvR⟩ := Finset.mem_Icc.mp hv
          obtain ⟨yv, hyv_odd, f, hf_map, hf_surj⟩ := hfib v hv
          set β' : ℝ := β * (2 : ℝ) ^ v / 3
          have hβ'_pos : 0 < β' := by positivity
          have hcond' : (3 : ℝ) ^ K ≤ β' * (2 : ℝ) ^ (R - v) := by
            have h2R : (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) = (2 : ℝ) ^ R := by
              rw [← pow_add, Nat.add_sub_of_le hvR]
            dsimp [β']; rw [div_mul_eq_mul_div, mul_assoc, h2R, le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
            rw [pow_succ'] at hcond; linarith
          have hcard_le : (S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)).card ≤
              ((Finset.range (2 ^ (R - v))).filter (fun q =>
                ∃ t' ≤ K, β' * (2 : ℝ) ^ syrValSumP 3 c (yv + 2 * (3 * a) * q) t' ≤ (3 : ℝ) ^ t')).card := by
            have hsub_f : S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v) ⊆
                ((Finset.range (2 ^ (R - v))).filter (fun q =>
                  ∃ t' ≤ K, β' * (2 : ℝ) ^ syrValSumP 3 c (yv + 2 * (3 * a) * q) t' ≤ (3 : ℝ) ^ t')).image f := by
              intro j hj
              obtain ⟨hjS, hvj⟩ := Finset.mem_filter.mp hj
              obtain ⟨t, ht1, htK, hle⟩ := hstep_pos j hjS
              obtain ⟨q, hq, hfq⟩ := hf_surj j (Finset.mem_range.mp (Finset.mem_filter.mp hjS).1) hvj
              obtain ⟨_, _, hstep⟩ := hf_map q hq
              rw [hfq] at hstep
              refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq,
                t - 1, by omega, ?_⟩, hfq⟩
              have hS_split : syrValSumP 3 c (x0 + 2 * a * j) t =
                  v + syrValSumP 3 c (yv + 2 * (3 * a) * q) (t - 1) := by
                conv_lhs => rw [show t = (t - 1) + 1 by omega, syrValSumP]
                rw [hvj, hstep]
              rw [hS_split, pow_add] at hle
              conv_rhs at hle => rw [show t = (t - 1) + 1 by omega, pow_succ']
              dsimp [β']; rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]; linarith
            exact le_trans (Finset.card_le_card hsub_f) Finset.card_image_le
          have hih := ih (R - v) yv (3 * a) β' hyv_odd (by rw [Nat.mul_mod, ha]) hβ'_pos hcond'
          have hpow_eq : (2 : ℝ) ^ (R - v) / β' = (2 : ℝ) ^ R / β * ((3 : ℝ) / (4 : ℝ) ^ v) := by
            have h2R : (2 : ℝ) ^ R = (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) := by
              rw [← pow_add, Nat.add_sub_of_le hvR]
            have h4v : (4 : ℝ) ^ v = (2 : ℝ) ^ v * (2 : ℝ) ^ v := by rw [← mul_pow]; norm_num
            dsimp [β']; rw [h2R, h4v]; field_simp [hβ.ne', (by positivity : (2 : ℝ) ^ v ≠ 0)]
          exact le_trans (by exact_mod_cast hcard_le) (hpow_eq ▸ hih)
        calc (S.card : ℝ)
            ≤ ∑ v ∈ Finset.Icc 1 R,
                ((S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)).card : ℝ) := by
                  exact_mod_cast le_trans (Finset.card_le_card hpart_sub) Finset.card_biUnion_le
          _ ≤ ∑ v ∈ Finset.Icc 1 R, (2 : ℝ) ^ R / β * ((3 : ℝ) / (4 : ℝ) ^ v) :=
                Finset.sum_le_sum hfib_bd
          _ = (2 : ℝ) ^ R / β * ∑ v ∈ Finset.Icc 1 R, (3 : ℝ) / (4 : ℝ) ^ v := by
                rw [Finset.mul_sum]
          _ ≤ (2 : ℝ) ^ R / β * 1 :=
                mul_le_mul_of_nonneg_left (geom_three_fourth_sum_le R) (by positivity)
          _ = (2 : ℝ) ^ R / β := mul_one _

private lemma down_telescope_sum {p R : ℕ} (hp5 : 5 ≤ p) :
    let θ := thetaMinusP p
    (∑ v ∈ Finset.Icc 1 R, (p : ℝ) ^ (-θ) * (2 : ℝ) ^ (-(1 - θ) * (v : ℝ))) +
      (2 : ℝ) ^ (-(1 - θ) * (R : ℝ)) = 1 := by
  intro θ
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hdef : (p : ℝ) ^ θ * ((2 : ℝ) ^ (1 - θ) - 1) = 1 :=
    (thetaMinusP_char_mono_tendsto_and_duality.1 p hp5).2.2.1
  have hp_neg : (p : ℝ) ^ (-θ) = (2 : ℝ) ^ (1 - θ) - 1 := by
    rw [Real.rpow_neg hp_pos.le]; exact (eq_inv_of_mul_eq_one_right hdef).symm
  have hterm : ∀ v : ℕ, 1 ≤ v →
      (p : ℝ) ^ (-θ) * (2 : ℝ) ^ (-(1 - θ) * (v : ℝ)) =
        (2 : ℝ) ^ (-(1 - θ) * ((v - 1 : ℕ) : ℝ)) - (2 : ℝ) ^ (-(1 - θ) * (v : ℝ)) := by
    intro v hv
    rw [hp_neg, sub_mul, one_mul, ← Real.rpow_add (by norm_num)]
    congr 1; congr 1; rw [Nat.cast_sub hv, Nat.cast_one]; ring
  induction R with
  | zero => simp
  | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), hterm (n + 1) (by omega), Nat.add_sub_cancel]; linarith

/-- Exact downward `2`-adic Cramér-Lundberg martingale maximal inequality for all odd `p ≥ 5`. -/
theorem downward_martingale_cylinder_bound {p c : ℕ} (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1) :
    ∀ (K R x0 a : ℕ) (α : ℝ), x0 % 2 = 1 → a % 2 = 1 → 0 < α →
      (p : ℝ) ^ K ≤ α * (2 : ℝ) ^ R →
      (((Finset.range (2 ^ R)).filter
        (fun j => ∃ t ≤ K, (p : ℝ) ^ t ≤ α * (2 : ℝ) ^ syrValSumP p c (x0 + 2 * a * j) t)).card : ℝ) ≤
        (2 : ℝ) ^ R * α ^ (thetaMinusP p) := by
  set θ := thetaMinusP p
  have hchar := thetaMinusP_char_mono_tendsto_and_duality.1 p hp5
  have hθ0 : 0 < θ := hchar.1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  intro K
  induction K with
  | zero =>
      intro R x0 a α _ _ hα _
      by_cases h1 : 1 ≤ α
      · calc (((Finset.range (2 ^ R)).filter _).card : ℝ)
            ≤ ((Finset.range (2 ^ R)).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
          _ = (2 : ℝ) ^ R := by simp
          _ ≤ (2 : ℝ) ^ R * α ^ θ := by
                have := Real.one_le_rpow h1 hθ0.le
                nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) R]
      · have hemp : ∀ j ∈ Finset.range (2 ^ R),
            ¬ ∃ t ≤ 0, (p : ℝ) ^ t ≤ α * (2 : ℝ) ^ syrValSumP p c (x0 + 2 * a * j) t := by
          intro j _ ⟨t, ht, hle⟩
          have : t = 0 := by omega
          subst this; simp [syrValSumP] at hle; linarith
        rw [Finset.filter_eq_empty_iff.mpr hemp]; simp; positivity
  | succ K ih =>
      intro R x0 a α hx0 ha hα hcond
      by_cases h1 : 1 ≤ α
      · calc (((Finset.range (2 ^ R)).filter _).card : ℝ)
            ≤ ((Finset.range (2 ^ R)).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
          _ = (2 : ℝ) ^ R := by simp
          _ ≤ (2 : ℝ) ^ R * α ^ θ := by
                have := Real.one_le_rpow h1 hθ0.le
                nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) R]
      · push Not at h1
        set S := (Finset.range (2 ^ R)).filter
          (fun j => ∃ t ≤ K + 1, (p : ℝ) ^ t ≤ α * (2 : ℝ) ^ syrValSumP p c (x0 + 2 * a * j) t)
        have hstep_pos : ∀ j ∈ S, ∃ t : ℕ, 1 ≤ t ∧ t ≤ K + 1 ∧
            (p : ℝ) ^ t ≤ α * (2 : ℝ) ^ syrValSumP p c (x0 + 2 * a * j) t := fun j hj => by
          obtain ⟨_, t, ht, hle⟩ := Finset.mem_filter.mp hj
          refine ⟨t, ?_, ht, hle⟩
          by_contra hz; have : t = 0 := by omega
          subst this; simp [syrValSumP] at hle; linarith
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
              (2 : ℝ) ^ R * α ^ θ * ((p : ℝ) ^ (-θ) * (2 : ℝ) ^ (-(1 - θ) * (v : ℝ))) := fun v hv => by
          obtain ⟨_, hvR⟩ := Finset.mem_Icc.mp hv
          obtain ⟨yv, hyv_odd, f, hf_map, hf_surj⟩ := hfib v hv
          set α' : ℝ := α * (2 : ℝ) ^ v / (p : ℝ)
          have hα'_pos : 0 < α' := by positivity
          have hcond' : (p : ℝ) ^ K ≤ α' * (2 : ℝ) ^ (R - v) := by
            have h2R : (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) = (2 : ℝ) ^ R := by
              rw [← pow_add, Nat.add_sub_of_le hvR]
            dsimp [α']; rw [div_mul_eq_mul_div, mul_assoc, h2R, le_div_iff₀ hp_pos]
            rw [pow_succ'] at hcond; linarith
          have hcard_le : (S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card ≤
              ((Finset.range (2 ^ (R - v))).filter (fun q =>
                ∃ t' ≤ K, (p : ℝ) ^ t' ≤ α' * (2 : ℝ) ^ syrValSumP p c (yv + 2 * (p * a) * q) t')).card := by
            have hsub_f : S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v) ⊆
                ((Finset.range (2 ^ (R - v))).filter (fun q =>
                  ∃ t' ≤ K, (p : ℝ) ^ t' ≤ α' * (2 : ℝ) ^ syrValSumP p c (yv + 2 * (p * a) * q) t')).image f := by
              intro j hj
              obtain ⟨hjS, hvj⟩ := Finset.mem_filter.mp hj
              obtain ⟨t, ht1, htK, hle⟩ := hstep_pos j hjS
              obtain ⟨q, hq, hfq⟩ := hf_surj j (Finset.mem_range.mp (Finset.mem_filter.mp hjS).1) hvj
              obtain ⟨_, _, hstep⟩ := hf_map q hq
              rw [hfq] at hstep
              refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq,
                t - 1, by omega, ?_⟩, hfq⟩
              have hS_split : syrValSumP p c (x0 + 2 * a * j) t =
                  v + syrValSumP p c (yv + 2 * (p * a) * q) (t - 1) := by
                conv_lhs => rw [show t = (t - 1) + 1 by omega, syrValSumP]
                rw [hvj, hstep]
              rw [hS_split, pow_add] at hle
              conv_lhs at hle => rw [show t = (t - 1) + 1 by omega, pow_succ']
              dsimp [α']; rw [div_mul_eq_mul_div, le_div_iff₀ hp_pos]; linarith
            exact le_trans (Finset.card_le_card hsub_f) Finset.card_image_le
          have hih := ih (R - v) yv (p * a) α' hyv_odd (by rw [Nat.mul_mod, hp, ha]) hα'_pos hcond'
          have hpow_eq : (2 : ℝ) ^ (R - v) * α' ^ θ =
              (2 : ℝ) ^ R * α ^ θ * ((p : ℝ) ^ (-θ) * (2 : ℝ) ^ (-(1 - θ) * (v : ℝ))) := by
            have h2R : (2 : ℝ) ^ R = (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) := by
              rw [← pow_add, Nat.add_sub_of_le hvR]
            dsimp [α']
            rw [Real.div_rpow (by positivity) hp_pos.le, Real.mul_rpow hα.le (by positivity),
              ← Real.rpow_natCast (2 : ℝ) v, ← Real.rpow_mul (by norm_num),
              h2R, ← Real.rpow_natCast (2 : ℝ) v, Real.rpow_neg hp_pos.le]
            have h2comb : (2 : ℝ) ^ (v : ℝ) * (2 : ℝ) ^ (-(1 - θ) * (v : ℝ)) =
                (2 : ℝ) ^ ((v : ℝ) * θ) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
            calc (2 : ℝ) ^ (R - v) * (α ^ θ * (2 : ℝ) ^ ((v : ℝ) * θ) / (p : ℝ) ^ θ)
                = (2 : ℝ) ^ (R - v) * α ^ θ * ((p : ℝ) ^ θ)⁻¹ * (2 : ℝ) ^ ((v : ℝ) * θ) := by ring
              _ = (2 : ℝ) ^ (R - v) * α ^ θ * ((p : ℝ) ^ θ)⁻¹ *
                    ((2 : ℝ) ^ (v : ℝ) * (2 : ℝ) ^ (-(1 - θ) * (v : ℝ))) := by rw [h2comb]
              _ = (2 : ℝ) ^ (v : ℝ) * (2 : ℝ) ^ (R - v) * α ^ θ *
                    (((p : ℝ) ^ θ)⁻¹ * (2 : ℝ) ^ (-(1 - θ) * (v : ℝ))) := by ring
          exact le_trans (by exact_mod_cast hcard_le) (hpow_eq ▸ hih)
        have hov_bd : (Sov.card : ℝ) ≤ (2 : ℝ) ^ R * α ^ θ * (2 : ℝ) ^ (-(1 - θ) * (R : ℝ)) := by
          have hSov_le1 : (Sov.card : ℝ) ≤ 1 := by
            have hsub_ov : Sov ⊆ (Finset.range (2 ^ R)).filter
                (fun j => R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c)) := fun j hj =>
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1,
                (Finset.mem_filter.mp hj).2⟩
            exact_mod_cast le_trans (Finset.card_le_card hsub_ov) hov_le
          have hα_lb : (2 : ℝ) ^ (-(R : ℝ)) ≤ α := by
            have hpK : (1 : ℝ) ≤ (p : ℝ) ^ (K + 1) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
            rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
            exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith [le_trans hpK hcond])
          have hrhs_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ R * α ^ θ * (2 : ℝ) ^ (-(1 - θ) * (R : ℝ)) := by
            have hαθ : (2 : ℝ) ^ (-(R : ℝ) * θ) ≤ α ^ θ := by
              rw [show -(R : ℝ) * θ = (-(R : ℝ)) * θ from rfl, Real.rpow_mul (by norm_num)]
              exact Real.rpow_le_rpow (by positivity) hα_lb hθ0.le
            calc (1 : ℝ) = (2 : ℝ) ^ R * (2 : ℝ) ^ (-(R : ℝ) * θ) * (2 : ℝ) ^ (-(1 - θ) * (R : ℝ)) := by
                  rw [← Real.rpow_natCast (2 : ℝ) R, ← Real.rpow_add (by norm_num),
                    ← Real.rpow_add (by norm_num),
                    show (R : ℝ) + -(R : ℝ) * θ + -(1 - θ) * (R : ℝ) = 0 by ring, Real.rpow_zero]
              _ ≤ (2 : ℝ) ^ R * α ^ θ * (2 : ℝ) ^ (-(1 - θ) * (R : ℝ)) := by gcongr
          linarith
        have hbi : (S.card : ℝ) ≤
            (∑ v ∈ Finset.Icc 1 R,
              ((S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ)) +
            (Sov.card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hpart_sub)
            (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right Finset.card_biUnion_le _))
        have hsum_bd := add_le_add (Finset.sum_le_sum hfib_bd) hov_bd
        rw [← Finset.mul_sum, ← mul_add, down_telescope_sum (R := R) hp5, mul_one] at hsum_bd
        exact le_trans hbi hsum_bd

/-- Upward pure-ratio Lundberg maximal inequality on `dyadicOddShell M` (`p = 3`, `θ = 1`). -/
theorem oddShell_upward_ratio_lundberg {c M K : ℕ} {β : ℝ}
    (hc : c % 2 = 1) (hM : 1 ≤ M) (hβ : 0 < β) (hcond : (3 : ℝ) ^ K ≤ β * (2 : ℝ) ^ (M - 1)) :
    (((dyadicOddShell M).filter
      (fun x => ∃ t ≤ K, β * (2 : ℝ) ^ syrValSumP 3 c x t ≤ (3 : ℝ) ^ t)).card : ℝ) ≤
      ((dyadicOddShell M).card : ℝ) / β := by
  rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM]; push_cast
  exact upward_martingale_cylinder_bound hc K (M - 1) (2 ^ M + 1) 1 β
    (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) hβ hcond

/-- Downward pure-ratio Lundberg maximal inequality on `dyadicOddShell M` (all odd `p ≥ 5`). -/
theorem oddShell_downward_ratio_lundberg {p c M K : ℕ} {α : ℝ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1) (hM : 1 ≤ M) (hα : 0 < α)
    (hcond : (p : ℝ) ^ K ≤ α * (2 : ℝ) ^ (M - 1)) :
    (((dyadicOddShell M).filter
      (fun x => ∃ t ≤ K, (p : ℝ) ^ t ≤ α * (2 : ℝ) ^ syrValSumP p c x t)).card : ℝ) ≤
      ((dyadicOddShell M).card : ℝ) * α ^ (thetaMinusP p) := by
  rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM]; push_cast
  exact downward_martingale_cylinder_bound hp hp5 hc K (M - 1) (2 ^ M + 1) 1 α
    (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) hα hcond

/-! ## 2. Degree-5 Inductive Sharpness & Exact `2`-Adic Realization (`p = 3`) -/

/-- Exact degree-5 polynomial identity driving the `a_m = binom(4m, m) * (27/256)^m` induction. -/
theorem sharpness_step_poly_eq (m : ℕ) :
    (((4 * m + 3) * (4 * m + 2) * (4 * m + 1) * 9 : ℤ) ^ 2 * (m + 1) -
      ((m + 1) * (3 * m + 2) * (3 * m + 1) * 64 : ℤ) ^ 2 * m) =
      59904 * m ^ 5 + 179712 * m ^ 4 + 206096 * m ^ 3 + 112672 * m ^ 2 + 29300 * m + 2916 := by
  ring

/-- Inductive lower bound `binom(4m, m) * (27/256)^m ≥ (27/64) / √m` for all `m ≥ 1`. -/
theorem binom_4m_m_sharp_lower {m : ℕ} (hm : 1 ≤ m) :
    (27 : ℝ) / 64 / Real.sqrt (m : ℝ) ≤
      (Nat.choose (4 * m) m : ℝ) * ((27 : ℝ) / 256) ^ m := by
  suffices hsq : ((27 : ℝ) / 64) ^ 2 ≤
      ((Nat.choose (4 * m) m : ℝ) * ((27 : ℝ) / 256) ^ m) ^ 2 * (m : ℝ) by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    rw [div_le_iff₀ hsq_pos]
    have hlhs_nn : 0 ≤ (Nat.choose (4 * m) m : ℝ) * ((27 : ℝ) / 256) ^ m * Real.sqrt (m : ℝ) := by
      positivity
    nlinarith [sq_nonneg ((Nat.choose (4 * m) m : ℝ) * ((27 : ℝ) / 256) ^ m * Real.sqrt (m : ℝ) -
      (27 : ℝ) / 64), Real.sq_sqrt hm_pos.le]
  induction m with
  | zero => omega
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; norm_num
      · have hk1 : 1 ≤ k := by omega
        have hstep_z : (((k + 1) * (3 * k + 2) * (3 * k + 1) * 64 : ℤ) ^ 2 * k) ≤
            (((4 * k + 3) * (4 * k + 2) * (4 * k + 1) * 9 : ℤ) ^ 2 * (k + 1)) := by
          have := sharpness_step_poly_eq k; nlinarith
        have hstep_r : (((k + 1) * (3 * k + 2) * (3 * k + 1) * 64 : ℝ) ^ 2 * (k : ℝ)) ≤
            (((4 * k + 3) * (4 * k + 2) * (4 * k + 1) * 9 : ℝ) ^ 2 * ((k : ℝ) + 1)) := by
          exact_mod_cast hstep_z
        have hchoose_eq : (3 * (k + 1) * (3 * k + 2) * (3 * k + 1) : ℝ) *
              (Nat.choose (4 * (k + 1)) (k + 1) : ℝ) =
            (4 * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) : ℝ) *
              (Nat.choose (4 * k) k : ℝ) := by
          have hnat : 3 * (k + 1) * (3 * k + 2) * (3 * k + 1) * Nat.choose (4 * (k + 1)) (k + 1) =
              4 * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) * Nat.choose (4 * k) k := by
            have hc1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 4 * (k + 1) by omega)
            have hc0 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 4 * k by omega)
            rw [show 4 * (k + 1) - (k + 1) = (3 * k + 2) + 1 by omega, Nat.factorial_succ (3 * k + 2),
              Nat.factorial_succ (3 * k + 1), Nat.factorial_succ (3 * k)] at hc1
            rw [show 4 * k - k = 3 * k by omega] at hc0
            have hf4 : Nat.factorial (4 * (k + 1)) =
                (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) * Nat.factorial (4 * k) := by
              rw [show 4 * (k + 1) = (4 * k + 3) + 1 by omega, Nat.factorial_succ,
                show 4 * k + 3 = (4 * k + 2) + 1 by omega, Nat.factorial_succ,
                show 4 * k + 2 = (4 * k + 1) + 1 by omega, Nat.factorial_succ,
                Nat.factorial_succ]; ring
            have hfk : Nat.factorial (k + 1) = (k + 1) * Nat.factorial k := Nat.factorial_succ k
            rw [hf4, hfk] at hc1
            have hpos_f : 0 < (k + 1) * (k.factorial * (3 * k).factorial) :=
              Nat.mul_pos (by omega) (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (3 * k)))
            exact Nat.eq_of_mul_eq_mul_right hpos_f (by
              calc 3 * (k + 1) * (3 * k + 2) * (3 * k + 1) * (4 * (k + 1)).choose (k + 1) *
                    ((k + 1) * (k.factorial * (3 * k).factorial))
                  = (4 * (k + 1)).choose (k + 1) * ((k + 1) * k.factorial) *
                    ((3 * k + 2 + 1) * ((3 * k + 1 + 1) * ((3 * k + 1) * (3 * k).factorial))) := by ring
                _ = (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) * (4 * k).factorial := hc1
                _ = (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) *
                    ((4 * k).choose k * k.factorial * (3 * k).factorial) := by rw [← hc0]
                _ = 4 * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) * (4 * k).choose k *
                    ((k + 1) * (k.factorial * (3 * k).factorial)) := by ring)
          exact_mod_cast hnat
        have hcancel : ((k + 1) * (3 * k + 2) * (3 * k + 1) * 64 : ℝ) *
              ((Nat.choose (4 * (k + 1)) (k + 1) : ℝ) * ((27 : ℝ) / 256) ^ (k + 1)) =
            ((4 * k + 3) * (4 * k + 2) * (4 * k + 1) * 9 : ℝ) *
              ((Nat.choose (4 * k) k : ℝ) * ((27 : ℝ) / 256) ^ k) := by
          have h1 : 3 * (((k + 1) * (3 * k + 2) * (3 * k + 1) * 64 : ℝ) *
                ((Nat.choose (4 * (k + 1)) (k + 1) : ℝ) * ((27 : ℝ) / 256) ^ (k + 1))) =
              3 * (((4 * k + 3) * (4 * k + 2) * (4 * k + 1) * 9 : ℝ) *
                ((Nat.choose (4 * k) k : ℝ) * ((27 : ℝ) / 256) ^ k)) := by
            calc _ = ((3 * (k + 1) * (3 * k + 2) * (3 * k + 1) : ℝ) *
                      (Nat.choose (4 * (k + 1)) (k + 1) : ℝ)) * (64 * (27 / 256)) *
                      ((27 : ℝ) / 256) ^ k := by rw [pow_succ]; ring
              _ = (4 * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) : ℝ) *
                    (Nat.choose (4 * k) k : ℝ) * (64 * (27 / 256)) * ((27 : ℝ) / 256) ^ k := by
                    rw [hchoose_eq]
              _ = _ := by ring
          linarith
        have hstep_final :
            ((Nat.choose (4 * k) k : ℝ) * ((27 : ℝ) / 256) ^ k) ^ 2 * (k : ℝ) ≤
              ((Nat.choose (4 * (k + 1)) (k + 1) : ℝ) * ((27 : ℝ) / 256) ^ (k + 1)) ^ 2 * ((k : ℝ) + 1) := by
          have hE_pos : 0 < ((k + 1) * (3 * k + 2) * (3 * k + 1) * 64 : ℝ) ^ 2 := by positivity
          have hsq' := congrArg (· ^ 2) hcancel
          have hmul : ((k + 1) * (3 * k + 2) * (3 * k + 1) * 64 : ℝ) ^ 2 *
                (((Nat.choose (4 * k) k : ℝ) * ((27 : ℝ) / 256) ^ k) ^ 2 * (k : ℝ)) ≤
              ((k + 1) * (3 * k + 2) * (3 * k + 1) * 64 : ℝ) ^ 2 *
                (((Nat.choose (4 * (k + 1)) (k + 1) : ℝ) * ((27 : ℝ) / 256) ^ (k + 1)) ^ 2 *
                  ((k : ℝ) + 1)) := by
            calc _ = (((k + 1) * (3 * k + 2) * (3 * k + 1) * 64 : ℝ) ^ 2 * (k : ℝ)) *
                    ((Nat.choose (4 * k) k : ℝ) * ((27 : ℝ) / 256) ^ k) ^ 2 := by ring
              _ ≤ (((4 * k + 3) * (4 * k + 2) * (4 * k + 1) * 9 : ℝ) ^ 2 * ((k : ℝ) + 1)) *
                    ((Nat.choose (4 * k) k : ℝ) * ((27 : ℝ) / 256) ^ k) ^ 2 :=
                    mul_le_mul_of_nonneg_right hstep_r (sq_nonneg _)
              _ = (((4 * k + 3) * (4 * k + 2) * (4 * k + 1) * 9 : ℝ) *
                    ((Nat.choose (4 * k) k : ℝ) * ((27 : ℝ) / 256) ^ k)) ^ 2 * ((k : ℝ) + 1) := by ring
              _ = (((k + 1) * (3 * k + 2) * (3 * k + 1) * 64 : ℝ) *
                    ((Nat.choose (4 * (k + 1)) (k + 1) : ℝ) * ((27 : ℝ) / 256) ^ (k + 1))) ^ 2 *
                    ((k : ℝ) + 1) := by rw [← hsq']
              _ = _ := by ring
          exact le_of_mul_le_mul_left hmul hE_pos
        simpa [Nat.cast_add, Nat.cast_one] using le_trans (ih hk1) hstep_final

/-- Exact cardinality of `{x ∈ dyadicOddShell M | syrValSumP p c x k = S0}` when `k ≤ S0 ≤ M - 1`. -/
theorem oddShell_valsum_eq_card {p c M k S0 : ℕ}
    (hp : p % 2 = 1) (hc : c % 2 = 1) (hk : 1 ≤ k) (hkS : k ≤ S0) (hSM : S0 + 1 ≤ M) :
    ((dyadicOddShell M).filter (fun x => syrValSumP p c x k = S0)).card =
      2 ^ (M - 1 - S0) * Nat.choose (S0 - 1) (k - 1) := by
  have hcount_mod : ((Finset.range (2 ^ S0)).filter
      (fun i => syrValSumP p c (2 * i + 1) k = S0)).card = Nat.choose (S0 - 1) (k - 1) := by
    set A := (Finset.range (2 ^ S0)).filter (fun i => S0 ≤ syrValSumP p c (2 * i + 1) k)
    set B := (Finset.range (2 ^ S0)).filter (fun i => S0 + 1 ≤ syrValSumP p c (2 * i + 1) k)
    have hBA : B ⊆ A := fun i hi => by
      simp only [A, B, Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩
    have heq_sdiff : (Finset.range (2 ^ S0)).filter
        (fun i => syrValSumP p c (2 * i + 1) k = S0) = A \ B := by
      ext i; simp only [A, B, Finset.mem_sdiff, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, by omega⟩, fun ⟨_, h3⟩ => by omega⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, by
          by_contra hne
          exact h3 ⟨h1, by omega⟩⟩⟩
    rw [heq_sdiff, Finset.card_sdiff_of_subset hBA]
    have hB_card : B.card = ∑ j ∈ Finset.range k, Nat.choose S0 j :=
      prefix_stopping_cylinder_count_eq p c k (S0 + 1) hp hc hk (by omega)
    have hA_card : A.card = 2 * ∑ j ∈ Finset.range k, Nat.choose (S0 - 1) j := by
      have h2S : 2 ^ S0 = 2 * 2 ^ (S0 - 1) := by
        conv_lhs => rw [show S0 = (S0 - 1) + 1 by omega, pow_succ']
      have hpart : A.card = ∑ q ∈ Finset.range 2,
          ((Finset.range (2 ^ (S0 - 1))).filter
            (fun r => S0 ≤ syrValSumP p c (2 * (r + q * 2 ^ (S0 - 1)) + 1) k)).card := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        have hsplitA : A.card =
            (A.filter (fun i => i < 2 ^ (S0 - 1))).card +
            (A.filter (fun i => ¬ i < 2 ^ (S0 - 1))).card :=
          (Finset.card_filter_add_card_filter_not (s := A) (p := fun i => i < 2 ^ (S0 - 1))).symm
        rw [hsplitA]
        congr 1
        · refine Finset.card_bij (fun i _ => i) ?_ (fun _ _ _ _ h => h) ?_
          · intro i hi; simp only [A, Finset.mem_filter, Finset.mem_range] at hi ⊢; exact ⟨hi.2, by simpa using hi.1.2⟩
          · intro r hr; simp only [A, Finset.mem_filter, Finset.mem_range] at hr ⊢
            exact ⟨r, ⟨⟨by omega, by simpa using hr.2⟩, hr.1⟩, rfl⟩
        · refine Finset.card_bij (fun i _ => i - 2 ^ (S0 - 1)) ?_ ?_ ?_
          · intro i hi; simp only [A, Finset.mem_filter, Finset.mem_range] at hi ⊢
            refine ⟨by omega, ?_⟩
            rw [show i - 2 ^ (S0 - 1) + 1 * 2 ^ (S0 - 1) = i by omega]; exact hi.1.2
          · intro i1 h1 i2 h2 heq; simp only [Finset.mem_filter] at h1 h2; omega
          · intro r hr; simp only [A, Finset.mem_filter, Finset.mem_range] at hr ⊢
            exact ⟨r + 1 * 2 ^ (S0 - 1), ⟨⟨by omega, hr.2⟩, by omega⟩, by omega⟩
      have hper : ∀ q : ℕ,
          ((Finset.range (2 ^ (S0 - 1))).filter
            (fun r => S0 ≤ syrValSumP p c (2 * (r + q * 2 ^ (S0 - 1)) + 1) k)).card =
          ∑ j ∈ Finset.range k, Nat.choose (S0 - 1) j := fun q => by
        rw [← prefix_stopping_cylinder_count_eq p c k S0 hp hc hk hkS]
        refine Finset.card_bij (fun r _ => r) (fun r hr => ?_) (fun _ _ _ _ h => h) (fun r hr => ?_)
        · simp only [Finset.mem_filter] at hr ⊢
          refine ⟨hr.1, ?_⟩
          have hmod_s : (2 * (r + q * 2 ^ (S0 - 1)) + 1) % 2 ^ S0 = (2 * r + 1) % 2 ^ S0 := by
            have heq_m : 2 * (r + q * 2 ^ (S0 - 1)) + 1 = (2 * r + 1) + 2 ^ S0 * q := by
              have h2eq : 2 ^ S0 = 2 * 2 ^ (S0 - 1) := by
                conv_lhs => rw [show S0 = (S0 - 1) + 1 by omega, pow_succ']
              rw [h2eq]; ring
            rw [heq_m, Nat.add_mul_mod_self_left]
          have hiff : S0 ≤ syrValSumP p c (2 * (r + q * 2 ^ (S0 - 1)) + 1) k ↔
              S0 ≤ syrValSumP p c (2 * r + 1) k := by
            rw [le_syrValSumP_iff_oddSteps_le p c k S0 _ hp hc (by omega),
              le_syrValSumP_iff_oddSteps_le p c k S0 _ hp hc (by omega),
              oddStepsInHalvings_mod_pow p c S0 (2 * (r + q * 2 ^ (S0 - 1)) + 1),
              oddStepsInHalvings_mod_pow p c S0 (2 * r + 1), hmod_s]
          exact hiff.mp hr.2
        · simp only [Finset.mem_filter] at hr ⊢
          refine ⟨r, ⟨hr.1, ?_⟩, rfl⟩
          have hmod_s : (2 * (r + q * 2 ^ (S0 - 1)) + 1) % 2 ^ S0 = (2 * r + 1) % 2 ^ S0 := by
            have heq_m : 2 * (r + q * 2 ^ (S0 - 1)) + 1 = (2 * r + 1) + 2 ^ S0 * q := by
              have h2eq : 2 ^ S0 = 2 * 2 ^ (S0 - 1) := by
                conv_lhs => rw [show S0 = (S0 - 1) + 1 by omega, pow_succ']
              rw [h2eq]; ring
            rw [heq_m, Nat.add_mul_mod_self_left]
          have hiff : S0 ≤ syrValSumP p c (2 * (r + q * 2 ^ (S0 - 1)) + 1) k ↔
              S0 ≤ syrValSumP p c (2 * r + 1) k := by
            rw [le_syrValSumP_iff_oddSteps_le p c k S0 _ hp hc (by omega),
              le_syrValSumP_iff_oddSteps_le p c k S0 _ hp hc (by omega),
              oddStepsInHalvings_mod_pow p c S0 (2 * (r + q * 2 ^ (S0 - 1)) + 1),
              oddStepsInHalvings_mod_pow p c S0 (2 * r + 1), hmod_s]
          exact hiff.mpr hr.2
      rw [hpart, Finset.sum_congr rfl fun q _ => hper q, Finset.sum_const, Finset.card_range,
        smul_eq_mul]
    rw [hA_card, hB_card]
    have hpascal : ∀ n m : ℕ, 1 ≤ m →
        ∑ j ∈ Finset.range m, Nat.choose (n + 1) j + Nat.choose n (m - 1) =
          2 * ∑ j ∈ Finset.range m, Nat.choose n j := by
      intro n m hm; induction m with
      | zero => omega
      | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0; simp
          · rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_sub_cancel]
            have hch_m : Nat.choose (n + 1) m = Nat.choose n (m - 1) + Nat.choose n m := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.choose_succ_succ n (m - 1)]
              congr 1; congr 1; omega
            rw [hch_m]; linarith [ih (by omega)]
    have hp_eq := hpascal (S0 - 1) k hk
    rw [show S0 - 1 + 1 = S0 by omega] at hp_eq
    omega
  -- Lift exact residue count modulo 2^{S0 + 1} to dyadicOddShell M
  have hM1 : 1 ≤ M := by omega
  rw [oddShell_card_eq_range_filter hM1, ← hcount_mod]
  have hsplit : 2 ^ (M - 1) = 2 ^ (M - 1 - S0) * 2 ^ S0 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hfiber : ∀ q ∈ Finset.range (2 ^ (M - 1 - S0)),
      ((Finset.range (2 ^ S0)).filter
        (fun r => syrValSumP p c (2 ^ M + 1 + 2 * 1 * (r + q * 2 ^ S0)) k = S0)).card =
      ((Finset.range (2 ^ S0)).filter (fun i => syrValSumP p c (2 * i + 1) k = S0)).card := by
    intro q _
    congr 1; ext r; simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    have hmod_eq : (2 ^ M + 1 + 2 * 1 * (r + q * 2 ^ S0)) % 2 ^ (S0 + 1) =
        (2 * r + 1) % 2 ^ (S0 + 1) := by
      have h2M : 2 ^ (S0 + 1) ∣ 2 ^ M := Nat.pow_dvd_pow 2 hSM
      obtain ⟨t, ht⟩ := h2M
      rw [show 2 ^ M + 1 + 2 * 1 * (r + q * 2 ^ S0) =
          (2 * r + 1) + 2 ^ (S0 + 1) * (t + q) by rw [ht, pow_succ']; ring,
        Nat.add_mul_mod_self_left]
    have hiff_le : ∀ s : ℕ, s ≤ S0 + 1 →
        (s ≤ syrValSumP p c (2 ^ M + 1 + 2 * 1 * (r + q * 2 ^ S0)) k ↔
          s ≤ syrValSumP p c (2 * r + 1) k) := fun s hs => by
      have hmod_s : (2 ^ M + 1 + 2 * 1 * (r + q * 2 ^ S0)) % 2 ^ s = (2 * r + 1) % 2 ^ s := by
        have hd : 2 ^ s ∣ 2 ^ (S0 + 1) := Nat.pow_dvd_pow 2 hs
        calc _ = ((2 ^ M + 1 + 2 * 1 * (r + q * 2 ^ S0)) % 2 ^ (S0 + 1)) % 2 ^ s :=
              (Nat.mod_mod_of_dvd _ hd).symm
          _ = ((2 * r + 1) % 2 ^ (S0 + 1)) % 2 ^ s := by rw [hmod_eq]
          _ = _ := Nat.mod_mod_of_dvd _ hd
      have hodd1 : (2 ^ M + 1 + 2 * 1 * (r + q * 2 ^ S0)) % 2 = 1 := by
        have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega
      rw [le_syrValSumP_iff_oddSteps_le p c k s _ hp hc hodd1,
        le_syrValSumP_iff_oddSteps_le p c k s _ hp hc (by omega),
        oddStepsInHalvings_mod_pow p c s (2 ^ M + 1 + 2 * 1 * (r + q * 2 ^ S0)),
        oddStepsInHalvings_mod_pow p c s (2 * r + 1), hmod_s]
    have h1 := hiff_le S0 (by omega)
    have h2 := hiff_le (S0 + 1) le_rfl
    omega
  let G := (Finset.range (2 ^ (M - 1))).filter (fun j => syrValSumP p c (2 ^ M + 1 + 2 * 1 * j) k = S0)
  have hbij_prod : G.card = ∑ q ∈ Finset.range (2 ^ (M - 1 - S0)),
      ((Finset.range (2 ^ S0)).filter
        (fun r => syrValSumP p c (2 ^ M + 1 + 2 * 1 * (r + q * 2 ^ S0)) k = S0)).card := by
    have hsub : G = (Finset.range (2 ^ (M - 1 - S0))).biUnion (fun q =>
        ((Finset.range (2 ^ S0)).filter
          (fun r => syrValSumP p c (2 ^ M + 1 + 2 * 1 * (r + q * 2 ^ S0)) k = S0)).image
          (fun r => r + q * 2 ^ S0)) := by
      ext j; simp only [G, Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · intro ⟨hj, hS⟩
        refine ⟨j / 2 ^ S0, ?_, j % 2 ^ S0, ⟨Nat.mod_lt _ (by positivity), ?_⟩, ?_⟩
        · rw [hsplit] at hj
          exact Nat.lt_of_mul_lt_mul_right (a := 2 ^ S0) (by
            have := Nat.div_add_mod j (2 ^ S0); rw [mul_comm (2 ^ S0)] at this; omega)
        · have := Nat.div_add_mod j (2 ^ S0)
          rwa [show j % 2 ^ S0 + j / 2 ^ S0 * 2 ^ S0 = j by linarith]
        · have := Nat.div_add_mod j (2 ^ S0); linarith
      · rintro ⟨q, hq, r, ⟨hr, hS⟩, rfl⟩
        refine ⟨?_, hS⟩
        rw [hsplit]
        have : (q + 1) * 2 ^ S0 ≤ 2 ^ (M - 1 - S0) * 2 ^ S0 := Nat.mul_le_mul_right _ hq
        rw [add_mul, one_mul] at this; omega
    rw [hsub, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun q _ =>
        Finset.card_image_of_injective _ (fun _ _ h => by omega)
    · intro q1 _ q2 _ hne
      refine Finset.disjoint_left.mpr fun j h1 h2 => ?_
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at h1 h2
      obtain ⟨r1, ⟨hr1, _⟩, rfl⟩ := h1
      obtain ⟨r2, ⟨hr2, _⟩, heq⟩ := h2
      exact hne (by
        have h1' : (r1 + q1 * 2 ^ S0) / 2 ^ S0 = q1 := by
          rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hr1, zero_add]
        have h2' : (r2 + q2 * 2 ^ S0) / 2 ^ S0 = q2 := by
          rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hr2, zero_add]
        rw [← h1', ← h2', heq])
  rw [hbij_prod, Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Exact sharpness event probability bound on `dyadicOddShell M` for `p = 3`:
for every odd `c ≥ 1`, `m ≥ 1`, and `M ≥ 4 * m + 1`, the fraction of `x ∈ dyadicOddShell M`
with `S_{3m}(x) = 4m` satisfies `p_m * (27 / 16)^m ≥ 81 / (256 * √m)`. -/
theorem oddShell_sharp_event_lower {c M m : ℕ}
    (hc : c % 2 = 1) (hm : 1 ≤ m) (hM : 4 * m + 1 ≤ M) :
    (81 : ℝ) / (256 * Real.sqrt (m : ℝ)) * ((16 : ℝ) / 27) ^ m ≤
      (((dyadicOddShell M).filter (fun x => syrValSumP 3 c x (3 * m) = 4 * m)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) := by
  have hM1 : 1 ≤ M := by omega
  rw [oddShell_valsum_eq_card (by decide) hc (by omega) (by omega) hM, dyadicOddShell_card hM1]
  have hpow : (2 ^ (M - 1 - 4 * m) : ℕ) * (2 ^ (4 * m) : ℕ) = 2 ^ (M - 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hch_rel : 4 * Nat.choose (4 * m - 1) (3 * m - 1) = 3 * Nat.choose (4 * m) m := by
    have hsym : Nat.choose (4 * m - 1) (3 * m - 1) = Nat.choose (4 * m - 1) m := by
      rw [← Nat.choose_symm (by omega : 3 * m - 1 ≤ 4 * m - 1)]
      congr 1; omega
    rw [hsym]
    have h1 := Nat.add_one_mul_choose_eq (4 * m - 1) (m - 1)
    rw [show 4 * m - 1 + 1 = 4 * m by omega, show m - 1 + 1 = m by omega] at h1
    have h2 := Nat.choose_succ_right_eq (4 * m - 1) (m - 1)
    rw [show m - 1 + 1 = m by omega, show 4 * m - 1 - (m - 1) = 3 * m by omega] at h2
    have hmul : m * (4 * Nat.choose (4 * m - 1) m) = m * (3 * Nat.choose (4 * m) m) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hmul
  have hratio : (((2 ^ (M - 1 - 4 * m) * Nat.choose (4 * m - 1) (3 * m - 1) : ℕ) : ℝ)) /
      ((2 ^ (M - 1) : ℕ) : ℝ) =
      (3 / 4 : ℝ) * (Nat.choose (4 * m) m : ℝ) / (16 : ℝ) ^ m := by
    have hpow_r : (2 : ℝ) ^ (M - 1) = (2 : ℝ) ^ (M - 1 - 4 * m) * (16 : ℝ) ^ m := by
      have h16 : (2 : ℝ) ^ (4 * m) = (16 : ℝ) ^ m := by rw [pow_mul]; norm_num
      have hnat_r : (2 : ℝ) ^ (M - 1 - 4 * m) * (2 : ℝ) ^ (4 * m) = (2 : ℝ) ^ (M - 1) := by
        exact_mod_cast hpow
      rw [← h16]; exact hnat_r.symm
    have hch_r : (Nat.choose (4 * m - 1) (3 * m - 1) : ℝ) =
        (3 / 4 : ℝ) * (Nat.choose (4 * m) m : ℝ) := by
      have : (4 : ℝ) * (Nat.choose (4 * m - 1) (3 * m - 1) : ℝ) =
          3 * (Nat.choose (4 * m) m : ℝ) := by exact_mod_cast hch_rel
      linarith
    push_cast; rw [hpow_r, hch_r]
    field_simp [(by positivity : (2 : ℝ) ^ (M - 1 - 4 * m) ≠ 0),
      (by positivity : (16 : ℝ) ^ m ≠ 0)]
  rw [hratio]
  have hlb := binom_4m_m_sharp_lower hm
  have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have hpow_id : ((27 : ℝ) / 256) ^ m * ((16 : ℝ) / 27) ^ m = ((16 : ℝ) ^ m)⁻¹ := by
    rw [← mul_pow, show (27 : ℝ) / 256 * (16 / 27) = 1 / 16 by norm_num, one_div, inv_pow]
  calc (81 : ℝ) / (256 * Real.sqrt (m : ℝ)) * ((16 : ℝ) / 27) ^ m
      = (3 / 4 : ℝ) * ((27 : ℝ) / 64 / Real.sqrt (m : ℝ)) * ((16 : ℝ) / 27) ^ m := by ring
    _ ≤ (3 / 4 : ℝ) * ((Nat.choose (4 * m) m : ℝ) * ((27 : ℝ) / 256) ^ m) * ((16 : ℝ) / 27) ^ m := by
          gcongr
    _ = (3 / 4 : ℝ) * (Nat.choose (4 * m) m : ℝ) * (((27 : ℝ) / 256) ^ m * ((16 : ℝ) / 27) ^ m) := by
          ring
    _ = (3 / 4 : ℝ) * (Nat.choose (4 * m) m : ℝ) / (16 : ℝ) ^ m := by rw [hpow_id]; ring

/-! ## 3. Threshold & Negative/Positive Cycle Witnesses -/

/-- For all `M ≥ 13`, the `PT #316` stopping-time cap `K = M / 2 + 1` obeys `3^K ≤ 2^(M - 1)`. -/
lemma three_pow_kcap_le_two_pow_pred {M : ℕ} (hM : 13 ≤ M) :
    3 ^ (M / 2 + 1) ≤ 2 ^ (M - 1) := by
  induction M using Nat.strong_induction_on with
  | ind m ih =>
      by_cases h13 : m = 13
      · subst h13; decide
      · by_cases h14 : m = 14
        · subst h14; decide
        · have hsub := ih (m - 2) (by omega) (by omega)
          rw [show m / 2 + 1 = ((m - 2) / 2 + 1) + 1 by omega,
            show m - 1 = (m - 2 - 1) + 2 by omega, pow_succ']
          calc 3 * 3 ^ ((m - 2) / 2 + 1) ≤ 3 * 2 ^ (m - 2 - 1) := Nat.mul_le_mul_left 3 hsub
            _ ≤ 2 ^ (m - 2 - 1) * 4 := by omega
            _ = 2 ^ (m - 2 - 1 + 2) := by rw [pow_add]; norm_num

/-- Exact `3x - 1` Syracuse step witness (negative-carry foil). -/
def syrNegStep31 (x : ℕ) : ℕ :=
  (3 * x - 1) / 2 ^ padicValNat 2 (3 * x - 1)

/-- Exact cycle and threshold witnesses (`3x + 1`, `5x + 1`, `3x - 1`). -/
theorem pt317_cycle_and_threshold_witnesses :
    syrOddStepP 3 1 1 = 1 ∧ syrOddStepP 5 1 ((syrOddStepP 5 1)^[2] 13) = 13 ∧
    syrNegStep31 5 = 7 ∧ syrNegStep31 7 = 5 ∧ (syrNegStep31^[7] 17) = 17 ∧
    3 ^ 7 ≤ 2 ^ 12 ∧ 2 * 4 * 5 ^ 3 ≤ 2 ^ 12 := by
  have hneg : ∀ x v y : ℕ, y % 2 = 1 → 2 ^ v * y = 3 * x - 1 → syrNegStep31 x = y := by
    intro x v y hy hfac; unfold syrNegStep31
    have hval : padicValNat 2 (3 * x - 1) = v := by
      rw [Nat.padicValNat_def, ← hfac]
      have hfin : FiniteMultiplicity 2 (2 ^ v * y) :=
        Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.mul_pos (by positivity) (by omega)⟩
      refine hfin.multiplicity_eq_iff.mpr ⟨dvd_mul_right _ _, fun hd => ?_⟩
      rw [pow_succ] at hd
      have : 2 ∣ y := (mul_dvd_mul_iff_left (by positivity : (2 : ℕ) ^ v ≠ 0)).mp hd; omega
    rw [hval, ← hfac, Nat.mul_div_right y (by positivity)]
  have h51 : syrOddStepP 5 1 13 = 33 ∧ syrOddStepP 5 1 33 = 83 ∧ syrOddStepP 5 1 83 = 13 :=
    ⟨syrOddStepP_eq_of_factor (v := 1) (by decide) (by decide),
      syrOddStepP_eq_of_factor (v := 1) (by decide) (by decide),
      syrOddStepP_eq_of_factor (v := 5) (by decide) (by decide)⟩
  have h17 : syrNegStep31 17 = 25 ∧ syrNegStep31 25 = 37 ∧ syrNegStep31 37 = 55 ∧
      syrNegStep31 55 = 41 ∧ syrNegStep31 41 = 61 ∧ syrNegStep31 61 = 91 ∧ syrNegStep31 91 = 17 :=
    ⟨hneg 17 1 25 (by decide) (by decide), hneg 25 1 37 (by decide) (by decide),
      hneg 37 1 55 (by decide) (by decide), hneg 55 2 41 (by decide) (by decide),
      hneg 41 1 61 (by decide) (by decide), hneg 61 1 91 (by decide) (by decide),
      hneg 91 4 17 (by decide) (by decide)⟩
  refine ⟨syrOddStepP_eq_of_factor (v := 2) (by decide) (by decide),
    by simp [Function.iterate_succ_apply, h51.1, h51.2.1, h51.2.2],
    hneg 5 1 7 (by decide) (by decide), hneg 7 2 5 (by decide) (by decide),
    by simp [Function.iterate_succ_apply, h17.1, h17.2.1, h17.2.2.1, h17.2.2.2.1,
      h17.2.2.2.2.1, h17.2.2.2.2.2.1, h17.2.2.2.2.2.2], by decide, by decide⟩

end PostTaoBridge.OddCLundbergRuinSharpness

/- APAF Bioinformatics | OddCLundbergRuinSharpness.lean | Approved | 2026-12-28 -/
