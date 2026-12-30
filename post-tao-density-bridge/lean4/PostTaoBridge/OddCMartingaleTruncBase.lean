/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PostTaoBridge.OddCDrawupChernoffBase

/-!
# Zero-Overflow Truncated Cramér-Lundberg Martingale Bounds (`PT #322` Part 1a)

Builds on `OddCDrawupChernoffBase`:
- `p3_phiUp_partial_sum_le`: exact finite-depth telescoping partial-sum bound for `phiUp 3 α`.
- `p3_upward_martingale_trunc_bound`: zero-overflow `p = 3` truncated upward maximal bound.
- `p_ge5_downward_martingale_trunc_bound`: zero-overflow all-odd `p ≥ 5` truncated downward bound.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCMartingaleTruncBase

open scoped BigOperators Classical
open Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCTwoBarrierOvershootBase
open PostTaoBridge.OddCWienerHopfBase
open PostTaoBridge.OddCWienerHopfDownwardSharpening
open PostTaoBridge.OddCWienerHopfMultiLadderBase
open PostTaoBridge.OddCDrawupChernoffBase

/-- Auxiliary helper transferring a filtered cardinality upper bound across `DecidablePred`
instances and propositionally equivalent predicates. -/
lemma cyl_filter_card_le_of_iff {s : Finset ℕ} {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    {B : ℝ} (h : ∀ x, p x ↔ q x) (hq : ((s.filter q).card : ℝ) ≤ B) :
    ((s.filter p).card : ℝ) ≤ B := by
  have heq : s.filter p = s.filter q := by ext x; simp only [Finset.mem_filter, h x]
  rwa [heq]

/-- Auxiliary partial sum bound for `p = 3` upward characteristic function. -/
lemma p3_phiUp_partial_sum_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (R : ℕ) :
    ∑ v ∈ Finset.Icc 1 R, (1 / 2 : ℝ) ^ v * ((3 : ℝ) / (2 : ℝ) ^ v) ^ α ≤ 1 := by
  have hphi_le1 : phiUp 3 α ≤ 1 := by
    rcases lt_or_eq_of_le hα1 with hlt | rfl
    · exact (phiUp_three_rhoStar_bounds.1 α hα0 hlt).2.le
    · unfold phiUp; norm_num
  have hden_pos : 0 < (2 : ℝ) ^ (1 + α) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (1 + α) := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < 1 + α)
    linarith
  have htel : ∑ v ∈ Finset.Icc 1 R,
      ((2 : ℝ) ^ (1 + α) - 1) * (1 / 2 : ℝ) ^ v * ((3 : ℝ) / (2 : ℝ) ^ v) ^ α =
      (3 : ℝ) ^ α * (1 - (2 : ℝ) ^ (-(1 + α) * (R : ℝ))) := by
    induction R with
    | zero => simp
    | succ n ih =>
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        have hterm : (1 / 2 : ℝ) ^ (n + 1) * ((3 : ℝ) / (2 : ℝ) ^ (n + 1)) ^ α =
            (3 : ℝ) ^ α * (2 : ℝ) ^ (-(1 + α) * ((n + 1 : ℕ) : ℝ)) := by
          rw [one_div_pow, Real.div_rpow (by norm_num) (by positivity),
            ← Real.rpow_natCast (2 : ℝ) (n + 1), ← Real.rpow_mul (by norm_num),
            one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          have h2c : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) =
              (2 : ℝ) ^ (-(1 + α) * ((n + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          calc (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) * ((3 : ℝ) ^ α * (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)))
              = (3 : ℝ) ^ α * ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α))) := by ring
            _ = _ := by rw [h2c]
        rw [mul_assoc, hterm]
        have hstep : (2 : ℝ) ^ (1 + α) * (2 : ℝ) ^ (-(1 + α) * ((n + 1 : ℕ) : ℝ)) =
            (2 : ℝ) ^ (-(1 + α) * (n : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
        have hmul : ((2 : ℝ) ^ (1 + α) - 1) * ((3 : ℝ) ^ α * (2 : ℝ) ^ (-(1 + α) * ((n + 1 : ℕ) : ℝ))) =
            (3 : ℝ) ^ α * ((2 : ℝ) ^ (-(1 + α) * (n : ℝ)) - (2 : ℝ) ^ (-(1 + α) * ((n + 1 : ℕ) : ℝ))) := by
          linarith [congrArg (fun z => (3 : ℝ) ^ α * z) hstep]
        linarith
  have hpull : ∑ v ∈ Finset.Icc 1 R, (1 / 2 : ℝ) ^ v * ((3 : ℝ) / (2 : ℝ) ^ v) ^ α =
      phiUp 3 α * (1 - (2 : ℝ) ^ (-(1 + α) * (R : ℝ))) := by
    have hmul := congrArg (fun z => z / ((2 : ℝ) ^ (1 + α) - 1)) htel
    rw [Finset.sum_div] at hmul
    have hl : ∑ v ∈ Finset.Icc 1 R,
          ((2 : ℝ) ^ (1 + α) - 1) * (1 / 2 : ℝ) ^ v * ((3 : ℝ) / (2 : ℝ) ^ v) ^ α /
            ((2 : ℝ) ^ (1 + α) - 1) =
        ∑ v ∈ Finset.Icc 1 R, (1 / 2 : ℝ) ^ v * ((3 : ℝ) / (2 : ℝ) ^ v) ^ α :=
      Finset.sum_congr rfl fun _ _ => by field_simp [hden_pos.ne']
    rw [hl] at hmul
    rw [hmul]; unfold phiUp; push_cast; rw [show α + 1 = 1 + α by ring]; ring
  rw [hpull]
  have hsub_le : 1 - (2 : ℝ) ^ (-(1 + α) * (R : ℝ)) ≤ 1 := by
    linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(1 + α) * (R : ℝ))]
  have hphi_nn : 0 ≤ phiUp 3 α := by
    unfold phiUp; rw [show α + 1 = 1 + α by ring]; exact div_nonneg (by positivity) hden_pos.le
  nlinarith

private def evUp3 (c H R : ℕ) (β : ℝ) (y : ℕ) : Prop :=
  (∃ h ≤ H, β * (2 : ℝ) ^ syrValSumP 3 c y h ≤ (3 : ℝ) ^ h) ∧ syrValSumP 3 c y H ≤ R

private def evDnP (p c H R : ℕ) (α : ℝ) (y : ℕ) : Prop :=
  (∃ h ≤ H, (p : ℝ) ^ h ≤ α * (2 : ℝ) ^ syrValSumP p c y h) ∧ syrValSumP p c y H ≤ R

/-- Helper lemma proving `p3_upward_martingale_trunc_bound` on `evUp3`. -/
lemma p3_upward_martingale_trunc_gen {c : ℕ} {α : ℝ}
    (hc : c % 2 = 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ (H R x0 a : ℕ) (β : ℝ), x0 % 2 = 1 → a % 2 = 1 → 0 < β →
      (((Finset.range (2 ^ R)).filter (fun j => evUp3 c H R β (x0 + 2 * a * j))).card : ℝ) ≤
        β ^ (-α) * (2 : ℝ) ^ R
  | 0, R, x0, a, β, _, _, hβ => by
      by_cases h1 : β ≤ 1
      · have hge1 : 1 ≤ β ^ (-α) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hβ h1 (by linarith)
        have hle : (((Finset.range (2 ^ R)).filter
            (fun j => evUp3 c 0 R β (x0 + 2 * a * j))).card : ℝ) ≤ (2 : ℝ) ^ R := by
          have := Finset.card_filter_le (Finset.range (2 ^ R)) (fun j => evUp3 c 0 R β (x0 + 2 * a * j))
          rw [Finset.card_range] at this; exact_mod_cast this
        calc _ ≤ (2 : ℝ) ^ R := hle
          _ ≤ β ^ (-α) * (2 : ℝ) ^ R := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) R]
      · refine cyl_filter_card_le_of_iff (q := fun _ => False) (fun j => ?_) (by simp; positivity)
        simp only [evUp3, iff_false, not_and, Nat.le_zero, exists_eq_left, syrValSumP, pow_zero, mul_one]
        intro _ hle; linarith
  | H + 1, R, x0, a, β, hx0, ha, hβ => by
      by_cases h1 : β ≤ 1
      · have hge1 : 1 ≤ β ^ (-α) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hβ h1 (by linarith)
        have hle : (((Finset.range (2 ^ R)).filter
            (fun j => evUp3 c (H + 1) R β (x0 + 2 * a * j))).card : ℝ) ≤ (2 : ℝ) ^ R := by
          have := Finset.card_filter_le (Finset.range (2 ^ R)) (fun j => evUp3 c (H + 1) R β (x0 + 2 * a * j))
          rw [Finset.card_range] at this; exact_mod_cast this
        calc _ ≤ (2 : ℝ) ^ R := hle
          _ ≤ β ^ (-α) * (2 : ℝ) ^ R := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) R]
      have hS_sub : (Finset.range (2 ^ R)).filter (fun j => evUp3 c (H + 1) R β (x0 + 2 * a * j)) ⊆
          (Finset.Icc 1 R).biUnion (fun v => (Finset.range (2 ^ R)).filter
            (fun j => evUp3 c (H + 1) R β (x0 + 2 * a * j) ∧
              padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)) := by
        intro j hj
        obtain ⟨hjR, hEx, hle⟩ := Finset.mem_filter.mp hj
        have hodd : (x0 + 2 * a * j) % 2 = 1 := by
          rw [Nat.add_mod, show 2 * a * j = 2 * (a * j) by ring, Nat.mul_mod_right, hx0]
        have hv1 := (syrOddStepP_spec (p := 3) (by decide) hc hodd).1
        have hvR : padicValNat 2 (3 * (x0 + 2 * a * j) + c) ≤ R := by
          simp only [syrValSumP] at hle; omega
        exact Finset.mem_biUnion.mpr
          ⟨_, Finset.mem_Icc.mpr ⟨hv1, hvR⟩, Finset.mem_filter.mpr ⟨hjR, ⟨hEx, hle⟩, rfl⟩⟩
      have hfib_bd : ∀ v ∈ Finset.Icc 1 R,
          (((Finset.range (2 ^ R)).filter
            (fun j => evUp3 c (H + 1) R β (x0 + 2 * a * j) ∧
              padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)).card : ℝ) ≤
            (2 : ℝ) ^ R * β ^ (-α) * ((1 / 2 : ℝ) ^ v * ((3 : ℝ) / (2 : ℝ) ^ v) ^ α) := fun v hv => by
        obtain ⟨hv1, hvR⟩ := Finset.mem_Icc.mp hv
        set β' : ℝ := β * (2 : ℝ) ^ v / 3
        exact cyl_fiber_step_le (p := 3) (c := c) (R := R) (x0 := x0) (a := a) (v := v)
          (P := evUp3 c (H + 1) R β)
          (Q := fun y' R' _ => evUp3 c H R' β' y')
          (B := (2 : ℝ) ^ R * β ^ (-α) * ((1 / 2 : ℝ) ^ v * ((3 : ℝ) / (2 : ℝ) ^ v) ^ α))
          (by decide) hc hx0 ha hv1 hvR
          (fun j _ hvj ⟨⟨h, hh, hle_h⟩, hle_H⟩ => by
            cases h with
            | zero => simp [syrValSumP] at hle_h; linarith
            | succ h' =>
                refine ⟨⟨h', by omega, ?_⟩, by simp only [syrValSumP, hvj] at hle_H; omega⟩
                simp only [syrValSumP, hvj, pow_add, pow_succ'] at hle_h
                dsimp [β']; rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]; linarith)
          (fun yv a' hyv ha' => by
            have hih := p3_upward_martingale_trunc_gen hc hα0 hα1 H (R - v) yv a' β'
              hyv ha' (by dsimp [β']; positivity)
            have h2R : (2 : ℝ) ^ R = (2 : ℝ) ^ (R - v) * (2 : ℝ) ^ v := by
              rw [← pow_add, Nat.sub_add_cancel hvR]
            have halg : β' ^ (-α) * (2 : ℝ) ^ (R - v) =
                (2 : ℝ) ^ R * β ^ (-α) * ((1 / 2 : ℝ) ^ v * ((3 : ℝ) / (2 : ℝ) ^ v) ^ α) := by
              dsimp [β']
              rw [show β * (2 : ℝ) ^ v / 3 = β * ((2 : ℝ) ^ v / 3) by ring,
                Real.mul_rpow hβ.le (by positivity),
                Real.rpow_neg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ v / 3),
                ← Real.inv_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ v / 3),
                inv_div, h2R, one_div_pow]
              field_simp [(by positivity : (2 : ℝ) ^ v ≠ 0)]
            rwa [halg] at hih)
      have hcard_le : (((Finset.range (2 ^ R)).filter
          (fun j => evUp3 c (H + 1) R β (x0 + 2 * a * j))).card : ℝ) ≤
          ∑ v ∈ Finset.Icc 1 R, (((Finset.range (2 ^ R)).filter
            (fun j => evUp3 c (H + 1) R β (x0 + 2 * a * j) ∧
              padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hS_sub) Finset.card_biUnion_le
      have hsum1 := le_trans hcard_le (Finset.sum_le_sum hfib_bd)
      rw [← Finset.mul_sum] at hsum1
      have hmul := mul_le_mul_of_nonneg_left (p3_phiUp_partial_sum_le hα0 hα1 R)
        (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ R) (Real.rpow_nonneg hβ.le (-α)))
      have heq_r : (2 : ℝ) ^ R * β ^ (-α) * 1 = β ^ (-α) * (2 : ℝ) ^ R := by ring
      exact le_trans hsum1 (le_trans hmul heq_r.le)

/-- Zero-overflow truncated upward martingale bound for `p = 3` (all `H, R : ℕ`, `β > 0`,
`α ∈ (0, 1]`). -/
theorem p3_upward_martingale_trunc_bound {c H R x0 a : ℕ} {β α : ℝ}
    (hc : c % 2 = 1) (hx0 : x0 % 2 = 1) (ha : a % 2 = 1)
    (hβ : 0 < β) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (((Finset.range (2 ^ R)).filter
      (fun j => (∃ h ≤ H, β * (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) h ≤ (3 : ℝ) ^ h) ∧
        syrValSumP 3 c (x0 + 2 * a * j) H ≤ R)).card : ℝ) / (2 : ℝ) ^ R ≤ β ^ (-α) := by
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ R)]
  refine cyl_filter_card_le_of_iff
    (q := fun j => evUp3 c H R β (x0 + 2 * a * j))
    (fun _ => by simp only [evUp3])
    (p3_upward_martingale_trunc_gen hc hα0 hα1 H R x0 a β hx0 ha hβ)

/-- Helper lemma proving `p_ge5_downward_martingale_trunc_bound` over plain parameter `θ`. -/
lemma p_ge5_downward_martingale_trunc_gen {p c : ℕ} {θ : ℝ}
    (hp : p % 2 = 1) (hc : c % 2 = 1) (hθ0 : 0 < θ)
    (hsum_down : ∀ R0 : ℕ,
      ∑ v ∈ Finset.Icc 1 R0, (p : ℝ) ^ (-θ) * (2 : ℝ) ^ (-(1 - θ) * (v : ℝ)) ≤ 1) :
    ∀ (H R x0 a : ℕ) (α' : ℝ), x0 % 2 = 1 → a % 2 = 1 → 0 < α' →
      (((Finset.range (2 ^ R)).filter (fun j => evDnP p c H R α' (x0 + 2 * a * j))).card : ℝ) ≤
        α' ^ θ * (2 : ℝ) ^ R
  | 0, R, x0, a, α', _, _, hα' => by
      by_cases h1 : 1 ≤ α'
      · have hge1 : 1 ≤ α' ^ θ := Real.one_le_rpow h1 hθ0.le
        have hle : (((Finset.range (2 ^ R)).filter
            (fun j => evDnP p c 0 R α' (x0 + 2 * a * j))).card : ℝ) ≤ (2 : ℝ) ^ R := by
          have := Finset.card_filter_le (Finset.range (2 ^ R)) (fun j => evDnP p c 0 R α' (x0 + 2 * a * j))
          rw [Finset.card_range] at this; exact_mod_cast this
        calc _ ≤ (2 : ℝ) ^ R := hle
          _ ≤ α' ^ θ * (2 : ℝ) ^ R := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) R]
      · refine cyl_filter_card_le_of_iff (q := fun _ => False) (fun j => ?_) (by simp; positivity)
        simp only [evDnP, iff_false, not_and, Nat.le_zero, exists_eq_left, syrValSumP, pow_zero, mul_one]
        intro _ hle; linarith
  | H + 1, R, x0, a, α', hx0, ha, hα' => by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by
        by_contra h0; have : p = 0 := by omega
        subst this; simp at hp)
      by_cases h1 : 1 ≤ α'
      · have hge1 : 1 ≤ α' ^ θ := Real.one_le_rpow h1 hθ0.le
        have hle : (((Finset.range (2 ^ R)).filter
            (fun j => evDnP p c (H + 1) R α' (x0 + 2 * a * j))).card : ℝ) ≤ (2 : ℝ) ^ R := by
          have := Finset.card_filter_le (Finset.range (2 ^ R)) (fun j => evDnP p c (H + 1) R α' (x0 + 2 * a * j))
          rw [Finset.card_range] at this; exact_mod_cast this
        calc _ ≤ (2 : ℝ) ^ R := hle
          _ ≤ α' ^ θ * (2 : ℝ) ^ R := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) R]
      have hS_sub : (Finset.range (2 ^ R)).filter (fun j => evDnP p c (H + 1) R α' (x0 + 2 * a * j)) ⊆
          (Finset.Icc 1 R).biUnion (fun v => (Finset.range (2 ^ R)).filter
            (fun j => evDnP p c (H + 1) R α' (x0 + 2 * a * j) ∧
              padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)) := by
        intro j hj
        obtain ⟨hjR, hEx, hle⟩ := Finset.mem_filter.mp hj
        have hodd : (x0 + 2 * a * j) % 2 = 1 := by
          rw [Nat.add_mod, show 2 * a * j = 2 * (a * j) by ring, Nat.mul_mod_right, hx0]
        have hv1 := (syrOddStepP_spec hp hc hodd).1
        have hvR : padicValNat 2 (p * (x0 + 2 * a * j) + c) ≤ R := by
          simp only [syrValSumP] at hle; omega
        exact Finset.mem_biUnion.mpr
          ⟨_, Finset.mem_Icc.mpr ⟨hv1, hvR⟩, Finset.mem_filter.mpr ⟨hjR, ⟨hEx, hle⟩, rfl⟩⟩
      have hfib_bd : ∀ v ∈ Finset.Icc 1 R,
          (((Finset.range (2 ^ R)).filter
            (fun j => evDnP p c (H + 1) R α' (x0 + 2 * a * j) ∧
              padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ) ≤
            (2 : ℝ) ^ R * α' ^ θ * ((p : ℝ) ^ (-θ) * (2 : ℝ) ^ (-(1 - θ) * (v : ℝ))) := fun v hv => by
        obtain ⟨hv1, hvR⟩ := Finset.mem_Icc.mp hv
        set α'' : ℝ := α' * (2 : ℝ) ^ v / (p : ℝ)
        exact cyl_fiber_step_le (p := p) (c := c) (R := R) (x0 := x0) (a := a) (v := v)
          (P := evDnP p c (H + 1) R α')
          (Q := fun y' R' _ => evDnP p c H R' α'' y')
          (B := (2 : ℝ) ^ R * α' ^ θ * ((p : ℝ) ^ (-θ) * (2 : ℝ) ^ (-(1 - θ) * (v : ℝ))))
          hp hc hx0 ha hv1 hvR
          (fun j _ hvj ⟨⟨h, hh, hle_h⟩, hle_H⟩ => by
            cases h with
            | zero => simp [syrValSumP] at hle_h; linarith
            | succ h' =>
                refine ⟨⟨h', by omega, ?_⟩, by simp only [syrValSumP, hvj] at hle_H; omega⟩
                simp only [syrValSumP, hvj, pow_add, pow_succ'] at hle_h
                dsimp [α'']; rw [div_mul_eq_mul_div, le_div_iff₀ hp_pos]; linarith)
          (fun yv a' hyv ha' => by
            have hih := p_ge5_downward_martingale_trunc_gen hp hc hθ0 hsum_down H (R - v) yv a' α''
              hyv ha' (by dsimp [α'']; positivity)
            have h2R : (2 : ℝ) ^ R = (2 : ℝ) ^ (R - v) * (2 : ℝ) ^ v := by
              rw [← pow_add, Nat.sub_add_cancel hvR]
            have halg : α'' ^ θ * (2 : ℝ) ^ (R - v) =
                (2 : ℝ) ^ R * α' ^ θ * ((p : ℝ) ^ (-θ) * (2 : ℝ) ^ (-(1 - θ) * (v : ℝ))) := by
              dsimp [α'']
              rw [show α' * (2 : ℝ) ^ v / (p : ℝ) = α' * ((2 : ℝ) ^ v / (p : ℝ)) by ring,
                Real.mul_rpow hα'.le (by positivity),
                Real.div_rpow (by positivity) hp_pos.le θ,
                h2R, ← Real.rpow_natCast (2 : ℝ) v, ← Real.rpow_mul (by norm_num),
                div_eq_mul_inv, ← Real.rpow_neg hp_pos.le]
              have h2c : (2 : ℝ) ^ (v : ℝ) * (2 : ℝ) ^ (-(1 - θ) * (v : ℝ)) =
                  (2 : ℝ) ^ ((v : ℝ) * θ) := by
                rw [← Real.rpow_add (by norm_num)]; congr 1; ring
              calc α' ^ θ * ((2 : ℝ) ^ ((v : ℝ) * θ) * (p : ℝ) ^ (-θ)) * (2 : ℝ) ^ (R - v)
                  = (2 : ℝ) ^ (R - v) * α' ^ θ * (p : ℝ) ^ (-θ) *
                      ((2 : ℝ) ^ (v : ℝ) * (2 : ℝ) ^ (-(1 - θ) * (v : ℝ))) := by rw [h2c]; ring
                _ = (2 : ℝ) ^ (R - v) * (2 : ℝ) ^ (v : ℝ) * α' ^ θ *
                      ((p : ℝ) ^ (-θ) * (2 : ℝ) ^ (-(1 - θ) * (v : ℝ))) := by ring
            rwa [halg] at hih)
      have hcard_le : (((Finset.range (2 ^ R)).filter
          (fun j => evDnP p c (H + 1) R α' (x0 + 2 * a * j))).card : ℝ) ≤
          ∑ v ∈ Finset.Icc 1 R, (((Finset.range (2 ^ R)).filter
            (fun j => evDnP p c (H + 1) R α' (x0 + 2 * a * j) ∧
              padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hS_sub) Finset.card_biUnion_le
      have hsum1 := le_trans hcard_le (Finset.sum_le_sum hfib_bd)
      rw [← Finset.mul_sum] at hsum1
      have hmul := mul_le_mul_of_nonneg_left (hsum_down R)
        (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ R) (Real.rpow_nonneg hα'.le θ))
      have heq_r : (2 : ℝ) ^ R * α' ^ θ * 1 = α' ^ θ * (2 : ℝ) ^ R := by ring
      exact le_trans hsum1 (le_trans hmul heq_r.le)

/-- Auxiliary finite-depth partial sum bound for `p ≥ 5` downward characteristic function. -/
lemma p_ge5_phiDown_partial_sum_le {p : ℕ} (hp5 : 5 ≤ p) (R0 : ℕ) :
    ∑ v ∈ Finset.Icc 1 R0, (p : ℝ) ^ (-(thetaMinusP p)) *
      (2 : ℝ) ^ (-(1 - thetaMinusP p) * (v : ℝ)) ≤ 1 := by
  have hchar := thetaMinusP_char_mono_tendsto_and_duality.1 p hp5
  have hθ1 : thetaMinusP p < 1 := hchar.2.1
  have hp_eq : (p : ℝ) ^ (-(thetaMinusP p)) = (2 : ℝ) ^ (1 - thetaMinusP p) - 1 := by
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (p : ℝ))]
    exact inv_eq_of_mul_eq_one_right hchar.2.2.1
  rw [hp_eq]
  suffices htel : ∀ n : ℕ,
      ∑ v ∈ Finset.Icc 1 n, ((2 : ℝ) ^ (1 - thetaMinusP p) - 1) *
        (2 : ℝ) ^ (-(1 - thetaMinusP p) * (v : ℝ)) =
      1 - (2 : ℝ) ^ (-(1 - thetaMinusP p) * (n : ℝ)) by
    rw [htel R0]
    linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(1 - thetaMinusP p) * (R0 : ℝ))]
  intro n; induction n with
  | zero => simp
  | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      have hstep : (2 : ℝ) ^ (1 - thetaMinusP p) *
          (2 : ℝ) ^ (-(1 - thetaMinusP p) * ((n + 1 : ℕ) : ℝ)) =
          (2 : ℝ) ^ (-(1 - thetaMinusP p) * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
      linarith

/-- Zero-overflow truncated downward martingale bound for all odd `p ≥ 5` (all `H, R : ℕ`,
`α ∈ (0, 1]`). -/
theorem p_ge5_downward_martingale_trunc_bound {p c H R x0 a : ℕ} {α : ℝ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1) (hx0 : x0 % 2 = 1) (ha : a % 2 = 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (((Finset.range (2 ^ R)).filter
      (fun j => (∃ h ≤ H, (p : ℝ) ^ h ≤ α * (2 : ℝ) ^ syrValSumP p c (x0 + 2 * a * j) h) ∧
        syrValSumP p c (x0 + 2 * a * j) H ≤ R)).card : ℝ) / (2 : ℝ) ^ R ≤
      α ^ (thetaMinusP p) := by
  have _ := hα1
  have hθ0 : 0 < thetaMinusP p := (qDown_sign_of_root hp5).1
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ R)]
  refine cyl_filter_card_le_of_iff
    (q := fun j => evDnP p c H R α (x0 + 2 * a * j))
    (fun _ => by simp only [evDnP])
    (p_ge5_downward_martingale_trunc_gen hp hc hθ0
      (p_ge5_phiDown_partial_sum_le hp5) H R x0 a α hx0 ha hα0)

end PostTaoBridge.OddCMartingaleTruncBase

/- APAF Bioinformatics | OddCMartingaleTruncBase.lean | Approved | 2026-12-28 -/
