/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
import CollatzAnalytic.AdelicTwoThreeBallotDualityBase

/-!
# Exact Integer Odd-Wrap Formula & Real-Mellin Cubic-Character Transfer (`#612` Base 1)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) on the actual unweighted Collatz strict-ballot tree `C_L`:

1. **Theorem 1A (`exact_integer_odd_wrap_formula`):** For every `n ≥ 1` and every `y < 2^(n - 1)`,
   the `2`-adic inverse image `((2 * y - 1) * 3⁻¹) mod 2^n` obeys the exact integer formula
   `oddWrapPreimage n y = (2 * y + wrapKappa n y * 2^n - 1) / 3` with `wrapKappa n y ∈ {0, 1, 2}`,
   `wrapKappa n y = 0 ↔ y % 3 = 2`, and `wrapKappa n y ≠ 0 → 2^n ≤ 3 * oddWrapPreimage n y + 1`.
2. **Theorem 1B (`realMellinSum_one_step_cubic_decomp_and_wrap_bound`):** Exact 1-step
   `ℝ_{>0} × ℤ_3 × ℤ_2` cubic-character decomposition of the origin-anchored smoothed real-Mellin
   sum `M_L(R; σ) = ∑_{w ∈ C_L} (z_L(w) + R)^{-σ}` over the **full** `ballotFinset 0 0 L` via
   `ω = exp(2 π i / 3)` and the exact equivalence `stepOneImage L w % 3 = 2 ↔ 3 * z + 1 < 2^L`,
   with explicit wrapped-tail bound `0 ≤ W_wrap ≤ 3^σ * 2^{-σ * L} * |C_L|`.
3. **Theorem 1C (`positivity_kills_one_run_dirac_residue`):** For `3x + 1`, every positive
   integer `z ≥ 1` with `z + 1 ≡ 0 (mod 3^K)` satisfies `3^K - 1 ≤ z` (suppressing `DE-0250`'s
   `1^K` Dirac weight to `((3^K - 1) + R)^{-σ}`), in exact contrast to `3x - 1`'s fixed point
   `z = 1` (`1 - 1 ≡ 0 (mod 3^K)` for every `K ≥ 1`).
-/

namespace CollatzAnalytic.ExactIntegerWrapAndRealMellinTransferBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase

/-! ## 1. Theorem 1A: Zero-Exception Exact Integer Odd-Wrap Formula -/

/-- Exact wrap multiplier `κ ∈ {0, 1, 2}` for the `3x + 1` inverse branch modulo `2^n`. -/
def wrapKappa (n y : ℕ) : ℕ :=
  if y % 3 = 2 then 0
  else if (2 * y + 2 ^ n % 3) % 3 = 1 then 1
  else 2

/-- Exact integer odd-wrap preimage `(2 * y + κ * 2^n - 1) / 3` (safe from `ℕ` underflow). -/
def oddWrapPreimage (n y : ℕ) : ℕ :=
  (2 * y + wrapKappa n y * 2 ^ n - 1) / 3

lemma wrapKappa_le_two (n y : ℕ) : wrapKappa n y ≤ 2 := by
  unfold wrapKappa; split_ifs <;> omega

lemma wrapKappa_eq_zero_iff (n y : ℕ) : wrapKappa n y = 0 ↔ y % 3 = 2 := by
  unfold wrapKappa; split_ifs <;> simp_all

private lemma two_pow_mod_three_cases (n : ℕ) : 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := by
  induction n with
  | zero => left; decide
  | succ k ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> decide

private lemma wrap_numer_pos {n y : ℕ} (hn : 1 ≤ n) : 1 ≤ 2 * y + wrapKappa n y * 2 ^ n := by
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  by_cases hy : y = 0
  · subst hy
    have hk : 1 ≤ wrapKappa n 0 := by
      have hne : wrapKappa n 0 ≠ 0 := by
        intro h0
        have := (wrapKappa_eq_zero_iff n 0).mp h0
        omega
      omega
    have : 2 ≤ wrapKappa n 0 * 2 ^ n := by nlinarith only [hk, h2n]
    omega
  · omega

/-- **Theorem 1A (`0` Axioms):** Zero-exception exact integer odd-wrap preimage formula. -/
theorem exact_integer_odd_wrap_formula {n y : ℕ} (hn : 1 ≤ n) (hy : y < 2 ^ (n - 1)) :
    3 ∣ (2 * y + wrapKappa n y * 2 ^ n - 1) ∧
    oddWrapPreimage n y < 2 ^ n ∧
    (3 * oddWrapPreimage n y + 1) % 2 ^ n = (2 * y) % 2 ^ n ∧
    (wrapKappa n y = 0 ↔ y % 3 = 2) ∧
    (wrapKappa n y ≠ 0 → 2 ^ n ≤ 3 * oddWrapPreimage n y + 1) := by
  have hpos : 1 ≤ 2 * y + wrapKappa n y * 2 ^ n := wrap_numer_pos hn
  have h2p := two_pow_mod_three_cases n
  have hym : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  have hmod3 : (2 * y + wrapKappa n y * 2 ^ n) % 3 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod (wrapKappa n y)]
    have hk_eq : ∀ p : ℕ, 2 ^ n % 3 = p →
        (2 * (y % 3) % 3 + wrapKappa n y % 3 * p % 3) % 3 = 1 := by
      intro p hp
      unfold wrapKappa
      rw [hp]
      rcases hym with h0 | h1 | h2
      · rw [h0]; rw [ite_eq_right (by decide : ¬ (0 = 2))]
        have : (2 * y + p) % 3 = (2 * (y % 3) + p) % 3 := by
          omega
        rw [this, h0]
        by_cases hp1 : p = 1
        · subst hp1; norm_num
        · have hp2 : p = 2 := by rcases h2p with h | h <;> omega
          subst hp2; norm_num
      · rw [h1]; rw [ite_eq_right (by decide : ¬ (1 = 2))]
        have : (2 * y + p) % 3 = (2 * (y % 3) + p) % 3 := by
          omega
        rw [this, h1]
        by_cases hp1 : p = 1
        · subst hp1; norm_num
        · have hp2 : p = 2 := by rcases h2p with h | h <;> omega
          subst hp2; norm_num
      · rw [h2]; norm_num
    rw [Nat.mul_mod 2 y 3]
    rcases h2p with hp | hp
    · rw [hp]; exact hk_eq 1 hp
    · rw [hp]; exact hk_eq 2 hp
  have hdvd : 3 ∣ (2 * y + wrapKappa n y * 2 ^ n - 1) := by omega
  have heq : 3 * oddWrapPreimage n y + 1 = 2 * y + wrapKappa n y * 2 ^ n := by
    unfold oddWrapPreimage; omega
  have h2y_lt : 2 * y < 2 ^ n := by
    have hmul : 2 * 2 ^ (n - 1) = 2 ^ n := by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    omega
  have hlt : oddWrapPreimage n y < 2 ^ n := by
    have hk : wrapKappa n y ≤ 2 := wrapKappa_le_two n y
    have h3z : 3 * oddWrapPreimage n y < 3 * 2 ^ n := by
      have : wrapKappa n y * 2 ^ n ≤ 2 * 2 ^ n := Nat.mul_le_mul_right _ hk
      omega
    omega
  have hcong : (3 * oddWrapPreimage n y + 1) % 2 ^ n = (2 * y) % 2 ^ n := by
    rw [heq, Nat.add_mul_mod_self_right]
  have hwrap_ge : wrapKappa n y ≠ 0 → 2 ^ n ≤ 3 * oddWrapPreimage n y + 1 := by
    intro hne
    have hk1 : 1 ≤ wrapKappa n y := Nat.pos_of_ne_zero hne
    rw [heq]
    have : 2 ^ n ≤ wrapKappa n y * 2 ^ n := Nat.le_mul_of_pos_left _ hk1
    omega
  exact ⟨hdvd, hlt, hcong, wrapKappa_eq_zero_iff n y, hwrap_ge⟩

/-! ## 2. Theorem 1B: Exact 1-Step `ℝ_{>0} × ℤ_3 × ℤ_2` Real-Mellin Decomposition -/

/-- Primitive cube root of unity `ω = exp(2 π i / 3)`. -/
def omega3 : ℂ := eReal (1 / 3)

/-- Origin-anchored smoothed real-Mellin sum `∑_{w ∈ C_L} (z_L(w) + R)^{-σ}`. -/
def realMellinSum (L : ℕ) (R σ : ℝ) : ℝ :=
  ∑ w ∈ ballotFinset 0 0 L, (((zPreimage L w).val : ℝ) + R) ^ (-σ)

/-- Exact 1-step forward image `y₁(w) = ((3 * z_L(w) + 1) / 2) mod 2^{L - 1}`. -/
def stepOneImage (L : ℕ) (w : Fin L → Bool) : ℕ :=
  ((3 * (zPreimage L w).val + 1) / 2) % 2 ^ (L - 1)

/-- Main unwrapped 1-step sum `M₁ = ∑_{w ∈ C_L} (y₁(w) + R')^{-σ}` over the full `C_L`. -/
def realMellinStepOneSum (L : ℕ) (R σ : ℝ) : ℝ :=
  ∑ w ∈ ballotFinset 0 0 L, (((stepOneImage L w : ℝ) + (3 * R - 1) / 2) ^ (-σ))

/-- Cubic-character 1-step sum `E₁ = ∑_{w ∈ C_L} (y₁(w) + R')^{-σ} * ω^{y₁(w)}` over full `C_L`. -/
def realMellinStepOneChar (L : ℕ) (R σ : ℝ) : ℂ :=
  ∑ w ∈ ballotFinset 0 0 L,
    ((((stepOneImage L w : ℝ) + (3 * R - 1) / 2) ^ (-σ) : ℝ) : ℂ) * omega3 ^ (stepOneImage L w)

/-- Wrapped-branch residual `W_wrap` over leaves with `2^L ≤ 3 * z_L(w) + 1`. -/
def realMellinWrapTail (L : ℕ) (R σ : ℝ) : ℝ :=
  ∑ w ∈ (ballotFinset 0 0 L).filter (fun w => 2 ^ L ≤ 3 * (zPreimage L w).val + 1),
    (((zPreimage L w).val : ℝ) + R) ^ (-σ)

private lemma omega3_pow_eq_eReal (k : ℕ) : omega3 ^ k = eReal ((k : ℝ) / 3) := by
  unfold omega3 eReal
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma omega3_inv2_mul_eq (k : ℕ) :
    eReal (-2 / 3) * omega3 ^ k = eReal (((k : ℝ) - 2) / 3) := by
  rw [omega3_pow_eq_eReal, ← eReal_add]; congr 1; ring

private lemma one_third_add_two_thirds_re_omega (y : ℕ) :
    (1 : ℝ) / 3 + (2 / 3 : ℝ) * (eReal (-2 / 3) * omega3 ^ y).re =
      if y % 3 = 2 then 1 else 0 := by
  rw [omega3_inv2_mul_eq]
  have hre : (eReal (((y : ℝ) - 2) / 3)).re = Real.cos (2 * Real.pi * ((y : ℝ) - 2) / 3) := by
    unfold eReal
    rw [show 2 * ↑Real.pi * Complex.I * ((((y : ℝ) - 2) / 3 : ℝ) : ℂ) =
      ((2 * Real.pi * ((y : ℝ) - 2) / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  rw [hre]
  have hdiv : y = 3 * (y / 3) + y % 3 := (Nat.div_add_mod y 3).symm
  have hcos_shift :
      Real.cos (2 * Real.pi * ((y : ℝ) - 2) / 3) =
        Real.cos (2 * Real.pi * (((y % 3 : ℕ) : ℝ) - 2) / 3) := by
    have hr : 2 * Real.pi * ((y : ℝ) - 2) / 3 =
        2 * Real.pi * (((y % 3 : ℕ) : ℝ) - 2) / 3 + ((y / 3 : ℕ) : ℝ) * (2 * Real.pi) := by
      have hcast : (y : ℝ) = 3 * ((y / 3 : ℕ) : ℝ) + ((y % 3 : ℕ) : ℝ) := by exact_mod_cast hdiv
      rw [hcast]; ring
    rw [hr, Real.cos_add_nat_mul_two_pi]
  rw [hcos_shift]
  have hm : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · rw [h0]; simp only [Nat.cast_zero, OfNat.zero_ne_ofNat, ↓reduceIte]
    have hc : Real.cos (2 * Real.pi * (0 - 2) / 3) = -(1 / 2 : ℝ) := by
      rw [show 2 * Real.pi * (0 - 2) / 3 = -(Real.pi / 3 + Real.pi) by ring,
        Real.cos_neg, Real.cos_add_pi, Real.cos_pi_div_three]
    rw [hc]; norm_num
  · rw [h1]; simp only [Nat.cast_one, OfNat.one_ne_ofNat, ↓reduceIte]
    have hc : Real.cos (2 * Real.pi * (1 - 2) / 3) = -(1 / 2 : ℝ) := by
      rw [show 2 * Real.pi * (1 - 2) / 3 = -(Real.pi - Real.pi / 3) by ring,
        Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [hc]; norm_num
  · rw [h2]; simp only [↓reduceIte, Nat.cast_ofNat, sub_self, mul_zero, zero_div, Real.cos_zero]
    norm_num

/-- **Exact Unwrap Equivalence:** For any `w ∈ C_L` (`L ≥ 1`) with odd `zPreimage L w`,
`stepOneImage L w % 3 = 2 ↔ 3 * (zPreimage L w).val + 1 < 2 ^ L`. -/
lemma stepOneImage_mod_three_eq_two_iff {L : ℕ} {w : Fin L → Bool} (hL : 1 ≤ L)
    (hodd : Odd (zPreimage L w).val) :
    stepOneImage L w % 3 = 2 ↔ 3 * (zPreimage L w).val + 1 < 2 ^ L := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  set z : ℕ := (zPreimage L w).val
  have hz_lt : z < 2 ^ L := ZMod.val_lt (zPreimage L w)
  have h2pow : 2 * 2 ^ (L - 1) = 2 ^ L := by
    conv_rhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
  rcases hodd with ⟨k, hk⟩
  set u : ℕ := (3 * z + 1) / 2
  have h2u : 2 * u = 3 * z + 1 := by omega
  set q : ℕ := u / 2 ^ (L - 1)
  have hu_eq : u = q * 2 ^ (L - 1) + stepOneImage L w := by
    unfold stepOneImage; exact (Nat.div_add_mod u (2 ^ (L - 1))).symm |> fun h => by
      dsimp only [q, u, z] at h ⊢; linarith
  have hq_lt3 : q < 3 := by
    have h3z : 3 * z + 1 < 3 * 2 ^ L := by omega
    have hu_lt : u < 3 * 2 ^ (L - 1) := by omega
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hu_lt
  have hrel : 3 * z + 1 = q * 2 ^ L + 2 * stepOneImage L w := by
    have : 2 * (q * 2 ^ (L - 1)) = q * 2 ^ L := by rw [← h2pow]; ring
    omega
  have h2p := two_pow_mod_three_cases L
  constructor
  · intro hm
    by_contra hge; push Not at hge
    have hq_ge1 : 1 ≤ q := by
      have hs_lt : stepOneImage L w < 2 ^ (L - 1) := Nat.mod_lt _ (by positivity)
      by_contra h0; have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
      rw [hq0, zero_mul, zero_add] at hrel
      have h2s : 2 * stepOneImage L w < 2 ^ L := by
        calc 2 * stepOneImage L w < 2 * 2 ^ (L - 1) := by omega
          _ = 2 ^ L := h2pow
      omega
    have hq_cases : q = 1 ∨ q = 2 := by omega
    have hmod3 : (q * 2 ^ L + 2 * stepOneImage L w) % 3 = 1 := by
      rw [← hrel]; omega
    rw [Nat.add_mod, Nat.mul_mod q, Nat.mul_mod 2, hm] at hmod3
    rcases hq_cases with hq1 | hq2 <;> rcases h2p with hp | hp
    · rw [hq1, hp] at hmod3; norm_num at hmod3
    · rw [hq1, hp] at hmod3; norm_num at hmod3
    · rw [hq2, hp] at hmod3; norm_num at hmod3
    · rw [hq2, hp] at hmod3; norm_num at hmod3
  · intro hlt
    have hq0 : q = 0 := by
      have hu_lt : u < 2 ^ (L - 1) := by omega
      exact Nat.div_eq_of_lt hu_lt
    rw [hq0, zero_mul, zero_add] at hrel
    omega

/-- For any leaf `w` with `3 * z + 1 < 2^L` and `Odd z`, `(y₁ + R') = (3/2) * (z + R)`. -/
private lemma rpow_stepOne_eq_of_unwrapped {L : ℕ} {w : Fin L → Bool} {R σ : ℝ}
    (hL : 1 ≤ L) (hR : 0 < R) (hodd : Odd (zPreimage L w).val)
    (hunw : 3 * (zPreimage L w).val + 1 < 2 ^ L) :
    ((3 / 2 : ℝ) ^ σ) * (((stepOneImage L w : ℝ) + (3 * R - 1) / 2) ^ (-σ)) =
      (((zPreimage L w).val : ℝ) + R) ^ (-σ) := by
  have h2pow : 2 * 2 ^ (L - 1) = 2 ^ L := by
    conv_rhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
  rcases hodd with ⟨k, hk⟩
  have hdiv : (3 * (zPreimage L w).val + 1) / 2 = 3 * k + 2 := by omega
  have himg : stepOneImage L w = 3 * k + 2 := by
    unfold stepOneImage; rw [hdiv, Nat.mod_eq_of_lt (by omega)]
  have h2y : 2 * stepOneImage L w = 3 * (zPreimage L w).val + 1 := by omega
  have hrel : (stepOneImage L w : ℝ) + (3 * R - 1) / 2 =
      (3 / 2 : ℝ) * (((zPreimage L w).val : ℝ) + R) := by
    have hr : 2 * (stepOneImage L w : ℝ) = 3 * ((zPreimage L w).val : ℝ) + 1 := by exact_mod_cast h2y
    linarith
  have hz_pos : 0 < ((zPreimage L w).val : ℝ) + R := by positivity
  rw [hrel, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) hz_pos.le, ← mul_assoc,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 2), add_neg_cancel, Real.rpow_zero, one_mul]

/-- Exact 1-step `ℕ` oddness: every `w ∈ C_L` (`L ≥ 1`) has odd `zPreimage L w`. -/
private lemma zPreimage_odd_of_ballot {L : ℕ} (hL : 1 ≤ L) {w : Fin L → Bool}
    (hw : w ∈ ballotFinset 0 0 L) : Odd (zPreimage L w).val := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have h1 := (Finset.mem_filter.mp hw).2 ⟨0, by omega⟩
  have hw0 : w ⟨0, by omega⟩ = true := by
    by_contra hf
    have hfb : w ⟨0, by omega⟩ = false := Bool.eq_false_iff.mpr hf
    have hone : onesTotal 1 (extWord L w) = 0 := by
      simp [onesTotal, extWord, hfb]
    simp only [Nat.zero_add, hone, pow_zero, pow_one] at h1
    omega
  have hcong : 2 ^ L ∣ 3 ^ finOnes L w * (zPreimage L w).val + finWordC L w := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, three_pow_mul_zPreimage, neg_add_cancel]
  have hdvd2 : 2 ∣ 3 ^ finOnes L w * (zPreimage L w).val + finWordC L w :=
    (Nat.pow_dvd_pow 2 hL).trans hcong
  have hC_odd : Odd (finWordC L w) := by
    cases L with
    | zero => omega
    | succ B =>
        have hw_eq : w = consWord (w 0) (fun i => w i.succ) := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp [consWord]
        have h0 : w 0 = true := by simpa using hw0
        rw [hw_eq, h0, finWordC_cons, ite_eq_left rfl]
        exact (Odd.pow (by decide : Odd 3)).add_even ⟨finWordC B (fun i => w i.succ), by ring⟩
  by_contra hnot
  rcases Nat.not_odd_iff_even.mp hnot with ⟨a, ha⟩
  rcases hC_odd with ⟨b, hb⟩
  rcases hdvd2 with ⟨q, hq⟩
  rw [ha, hb] at hq
  have h3even : 3 ^ finOnes L w * (a + a) = 2 * (3 ^ finOnes L w * a) := by ring
  rw [h3even] at hq
  omega

/-- Wrapped-branch upper bound `0 ≤ W_wrap ≤ 3^σ * 2^{-σ * L} * |C_L|`. -/
lemma realMellinWrapTail_bounds {L : ℕ} {R σ : ℝ} (hR : 1 < R) (hσ : 0 < σ) :
    0 ≤ realMellinWrapTail L R σ ∧
    realMellinWrapTail L R σ ≤
      (3 : ℝ) ^ σ * (2 : ℝ) ^ (-σ * (L : ℝ)) * (ballotCount 0 0 L : ℝ) := by
  constructor
  · exact Finset.sum_nonneg fun w _ => Real.rpow_nonneg (by positivity) _
  · have hterm : ∀ w ∈ (ballotFinset 0 0 L).filter (fun w => 2 ^ L ≤ 3 * (zPreimage L w).val + 1),
        (((zPreimage L w).val : ℝ) + R) ^ (-σ) ≤ (3 : ℝ) ^ σ * (2 : ℝ) ^ (-σ * (L : ℝ)) := by
      intro w hw
      have hge : 2 ^ L ≤ 3 * (zPreimage L w).val + 1 := (Finset.mem_filter.mp hw).2
      have hzR_ge : (2 : ℝ) ^ L / 3 ≤ ((zPreimage L w).val : ℝ) + R := by
        have hr : (2 : ℝ) ^ L ≤ 3 * ((zPreimage L w).val : ℝ) + 1 := by exact_mod_cast hge
        linarith
      have hpos : (0 : ℝ) < (2 : ℝ) ^ L / 3 := by positivity
      calc (((zPreimage L w).val : ℝ) + R) ^ (-σ)
          ≤ ((2 : ℝ) ^ L / 3) ^ (-σ) :=
            Real.rpow_le_rpow_of_nonpos hpos hzR_ge (by linarith)
        _ = (3 : ℝ) ^ σ * (2 : ℝ) ^ (-σ * (L : ℝ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
              Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
              neg_neg, ← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            ring
    have hsum := Finset.sum_le_sum hterm
    have hcard : (((ballotFinset 0 0 L).filter
        (fun w => 2 ^ L ≤ 3 * (zPreimage L w).val + 1)).card : ℝ) ≤ (ballotCount 0 0 L : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    exact hsum.trans (by
      rw [mul_comm ((3 : ℝ) ^ σ * (2 : ℝ) ^ (-σ * (L : ℝ)))]
      exact mul_le_mul_of_nonneg_right hcard (by positivity))

/-- **Theorem 1B (`0` Axioms):** Exact 1-step `ℝ_{>0} × ℤ_3 × ℤ_2` cubic-character decomposition
of `realMellinSum L R σ` over the **full** `ballotFinset 0 0 L`, with explicit wrapped-tail bound. -/
theorem realMellinSum_one_step_cubic_decomp_and_wrap_bound {L : ℕ} {R σ : ℝ}
    (hL : 2 ≤ L) (hR : 1 < R) (hσ : 0 < σ) :
    realMellinSum L R σ =
      ((3 / 2 : ℝ) ^ σ / 3) *
        (realMellinStepOneSum L R σ +
         2 * (eReal (-2 / 3) * realMellinStepOneChar L R σ).re) +
      realMellinWrapTail L R σ ∧
    0 ≤ realMellinWrapTail L R σ ∧
    realMellinWrapTail L R σ ≤
      (3 : ℝ) ^ σ * (2 : ℝ) ^ (-σ * (L : ℝ)) * (ballotCount 0 0 L : ℝ) := by
  have hterm : ∀ w ∈ ballotFinset 0 0 L,
      ((3 / 2 : ℝ) ^ σ / 3) *
        ((((stepOneImage L w : ℝ) + (3 * R - 1) / 2) ^ (-σ)) +
         2 * (eReal (-2 / 3) *
           (((((stepOneImage L w : ℝ) + (3 * R - 1) / 2) ^ (-σ) : ℝ) : ℂ) *
             omega3 ^ (stepOneImage L w))).re) =
      if 3 * (zPreimage L w).val + 1 < 2 ^ L
      then (((zPreimage L w).val : ℝ) + R) ^ (-σ)
      else 0 := by
    intro w hw
    have hodd := zPreimage_odd_of_ballot (by omega : 1 ≤ L) hw
    have hre_pull :
        (eReal (-2 / 3) *
          (((((stepOneImage L w : ℝ) + (3 * R - 1) / 2) ^ (-σ) : ℝ) : ℂ) *
            omega3 ^ (stepOneImage L w))).re =
        (((stepOneImage L w : ℝ) + (3 * R - 1) / 2) ^ (-σ)) *
          (eReal (-2 / 3) * omega3 ^ (stepOneImage L w)).re := by
      have : eReal (-2 / 3) *
          (((((stepOneImage L w : ℝ) + (3 * R - 1) / 2) ^ (-σ) : ℝ) : ℂ) *
            omega3 ^ (stepOneImage L w)) =
        ((((stepOneImage L w : ℝ) + (3 * R - 1) / 2) ^ (-σ) : ℝ) : ℂ) *
          (eReal (-2 / 3) * omega3 ^ (stepOneImage L w)) := by ring
      rw [this, Complex.re_ofReal_mul]
    rw [hre_pull]
    have hcomb :
        ((3 / 2 : ℝ) ^ σ / 3) *
          ((((stepOneImage L w : ℝ) + (3 * R - 1) / 2) ^ (-σ)) +
           2 * ((((stepOneImage L w : ℝ) + (3 * R - 1) / 2) ^ (-σ)) *
             (eReal (-2 / 3) * omega3 ^ (stepOneImage L w)).re)) =
        ((1 : ℝ) / 3 + (2 / 3 : ℝ) * (eReal (-2 / 3) * omega3 ^ (stepOneImage L w)).re) *
          ((3 / 2 : ℝ) ^ σ * (((stepOneImage L w : ℝ) + (3 * R - 1) / 2) ^ (-σ))) := by ring
    rw [hcomb, one_third_add_two_thirds_re_omega]
    by_cases hunw : 3 * (zPreimage L w).val + 1 < 2 ^ L
    · have hm := (stepOneImage_mod_three_eq_two_iff (by omega : 1 ≤ L) hodd).mpr hunw
      simp only [hm, hunw, ↓reduceIte, one_mul]
      exact rpow_stepOne_eq_of_unwrapped (by omega : 1 ≤ L) (by linarith : 0 < R) hodd hunw
    · have hnm : stepOneImage L w % 3 ≠ 2 :=
        fun hm => hunw ((stepOneImage_mod_three_eq_two_iff (by omega : 1 ≤ L) hodd).mp hm)
      simp only [hnm, hunw, ↓reduceIte, zero_mul]
  have hfull_eq :
      ((3 / 2 : ℝ) ^ σ / 3) *
        (realMellinStepOneSum L R σ +
         2 * (eReal (-2 / 3) * realMellinStepOneChar L R σ).re) =
      ∑ w ∈ (ballotFinset 0 0 L).filter (fun w => 3 * (zPreimage L w).val + 1 < 2 ^ L),
        (((zPreimage L w).val : ℝ) + R) ^ (-σ) := by
    unfold realMellinStepOneSum realMellinStepOneChar
    rw [Finset.mul_sum, Complex.re_sum, mul_add, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    calc ∑ w ∈ ballotFinset 0 0 L,
          ((3 / 2 : ℝ) ^ σ / 3 * (((stepOneImage L w : ℝ) + (3 * R - 1) / 2) ^ (-σ)) +
           (3 / 2 : ℝ) ^ σ / 3 * (2 * (eReal (-2 / 3) *
             (((((stepOneImage L w : ℝ) + (3 * R - 1) / 2) ^ (-σ) : ℝ) : ℂ) *
               omega3 ^ (stepOneImage L w))).re))
        = ∑ w ∈ ballotFinset 0 0 L,
            ((3 / 2 : ℝ) ^ σ / 3) *
              ((((stepOneImage L w : ℝ) + (3 * R - 1) / 2) ^ (-σ)) +
               2 * (eReal (-2 / 3) *
                 (((((stepOneImage L w : ℝ) + (3 * R - 1) / 2) ^ (-σ) : ℝ) : ℂ) *
                   omega3 ^ (stepOneImage L w))).re) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ w ∈ ballotFinset 0 0 L,
            if 3 * (zPreimage L w).val + 1 < 2 ^ L
            then (((zPreimage L w).val : ℝ) + R) ^ (-σ) else 0 :=
          Finset.sum_congr rfl hterm
      _ = ∑ w ∈ (ballotFinset 0 0 L).filter (fun w => 3 * (zPreimage L w).val + 1 < 2 ^ L),
            (((zPreimage L w).val : ℝ) + R) ^ (-σ) := by
          rw [Finset.sum_filter]
  have hsplit : realMellinSum L R σ =
      (∑ w ∈ (ballotFinset 0 0 L).filter (fun w => 3 * (zPreimage L w).val + 1 < 2 ^ L),
        (((zPreimage L w).val : ℝ) + R) ^ (-σ)) +
      realMellinWrapTail L R σ := by
    unfold realMellinSum realMellinWrapTail
    rw [show (ballotFinset 0 0 L).filter (fun w => 2 ^ L ≤ 3 * (zPreimage L w).val + 1) =
        (ballotFinset 0 0 L).filter (fun w => ¬ (3 * (zPreimage L w).val + 1 < 2 ^ L)) by
      ext w; simp [not_lt]]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have ⟨hnn, hub⟩ := realMellinWrapTail_bounds (L := L) hR hσ
  exact ⟨by rw [hsplit, ← hfull_eq], hnn, hub⟩

/-! ## 3. Theorem 1C: Positivity Suppression of `DE-0250`'s `1^K` Dirac Residue -/

/-- **Theorem 1C (`0` Axioms):** For `3x + 1`, positivity forces every `z ≥ 1` on the critical
`1^K` residue `z + 1 ≡ 0 (mod 3^K)` to satisfy `3^K - 1 ≤ z` (suppressing its real-Mellin weight
to `≤ (3^K - 1 + R)^{-σ}`), whereas `3x - 1`'s `z = 1` fixed point persists at every `K ≥ 1`. -/
theorem positivity_kills_one_run_dirac_residue {K : ℕ} (hK : 1 ≤ K) :
    (∀ z : ℕ, 1 ≤ z → 3 ^ K ∣ (z + 1) →
      3 ^ K - 1 ≤ z ∧
      ∀ R σ : ℝ, 0 < R → 0 < σ →
        ((z : ℝ) + R) ^ (-σ) ≤ (((3 ^ K - 1 : ℕ) : ℝ) + R) ^ (-σ)) ∧
    (∃ z : ℕ, 1 ≤ z ∧ z = 1 ∧ 3 ^ K ∣ (z - 1)) := by
  constructor
  · intro z _ hdvd
    rcases hdvd with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by
      by_contra h0; have : q = 0 := by omega
      rw [this, mul_zero] at hq; omega
    have hge : 3 ^ K ≤ z + 1 := by
      rw [hq]; exact Nat.le_mul_of_pos_right _ hq1
    have hsub : 3 ^ K - 1 ≤ z := by omega
    refine ⟨hsub, fun R σ hR hσ => ?_⟩
    have hbase : (((3 ^ K - 1 : ℕ) : ℝ) + R) ≤ (z : ℝ) + R := by
      have : ((3 ^ K - 1 : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast hsub
      linarith
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith)
  · exact ⟨1, le_rfl, rfl, by simp⟩

end

end CollatzAnalytic.ExactIntegerWrapAndRealMellinTransferBase

/- APAF Bioinformatics | ExactIntegerWrapAndRealMellinTransferBase.lean | Approved | 2026-12-20 -/
