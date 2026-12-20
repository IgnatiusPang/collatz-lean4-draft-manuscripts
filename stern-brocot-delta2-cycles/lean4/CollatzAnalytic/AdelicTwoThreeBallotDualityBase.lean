/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
import CollatzAnalytic.UnconditionalTwoAdicTwoLogAndBallotEquidistributionCore

/-!
# Universal Adelic `2`-Adic / `3`-Adic Duality on Actual `C_L` (`#607` Base 1, `0` Axioms)

Unites the `2`-adic preimage `z_2(w) ∈ ZMod (2^L)` and the `3`-adic image
`z_3(w) = (3^{m_L(w)} z_2(w) + C_L(w)) / 2^L ∈ [1, 3^{m_L(w)})` on every leaf `w` of the
actual unweighted Collatz strict-ballot tree `C_L`:
1. `finWordC_strict_ballot_bound`: `1 ≤ m_L`, `0 < C_L`, and `3 * C_L ≤ m_L * 3^{m_L}`.
2. `z3Output_exact_and_no_wrap`: zero-wrap exact integer conservation
   `2^L * z3Output L w = 3^{m_L} * z_2 + C_L`, `1 ≤ z3Output L w < 3^{m_L}`, and
   `0 < z_3 / 3^{m_L} - z_2 / 2^L ≤ L / (3 * 2^L)`.
3. **Theorem 1 (`exact_adelic_two_three_duality_and_fourier_transfer`, `0` axioms):**
   `‖ballotNu 0 0 L r - ballotNu3Raw L r‖ ≤ 2 * π * |r| * L / (3 * 2^L)`.
Corollary 1B (`3`-adic Weyl equidistribution and arc discrepancy) lives in
`CollatzAnalytic.ThreeAdicBallotEquidistributionBase`.
-/

namespace CollatzAnalytic.AdelicTwoThreeBallotDualityBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.UnconditionalTwoAdicTwoLogAndBallotEquidistributionCore

/-! ## 1. Real-Phase Additive Character & Lipschitz Bound -/

/-- Real-phase circle character `e(x) = exp(2 π i x)`. -/
def eReal (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

lemma eReal_zero : eReal 0 = 1 := by simp [eReal]

lemma eReal_add (x y : ℝ) : eReal (x + y) = eReal x * eReal y := by
  unfold eReal; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma eReal_neg (x : ℝ) : eReal (-x) = (eReal x)⁻¹ := by
  unfold eReal; rw [← Complex.exp_neg]; congr 1; push_cast; ring

lemma eReal_sub (x y : ℝ) : eReal (x - y) = eReal x * (eReal y)⁻¹ := by
  rw [sub_eq_add_neg, eReal_add, eReal_neg]

lemma norm_eReal (x : ℝ) : ‖eReal x‖ = 1 := by
  unfold eReal
  rw [show 2 * ↑Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma eReal_int (k : ℤ) : eReal (k : ℝ) = 1 := by
  unfold eReal
  rw [show 2 * ↑Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma eReal_add_int (x : ℝ) (k : ℤ) : eReal (x + (k : ℝ)) = eReal x := by
  rw [eReal_add, eReal_int, mul_one]

lemma addCharB_eq_eReal (L : ℕ) (x : ZMod (2 ^ L)) :
    addCharB L x = eReal ((x.val : ℝ) / (2 : ℝ) ^ L) := by
  unfold addCharB e2Pow eReal; push_cast; rfl

lemma addCharB_int_mul_zPreimage_eq_eReal (L : ℕ) (r : ℤ) (w : Fin L → Bool) :
    addCharB L ((r : ZMod (2 ^ L)) * zPreimage L w) =
      eReal ((r : ℝ) * ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L) := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hz : (r : ZMod (2 ^ L)) * zPreimage L w =
      ((r * ((zPreimage L w).val : ℤ) : ℤ) : ZMod (2 ^ L)) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hz, addCharB_eq_eReal]
  set n : ℤ := r * ((zPreimage L w).val : ℤ)
  have hmod : (((n : ZMod (2 ^ L)).val : ℕ) : ℤ) = n % ((2 ^ L : ℕ) : ℤ) := by
    exact_mod_cast ZMod.val_intCast n
  have hdiv : n = (2 ^ L : ℕ) * (n / ((2 ^ L : ℕ) : ℤ)) + n % ((2 ^ L : ℕ) : ℤ) :=
    (Int.mul_ediv_add_emod n ((2 ^ L : ℕ) : ℤ)).symm
  have hrat : (r : ℝ) * ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L =
      (((n : ZMod (2 ^ L)).val : ℕ) : ℝ) / (2 : ℝ) ^ L + ((n / ((2 ^ L : ℕ) : ℤ) : ℤ) : ℝ) := by
    have hnr : (r : ℝ) * ((zPreimage L w).val : ℝ) = (n : ℝ) := by dsimp only [n]; push_cast; ring
    have hdiv_r : (n : ℝ) = (2 : ℝ) ^ L * ((n / ((2 ^ L : ℕ) : ℤ) : ℤ) : ℝ) +
        (((n : ZMod (2 ^ L)).val : ℕ) : ℝ) := by
      have hd' : n = (2 ^ L : ℕ) * (n / ((2 ^ L : ℕ) : ℤ)) + (((n : ZMod (2 ^ L)).val : ℕ) : ℤ) := by
        rw [hmod]; exact hdiv
      exact_mod_cast hd'
    rw [hnr, hdiv_r]; field_simp [(by positivity : (2 : ℝ) ^ L ≠ 0)]; ring
  rw [hrat, eReal_add_int]

lemma norm_eReal_sub_le (x y : ℝ) : ‖eReal x - eReal y‖ ≤ 2 * Real.pi * |x - y| := by
  have hfac : eReal x - eReal y = eReal y * (eReal (x - y) - 1) := by
    rw [mul_sub, mul_one, ← eReal_add, add_sub_cancel]
  rw [hfac, norm_mul, norm_eReal, one_mul]
  set θ : ℝ := 2 * Real.pi * (x - y)
  have harg : eReal (x - y) = Complex.exp ((θ : ℂ) * Complex.I) := by
    unfold eReal; dsimp only [θ]; push_cast; ring_nf
  rw [harg, Complex.exp_mul_I]
  have hre : (Complex.cos θ + Complex.sin θ * Complex.I - 1).re = Real.cos θ - 1 := by
    simp [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have him : (Complex.cos θ + Complex.sin θ * Complex.I - 1).im = Real.sin θ := by
    simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im, Complex.sin_ofReal_re]
  have hsq : ‖Complex.cos θ + Complex.sin θ * Complex.I - 1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at this; linarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have := Real.sin_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at this
    rw [hcos, hsin]
    have hpy := Real.sin_sq_add_cos_sq (θ / 2)
    nlinarith
  have hsin_abs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hnorm_eq : ‖Complex.cos θ + Complex.sin θ * Complex.I - 1‖ = 2 * |Real.sin (θ / 2)| := by
    have hnn := norm_nonneg (Complex.cos θ + Complex.sin θ * Complex.I - 1)
    have hsq2 : ‖Complex.cos θ + Complex.sin θ * Complex.I - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
      rw [hsq, mul_pow, mul_pow, sq_abs]
    nlinarith only [hnn, abs_nonneg (Real.sin (θ / 2)), hsq2]
  rw [hnorm_eq]
  have hθ_abs : |θ| = 2 * Real.pi * |x - y| := by
    dsimp only [θ]; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  calc 2 * |Real.sin (θ / 2)|
      ≤ 2 * |θ / 2| := mul_le_mul_of_nonneg_left hsin_abs (by norm_num)
    _ = |θ| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    _ = 2 * Real.pi * |x - y| := hθ_abs

/-! ## 2. Exact `3`-Adic Output `z3Output`, Carry Bound, & Zero-Wrap Duality -/

/-- Exact `3`-adic image state `z_3(w) = (3^{m_L(w)} z_2(w) + C_L(w)) / 2^L` on `C_L`. -/
def z3Output (L : ℕ) (w : Fin L → Bool) : ℕ :=
  (3 ^ finOnes L w * (zPreimage L w).val + finWordC L w) / 2 ^ L

/-- Raw `3`-adic Fourier transform on the actual strict-ballot tree `C_L`. -/
def ballotNu3Raw (L : ℕ) (r : ℤ) : ℂ :=
  (∑ w ∈ ballotFinset 0 0 L, eReal ((r : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w)) /
    ((ballotCount 0 0 L : ℝ) : ℂ)

/-- Exact strict-ballot carry bound: for every `L ≥ 1` and `w ∈ ballotFinset 0 0 L`,
`1 ≤ finOnes L w`, `0 < finWordC L w`, and `3 * finWordC L w ≤ finOnes L w * 3 ^ finOnes L w`. -/
theorem finWordC_strict_ballot_bound {L : ℕ} (hL : 1 ≤ L) {w : Fin L → Bool}
    (hw : w ∈ ballotFinset 0 0 L) :
    1 ≤ finOnes L w ∧ 0 < finWordC L w ∧ 3 * finWordC L w ≤ finOnes L w * 3 ^ finOnes L w := by
  have hballot : ∀ s : Fin L, 2 ^ (s.val + 1) < 3 ^ onesTotal (s.val + 1) (extWord L w) := by
    simp only [ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      IsShiftedStrictBallot, zero_add] at hw
    exact hw
  have hstep : ∀ k : ℕ, k ≤ L →
      (1 ≤ k → 1 ≤ onesTotal k (extWord L w) ∧ 0 < wordC k (extWord L w)) ∧
      3 * wordC k (extWord L w) ≤ onesTotal k (extWord L w) * 3 ^ onesTotal k (extWord L w) := by
    intro k hk
    induction k with
    | zero => simp [onesTotal, wordC]
    | succ k ih =>
        have ⟨hpos_k, hbd_k⟩ := ih (by omega)
        have hwk_ballot : 2 ^ (k + 1) < 3 ^ onesTotal (k + 1) (extWord L w) :=
          hballot ⟨k, by omega⟩
        rw [onesTotal_succ, wordC_succ]
        cases hb : extWord L w k with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            have h1 : 1 ≤ onesTotal k (extWord L w) ∧ 0 < wordC k (extWord L w) := by
              by_cases hk0 : k = 0
              · subst hk0
                simp only [onesTotal_succ, hb, Bool.false_eq_true, ↓reduceIte, add_zero,
                  show onesTotal 0 (extWord L w) = 0 by simp [onesTotal]] at hwk_ballot
                omega
              · exact hpos_k (by omega)
            exact ⟨fun _ => h1, hbd_k⟩
        | true =>
            simp only [↓reduceIte]
            have h2k_le : 2 ^ k ≤ 3 ^ onesTotal k (extWord L w) := by
              by_cases hk0 : k = 0
              · subst hk0; simp [onesTotal]
              · have hkp := (hballot ⟨k - 1, by omega⟩).le
                dsimp only at hkp
                rwa [show k - 1 + 1 = k by omega] at hkp
            have hmul : 3 * (3 * wordC k (extWord L w) + 2 ^ k) ≤
                (onesTotal k (extWord L w) + 1) * 3 ^ (onesTotal k (extWord L w) + 1) := by
              rw [pow_succ]
              nlinarith only [hbd_k, h2k_le]
            exact ⟨fun _ => ⟨by omega, by positivity⟩, hmul⟩
  have ⟨h1, h2⟩ := hstep L le_rfl
  exact ⟨(h1 hL).1, (h1 hL).2, h2⟩

private lemma wordC_prefix_odd {L : ℕ} {w : Fin L → Bool} (_hL : 1 ≤ L)
    (hw0 : extWord L w 0 = true) :
    ∀ k : ℕ, 1 ≤ k → k ≤ L → wordC k (extWord L w) % 2 = 1 := by
  intro k hk1 hkL
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp [wordC_succ, show wordC 0 (extWord L w) = 0 by simp [wordC], hw0]
      · rw [wordC_succ]
        have hih := ih (by omega) (by omega)
        have h2ev : 2 ^ k % 2 = 0 := by
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          rw [pow_succ]; omega
        split_ifs <;> omega

/-- **Zero-Wrap Universal Adelic Duality (`0` Axioms):**
Every leaf `w ∈ ballotFinset 0 0 L` (`L ≥ 1`) satisfies exact integer conservation
`2^L * z3Output L w = 3^{m_L} * z_2 + C_L`, zero-wrap bounds `1 ≤ z3Output L w < 3^{m_L}`, and
Archimedean closeness `0 < z_3 / 3^{m_L} - z_2 / 2^L ≤ L / (3 * 2^L)`. -/
theorem z3Output_exact_and_no_wrap {L : ℕ} (hL : 1 ≤ L) {w : Fin L → Bool}
    (hw : w ∈ ballotFinset 0 0 L) :
    2 ^ L * z3Output L w = 3 ^ finOnes L w * (zPreimage L w).val + finWordC L w ∧
    1 ≤ z3Output L w ∧ z3Output L w < 3 ^ finOnes L w ∧
    0 < (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w - ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L ∧
    (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w - ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L ≤
      (L : ℝ) / (3 * (2 : ℝ) ^ L) := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  set m := finOnes L w
  set C := finWordC L w
  set z2 := (zPreimage L w).val
  have ⟨hm1, hCpos, hCbd⟩ := finWordC_strict_ballot_bound hL hw
  have hballot : ∀ s : Fin L, 2 ^ (s.val + 1) < 3 ^ onesTotal (s.val + 1) (extWord L w) := by
    simp only [ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      IsShiftedStrictBallot, zero_add] at hw
    exact hw
  have hw0 : extWord L w 0 = true := by
    have h0 := hballot ⟨0, by omega⟩
    simp only [Nat.zero_add, onesTotal_succ, show onesTotal 0 (extWord L w) = 0 by simp [onesTotal]] at h0
    cases hb : extWord L w 0 with
    | false => simp [hb] at h0
    | true => rfl
  have hCodd : C % 2 = 1 := wordC_prefix_odd hL hw0 L hL le_rfl
  have hdvd_pos : 2 ^ L ∣ (3 ^ m * z2 + C) := by
    have hz := three_pow_mul_zPreimage L w
    have hcast : ((3 ^ m * z2 + C : ℕ) : ZMod (2 ^ L)) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, hz]; simp [C]
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hexact : 2 ^ L * z3Output L w = 3 ^ m * z2 + C := by
    unfold z3Output; exact Nat.mul_div_cancel' hdvd_pos
  have hz3_pos : 1 ≤ z3Output L w := by
    have : 1 ≤ 3 ^ m * z2 + C := by omega
    by_contra h0; push Not at h0
    have hz0 : z3Output L w = 0 := by omega
    rw [hz0, mul_zero] at hexact; omega
  have hz2_lt : z2 < 2 ^ L := ZMod.val_lt _
  have hz2_odd : z2 % 2 = 1 := by
    have h2dvd : 2 ∣ (3 ^ m * z2 + C) := (pow_dvd_pow 2 hL).trans hdvd_pos
    have h3odd : (3 ^ m) % 2 = 1 := by
      have := Odd.pow (by decide : Odd 3) (n := m); rcases this with ⟨q, hq⟩; omega
    have : (3 ^ m * z2 + C) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
    rw [Nat.add_mod, Nat.mul_mod, h3odd, hCodd] at this; omega
  have hz2_pos : 1 ≤ z2 := by omega
  set zNeg : ℕ := 2 ^ L - z2
  have hzNeg_pos : 1 ≤ zNeg := by omega
  have hpos_z : ∀ k : ℕ, k ≤ L →
      (2 : ℤ) ^ k ≤ (3 : ℤ) ^ onesTotal k (extWord L w) * (zNeg : ℤ) - (wordC k (extWord L w) : ℤ) := by
    have hfull_z : (2 : ℤ) ^ L ∣ ((3 : ℤ) ^ m * (zNeg : ℤ) - (C : ℤ)) := by
      have heq : (3 : ℤ) ^ m * (zNeg : ℤ) - (C : ℤ) =
          (3 : ℤ) ^ m * (2 : ℤ) ^ L - ((3 ^ m * z2 + C : ℕ) : ℤ) := by
        have hzn : (zNeg : ℤ) = (2 : ℤ) ^ L - (z2 : ℤ) := by dsimp only [zNeg]; rw [Nat.cast_sub hz2_lt.le]; push_cast; rfl
        rw [hzn]; push_cast; ring
      rw [heq]
      exact dvd_sub (dvd_mul_left _ _) (Int.natCast_dvd_natCast.mpr hdvd_pos)
    have hdvd_z : ∀ k : ℕ, k ≤ L →
        (2 : ℤ) ^ k ∣ ((3 : ℤ) ^ onesTotal k (extWord L w) * (zNeg : ℤ) - (wordC k (extWord L w) : ℤ)) := by
      have hback : ∀ d : ℕ, d ≤ L →
          (2 : ℤ) ^ (L - d) ∣ ((3 : ℤ) ^ onesTotal (L - d) (extWord L w) * (zNeg : ℤ) -
            (wordC (L - d) (extWord L w) : ℤ)) := by
        intro d hd
        induction d with
        | zero =>
            rw [Nat.sub_zero]
            exact hfull_z
        | succ d ih =>
            have hih := ih (by omega)
            set k := L - (d + 1)
            have hk1 : L - d = k + 1 := by omega
            rw [hk1, onesTotal_succ, wordC_succ] at hih
            have hhh : (2 : ℤ) ^ k ∣ _ := (pow_dvd_pow (2 : ℤ) (by omega : k ≤ k + 1)).trans hih
            cases hb : extWord L w k with
            | false => simpa [hb] using hhh
            | true =>
                simp only [hb, ↓reduceIte] at hhh
                have hlin : ((3 : ℤ) ^ (onesTotal k (extWord L w) + 1) * (zNeg : ℤ) -
                    ((3 * wordC k (extWord L w) + 2 ^ k : ℕ) : ℤ)) =
                    3 * ((3 : ℤ) ^ onesTotal k (extWord L w) * (zNeg : ℤ) -
                      (wordC k (extWord L w) : ℤ)) - (2 : ℤ) ^ k := by
                  rw [pow_succ]; push_cast; ring
                rw [hlin] at hhh
                have h3d : (2 : ℤ) ^ k ∣ (3 * ((3 : ℤ) ^ onesTotal k (extWord L w) * (zNeg : ℤ) -
                    (wordC k (extWord L w) : ℤ))) := by
                  simpa using dvd_add hhh (dvd_refl ((2 : ℤ) ^ k))
                have hcop : IsCoprime ((2 : ℤ) ^ k) (3 : ℤ) :=
                  Int.isCoprime_iff_nat_coprime.mpr (by
                    simpa [Int.natAbs_pow] using ((by decide : Nat.Coprime 2 3).pow_left k))
                exact hcop.dvd_of_dvd_mul_left h3d
      intro k hk; simpa [show L - (L - k) = k by omega] using hback (L - k) (by omega)
    intro k hk
    induction k with
    | zero => simp [onesTotal, wordC]; omega
    | succ k ih =>
        have hprev := ih (by omega)
        obtain ⟨y, hy⟩ := hdvd_z k (by omega)
        have hy1 : 1 ≤ y := by
          have : (2 : ℤ) ^ k * 1 ≤ (2 : ℤ) ^ k * y := by linarith
          exact le_of_mul_le_mul_left this (pow_pos (by norm_num) k)
        obtain ⟨y', hy'⟩ := hdvd_z (k + 1) hk
        rw [onesTotal_succ, wordC_succ] at hy' ⊢
        cases hb : extWord L w k with
        | false =>
            simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero] at hy' ⊢
            have hy_eq : 2 * y' = y := by
              have h1 : (2 : ℤ) ^ k * (2 * y') = (2 : ℤ) ^ k * y := by
                calc (2 : ℤ) ^ k * (2 * y') = (2 : ℤ) ^ (k + 1) * y' := by rw [pow_succ]; ring
                  _ = _ := hy'.symm
                  _ = (2 : ℤ) ^ k * y := hy
              exact mul_left_cancel₀ (by positivity) h1
            have hy'1 : 1 ≤ y' := by omega
            have : (2 : ℤ) ^ (k + 1) * 1 ≤ (2 : ℤ) ^ (k + 1) * y' :=
              mul_le_mul_of_nonneg_left hy'1 (by positivity)
            linarith
        | true =>
            simp only [hb, ↓reduceIte] at hy' ⊢
            have hy_eq : 2 * y' = 3 * y - 1 := by
              have h1 : (2 : ℤ) ^ k * (2 * y') = (2 : ℤ) ^ k * (3 * y - 1) := by
                calc (2 : ℤ) ^ k * (2 * y') = (2 : ℤ) ^ (k + 1) * y' := by rw [pow_succ]; ring
                  _ = (3 : ℤ) ^ (onesTotal k (extWord L w) + 1) * (zNeg : ℤ) -
                        ((3 * wordC k (extWord L w) + 2 ^ k : ℕ) : ℤ) := hy'.symm
                  _ = 3 * ((3 : ℤ) ^ onesTotal k (extWord L w) * (zNeg : ℤ) -
                        (wordC k (extWord L w) : ℤ)) - (2 : ℤ) ^ k := by rw [pow_succ]; push_cast; ring
                  _ = 3 * ((2 : ℤ) ^ k * y) - (2 : ℤ) ^ k := by rw [hy]
                  _ = (2 : ℤ) ^ k * (3 * y - 1) := by ring
              exact mul_left_cancel₀ (by positivity) h1
            have hy'1 : 1 ≤ y' := by omega
            have : (2 : ℤ) ^ (k + 1) * 1 ≤ (2 : ℤ) ^ (k + 1) * y' :=
              mul_le_mul_of_nonneg_left hy'1 (by positivity)
            linarith
  have hz3_lt : z3Output L w < 3 ^ m := by
    have hL_pos := hpos_z L le_rfl
    change (2 : ℤ) ^ L ≤ (3 : ℤ) ^ m * (zNeg : ℤ) - (C : ℤ) at hL_pos
    have hzn : (zNeg : ℤ) = (2 : ℤ) ^ L - (z2 : ℤ) := by
      dsimp only [zNeg]; rw [Nat.cast_sub hz2_lt.le]; push_cast; rfl
    rw [hzn] at hL_pos
    have hmul_z : (2 : ℤ) ^ L * (z3Output L w : ℤ) < (2 : ℤ) ^ L * (3 : ℤ) ^ m := by
      have hex_z : (2 : ℤ) ^ L * (z3Output L w : ℤ) = (3 : ℤ) ^ m * (z2 : ℤ) + (C : ℤ) := by
        exact_mod_cast hexact
      linarith
    exact_mod_cast lt_of_mul_lt_mul_left hmul_z (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ L)
  have hdiff_eq : (z3Output L w : ℝ) / (3 : ℝ) ^ m - (z2 : ℝ) / (2 : ℝ) ^ L =
      (C : ℝ) / ((2 : ℝ) ^ L * (3 : ℝ) ^ m) := by
    have hex_r : (2 : ℝ) ^ L * (z3Output L w : ℝ) = (3 : ℝ) ^ m * (z2 : ℝ) + (C : ℝ) := by
      exact_mod_cast hexact
    field_simp [(by positivity : (3 : ℝ) ^ m ≠ 0), (by positivity : (2 : ℝ) ^ L ≠ 0)]
    linarith
  have hdiff_pos : 0 < (z3Output L w : ℝ) / (3 : ℝ) ^ m - (z2 : ℝ) / (2 : ℝ) ^ L := by
    rw [hdiff_eq]; positivity
  have hdiff_le : (z3Output L w : ℝ) / (3 : ℝ) ^ m - (z2 : ℝ) / (2 : ℝ) ^ L ≤
      (L : ℝ) / (3 * (2 : ℝ) ^ L) := by
    rw [hdiff_eq]
    have hC_r : (C : ℝ) ≤ (m : ℝ) * (3 : ℝ) ^ m / 3 := by
      have : 3 * (C : ℝ) ≤ (m : ℝ) * (3 : ℝ) ^ m := by exact_mod_cast hCbd
      linarith
    have hm_le : (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast finOnes_le L w
    calc (C : ℝ) / ((2 : ℝ) ^ L * (3 : ℝ) ^ m)
        ≤ ((m : ℝ) * (3 : ℝ) ^ m / 3) / ((2 : ℝ) ^ L * (3 : ℝ) ^ m) :=
          div_le_div_of_nonneg_right hC_r (by positivity)
      _ = (m : ℝ) / (3 * (2 : ℝ) ^ L) := by field_simp [(by positivity : (3 : ℝ) ^ m ≠ 0), (by positivity : (2 : ℝ) ^ L ≠ 0)]
      _ ≤ (L : ℝ) / (3 * (2 : ℝ) ^ L) := div_le_div_of_nonneg_right hm_le (by positivity)
  exact ⟨hexact, hz3_pos, hz3_lt, hdiff_pos, hdiff_le⟩

/-! ## 3. Theorem 1: Exact Adelic Fourier Transfer on Actual `C_L` (`0` Axioms) -/

/-- **Theorem 1 (`0` Axioms, Exact Adelic `2`-Adic / `3`-Adic Fourier Transfer):**
For every `L ≥ 1` and every `r : ℤ`,
`‖ballotNu 0 0 L r - ballotNu3Raw L r‖ ≤ 2 * π * |r| * L / (3 * 2^L)`. -/
theorem exact_adelic_two_three_duality_and_fourier_transfer {L : ℕ} (hL : 1 ≤ L) (r : ℤ) :
    ‖ballotNu 0 0 L (r : ZMod (2 ^ L)) - ballotNu3Raw L r‖ ≤
      2 * Real.pi * (r.natAbs : ℝ) * (L : ℝ) / (3 * (2 : ℝ) ^ L) := by
  have hcnt_pos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
    exact_mod_cast ballotCount_pos_of_ge (by simp : 2 ^ 0 ≤ 3 ^ 0)
  have hsub : ballotNu 0 0 L (r : ZMod (2 ^ L)) - ballotNu3Raw L r =
      (∑ w ∈ ballotFinset 0 0 L,
        (eReal ((r : ℝ) * ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L) -
         eReal ((r : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w))) /
        ((ballotCount 0 0 L : ℝ) : ℂ) := by
    unfold ballotNu ballotFourierSum ballotNu3Raw
    rw [← sub_div, ← Finset.sum_sub_distrib]
    exact congrArg (fun x : ℂ => x / ((ballotCount 0 0 L : ℝ) : ℂ))
      (Finset.sum_congr rfl fun w _ => by rw [addCharB_int_mul_zPreimage_eq_eReal])
  rw [hsub, norm_div, Complex.norm_real, Real.norm_of_nonneg hcnt_pos.le, div_le_iff₀ hcnt_pos]
  calc ‖∑ w ∈ ballotFinset 0 0 L,
          (eReal ((r : ℝ) * ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L) -
           eReal ((r : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w))‖
      ≤ ∑ w ∈ ballotFinset 0 0 L,
          ‖eReal ((r : ℝ) * ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L) -
           eReal ((r : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w)‖ := norm_sum_le _ _
    _ ≤ ∑ _w ∈ ballotFinset 0 0 L,
          (2 * Real.pi * (r.natAbs : ℝ) * (L : ℝ) / (3 * (2 : ℝ) ^ L)) := by
        refine Finset.sum_le_sum fun w hw => ?_
        have ⟨_, _, _, hdp, hdl⟩ := z3Output_exact_and_no_wrap hL hw
        have hlip := norm_eReal_sub_le
          ((r : ℝ) * ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L)
          ((r : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w)
        have hdiff : |(r : ℝ) * ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L -
              (r : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w| =
            (r.natAbs : ℝ) * ((z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w -
              ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L) := by
          have hr_abs : |(r : ℝ)| = (r.natAbs : ℝ) := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          calc |(r : ℝ) * ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L -
                  (r : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w|
              = |(r : ℝ) * (((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L -
                  (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w)| := by
                rw [mul_div_assoc, mul_div_assoc, ← mul_sub]
            _ = |(r : ℝ)| * |((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L -
                  (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w| := abs_mul _ _
            _ = (r.natAbs : ℝ) * ((z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w -
                  ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L) := by
                  rw [hr_abs, abs_sub_comm, abs_of_pos hdp]
        refine hlip.trans ?_
        rw [hdiff]
        calc 2 * Real.pi * ((r.natAbs : ℝ) * ((z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w -
                ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L))
            ≤ 2 * Real.pi * ((r.natAbs : ℝ) * ((L : ℝ) / (3 * (2 : ℝ) ^ L))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdl (by positivity)) (by positivity)
          _ = 2 * Real.pi * (r.natAbs : ℝ) * (L : ℝ) / (3 * (2 : ℝ) ^ L) := by ring
    _ = (2 * Real.pi * (r.natAbs : ℝ) * (L : ℝ) / (3 * (2 : ℝ) ^ L)) * (ballotCount 0 0 L : ℝ) := by
        simp [ballotCount, mul_comm]


end

end CollatzAnalytic.AdelicTwoThreeBallotDualityBase

/- APAF Bioinformatics | AdelicTwoThreeBallotDualityBase.lean | Approved | 2026-12-20 -/
