/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LiftedTailSupermartingaleAndFutureParityBase
import CollatzAnalytic.UnconditionalTwoAdicTwoLogAndBallotEquidistributionCore

/-!
# Lifted-Tail Adaptive Supermartingale & Vanishing (`#613` Base 3B-i)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) on the actual unweighted Collatz strict-ballot tree `C_L`:

- **`liftedBallotAdaptU2Stop`:** Dedicated lifted-tail adaptive supermartingale weighting
  children by `ballotCount t₁ m₁ (L - t₁)` while evaluating cosine phases at modulus
  `2^{L_eff - t₁}` (`t_stop ≤ min L L_eff`).
- **`minLoud_shift_stop_le`:** Shifting `t_stop₁ ≤ t_stop₂` increases `minLoud` by at most
  `t_stop₂ - t_stop₁ + 16`.
- **`liftedTailNu_tendsto_zero`:** For every fixed `k ≥ 1`, tail word `u : Fin k → Bool`,
  and nonzero frequency `r : ℤ`, `‖liftedTailNu L k u (r : ZMod (2^(L + k)))‖ → 0` as `L → ∞`.
-/

namespace CollatzAnalytic.LiftedTailSupermartingaleBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.PascalPhysicalSupermartingaleAndQuietForcingBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdaptiveBallotSupermartingaleBase
open CollatzAnalytic.TruncatedBallotSupermartingaleBase
open CollatzAnalytic.MultiStreakIntervalPeelingAndMinLoudBase
open CollatzAnalytic.TwoAdicTwoLogTheoremBase
open CollatzAnalytic.UnconditionalMinLoudAndSubexpBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.LiftedTailSupermartingaleAndFutureParityBase

/-! ## 1. Lifted-Tail Fourier Sum & `liftedBallotAdaptU2Stop` -/

/-- Exact normalised lifted-tail Fourier sum on `C_L` at modulus `2^{L+k}`. -/
def liftedTailNu (L k : ℕ) (u : Fin k → Bool) (r : ZMod (2 ^ (L + k))) : ℂ :=
  (∑ w ∈ ballotFinset 0 0 L,
    addCharB (L + k) (r * zPreimage (L + k) (appendBits L k w u))) /
  ((ballotCount 0 0 L : ℝ) : ℂ)

/-- Subtree lifted-tail Fourier sum over `w ∈ ballotFinset t m n` with fixed tail `u : Fin k → Bool`. -/
def liftedBallotSum (t m n k : ℕ) (u : Fin k → Bool) (r : ZMod (2 ^ (n + k))) : ℂ :=
  ∑ w ∈ ballotFinset t m n,
    addCharB (n + k) (r * (-(3 : ZMod (2 ^ (n + k)))⁻¹ ^ (finOnes n w + finOnes k u) *
      ((3 ^ finOnes k u * finWordC n w + 2 ^ n * finWordC k u : ℕ) : ZMod (2 ^ (n + k)))))

/-- Normalised subtree lifted-tail Fourier average. -/
def liftedBallotNu (t m n k : ℕ) (u : Fin k → Bool) (r : ZMod (2 ^ (n + k))) : ℂ :=
  liftedBallotSum t m n k u r / ((ballotCount t m n : ℝ) : ℂ)

private lemma zPreimage_appendBits_eq (L k : ℕ) (w : Fin L → Bool) (u : Fin k → Bool) :
    zPreimage (L + k) (appendBits L k w u) =
      -(3 : ZMod (2 ^ (L + k)))⁻¹ ^ (finOnes L w + finOnes k u) *
        ((3 ^ finOnes k u * finWordC L w + 2 ^ L * finWordC k u : ℕ) : ZMod (2 ^ (L + k))) := by
  have hm : finOnes (L + k) (appendBits L k w u) = finOnes L w + finOnes k u :=
    onesTotal_appendBits L k w u
  have hc : finWordC (L + k) (appendBits L k w u) =
      3 ^ finOnes k u * finWordC L w + 2 ^ L * finWordC k u :=
    wordC_appendBits L k w u
  have hz := three_pow_mul_zPreimage (L + k) (appendBits L k w u)
  rw [hm, hc] at hz
  have h1 : (3 : ZMod (2 ^ (L + k))) ^ (finOnes L w + finOnes k u) *
      zPreimage (L + k) (appendBits L k w u) =
      -((3 ^ finOnes k u * finWordC L w + 2 ^ L * finWordC k u : ℕ) : ZMod (2 ^ (L + k))) := by
    linear_combination hz
  have h3i : (3 : ZMod (2 ^ (L + k)))⁻¹ * (3 : ZMod (2 ^ (L + k))) = 1 := by
    rw [mul_comm]; exact three_mul_inv_zmod (L + k)
  have h2 := congrArg ((3 : ZMod (2 ^ (L + k)))⁻¹ ^ (finOnes L w + finOnes k u) * ·) h1
  simp only [← mul_assoc, ← mul_pow, h3i, one_pow, one_mul] at h2
  rw [h2]; ring

lemma liftedTailNu_eq_liftedBallotNu (L k : ℕ) (u : Fin k → Bool) (r : ZMod (2 ^ (L + k))) :
    liftedTailNu L k u r = liftedBallotNu 0 0 L k u r := by
  unfold liftedTailNu liftedBallotNu liftedBallotSum
  refine congrArg (· / ((ballotCount 0 0 L : ℝ) : ℂ)) (Finset.sum_congr rfl fun w _ => ?_)
  rw [zPreimage_appendBits_eq]

private lemma addCharB_two_mul_cast_shift (M : ℕ) (x : ZMod (2 ^ (M + 1))) :
    addCharB (M + 1) (2 * x) =
      addCharB M (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ M)) (ZMod (2 ^ M)) x) :=
  addCharB_two_mul_cast_eq M x

private lemma castHom_three_inv_gen {M₁ M₂ : ℕ} (hle : M₁ ≤ M₂) :
    let c : ZMod (2 ^ M₂) →+* ZMod (2 ^ M₁) :=
      ZMod.castHom (pow_dvd_pow 2 hle) (ZMod (2 ^ M₁))
    c ((3 : ZMod (2 ^ M₂))⁻¹) = (3 : ZMod (2 ^ M₁))⁻¹ := by
  intro c
  have hmul : (3 : ZMod (2 ^ M₁)) * c ((3 : ZMod (2 ^ M₂))⁻¹) = 1 := by
    rw [show (3 : ZMod (2 ^ M₁)) = c 3 from (map_ofNat _ 3).symm,
      ← map_mul, three_mul_inv_zmod, map_one]
  exact zmod_inv_three_mul_left_cancel (by rw [hmul, three_mul_inv_zmod])

private lemma norm_addCharB_neg_two_add_neg_eq_two_abs_cos (M : ℕ) (u : ZMod (2 ^ (M + 2))) :
    ‖addCharB (M + 2) (-(2 : ZMod (2 ^ (M + 2))) * u) + addCharB (M + 2) (-u)‖ =
      2 * |Real.cos (Real.pi * (u.val : ℝ) / ((2 ^ (M + 2) : ℕ) : ℝ))| := by
  have h2 : addCharB (M + 2) (-(2 : ZMod (2 ^ (M + 2))) * u) =
      addCharB (M + 1) (-(ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (M + 1)))
        (ZMod (2 ^ (M + 1))) u)) := by
    rw [show -(2 : ZMod (2 ^ (M + 2))) * u = (2 : ZMod (2 ^ (M + 2))) * (-u) by ring,
      addCharB_two_mul_cast_eq, map_neg]
  rw [h2]
  exact norm_addCharB_cast_add_eq_two_abs_cos M u

private lemma liftedTerm_false_eq {n k : ℕ} (u : Fin k → Bool)
    (r : ZMod (2 ^ ((n + 1) + k))) (w : Fin n → Bool) :
    let c1 : ZMod (2 ^ ((n + 1) + k)) →+* ZMod (2 ^ (n + k)) :=
      ZMod.castHom (pow_dvd_pow 2 (by omega : n + k ≤ (n + 1) + k)) (ZMod (2 ^ (n + k)))
    addCharB ((n + 1) + k) (r * (-(3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ ^ (finOnes (n + 1) (consWord false w) + finOnes k u) *
      ((3 ^ finOnes k u * finWordC (n + 1) (consWord false w) + 2 ^ (n + 1) * finWordC k u : ℕ) :
        ZMod (2 ^ ((n + 1) + k))))) =
    addCharB (n + k) (c1 r * (-(3 : ZMod (2 ^ (n + k)))⁻¹ ^ (finOnes n w + finOnes k u) *
      ((3 ^ finOnes k u * finWordC n w + 2 ^ n * finWordC k u : ℕ) : ZMod (2 ^ (n + k))))) := by
  intro c1
  have hm_f : finOnes (n + 1) (consWord false w) = finOnes n w := by
    simpa using finOnes_cons false w
  have hc_f : finWordC (n + 1) (consWord false w) = 2 * finWordC n w := by
    simpa using finWordC_cons false w
  rw [hm_f, hc_f]
  have h2fac :
      r * (-(3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ ^ (finOnes n w + finOnes k u) *
        ((3 ^ finOnes k u * (2 * finWordC n w) + 2 ^ (n + 1) * finWordC k u : ℕ) :
          ZMod (2 ^ ((n + 1) + k)))) =
      2 * (r * (-(3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ ^ (finOnes n w + finOnes k u) *
        ((3 ^ finOnes k u * finWordC n w + 2 ^ n * finWordC k u : ℕ) :
          ZMod (2 ^ ((n + 1) + k))))) := by
    have hnat : 3 ^ finOnes k u * (2 * finWordC n w) + 2 ^ (n + 1) * finWordC k u =
        2 * (3 ^ finOnes k u * finWordC n w + 2 ^ n * finWordC k u) := by
      rw [pow_succ']; ring
    rw [hnat, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hlift : ∀ (M : ℕ) (hM : M = (n + k) + 1) (y : ZMod (2 ^ M)),
      addCharB M (2 * y) =
        addCharB (n + k) (ZMod.castHom (pow_dvd_pow 2 (by omega : n + k ≤ M)) (ZMod (2 ^ (n + k))) y) := by
    rintro M rfl y; exact addCharB_two_mul_cast_shift (n + k) y
  rw [h2fac, hlift ((n + 1) + k) (by omega)]
  have hc3 : ZMod.castHom (pow_dvd_pow 2 (by omega : n + k ≤ (n + 1) + k)) (ZMod (2 ^ (n + k)))
      ((3 : ZMod (2 ^ ((n + 1) + k)))⁻¹) = (3 : ZMod (2 ^ (n + k)))⁻¹ :=
    castHom_three_inv_gen (by omega)
  exact congrArg (addCharB (n + k)) (by
    dsimp only [c1]
    simp only [map_mul, map_neg, map_pow, map_natCast, hc3])

private lemma liftedTerm_true_alg {R : Type*} [CommRing R]
    (r inv3 powInv3 : R) (p3u p3w p2n cw cu : R)
    (hcancel : inv3 * powInv3 * (p3u * p3w) = inv3) :
    r * (-(inv3 * powInv3) * (p3u * (2 * cw + p3w) + 2 * p2n * cu)) =
      -(inv3 * r) + 2 * ((inv3 * r) * (-powInv3 * (p3u * cw + p2n * cu))) := by
  linear_combination -r * hcancel

private lemma liftedTerm_true_eq {n k : ℕ} (u : Fin k → Bool)
    (r : ZMod (2 ^ ((n + 1) + k))) (w : Fin n → Bool) :
    let c1 : ZMod (2 ^ ((n + 1) + k)) →+* ZMod (2 ^ (n + k)) :=
      ZMod.castHom (pow_dvd_pow 2 (by omega : n + k ≤ (n + 1) + k)) (ZMod (2 ^ (n + k)))
    addCharB ((n + 1) + k) (r * (-(3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ ^ (finOnes (n + 1) (consWord true w) + finOnes k u) *
      ((3 ^ finOnes k u * finWordC (n + 1) (consWord true w) + 2 ^ (n + 1) * finWordC k u : ℕ) :
        ZMod (2 ^ ((n + 1) + k))))) =
    addCharB ((n + 1) + k) (-((3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ * r)) *
    addCharB (n + k) (c1 ((3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ * r) *
      (-(3 : ZMod (2 ^ (n + k)))⁻¹ ^ (finOnes n w + finOnes k u) *
        ((3 ^ finOnes k u * finWordC n w + 2 ^ n * finWordC k u : ℕ) : ZMod (2 ^ (n + k))))) := by
  intro c1
  have hm_t : finOnes (n + 1) (consWord true w) = finOnes n w + 1 := by
    simpa [Nat.add_comm] using finOnes_cons true w
  have hc_t : finWordC (n + 1) (consWord true w) = 2 * finWordC n w + 3 ^ finOnes n w := by
    simpa [Nat.add_comm] using finWordC_cons true w
  rw [hm_t, hc_t]
  have h3i : (3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ * (3 : ZMod (2 ^ ((n + 1) + k))) = 1 := by
    rw [mul_comm]; exact three_mul_inv_zmod ((n + 1) + k)
  have hcancel :
      (3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ *
        (3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ ^ (finOnes n w + finOnes k u) *
        ((3 : ZMod (2 ^ ((n + 1) + k))) ^ finOnes k u * (3 : ZMod (2 ^ ((n + 1) + k))) ^ finOnes n w) =
      (3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ := by
    rw [mul_comm ((3 : ZMod (2 ^ ((n + 1) + k))) ^ finOnes k u), ← pow_add,
      mul_assoc, ← mul_pow, h3i, one_pow, mul_one]
  have hsplit_arg :
      r * (-(3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ ^ (finOnes n w + 1 + finOnes k u) *
        ((3 ^ finOnes k u * (2 * finWordC n w + 3 ^ finOnes n w) + 2 ^ (n + 1) * finWordC k u : ℕ) :
          ZMod (2 ^ ((n + 1) + k)))) =
      -((3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ * r) +
      2 * (((3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ * r) *
        (-(3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ ^ (finOnes n w + finOnes k u) *
          ((3 ^ finOnes k u * finWordC n w + 2 ^ n * finWordC k u : ℕ) :
            ZMod (2 ^ ((n + 1) + k))))) := by
    rw [show finOnes n w + 1 + finOnes k u = (finOnes n w + finOnes k u) + 1 by omega, pow_succ']
    push_cast
    rw [pow_succ' (2 : ZMod (2 ^ ((n + 1) + k))) n]
    exact liftedTerm_true_alg r _ _ _ _ _ _ _ hcancel
  have hlift : ∀ (M : ℕ) (hM : M = (n + k) + 1) (y : ZMod (2 ^ M)),
      addCharB M (2 * y) =
        addCharB (n + k) (ZMod.castHom (pow_dvd_pow 2 (by omega : n + k ≤ M)) (ZMod (2 ^ (n + k))) y) := by
    rintro M rfl y; exact addCharB_two_mul_cast_shift (n + k) y
  rw [hsplit_arg, addCharB_add, hlift ((n + 1) + k) (by omega)]
  have hc3 : ZMod.castHom (pow_dvd_pow 2 (by omega : n + k ≤ (n + 1) + k)) (ZMod (2 ^ (n + k)))
      ((3 : ZMod (2 ^ ((n + 1) + k)))⁻¹) = (3 : ZMod (2 ^ (n + k)))⁻¹ :=
    castHom_three_inv_gen (by omega)
  exact congrArg (addCharB ((n + 1) + k) (-((3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ * r)) * ·)
    (congrArg (addCharB (n + k)) (by
      dsimp only [c1]
      simp only [map_mul, map_neg, map_pow, map_natCast, hc3]))

private lemma liftedBallotSum_succ {t m n k : ℕ} (u : Fin k → Bool)
    (r : ZMod (2 ^ ((n + 1) + k))) :
    let c1 : ZMod (2 ^ ((n + 1) + k)) →+* ZMod (2 ^ (n + k)) :=
      ZMod.castHom (pow_dvd_pow 2 (by omega : n + k ≤ (n + 1) + k)) (ZMod (2 ^ (n + k)))
    liftedBallotSum t m (n + 1) k u r =
      (if 2 ^ (t + 1) < 3 ^ m then
        liftedBallotSum (t + 1) m n k u (c1 r)
      else 0) +
      (if 2 ^ (t + 1) < 3 ^ (m + 1) then
        addCharB ((n + 1) + k) (-((3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ * r)) *
          liftedBallotSum (t + 1) (m + 1) n k u (c1 ((3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ * r))
      else 0) := by
  intro c1
  unfold liftedBallotSum
  rw [ballotSum_succ]
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases h0 : 2 ^ (t + 1) < 3 ^ m
    · simp only [h0, ↓reduceIte]
      exact Finset.sum_congr rfl fun w _ => liftedTerm_false_eq u r w
    · simp only [h0, ↓reduceIte]
  · by_cases h1 : 2 ^ (t + 1) < 3 ^ (m + 1)
    · simp only [h1, ↓reduceIte]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => liftedTerm_true_eq u r w
    · simp only [h1, ↓reduceIte]

private lemma norm_liftedBallotNu_le_one {t m n k : ℕ} (hle : 2 ^ t ≤ 3 ^ m)
    (u : Fin k → Bool) (r : ZMod (2 ^ (n + k))) :
    ‖liftedBallotNu t m n k u r‖ ≤ 1 := by
  have hp : (0 : ℝ) < (ballotCount t m n : ℝ) := by exact_mod_cast ballotCount_pos_of_ge hle
  unfold liftedBallotNu liftedBallotSum
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le, div_le_one hp]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ => (norm_addCharB _ _).le).trans_eq (by simp [ballotCount]))

private lemma norm_liftedBallotSum_two_step_interior_le {t m n k : ℕ}
    (hint : 2 ^ (t + 1) < 3 ^ m) (u : Fin k → Bool) (r : ZMod (2 ^ ((n + 2) + k))) :
    let c2 : ZMod (2 ^ ((n + 2) + k)) →+* ZMod (2 ^ (n + k)) :=
      ZMod.castHom (pow_dvd_pow 2 (by omega : n + k ≤ (n + 2) + k)) (ZMod (2 ^ (n + k)))
    ‖liftedBallotSum t m (n + 2) k u r‖ ≤
      (if 2 ^ (t + 2) < 3 ^ m then ‖liftedBallotSum (t + 2) m n k u (c2 r)‖ else 0) +
      2 * |Real.cos (Real.pi * (((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ * r).val : ℝ) /
        ((2 ^ ((n + 2) + k) : ℕ) : ℝ))| *
        ‖liftedBallotSum (t + 2) (m + 1) n k u (c2 ((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ * r))‖ +
      ‖liftedBallotSum (t + 2) (m + 2) n k u (c2 ((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ ^ 2 * r))‖ := by
  intro c2
  let c1 : ZMod (2 ^ ((n + 2) + k)) →+* ZMod (2 ^ ((n + 1) + k)) :=
    ZMod.castHom (pow_dvd_pow 2 (by omega : (n + 1) + k ≤ (n + 2) + k)) (ZMod (2 ^ ((n + 1) + k)))
  let c0 : ZMod (2 ^ ((n + 1) + k)) →+* ZMod (2 ^ (n + k)) :=
    ZMod.castHom (pow_dvd_pow 2 (by omega : n + k ≤ (n + 1) + k)) (ZMod (2 ^ (n + k)))
  have hc_comp : ∀ x : ZMod (2 ^ ((n + 2) + k)), c0 (c1 x) = c2 x := fun x =>
    congrArg (fun f : ZMod (2 ^ ((n + 2) + k)) →+* ZMod (2 ^ (n + k)) => f x) (Subsingleton.elim (c0.comp c1) c2)
  have hc3_1 : ∀ x : ZMod (2 ^ ((n + 2) + k)),
      (3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ * c1 x = c1 ((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ * x) := fun x => by
    rw [map_mul]; congr 1
    have hmul : (3 : ZMod (2 ^ ((n + 1) + k))) * c1 ((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹) = 1 := by
      rw [show (3 : ZMod (2 ^ ((n + 1) + k))) = c1 3 from (map_ofNat _ 3).symm,
        ← map_mul, three_mul_inv_zmod, map_one]
    exact (zmod_inv_three_mul_left_cancel (by rw [hmul, three_mul_inv_zmod])).symm
  have h1 : 2 ^ (t + 2) < 3 ^ (m + 1) := by rw [show t + 2 = (t + 1) + 1 by omega, pow_succ, pow_succ]; omega
  have h2 : 2 ^ (t + 2) < 3 ^ (m + 2) := lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
  have hm1 : 2 ^ (t + 1) < 3 ^ (m + 1) := lt_of_lt_of_le hint (Nat.pow_le_pow_right (by decide) (by omega))
  rw [liftedBallotSum_succ, liftedBallotSum_succ, liftedBallotSum_succ]
  simp only [hint, hm1, h1, h2, ↓reduceIte]
  have hch_mid : addCharB ((n + 1) + k) (-((3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ * c1 r)) =
      addCharB ((n + 2) + k) (-(2 : ZMod (2 ^ ((n + 2) + k))) * ((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ * r)) := by
    rw [hc3_1, ← map_neg, show -(2 : ZMod (2 ^ ((n + 2) + k))) * ((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ * r) =
      (2 : ZMod (2 ^ ((n + 2) + k))) * (-((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ * r)) by ring]
    have hgen : ∀ (M : ℕ) (hM : M = ((n + 1) + k) + 1) (y : ZMod (2 ^ M)),
        addCharB M (2 * y) =
          addCharB ((n + 1) + k) (ZMod.castHom (pow_dvd_pow 2 (by omega : (n + 1) + k ≤ M)) (ZMod (2 ^ ((n + 1) + k))) y) := by
      rintro M rfl y; exact addCharB_two_mul_cast_eq ((n + 1) + k) y
    exact (hgen ((n + 2) + k) (by omega) (-((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ * r))).symm
  have hr_sq : c0 ((3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ * c1 ((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ * r)) =
      c2 ((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ ^ 2 * r) := by
    rw [hc3_1, hc_comp, sq, mul_assoc]
  have hcos : ‖addCharB ((n + 2) + k) (-(2 : ZMod (2 ^ ((n + 2) + k))) * ((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ * r)) +
      addCharB ((n + 2) + k) (-((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ * r))‖ =
      2 * |Real.cos (Real.pi * (((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ * r).val : ℝ) /
        ((2 ^ ((n + 2) + k) : ℕ) : ℝ))| := by
    have htr : ∀ (M : ℕ) (hM : M = (n + k) + 2) (x : ZMod (2 ^ M)),
        ‖addCharB M (-(2 : ZMod (2 ^ M)) * x) + addCharB M (-x)‖ =
          2 * |Real.cos (Real.pi * (x.val : ℝ) / ((2 ^ M : ℕ) : ℝ))| := by
      rintro M rfl x; exact norm_addCharB_neg_two_add_neg_eq_two_abs_cos (n + k) x
    exact htr ((n + 2) + k) (by omega) ((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ * r)
  set T0 : ℂ := if 2 ^ (t + 2) < 3 ^ m then liftedBallotSum (t + 2) m n k u (c2 r) else 0
  set Tmid : ℂ :=
    (addCharB ((n + 2) + k) (-(2 : ZMod (2 ^ ((n + 2) + k))) * ((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ * r)) +
      addCharB ((n + 2) + k) (-((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ * r))) *
      liftedBallotSum (t + 2) (m + 1) n k u (c2 ((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ * r))
  set T2 : ℂ :=
    addCharB ((n + 2) + k) (-((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ * r)) *
      (addCharB ((n + 1) + k) (-((3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ * c1 ((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ * r))) *
        liftedBallotSum (t + 2) (m + 2) n k u (c2 ((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ ^ 2 * r)))
  have heq_tot :
      ((if 2 ^ (t + 2) < 3 ^ m then liftedBallotSum (t + 2) m n k u (c0 (c1 r)) else 0) +
        addCharB ((n + 1) + k) (-((3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ * c1 r)) *
          liftedBallotSum (t + 2) (m + 1) n k u (c0 ((3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ * c1 r))) +
        addCharB ((n + 2) + k) (-((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ * r)) *
          (liftedBallotSum (t + 2) (m + 1) n k u (c0 (c1 ((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ * r))) +
            addCharB ((n + 1) + k) (-((3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ * c1 ((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ * r))) *
              liftedBallotSum (t + 2) (m + 2) n k u
                (c0 ((3 : ZMod (2 ^ ((n + 1) + k)))⁻¹ * c1 ((3 : ZMod (2 ^ ((n + 2) + k)))⁻¹ * r)))) =
      T0 + Tmid + T2 := by
    rw [hc_comp, hch_mid, hc3_1, hc_comp, hr_sq]; dsimp only [T0, Tmid, T2]; ring
  rw [heq_tot]
  calc ‖T0 + Tmid + T2‖
      ≤ ‖T0‖ + ‖Tmid‖ + ‖T2‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · dsimp only [T0]; split_ifs <;> simp
        · dsimp only [Tmid]; rw [norm_mul, hcos]
        · dsimp only [T2]; rw [norm_mul, norm_mul, norm_addCharB, norm_addCharB, one_mul, one_mul]

/-- Dedicated lifted-tail adaptive supermartingale weighting children by `ballotCount t₁ m₁ (L - t₁)`
and evaluating cosine phases at `L_eff - t₁` (`t_stop ≤ min L L_eff`). -/
def liftedBallotAdaptU2Stop (L L_eff t_stop t m r : ℕ) : ℝ :=
  if h : t + 16 ≤ t_stop ∧ t_stop ≤ L ∧ t_stop ≤ L_eff then
    let b := forcedOnes t m
    let t₁ := t + b
    let m₁ := m + b
    let t₂ := t₁ + 2
    let cnt := ballotCount t₁ m₁ (L - t₁)
    let d00 := if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0
    let d01 := ballotCount t₂ (m₁ + 1) (L - t₂)
    let d11 := ballotCount t₂ (m₁ + 2) (L - t₂)
    let c_val := |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) /
      ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|
    ((d00 : ℝ) / (cnt : ℝ)) * liftedBallotAdaptU2Stop L L_eff t_stop t₂ m₁ r +
      (2 * ((d01 : ℝ) / (cnt : ℝ)) * c_val) * liftedBallotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r +
      ((d11 : ℝ) / (cnt : ℝ)) * liftedBallotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 2) r
  else 1
termination_by t_stop - t
decreasing_by all_goals omega

lemma liftedBallotAdaptU2Stop_nonneg (L L_eff t_stop t m r : ℕ) :
    0 ≤ liftedBallotAdaptU2Stop L L_eff t_stop t m r := by
  unfold liftedBallotAdaptU2Stop
  split_ifs with h
  · have h0 := liftedBallotAdaptU2Stop_nonneg L L_eff t_stop (t + forcedOnes t m + 2) (m + forcedOnes t m) r
    have h1 := liftedBallotAdaptU2Stop_nonneg L L_eff t_stop (t + forcedOnes t m + 2) (m + forcedOnes t m + 1) r
    have h2 := liftedBallotAdaptU2Stop_nonneg L L_eff t_stop (t + forcedOnes t m + 2) (m + forcedOnes t m + 2) r
    positivity
  · norm_num
termination_by t_stop - t
decreasing_by all_goals omega

private lemma forced_step_lifted {L k v r : ℕ} (u : Fin k → Bool)
    (t m : ℕ) (hle : 2 ^ t ≤ 3 ^ m) (htL : t + forcedOnes t m ≤ L) :
    let b := forcedOnes t m
    ballotCount t m (L - t) = ballotCount (t + b) (m + b) (L - (t + b)) ∧
    ‖liftedBallotNu t m (L - t) k u
      (((2 ^ v : ℕ) : ZMod (2 ^ ((L - t) + k))) *
        ((3 : ZMod (2 ^ ((L - t) + k)))⁻¹ ^ m * (r : ZMod (2 ^ ((L - t) + k)))))‖ =
    ‖liftedBallotNu (t + b) (m + b) (L - (t + b)) k u
      (((2 ^ v : ℕ) : ZMod (2 ^ ((L - (t + b)) + k))) *
        ((3 : ZMod (2 ^ ((L - (t + b)) + k)))⁻¹ ^ (m + b) *
          (r : ZMod (2 ^ ((L - (t + b)) + k)))))‖ := by
  dsimp only
  have hrem : ∀ d t0 m0 : ℕ, (∀ i < d, ¬ (2 ^ (t0 + i + 1) < 3 ^ (m0 + i))) →
      2 ^ t0 ≤ 3 ^ m0 → t0 + d ≤ L →
      ballotCount t0 m0 (L - t0) = ballotCount (t0 + d) (m0 + d) (L - (t0 + d)) ∧
      ‖liftedBallotNu t0 m0 (L - t0) k u
        (((2 ^ v : ℕ) : ZMod (2 ^ ((L - t0) + k))) *
          ((3 : ZMod (2 ^ ((L - t0) + k)))⁻¹ ^ m0 * (r : ZMod (2 ^ ((L - t0) + k)))))‖ =
      ‖liftedBallotNu (t0 + d) (m0 + d) (L - (t0 + d)) k u
        (((2 ^ v : ℕ) : ZMod (2 ^ ((L - (t0 + d)) + k))) *
          ((3 : ZMod (2 ^ ((L - (t0 + d)) + k)))⁻¹ ^ (m0 + d) *
            (r : ZMod (2 ^ ((L - (t0 + d)) + k)))))‖ := by
    intro d
    induction d with
    | zero => intro t0 m0 _ _ _; simp
    | succ d ihd =>
        intro t0 m0 hdead hle0 hbound
        have h0d := hdead 0 (by omega)
        have h0a : 2 ^ (t0 + 1) < 3 ^ (m0 + 1) := by
          have h3pos : 0 < 3 ^ m0 := by positivity
          rw [pow_succ, pow_succ]; omega
        have hstep_len : L - t0 = (L - (t0 + 1)) + 1 := by omega
        have hcnt : ballotCount t0 m0 (L - t0) = ballotCount (t0 + 1) (m0 + 1) (L - (t0 + 1)) := by
          rw [hstep_len, ballotCount_succ]
          simp [show ¬ (2 ^ (t0 + 1) < 3 ^ m0) by simpa using h0d, h0a]
        have hsum_norm :
            ‖liftedBallotSum t0 m0 (L - t0) k u
              (((2 ^ v : ℕ) : ZMod (2 ^ ((L - t0) + k))) *
                ((3 : ZMod (2 ^ ((L - t0) + k)))⁻¹ ^ m0 * (r : ZMod (2 ^ ((L - t0) + k)))))‖ =
            ‖liftedBallotSum (t0 + 1) (m0 + 1) (L - (t0 + 1)) k u
              (((2 ^ v : ℕ) : ZMod (2 ^ ((L - (t0 + 1)) + k))) *
                ((3 : ZMod (2 ^ ((L - (t0 + 1)) + k)))⁻¹ ^ (m0 + 1) *
                  (r : ZMod (2 ^ ((L - (t0 + 1)) + k)))))‖ := by
          have hgen : ∀ (n1 : ℕ) (hn1 : L - t0 = n1 + 1),
              ‖liftedBallotSum t0 m0 (L - t0) k u
                (((2 ^ v : ℕ) : ZMod (2 ^ ((L - t0) + k))) *
                  ((3 : ZMod (2 ^ ((L - t0) + k)))⁻¹ ^ m0 * (r : ZMod (2 ^ ((L - t0) + k)))))‖ =
              ‖liftedBallotSum (t0 + 1) (m0 + 1) n1 k u
                (((2 ^ v : ℕ) : ZMod (2 ^ (n1 + k))) *
                  ((3 : ZMod (2 ^ (n1 + k)))⁻¹ ^ (m0 + 1) * (r : ZMod (2 ^ (n1 + k)))))‖ := by
            intro n1 hn1; rw [hn1, liftedBallotSum_succ]
            simp only [show ¬ (2 ^ (t0 + 1) < 3 ^ m0) by simpa using h0d, h0a, ↓reduceIte, zero_add]
            rw [norm_mul, norm_addCharB, one_mul]; congr 2
            have hc3 : ZMod.castHom (pow_dvd_pow 2 (by omega : n1 + k ≤ (n1 + 1) + k)) (ZMod (2 ^ (n1 + k)))
                ((3 : ZMod (2 ^ ((n1 + 1) + k)))⁻¹) = (3 : ZMod (2 ^ (n1 + k)))⁻¹ := by
              have hmul : (3 : ZMod (2 ^ (n1 + k))) *
                  ZMod.castHom (pow_dvd_pow 2 (by omega : n1 + k ≤ (n1 + 1) + k)) (ZMod (2 ^ (n1 + k)))
                    ((3 : ZMod (2 ^ ((n1 + 1) + k)))⁻¹) = 1 := by
                rw [show (3 : ZMod (2 ^ (n1 + k))) =
                  ZMod.castHom (pow_dvd_pow 2 (by omega : n1 + k ≤ (n1 + 1) + k)) (ZMod (2 ^ (n1 + k))) 3
                  from (map_ofNat _ 3).symm, ← map_mul, three_mul_inv_zmod, map_one]
              exact zmod_inv_three_mul_left_cancel (by rw [hmul, three_mul_inv_zmod])
            simp only [map_mul, map_pow, hc3, map_natCast, pow_succ']; ring
          exact hgen (L - (t0 + 1)) hstep_len
        have hnu_step :
            ‖liftedBallotNu t0 m0 (L - t0) k u
              (((2 ^ v : ℕ) : ZMod (2 ^ ((L - t0) + k))) *
                ((3 : ZMod (2 ^ ((L - t0) + k)))⁻¹ ^ m0 * (r : ZMod (2 ^ ((L - t0) + k)))))‖ =
            ‖liftedBallotNu (t0 + 1) (m0 + 1) (L - (t0 + 1)) k u
              (((2 ^ v : ℕ) : ZMod (2 ^ ((L - (t0 + 1)) + k))) *
                ((3 : ZMod (2 ^ ((L - (t0 + 1)) + k)))⁻¹ ^ (m0 + 1) *
                  (r : ZMod (2 ^ ((L - (t0 + 1)) + k)))))‖ := by
          unfold liftedBallotNu; rw [norm_div, norm_div, hsum_norm, hcnt]
        have ⟨hc_ih, hn_ih⟩ := ihd (t0 + 1) (m0 + 1)
          (fun i hi => by
            have := hdead (i + 1) (by omega)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
          h0a.le (by omega)
        rw [show t0 + 1 + d = t0 + (d + 1) by omega, show m0 + 1 + d = m0 + (d + 1) by omega] at hc_ih hn_ih
        exact ⟨hcnt.trans hc_ih, hnu_step.trans hn_ih⟩
  refine hrem (forcedOnes t m) t m ?_ hle htL
  intro i hi
  unfold forcedOnes at hi
  split_ifs at hi with f0 f1
  · omega
  · have : i = 0 := by omega
    subst this; simpa using f0
  · by_cases hi0 : i = 0
    · subst hi0; simpa using f0
    · have : i = 1 := by omega
      subst this; simpa [Nat.add_assoc] using f1

theorem norm_liftedBallotNu_le_liftedBallotAdaptU2Stop (L k L_eff t_stop v r : ℕ)
    (hL : L + k = L_eff + v) (u : Fin k → Bool) (t m : ℕ) (hle : 2 ^ t ≤ 3 ^ m) :
    ‖liftedBallotNu t m (L - t) k u
      (((2 ^ v : ℕ) : ZMod (2 ^ ((L - t) + k))) *
        ((3 : ZMod (2 ^ ((L - t) + k)))⁻¹ ^ m * (r : ZMod (2 ^ ((L - t) + k)))))‖ ≤
    liftedBallotAdaptU2Stop L L_eff t_stop t m r := by
  unfold liftedBallotAdaptU2Stop
  split_ifs with h
  · dsimp only
    set b := forcedOnes t m
    set t₁ := t + b
    set m₁ := m + b
    set t₂ := t₁ + 2
    have hb := forcedOnes_le_two t m
    have hint : 2 ^ (t₁ + 1) < 3 ^ m₁ := forcedOnes_interior hle
    have ⟨_, hnu_f⟩ := forced_step_lifted (L := L) (k := k) (v := v) (r := r)
      u t m hle (by omega)
    rw [hnu_f]
    set n0 : ℕ := L - t₂
    have hlen : L - t₁ = n0 + 2 := by omega
    set r_cur : ZMod (2 ^ ((n0 + 2) + k)) :=
      ((2 ^ v : ℕ) : ZMod (2 ^ ((n0 + 2) + k))) *
        ((3 : ZMod (2 ^ ((n0 + 2) + k)))⁻¹ ^ m₁ * (r : ZMod (2 ^ ((n0 + 2) + k))))
    let c2 : ZMod (2 ^ ((n0 + 2) + k)) →+* ZMod (2 ^ (n0 + k)) :=
      ZMod.castHom (pow_dvd_pow 2 (by omega : n0 + k ≤ (n0 + 2) + k)) (ZMod (2 ^ (n0 + k)))
    have hc2_r : ∀ a : ℕ, c2 ((3 : ZMod (2 ^ ((n0 + 2) + k)))⁻¹ ^ a * r_cur) =
        ((2 ^ v : ℕ) : ZMod (2 ^ (n0 + k))) *
          ((3 : ZMod (2 ^ (n0 + k)))⁻¹ ^ (m₁ + a) * (r : ZMod (2 ^ (n0 + k)))) := fun a => by
      have hc3 : c2 ((3 : ZMod (2 ^ ((n0 + 2) + k)))⁻¹) = (3 : ZMod (2 ^ (n0 + k)))⁻¹ := by
        have hmul : (3 : ZMod (2 ^ (n0 + k))) * c2 ((3 : ZMod (2 ^ ((n0 + 2) + k)))⁻¹) = 1 := by
          rw [show (3 : ZMod (2 ^ (n0 + k))) = c2 3 from (map_ofNat _ 3).symm,
            ← map_mul, three_mul_inv_zmod, map_one]
        exact zmod_inv_three_mul_left_cancel (by rw [hmul, three_mul_inv_zmod])
      dsimp only [r_cur]; simp only [map_mul, map_pow, hc3, map_natCast, pow_add]; ring
    have hcos_eq : |Real.cos (Real.pi * (((3 : ZMod (2 ^ ((n0 + 2) + k)))⁻¹ * r_cur).val : ℝ) /
          ((2 ^ ((n0 + 2) + k) : ℕ) : ℝ))| =
        |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))| := by
      have hgen : ∀ (M : ℕ) (hM : M = (L_eff - t₁) + v),
          |Real.cos (Real.pi *
            (((3 : ZMod (2 ^ M))⁻¹ *
              (((2 ^ v : ℕ) : ZMod (2 ^ M)) *
                ((3 : ZMod (2 ^ M))⁻¹ ^ m₁ * (r : ZMod (2 ^ M))))).val : ℝ) /
            ((2 ^ M : ℕ) : ℝ))| =
          |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))| := by
        rintro M rfl; exact norm_cos_two_pow_mul_eq (L_eff - t₁) v m₁ r
      exact hgen ((n0 + 2) + k) (by omega)
    have h2step := norm_liftedBallotSum_two_step_interior_le hint u r_cur
    have hcnt_pos : (0 : ℝ) < (ballotCount t₁ m₁ (n0 + 2) : ℝ) := by
      exact_mod_cast ballotCount_pos_of_ge
        (le_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega : t₁ < t₁ + 1)) hint.le))
    have hle_m1 : 2 ^ t₂ ≤ 3 ^ (m₁ + 1) := by
      have : 2 ^ t₂ < 3 ^ (m₁ + 1) := by rw [show t₂ = (t₁ + 1) + 1 by omega, pow_succ, pow_succ]; omega
      exact this.le
    have hle_m2 : 2 ^ t₂ ≤ 3 ^ (m₁ + 2) := le_trans hle_m1 (Nat.pow_le_pow_right (by decide) (by omega))
    have hstep_nu : ‖liftedBallotNu t₁ m₁ (n0 + 2) k u r_cur‖ ≤
        ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ n0 else 0 : ℕ) : ℝ) /
          (ballotCount t₁ m₁ (n0 + 2) : ℝ) *
          (if 2 ^ t₂ < 3 ^ m₁ then ‖liftedBallotNu t₂ m₁ n0 k u (c2 r_cur)‖ else 0) +
        (2 * ((ballotCount t₂ (m₁ + 1) n0 : ℝ) / (ballotCount t₁ m₁ (n0 + 2) : ℝ)) *
          |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
          ‖liftedBallotNu t₂ (m₁ + 1) n0 k u (c2 ((3 : ZMod (2 ^ ((n0 + 2) + k)))⁻¹ * r_cur))‖ +
        (ballotCount t₂ (m₁ + 2) n0 : ℝ) / (ballotCount t₁ m₁ (n0 + 2) : ℝ) *
          ‖liftedBallotNu t₂ (m₁ + 2) n0 k u (c2 ((3 : ZMod (2 ^ ((n0 + 2) + k)))⁻¹ ^ 2 * r_cur))‖ := by
      unfold liftedBallotNu
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _), div_le_iff₀ hcnt_pos]
      rw [hcos_eq] at h2step
      have ht0 : (if 2 ^ t₂ < 3 ^ m₁ then ‖liftedBallotSum t₂ m₁ n0 k u (c2 r_cur)‖ else 0) =
          ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ n0 else 0 : ℕ) : ℝ) *
            (if 2 ^ t₂ < 3 ^ m₁ then ‖liftedBallotSum t₂ m₁ n0 k u (c2 r_cur)‖ / (ballotCount t₂ m₁ n0 : ℝ) else 0) := by
        split_ifs with ha
        · have hp : (ballotCount t₂ m₁ n0 : ℝ) ≠ 0 := by exact_mod_cast (ballotCount_pos_of_ge ha.le).ne'
          field_simp [hp]
        · simp
      have ht1 : ‖liftedBallotSum t₂ (m₁ + 1) n0 k u (c2 ((3 : ZMod (2 ^ ((n0 + 2) + k)))⁻¹ * r_cur))‖ =
          (ballotCount t₂ (m₁ + 1) n0 : ℝ) *
            (‖liftedBallotSum t₂ (m₁ + 1) n0 k u (c2 ((3 : ZMod (2 ^ ((n0 + 2) + k)))⁻¹ * r_cur))‖ /
              (ballotCount t₂ (m₁ + 1) n0 : ℝ)) := by
        have hp : (ballotCount t₂ (m₁ + 1) n0 : ℝ) ≠ 0 := by exact_mod_cast (ballotCount_pos_of_ge hle_m1).ne'
        field_simp [hp]
      have ht2 : ‖liftedBallotSum t₂ (m₁ + 2) n0 k u (c2 ((3 : ZMod (2 ^ ((n0 + 2) + k)))⁻¹ ^ 2 * r_cur))‖ =
          (ballotCount t₂ (m₁ + 2) n0 : ℝ) *
            (‖liftedBallotSum t₂ (m₁ + 2) n0 k u (c2 ((3 : ZMod (2 ^ ((n0 + 2) + k)))⁻¹ ^ 2 * r_cur))‖ /
              (ballotCount t₂ (m₁ + 2) n0 : ℝ)) := by
        have hp : (ballotCount t₂ (m₁ + 2) n0 : ℝ) ≠ 0 := by exact_mod_cast (ballotCount_pos_of_ge hle_m2).ne'
        field_simp [hp]
      simp_rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      refine h2step.trans_eq ?_
      rw [ht0, ht1, ht2]; field_simp [ne_of_gt hcnt_pos]
    have hih0 : (if 2 ^ t₂ < 3 ^ m₁ then ‖liftedBallotNu t₂ m₁ n0 k u (c2 r_cur)‖ else 0) ≤
        liftedBallotAdaptU2Stop L L_eff t_stop t₂ m₁ r := by
      split_ifs with ha
      · have h0 := norm_liftedBallotNu_le_liftedBallotAdaptU2Stop L k L_eff t_stop v r hL u t₂ m₁ ha.le
        have := hc2_r 0; simp only [pow_zero, one_mul, add_zero] at this; rwa [← this] at h0
      · exact liftedBallotAdaptU2Stop_nonneg L L_eff t_stop t₂ m₁ r
    have hih1 : ‖liftedBallotNu t₂ (m₁ + 1) n0 k u (c2 ((3 : ZMod (2 ^ ((n0 + 2) + k)))⁻¹ * r_cur))‖ ≤
        liftedBallotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r := by
      have h1 := norm_liftedBallotNu_le_liftedBallotAdaptU2Stop L k L_eff t_stop v r hL u t₂ (m₁ + 1) hle_m1
      have := hc2_r 1; simp only [pow_one] at this; rwa [← this] at h1
    have hih2 : ‖liftedBallotNu t₂ (m₁ + 2) n0 k u (c2 ((3 : ZMod (2 ^ ((n0 + 2) + k)))⁻¹ ^ 2 * r_cur))‖ ≤
        liftedBallotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 2) r := by
      have h2 := norm_liftedBallotNu_le_liftedBallotAdaptU2Stop L k L_eff t_stop v r hL u t₂ (m₁ + 2) hle_m2
      rwa [← hc2_r 2] at h2
    have hrw_len : ‖liftedBallotNu t₁ m₁ (L - t₁) k u
        (((2 ^ v : ℕ) : ZMod (2 ^ ((L - t₁) + k))) *
          ((3 : ZMod (2 ^ ((L - t₁) + k)))⁻¹ ^ m₁ * (r : ZMod (2 ^ ((L - t₁) + k)))))‖ =
        ‖liftedBallotNu t₁ m₁ (n0 + 2) k u r_cur‖ := by
      have hgen : ∀ (M : ℕ) (hM : M = n0 + 2),
          ‖liftedBallotNu t₁ m₁ M k u (((2 ^ v : ℕ) : ZMod (2 ^ (M + k))) *
            ((3 : ZMod (2 ^ (M + k)))⁻¹ ^ m₁ * (r : ZMod (2 ^ (M + k)))))‖ =
          ‖liftedBallotNu t₁ m₁ (n0 + 2) k u r_cur‖ := by rintro M rfl; rfl
      exact hgen (L - t₁) hlen
    rw [hrw_len]
    refine hstep_nu.trans ?_
    have hbc_eq : ballotCount t₁ m₁ (L - t₁) = ballotCount t₁ m₁ (n0 + 2) := congrArg (ballotCount t₁ m₁) hlen
    rw [hbc_eq]
    linarith [mul_le_mul_of_nonneg_left hih0 (by positivity : 0 ≤ ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ n0 else 0 : ℕ) : ℝ) / (ballotCount t₁ m₁ (n0 + 2) : ℝ)),
      mul_le_mul_of_nonneg_left hih1 (by positivity : 0 ≤ 2 * ((ballotCount t₂ (m₁ + 1) n0 : ℝ) / (ballotCount t₁ m₁ (n0 + 2) : ℝ)) * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|),
      mul_le_mul_of_nonneg_left hih2 (by positivity : 0 ≤ (ballotCount t₂ (m₁ + 2) n0 : ℝ) / (ballotCount t₁ m₁ (n0 + 2) : ℝ))]
  · exact norm_liftedBallotNu_le_one hle u _
termination_by t_stop - t
decreasing_by all_goals omega

end

end CollatzAnalytic.LiftedTailSupermartingaleBase

/- APAF Bioinformatics | LiftedTailSupermartingaleBase.lean | Approved | 2026-12-20 -/
