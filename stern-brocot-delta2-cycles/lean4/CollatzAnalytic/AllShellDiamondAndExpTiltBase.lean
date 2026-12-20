/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase
import CollatzAnalytic.FreeDepthUniqueLiftCardBase
import CollatzAnalytic.UnconditionalExponentialDensityOneDecayBase
import CollatzAnalytic.UniversalAllFrequencySpectralGapAndMellinBase

/-!
# All-Conductor-Shell Diamond Supermartingale & Exponential-Tilt Bound (`#610` Base 1A)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`) on the actual
unweighted Collatz strict-ballot tree `C_L`:
1. `norm_ballotNu_conductor_shell_le_pow_minLoudFree6`: for every `l ≤ L` and `r₀ : ℕ`,
   `‖ballotNu 0 0 L (2^(L - l) * r₀)‖ ≤ lambdaFree6 ^ minLoudFree6 r₀ 0 0 l`.
2. `freeExceptionalSet_card_le_exp_tilt`: for all `8 ≤ L`, `1 ≤ K`, `4 * K ≤ L`,
   `|freeExceptionalSet L K| ≤ 2^11 * L * (1024 * L^2 / K^2)^K`.
-/

namespace CollatzAnalytic.AllShellDiamondAndExpTiltBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.PascalPhysicalSupermartingaleAndQuietForcingBase
open CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase
open CollatzAnalytic.FreeDepthUniqueLiftCardBase
open CollatzAnalytic.UnconditionalExponentialDensityOneDecayBase

/-! ## 1. All-Conductor-Shell Scale Invariance & Free-Depth Diamond Bound -/

private lemma castHom_inv_three_pow_mul_le {n m : ℕ} (h : n ≤ m) (k r : ℕ) :
    ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ n))
      ((3 : ZMod (2 ^ m))⁻¹ ^ k * (r : ZMod (2 ^ m))) =
    (3 : ZMod (2 ^ n))⁻¹ ^ k * (r : ZMod (2 ^ n)) := by
  have hc_inv : ∀ d : ℕ,
      ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right n d)) (ZMod (2 ^ n))
        ((3 : ZMod (2 ^ (n + d)))⁻¹) = (3 : ZMod (2 ^ n))⁻¹ := by
    intro d
    induction d with
    | zero =>
        exact congrArg (fun f : ZMod (2 ^ n) →+* ZMod (2 ^ n) => f ((3 : ZMod (2 ^ n))⁻¹))
          (Subsingleton.elim
            (ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right n 0)) (ZMod (2 ^ n)))
            (RingHom.id _))
    | succ d ih =>
        let c1 : ZMod (2 ^ (n + d + 1)) →+* ZMod (2 ^ (n + d)) :=
          ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (n + d))) (ZMod (2 ^ (n + d)))
        let c0 : ZMod (2 ^ (n + d)) →+* ZMod (2 ^ n) :=
          ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right n d)) (ZMod (2 ^ n))
        have hcomp : c0.comp c1 =
            ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n + (d + 1))) (ZMod (2 ^ n)) :=
          Subsingleton.elim _ _
        rw [← hcomp, RingHom.comp_apply, castHom_three_inv, ih]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [map_mul, map_pow, hc_inv d, map_natCast]

private lemma nodeU_scale_ratio (b s m r₀ : ℕ) :
    (((3 : ZMod (2 ^ (b + s)))⁻¹ ^ (m + 1) *
        ((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (b + s)))).val : ℝ) / ((2 ^ (b + s) : ℕ) : ℝ) =
      (nodeU b m r₀ : ℝ) / ((2 ^ b : ℕ) : ℝ) := by
  have hch_eq : (3 : ZMod (2 ^ (b + s)))⁻¹ ^ (m + 1) * (r₀ : ZMod (2 ^ (b + s))) =
      (3 : ZMod (2 ^ (b + s)))⁻¹ ^ (m + 1) * (r₀ : ZMod (2 ^ (b + s))) := rfl
  have : NeZero (2 ^ (b + s)) := ⟨by positivity⟩
  have : NeZero (2 ^ b) := ⟨by positivity⟩
  set uBig : ℕ := ((3 : ZMod (2 ^ (b + s)))⁻¹ ^ (m + 1) * (r₀ : ZMod (2 ^ (b + s)))).val
  have hcast_eq : (uBig % 2 ^ b : ℕ) = nodeU b m r₀ := by
    have hch := castHom_inv_three_pow_mul_le (Nat.le_add_right b s) (m + 1) r₀
    have hv := congrArg ZMod.val hch
    have hleft : (ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right b s)) (ZMod (2 ^ b))
        ((3 : ZMod (2 ^ (b + s)))⁻¹ ^ (m + 1) * (r₀ : ZMod (2 ^ (b + s))))).val = uBig % 2 ^ b := by
      conv_lhs =>
        rw [← ZMod.natCast_zmod_val ((3 : ZMod (2 ^ (b + s)))⁻¹ ^ (m + 1) * (r₀ : ZMod (2 ^ (b + s))))]
      rw [map_natCast, ZMod.val_natCast]
    rw [hleft] at hv
    simpa only [nodeU, show 1 + m = m + 1 by omega] using hv
  have hval_eq :
      ((3 : ZMod (2 ^ (b + s)))⁻¹ ^ (m + 1) *
        ((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (b + s)))).val = 2 ^ s * (uBig % 2 ^ b) := by
    have hmul : (3 : ZMod (2 ^ (b + s)))⁻¹ ^ (m + 1) *
        ((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (b + s))) = ((2 ^ s * uBig : ℕ) : ZMod (2 ^ (b + s))) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [hmul, ZMod.val_natCast, pow_add, mul_comm (2 ^ b) (2 ^ s), Nat.mul_mod_mul_left]
  rw [hval_eq, hcast_eq]
  have hpow : ((2 ^ (b + s) : ℕ) : ℝ) = ((2 ^ s : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ) := by
    rw [pow_add]; push_cast; ring
  rw [Nat.cast_mul, hpow]
  field_simp [show ((2 ^ s : ℕ) : ℝ) ≠ 0 by positivity, show ((2 ^ b : ℕ) : ℝ) ≠ 0 by positivity]

/-- All-conductor-shell free-depth `D = 2` Pascal diamond supermartingale. -/
def freeDiamondU2Shell (r₀ s : ℕ) : ℕ → ℕ → ℕ → ℝ
  | t, m, 0 => (ballotCount t m s : ℝ)
  | t, m, 1 =>
      (if 2 ^ (t + 1) < 3 ^ m then (ballotCount (t + 1) m s : ℝ) else 0) +
      (if 2 ^ (t + 1) < 3 ^ (m + 1) then (ballotCount (t + 1) (m + 1) s : ℝ) else 0)
  | t, m, rem + 2 =>
      if 2 ≤ t ∧ 6 ≤ rem + 2 ∧ isFreeDepth t = true ∧ 2 ^ (t + 1) < 3 ^ m then
        (if 2 ^ (t + 2) < 3 ^ m then freeDiamondU2Shell r₀ s (t + 2) m rem else 0) +
        2 * |Real.cos (Real.pi * (nodeU (rem + 2) m r₀ : ℝ) / ((2 ^ (rem + 2) : ℕ) : ℝ))| *
          freeDiamondU2Shell r₀ s (t + 2) (m + 1) rem +
        freeDiamondU2Shell r₀ s (t + 2) (m + 2) rem
      else
        (if 2 ^ (t + 1) < 3 ^ m then freeDiamondU2Shell r₀ s (t + 1) m (rem + 1) else 0) +
        (if 2 ^ (t + 1) < 3 ^ (m + 1) then freeDiamondU2Shell r₀ s (t + 1) (m + 1) (rem + 1) else 0)

/-- Fourier upper bound on conductor shell `2^l`: `‖ballotFourierSum‖ ≤ freeDiamondU2Shell`. -/
theorem norm_ballotFourierSum_shell_le_freeDiamondU2Shell (r₀ s : ℕ) :
    ∀ rem t m : ℕ,
      ‖ballotFourierSum t m (s + rem)
        ((3 : ZMod (2 ^ (s + rem)))⁻¹ ^ m * ((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (s + rem))))‖ ≤
        freeDiamondU2Shell r₀ s t m rem := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
      intro t m
      cases rem with
      | zero =>
          simp only [freeDiamondU2Shell]
          exact norm_ballotFourierSum_le_card t m s _
      | succ rem1 =>
          cases rem1 with
          | zero =>
              rw [ballotFourierSum_succ]
              simp only [freeDiamondU2Shell]
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · split_ifs
                · exact norm_ballotFourierSum_le_card (t + 1) m s _
                · simp
              · split_ifs
                · rw [norm_mul, norm_addCharB, one_mul]
                  exact norm_ballotFourierSum_le_card (t + 1) (m + 1) s _
                · simp
          | succ rem2 =>
              simp only [freeDiamondU2Shell]
              by_cases hcond : 2 ≤ t ∧ 6 ≤ rem2 + 2 ∧ isFreeDepth t = true ∧ 2 ^ (t + 1) < 3 ^ m
              · rw [ite_eq_left hcond]
                set rArg : ZMod (2 ^ (s + rem2 + 2)) :=
                  (3 : ZMod (2 ^ (s + rem2 + 2)))⁻¹ ^ m *
                    ((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (s + rem2 + 2)))
                have hstep := norm_ballotFourierSum_two_step_interior_le hcond.2.2.2 rArg
                have hnode :
                    (((3 : ZMod (2 ^ (s + rem2 + 2)))⁻¹ * rArg).val : ℝ) /
                      ((2 ^ (s + rem2 + 2) : ℕ) : ℝ) =
                    (nodeU (rem2 + 2) m r₀ : ℝ) / ((2 ^ (rem2 + 2) : ℕ) : ℝ) := by
                  have hmul : (3 : ZMod (2 ^ (s + rem2 + 2)))⁻¹ * rArg =
                      (3 : ZMod (2 ^ (s + rem2 + 2)))⁻¹ ^ (m + 1) *
                        ((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (s + rem2 + 2))) := by
                    dsimp only [rArg]; rw [pow_succ']; ring
                  rw [hmul]
                  have hrat := nodeU_scale_ratio (rem2 + 2) s m r₀
                  have heq_n : rem2 + 2 + s = s + rem2 + 2 := by omega
                  revert hrat; rw [heq_n]; exact id
                have hcast1 : ZMod.castHom (pow_dvd_pow 2 (by omega : s + rem2 ≤ s + rem2 + 2))
                    (ZMod (2 ^ (s + rem2))) ((3 : ZMod (2 ^ (s + rem2 + 2)))⁻¹ * rArg) =
                    (3 : ZMod (2 ^ (s + rem2)))⁻¹ ^ (m + 1) *
                      ((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (s + rem2))) := by
                  rw [show (3 : ZMod (2 ^ (s + rem2 + 2)))⁻¹ * rArg =
                      (3 : ZMod (2 ^ (s + rem2 + 2)))⁻¹ ^ (m + 1) *
                        ((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (s + rem2 + 2))) by
                        dsimp only [rArg]; rw [pow_succ']; ring]
                  exact castHom_inv_three_pow_mul_le (by omega) (m + 1) (2 ^ s * r₀)
                have hcast2 : ZMod.castHom (pow_dvd_pow 2 (by omega : s + rem2 ≤ s + rem2 + 2))
                    (ZMod (2 ^ (s + rem2))) ((3 : ZMod (2 ^ (s + rem2 + 2)))⁻¹ ^ 2 * rArg) =
                    (3 : ZMod (2 ^ (s + rem2)))⁻¹ ^ (m + 2) *
                      ((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (s + rem2))) := by
                  rw [show (3 : ZMod (2 ^ (s + rem2 + 2)))⁻¹ ^ 2 * rArg =
                      (3 : ZMod (2 ^ (s + rem2 + 2)))⁻¹ ^ (m + 2) *
                        ((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (s + rem2 + 2))) by
                        dsimp only [rArg]; rw [pow_add]; ring]
                  exact castHom_inv_three_pow_mul_le (by omega) (m + 2) (2 ^ s * r₀)
                have hcast0 : ZMod.castHom (pow_dvd_pow 2 (by omega : s + rem2 ≤ s + rem2 + 2))
                    (ZMod (2 ^ (s + rem2))) rArg =
                    (3 : ZMod (2 ^ (s + rem2)))⁻¹ ^ m *
                      ((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (s + rem2))) :=
                  castHom_inv_three_pow_mul_le (by omega) m (2 ^ s * r₀)
                have harg_eq : Real.pi * (((3 : ZMod (2 ^ (s + rem2 + 2)))⁻¹ * rArg).val : ℝ) /
                    ((2 ^ (s + rem2 + 2) : ℕ) : ℝ) =
                    Real.pi * (nodeU (rem2 + 2) m r₀ : ℝ) / ((2 ^ (rem2 + 2) : ℕ) : ℝ) := by
                  rw [mul_div_assoc, hnode, ← mul_div_assoc]
                change _ ≤ _ at hstep
                rw [harg_eq] at hstep
                simp only [hcast0, hcast1, hcast2] at hstep
                have h0_ih := ih rem2 (by omega) (t + 2) m
                have h1_ih := ih rem2 (by omega) (t + 2) (m + 1)
                have h2_ih := ih rem2 (by omega) (t + 2) (m + 2)
                have hc_nn : 0 ≤ 2 * |Real.cos (Real.pi * (nodeU (rem2 + 2) m r₀ : ℝ) /
                    ((2 ^ (rem2 + 2) : ℕ) : ℝ))| := by positivity
                have h0_bd : (if 2 ^ (t + 2) < 3 ^ m then
                      ‖ballotFourierSum (t + 2) m (s + rem2)
                        ((3 : ZMod (2 ^ (s + rem2)))⁻¹ ^ m * ((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (s + rem2))))‖
                      else 0) ≤
                    (if 2 ^ (t + 2) < 3 ^ m then freeDiamondU2Shell r₀ s (t + 2) m rem2 else 0) := by
                  split_ifs
                  · exact h0_ih
                  · exact le_rfl
                change ‖ballotFourierSum t m (s + rem2 + 2) rArg‖ ≤ _
                nlinarith only [hstep, h0_bd, h1_ih, h2_ih, hc_nn]
              · rw [ite_eq_right hcond]
                have hstep := ballotFourierSum_succ t m (s + (rem2 + 1))
                  ((3 : ZMod (2 ^ (s + (rem2 + 1) + 1)))⁻¹ ^ m *
                    ((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (s + (rem2 + 1) + 1))))
                set rArg : ZMod (2 ^ (s + (rem2 + 1) + 1)) :=
                  (3 : ZMod (2 ^ (s + (rem2 + 1) + 1)))⁻¹ ^ m *
                    ((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (s + (rem2 + 1) + 1)))
                have hcast0 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (s + (rem2 + 1))))
                    (ZMod (2 ^ (s + (rem2 + 1)))) rArg =
                    (3 : ZMod (2 ^ (s + (rem2 + 1))))⁻¹ ^ m *
                      ((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (s + (rem2 + 1)))) :=
                  castHom_inv_three_pow_mul_le (Nat.le_succ _) m (2 ^ s * r₀)
                have hcast1 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (s + (rem2 + 1))))
                    (ZMod (2 ^ (s + (rem2 + 1)))) ((3 : ZMod (2 ^ (s + (rem2 + 1) + 1)))⁻¹ * rArg) =
                    (3 : ZMod (2 ^ (s + (rem2 + 1))))⁻¹ ^ (m + 1) *
                      ((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (s + (rem2 + 1)))) := by
                  rw [show (3 : ZMod (2 ^ (s + (rem2 + 1) + 1)))⁻¹ * rArg =
                      (3 : ZMod (2 ^ (s + (rem2 + 1) + 1)))⁻¹ ^ (m + 1) *
                        ((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (s + (rem2 + 1) + 1))) by
                        dsimp only [rArg]; rw [pow_succ']; ring]
                  exact castHom_inv_three_pow_mul_le (Nat.le_succ _) (m + 1) (2 ^ s * r₀)
                have h0_ih := ih (rem2 + 1) (by omega) (t + 1) m
                have h1_ih := ih (rem2 + 1) (by omega) (t + 1) (m + 1)
                change ‖ballotFourierSum t m (s + (rem2 + 1) + 1) rArg‖ ≤ _
                rw [hstep]
                refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
                · split_ifs
                  · rw [hcast0]; exact h0_ih
                  · simp
                · split_ifs
                  · rw [norm_mul, norm_addCharB, one_mul, hcast1]; exact h1_ih
                  · simp

/-- Supermartingale contraction on shell `2^l` reusing `#609`'s `minLoudFree6`. -/
theorem freeDiamondU2Shell_le_pow_minLoudFree6 (r₀ s : ℕ) :
    ∀ rem t m : ℕ, 2 ^ t ≤ 3 ^ m →
      freeDiamondU2Shell r₀ s t m rem ≤
        lambdaFree6 ^ minLoudFree6 r₀ t m rem * (ballotCount t m (rem + s) : ℝ) := by
  have hlam_pos : 0 < lambdaFree6 := by unfold lambdaFree6; norm_num
  have hlam_le1 : lambdaFree6 ≤ 1 := by unfold lambdaFree6; norm_num
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
      intro t m hle
      cases rem with
      | zero => simp [freeDiamondU2Shell, minLoudFree6]
      | succ rem1 =>
          cases rem1 with
          | zero =>
              simp only [freeDiamondU2Shell, minLoudFree6, pow_zero, one_mul]
              rw [show (1 : ℕ) + s = s + 1 by omega, ballotCount_succ]
              push_cast; rfl
          | succ rem2 =>
              simp only [freeDiamondU2Shell, minLoudFree6]
              have hrw_tot : rem2 + 2 + s = (rem2 + s) + 2 := by omega
              by_cases hcond : 2 ≤ t ∧ 6 ≤ rem2 + 2 ∧ isFreeDepth t = true ∧ 2 ^ (t + 1) < 3 ^ m
              · rw [ite_eq_left hcond, ite_eq_left hcond]
                have h1 : 2 ^ (t + 2) < 3 ^ (m + 1) := by
                  calc 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by rw [pow_succ']
                    _ < 2 * 3 ^ m := Nat.mul_lt_mul_of_pos_left hcond.2.2.2 (by decide)
                    _ < 3 * 3 ^ m := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
                    _ = 3 ^ (m + 1) := by rw [pow_succ']
                have h2 : 2 ^ (t + 2) < 3 ^ (m + 2) :=
                  lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
                have hih1 := ih rem2 (by omega) (t + 2) (m + 1) (le_of_lt h1)
                have hih2 := ih rem2 (by omega) (t + 2) (m + 2) (le_of_lt h2)
                set ml := min
                  (if 2 ^ (t + 2) < 3 ^ m then minLoudFree6 r₀ (t + 2) m rem2
                    else minLoudFree6 r₀ (t + 2) (m + 1) rem2)
                  (min (minLoudFree6 r₀ (t + 2) (m + 1) rem2) (minLoudFree6 r₀ (t + 2) (m + 2) rem2))
                have hpow_le : ∀ a : ℕ, ml ≤ a → lambdaFree6 ^ a ≤ lambdaFree6 ^ ml := fun a ha =>
                  pow_le_pow_of_le_one hlam_pos.le hlam_le1 ha
                have hb0 : (if 2 ^ (t + 2) < 3 ^ m then freeDiamondU2Shell r₀ s (t + 2) m rem2 else 0) ≤
                    lambdaFree6 ^ ml * (if 2 ^ (t + 2) < 3 ^ m
                      then (ballotCount (t + 2) m (rem2 + s) : ℝ) else 0) := by
                  split_ifs with h0
                  · have hih0 := ih rem2 (by omega) (t + 2) m (le_of_lt h0)
                    have hml0 : ml ≤ minLoudFree6 r₀ (t + 2) m rem2 := by dsimp only [ml]; simp [h0]
                    exact hih0.trans (mul_le_mul_of_nonneg_right (hpow_le _ hml0) (Nat.cast_nonneg _))
                  · simp
                have hb1 : freeDiamondU2Shell r₀ s (t + 2) (m + 1) rem2 ≤
                    lambdaFree6 ^ ml * (ballotCount (t + 2) (m + 1) (rem2 + s) : ℝ) :=
                  hih1.trans (mul_le_mul_of_nonneg_right
                    (hpow_le _ (le_trans (min_le_right _ _) (min_le_left _ _))) (Nat.cast_nonneg _))
                have hb2 : freeDiamondU2Shell r₀ s (t + 2) (m + 2) rem2 ≤
                    lambdaFree6 ^ ml * (ballotCount (t + 2) (m + 2) (rem2 + s) : ℝ) :=
                  hih2.trans (mul_le_mul_of_nonneg_right
                    (hpow_le _ (le_trans (min_le_right _ _) (min_le_right _ _))) (Nat.cast_nonneg _))
                have hcnt_r : (ballotCount t m (rem2 + 2 + s) : ℝ) =
                    (if 2 ^ (t + 2) < 3 ^ m then (ballotCount (t + 2) m (rem2 + s) : ℝ) else 0) +
                    2 * (ballotCount (t + 2) (m + 1) (rem2 + s) : ℝ) +
                    (ballotCount (t + 2) (m + 2) (rem2 + s) : ℝ) := by
                  rw [hrw_tot]; exact_mod_cast ballotCount_two_step_interior (n := rem2 + s) hcond.2.2.2
                have hmid_lb : (ballotCount t m (rem2 + 2 + s) : ℝ) ≤
                    11 * (ballotCount (t + 2) (m + 1) (rem2 + s) : ℝ) := by
                  rw [hrw_tot]; exact_mod_cast ballotCount_le_eleven_mul_mid (n := rem2 + s) hcond.2.2.2
                set c_mid : ℝ := (ballotCount (t + 2) (m + 1) (rem2 + s) : ℝ)
                set c_tot : ℝ := (ballotCount t m (rem2 + 2 + s) : ℝ)
                set cs : ℝ := |Real.cos (Real.pi * (nodeU (rem2 + 2) m r₀ : ℝ) / ((2 ^ (rem2 + 2) : ℕ) : ℝ))|
                have hcs_nn : 0 ≤ cs := abs_nonneg _
                have hcomb : (if 2 ^ (t + 2) < 3 ^ m then freeDiamondU2Shell r₀ s (t + 2) m rem2 else 0) +
                    2 * cs * freeDiamondU2Shell r₀ s (t + 2) (m + 1) rem2 +
                    freeDiamondU2Shell r₀ s (t + 2) (m + 2) rem2 ≤
                    lambdaFree6 ^ ml * (c_tot - 2 * (1 - cs) * c_mid) := by
                  have hlin : lambdaFree6 ^ ml * (c_tot - 2 * (1 - cs) * c_mid) =
                      lambdaFree6 ^ ml * (if 2 ^ (t + 2) < 3 ^ m
                        then (ballotCount (t + 2) m (rem2 + s) : ℝ) else 0) +
                      2 * cs * (lambdaFree6 ^ ml * c_mid) +
                      lambdaFree6 ^ ml * (ballotCount (t + 2) (m + 2) (rem2 + s) : ℝ) := by
                    rw [hcnt_r]; ring
                  rw [hlin]; nlinarith only [hb0, hb1, hb2, hcs_nn]
                by_cases hq : isQuiet6 (rem2 + 2) m r₀ = true
                · simp only [hq, ↓reduceIte, zero_add]
                  have hcs1 : cs ≤ 1 := Real.abs_cos_le_one _
                  have hnn_cm : 0 ≤ c_mid := Nat.cast_nonneg _
                  have hdrop : c_tot - 2 * (1 - cs) * c_mid ≤ c_tot := by nlinarith only [hcs1, hnn_cm]
                  exact hcomb.trans (mul_le_mul_of_nonneg_left hdrop (pow_nonneg hlam_pos.le _))
                · have hqf : isQuiet6 (rem2 + 2) m r₀ = false := Bool.eq_false_iff.mpr hq
                  simp only [hqf, Bool.false_eq_true, ↓reduceIte]
                  have hcs_bd : cs ≤ 1 - (1 : ℝ) / 2048 := abs_cos_le_of_not_isQuiet6 hcond.2.1 hqf
                  have hdrop : c_tot - 2 * (1 - cs) * c_mid ≤ lambdaFree6 * c_tot := by
                    unfold lambdaFree6
                    nlinarith only [hcs_bd, hmid_lb,
                      (Nat.cast_nonneg (ballotCount (t + 2) (m + 1) (rem2 + s)) : 0 ≤ c_mid)]
                  calc _ ≤ lambdaFree6 ^ ml * (c_tot - 2 * (1 - cs) * c_mid) := hcomb
                    _ ≤ lambdaFree6 ^ ml * (lambdaFree6 * c_tot) :=
                        mul_le_mul_of_nonneg_left hdrop (pow_nonneg hlam_pos.le _)
                    _ = lambdaFree6 ^ (1 + ml) * c_tot := by rw [pow_add, pow_one]; ring
              · rw [ite_eq_right hcond, ite_eq_right hcond]
                have h1 : 2 ^ (t + 1) < 3 ^ (m + 1) := by
                  calc 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
                    _ ≤ 2 * 3 ^ m := Nat.mul_le_mul_left 2 hle
                    _ < 3 * 3 ^ m := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
                    _ = 3 ^ (m + 1) := by rw [pow_succ']
                have hih1 := ih (rem2 + 1) (by omega) (t + 1) (m + 1) (le_of_lt h1)
                set ml := min
                  (if 2 ^ (t + 1) < 3 ^ m then minLoudFree6 r₀ (t + 1) m (rem2 + 1)
                    else minLoudFree6 r₀ (t + 1) (m + 1) (rem2 + 1))
                  (if 2 ^ (t + 1) < 3 ^ (m + 1) then minLoudFree6 r₀ (t + 1) (m + 1) (rem2 + 1)
                    else minLoudFree6 r₀ (t + 1) m (rem2 + 1))
                have hpow_le : ∀ a : ℕ, ml ≤ a → lambdaFree6 ^ a ≤ lambdaFree6 ^ ml := fun a ha =>
                  pow_le_pow_of_le_one hlam_pos.le hlam_le1 ha
                rw [show rem2 + 2 + s = (rem2 + 1 + s) + 1 by omega, ballotCount_succ]
                push_cast
                have hb1 : freeDiamondU2Shell r₀ s (t + 1) (m + 1) (rem2 + 1) ≤
                    lambdaFree6 ^ ml * (ballotCount (t + 1) (m + 1) (rem2 + 1 + s) : ℝ) := by
                  have hml1 : ml ≤ minLoudFree6 r₀ (t + 1) (m + 1) (rem2 + 1) := by
                    dsimp only [ml]; simp [h1]
                  exact hih1.trans (mul_le_mul_of_nonneg_right (hpow_le _ hml1) (Nat.cast_nonneg _))
                by_cases h0 : 2 ^ (t + 1) < 3 ^ m
                · have hih0 := ih (rem2 + 1) (by omega) (t + 1) m (le_of_lt h0)
                  have hml0 : ml ≤ minLoudFree6 r₀ (t + 1) m (rem2 + 1) := by
                    dsimp only [ml]; simp [h0]
                  have hb0 := hih0.trans (mul_le_mul_of_nonneg_right (hpow_le _ hml0) (Nat.cast_nonneg _))
                  simp only [h0, h1, ↓reduceIte]; linarith
                · simp only [h0, h1, ↓reduceIte, zero_add]; exact hb1

/-- **All-Conductor-Shell Diamond Decay (`0` Axioms):**
For every `l ≤ L` and `r₀ : ℕ`,
`‖ballotNu 0 0 L (2^(L - l) * r₀)‖ ≤ lambdaFree6 ^ minLoudFree6 r₀ 0 0 l`. -/
theorem norm_ballotNu_conductor_shell_le_pow_minLoudFree6 {L l : ℕ} (hlL : l ≤ L) (r₀ : ℕ) :
    ‖ballotNu 0 0 L (((2 ^ (L - l) * r₀ : ℕ) : ZMod (2 ^ L)))‖ ≤
      lambdaFree6 ^ minLoudFree6 r₀ 0 0 l := by
  set s := L - l
  have hL_eq : L = s + l := by omega
  have hcnt_pos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
    exact_mod_cast ballotCount_pos_of_ge (by simp : 2 ^ 0 ≤ 3 ^ 0)
  have h1 := norm_ballotFourierSum_shell_le_freeDiamondU2Shell r₀ s l 0 0
  have h2 := freeDiamondU2Shell_le_pow_minLoudFree6 r₀ s l 0 0 (by simp)
  rw [show l + s = s + l by omega] at h2
  rw [← hL_eq] at h1 h2
  simp only [pow_zero, one_mul] at h1
  unfold ballotNu
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hcnt_pos.le, div_le_iff₀ hcnt_pos]
  exact h1.trans h2

/-! ## 2. Exponential-Tilt Bound on `freeExceptionalSet` -/

/-- **Exponential-Tilt Exceptional-Set Bound (`0` Axioms):**
For all `8 ≤ L`, `1 ≤ K`, and `4 * K ≤ L`,
`|freeExceptionalSet L K| ≤ 2^11 * L * (1024 * L^2 / K^2)^K`. -/
theorem freeExceptionalSet_card_le_exp_tilt {L K : ℕ}
    (hL : 8 ≤ L) (hK1 : 1 ≤ K) (hKL : 4 * K ≤ L) :
    ((freeExceptionalSet L K).card : ℝ) ≤
      (2 : ℝ) ^ 11 * (L : ℝ) * (1024 * (L : ℝ) ^ 2 / (K : ℝ) ^ 2) ^ K := by
  have hb := bottom_up_unique_lift_card_bound (L := L) (K := K) hL
  set M := (freeDepthList L).length
  have hM_le : 8 * M ≤ 3 * L := freeDepthList_length_mul_eight_le hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  set x : ℝ := (K : ℝ) / (L : ℝ)
  have hx_pos : 0 < x := div_pos hK_pos hL_pos
  have hx_le1 : x ≤ 1 := by
    rw [div_le_one hL_pos]; exact_mod_cast (by omega : K ≤ L)
  have hinv_eq : ∀ c : ℝ, c / x ^ K = c * ((L : ℝ) / (K : ℝ)) ^ K := fun c => by
    have : x ^ K = (K : ℝ) ^ K / (L : ℝ) ^ K := div_pow _ _ _
    rw [this, div_div_eq_mul_div, mul_div_assoc, ← div_pow]
  have hterm : ∀ j ∈ Finset.range (K + 1),
      ((Nat.choose M j * 2 ^ (6 * j) * Nat.choose (L + j + 1) (j + 1) : ℕ) : ℝ) ≤
        2 * (L : ℝ) * (512 * (L : ℝ) ^ 2 / (K : ℝ) ^ 2) ^ K := by
    intro j hj
    have hjK : j ≤ K := by have := Finset.mem_range.mp hj; omega
    have h1 : (Nat.choose M j : ℝ) ≤ Real.exp (3 * (K : ℝ) / 8) * ((L : ℝ) / (K : ℝ)) ^ K := by
      by_cases hjm : j ≤ M
      · have hc := choose_le_pow_div_pow hx_pos hjm
        have hpow_top : (1 + x) ^ M ≤ Real.exp (3 * (K : ℝ) / 8) := by
          calc (1 + x) ^ M ≤ (Real.exp x) ^ M :=
                pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) M
            _ = Real.exp ((M : ℝ) * x) := (Real.exp_nat_mul x M).symm
            _ ≤ Real.exp (3 * (K : ℝ) / 8) := by
                refine Real.exp_le_exp.mpr ?_
                have hMr : (M : ℝ) ≤ 3 * (L : ℝ) / 8 := by
                  have : 8 * (M : ℝ) ≤ 3 * (L : ℝ) := by exact_mod_cast hM_le
                  linarith
                calc (M : ℝ) * x ≤ (3 * (L : ℝ) / 8) * ((K : ℝ) / (L : ℝ)) :=
                      mul_le_mul_of_nonneg_right hMr hx_pos.le
                  _ = 3 * (K : ℝ) / 8 := by field_simp [hL_pos.ne']
        have hpow_bot : x ^ K ≤ x ^ j := pow_le_pow_of_le_one hx_pos.le hx_le1 hjK
        have hdiv : (1 + x) ^ M / x ^ j ≤ Real.exp (3 * (K : ℝ) / 8) / x ^ K :=
          div_le_div₀ (Real.exp_pos _).le hpow_top (pow_pos hx_pos K) hpow_bot
        exact hc.trans (hdiv.trans_eq (hinv_eq _))
      · push Not at hjm; rw [Nat.choose_eq_zero_of_lt hjm]; positivity
    have h2 : (Nat.choose (L + j + 1) (j + 1) : ℝ) ≤
        2 * (L : ℝ) * (Real.exp (5 * (K : ℝ) / 4) * ((L : ℝ) / (K : ℝ)) ^ K) := by
      have hsucc_eq : ((j + 1) * Nat.choose (L + j + 1) (j + 1) : ℕ) =
          (L + j + 1) * Nat.choose (L + j) j := by
        simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq (L + j) j).symm
      have hstep : (Nat.choose (L + j + 1) (j + 1) : ℝ) ≤ 2 * (L : ℝ) * (Nat.choose (L + j) j : ℝ) := by
        have hs : ((j + 1 : ℕ) : ℝ) * (Nat.choose (L + j + 1) (j + 1) : ℝ) =
            ((L + j + 1 : ℕ) : ℝ) * (Nat.choose (L + j) j : ℝ) := by exact_mod_cast hsucc_eq
        have hj1_ge : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
        have hL_ge : ((L + j + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (by omega : L + j + 1 ≤ 2 * L)
        nlinarith only [hs, hj1_ge, hL_ge, (Nat.cast_nonneg (Nat.choose (L + j + 1) (j + 1)) : (0 : ℝ) ≤ _),
          (Nat.cast_nonneg (Nat.choose (L + j) j) : (0 : ℝ) ≤ _)]
      have hc := choose_le_pow_div_pow hx_pos (by omega : j ≤ L + j)
      have hpow_top : (1 + x) ^ (L + j) ≤ Real.exp (5 * (K : ℝ) / 4) := by
        calc (1 + x) ^ (L + j) ≤ (Real.exp x) ^ (L + j) :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) (L + j)
          _ = Real.exp (((L + j : ℕ) : ℝ) * x) := (Real.exp_nat_mul x (L + j)).symm
          _ ≤ Real.exp (5 * (K : ℝ) / 4) := by
              refine Real.exp_le_exp.mpr ?_
              have hlj : ((L + j : ℕ) : ℝ) ≤ 5 * (L : ℝ) / 4 := by
                have : 4 * (L + j) ≤ 5 * L := by omega
                have hr : 4 * ((L + j : ℕ) : ℝ) ≤ 5 * (L : ℝ) := by exact_mod_cast this
                linarith
              calc ((L + j : ℕ) : ℝ) * x ≤ (5 * (L : ℝ) / 4) * ((K : ℝ) / (L : ℝ)) :=
                    mul_le_mul_of_nonneg_right hlj hx_pos.le
                _ = 5 * (K : ℝ) / 4 := by field_simp [hL_pos.ne']
      have hpow_bot : x ^ K ≤ x ^ j := pow_le_pow_of_le_one hx_pos.le hx_le1 hjK
      have hdiv : (1 + x) ^ (L + j) / x ^ j ≤ Real.exp (5 * (K : ℝ) / 4) / x ^ K :=
        div_le_div₀ (Real.exp_pos _).le hpow_top (pow_pos hx_pos K) hpow_bot
      exact hstep.trans (mul_le_mul_of_nonneg_left (hc.trans (hdiv.trans_eq (hinv_eq _))) (by positivity))
    have h64 : ((2 ^ (6 * j) : ℕ) : ℝ) ≤ (64 : ℝ) ^ K := by
      have : 2 ^ (6 * j) ≤ 64 ^ K := by
        rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast this
    have hexp_bd : Real.exp (3 * (K : ℝ) / 8) * Real.exp (5 * (K : ℝ) / 4) ≤ (8 : ℝ) ^ K := by
      rw [← Real.exp_add]
      calc Real.exp (3 * (K : ℝ) / 8 + 5 * (K : ℝ) / 4)
          ≤ Real.exp (2 * (K : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp 2) ^ K := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (8 : ℝ) ^ K := by
            have he2 : Real.exp 2 ≤ 8 := by
              rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
              nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1]
            exact pow_le_pow_left₀ (Real.exp_pos 2).le he2 K
    push_cast
    calc (Nat.choose M j : ℝ) * (2 : ℝ) ^ (6 * j) * (Nat.choose (L + j + 1) (j + 1) : ℝ)
        ≤ (Real.exp (3 * (K : ℝ) / 8) * ((L : ℝ) / (K : ℝ)) ^ K) * (64 : ℝ) ^ K *
            (2 * (L : ℝ) * (Real.exp (5 * (K : ℝ) / 4) * ((L : ℝ) / (K : ℝ)) ^ K)) := by
          refine mul_le_mul (mul_le_mul h1 (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h64)
            (by positivity) (by positivity)) h2 (by positivity) (by positivity)
      _ = 2 * (L : ℝ) * ((Real.exp (3 * (K : ℝ) / 8) * Real.exp (5 * (K : ℝ) / 4)) *
            (64 : ℝ) ^ K * (((L : ℝ) / (K : ℝ)) ^ K) ^ 2) := by ring
      _ ≤ 2 * (L : ℝ) * ((8 : ℝ) ^ K * (64 : ℝ) ^ K * (((L : ℝ) / (K : ℝ)) ^ K) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          gcongr
      _ = 2 * (L : ℝ) * (512 * (L : ℝ) ^ 2 / (K : ℝ) ^ 2) ^ K := by
          congr 1
          have hl2 : (((L : ℝ) / (K : ℝ)) ^ K) ^ 2 = ((L : ℝ) ^ 2 / (K : ℝ) ^ 2) ^ K := by
            rw [← pow_mul, mul_comm K 2, pow_mul, div_pow]
          rw [hl2, ← mul_pow, ← mul_pow]
          congr 1; ring
  have hK1_pow : ((K + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ K := by
    have : K + 1 ≤ 2 ^ K := by
      have hlt : ∀ n : ℕ, n + 1 ≤ 2 ^ n := fun n => by
        induction n with
        | zero => simp
        | succ k ih => rw [pow_succ']; omega
      exact hlt K
    exact_mod_cast this
  have hbr : ((freeExceptionalSet L K).card : ℝ) ≤
      (2 : ℝ) ^ 10 * ∑ j ∈ Finset.range (K + 1),
        ((Nat.choose M j * 2 ^ (6 * j) * Nat.choose (L + j + 1) (j + 1) : ℕ) : ℝ) := by
    exact_mod_cast hb
  calc ((freeExceptionalSet L K).card : ℝ)
      ≤ (2 : ℝ) ^ 10 * ∑ _ ∈ Finset.range (K + 1),
          (2 * (L : ℝ) * (512 * (L : ℝ) ^ 2 / (K : ℝ) ^ 2) ^ K) :=
        hbr.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity))
    _ = (2 : ℝ) ^ 10 * (2 * (L : ℝ)) * (((K + 1 : ℕ) : ℝ) *
          (512 * (L : ℝ) ^ 2 / (K : ℝ) ^ 2) ^ K) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ (2 : ℝ) ^ 10 * (2 * (L : ℝ)) * ((2 : ℝ) ^ K *
          (512 * (L : ℝ) ^ 2 / (K : ℝ) ^ 2) ^ K) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK1_pow (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ 11 * (L : ℝ) * (1024 * (L : ℝ) ^ 2 / (K : ℝ) ^ 2) ^ K := by
        rw [← mul_pow]; congr 1 <;> ring

end

end CollatzAnalytic.AllShellDiamondAndExpTiltBase

/- APAF Bioinformatics | AllShellDiamondAndExpTiltBase.lean | Approved | 2026-12-20 -/
