/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.AdelicPrefixSuffixSplittingBase

/-!
# Exact Conductor-Shell `L²` Parseval & Ballot-Slack Concentration on `C_L` (`#608` Base 1)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`) on the
actual unweighted Collatz strict-ballot tree `C_L`:
1. Minimum alive count `ballotMinM t` with `2^t < 3^{ballotMinM t}`,
   `3^{ballotMinM t - 1} ≤ 2^t`, and `5 * t ≤ 8 * ballotMinM t` (`3^5 = 243 < 256 = 2^8`).
2. **Theorem 1 (`exact_actual_ballot_conductor_shell_l2_parseval`):**
   Exact odd-shell `L²` Parseval identity for every `1 ≤ l ≤ L` on `C_L`, plus exact vanishing
   at pure-free Sturmian depths (`pure_free_depth_odd_shell_l2_eq_zero`).
3. **Theorem 2A (`raney_strict_ballot_choose_lower_bound`):**
   Cyclic-shift Raney lower bound `Nat.choose L m ≤ L * ballotCount 0 0 L` (`2^L < 3^m`).
4. **Theorem 2B (`actual_ballot_slack_tail_concentration_bound`):**
   Elementary exponential-tilt tail concentration bound on `P(m_{t₀} ≥ ballotMinM t₀ + G)`
   over `ballotFinset 0 0 L`.
-/

namespace CollatzAnalytic.BallotShellParsevalBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicPrefixSuffixSplittingBase

/-! ## 1. Minimum Alive `1`-Count `ballotMinM` & Elementary Slope Bounds -/

private lemma exists_three_pow_gt_two_pow (t : ℕ) : ∃ m : ℕ, 2 ^ t < 3 ^ m :=
  ⟨t + 1, by
    calc 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      _ ≤ 3 ^ (t + 1) := Nat.pow_le_pow_left (by decide) _⟩

/-- Minimum number of `1`-bits `m` such that `2^t < 3^m`. -/
def ballotMinM (t : ℕ) : ℕ :=
  Nat.find (exists_three_pow_gt_two_pow t)

lemma two_pow_lt_three_pow_ballotMinM (t : ℕ) : 2 ^ t < 3 ^ ballotMinM t :=
  Nat.find_spec (exists_three_pow_gt_two_pow t)

lemma ballotMinM_le_of_lt {t m : ℕ} (h : 2 ^ t < 3 ^ m) : ballotMinM t ≤ m :=
  Nat.find_min' (exists_three_pow_gt_two_pow t) h

lemma ballotMinM_le_self_of_pos {t : ℕ} (ht : 1 ≤ t) : ballotMinM t ≤ t :=
  ballotMinM_le_of_lt (Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega))

lemma ballotMinM_pos (t : ℕ) : 1 ≤ ballotMinM t := by
  by_contra h
  have hz : ballotMinM t = 0 := by omega
  have hlt := two_pow_lt_three_pow_ballotMinM t
  rw [hz, pow_zero] at hlt
  have hpos : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
  omega

lemma three_pow_pred_ballotMinM_le_two_pow (t : ℕ) :
    3 ^ (ballotMinM t - 1) ≤ 2 ^ t := by
  by_contra h; push Not at h
  have hle := ballotMinM_le_of_lt h
  have hp := ballotMinM_pos t
  omega

/-- Universal slope bound `5 * t ≤ 8 * ballotMinM t` (`3^5 = 243 < 256 = 2^8`). -/
lemma five_mul_le_eight_mul_ballotMinM (t : ℕ) : 5 * t ≤ 8 * ballotMinM t := by
  by_contra h; push Not at h
  set m := ballotMinM t
  have h1 : 2 ^ (5 * t) < 3 ^ (5 * m) := by
    rw [mul_comm 5 t, mul_comm 5 m, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left (two_pow_lt_three_pow_ballotMinM t) (by decide : 5 ≠ 0)
  have h2 : 3 ^ (5 * m) ≤ 2 ^ (8 * m) := by
    rw [show 5 * m = 5 * m by rfl, pow_mul, show 8 * m = 8 * m by rfl, pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) m
  have h3 : 2 ^ (8 * m) ≤ 2 ^ (5 * t) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Consequence: `5 * (t - ballotMinM t) ≤ 3 * (ballotMinM t + 1)`. -/
lemma five_mul_sub_ballotMinM_le (t : ℕ) :
    5 * (t - ballotMinM t) ≤ 3 * (ballotMinM t + 1) := by
  have h := five_mul_le_eight_mul_ballotMinM t
  omega

/-- Drift inequality between `ballotMinM L` and `ballotMinM t₀`. -/
lemma mul_ballotMinM_le_add {t₀ L : ℕ} (hL : 1 ≤ L) :
    t₀ * ballotMinM L ≤ L * ballotMinM t₀ + t₀ := by
  have h1 : 3 ^ (t₀ * (ballotMinM L - 1)) ≤ 2 ^ (t₀ * L) := by
    rw [mul_comm t₀ (ballotMinM L - 1), mul_comm t₀ L, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (three_pow_pred_ballotMinM_le_two_pow L) t₀
  have h2 : 2 ^ (t₀ * L) < 3 ^ (L * ballotMinM t₀) := by
    rw [pow_mul, mul_comm L (ballotMinM t₀), pow_mul]
    exact Nat.pow_lt_pow_left (two_pow_lt_three_pow_ballotMinM t₀) (by omega)
  have hlt : t₀ * (ballotMinM L - 1) < L * ballotMinM t₀ :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (lt_of_le_of_lt h1 h2)
  have hp := ballotMinM_pos L
  calc t₀ * ballotMinM L = t₀ * (ballotMinM L - 1) + t₀ := by
        rw [show t₀ * ballotMinM L = t₀ * ((ballotMinM L - 1) + 1) by
          congr 1; omega, mul_add, mul_one]
    _ ≤ L * ballotMinM t₀ + t₀ := by omega

/-! ## 2. Theorem 1: Exact Closed-Form Conductor-Shell `L²` Parseval on `C_L` -/

/-- Exact signed difference of completion counts at conductor shell `l`. -/
def shellCountDiff (L l m : ℕ) : ℤ :=
  (if 2 ^ l < 3 ^ (m + 1) then (ballotCount l (m + 1) (L - l) : ℤ) else 0) -
  (if 2 ^ l < 3 ^ m then (ballotCount l m (L - l) : ℤ) else 0)

private lemma addCharB_half_mul_odd {l r₀ : ℕ} (hl : 1 ≤ l) (hr : Odd r₀) :
    addCharB l (((r₀ : ℕ) : ZMod (2 ^ l)) * ((2 ^ (l - 1) : ℕ) : ZMod (2 ^ l))) = -1 := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  rcases hr with ⟨q, rfl⟩
  have harg : ((2 * q + 1 : ℕ) : ZMod (2 ^ l)) * ((2 ^ (l - 1) : ℕ) : ZMod (2 ^ l)) =
      ((2 ^ (l - 1) : ℕ) : ZMod (2 ^ l)) := by
    have h0 : ((2 ^ l : ℕ) : ZMod (2 ^ l)) = 0 := ZMod.natCast_self _
    have hpow : 2 ^ l = 2 * 2 ^ (l - 1) := by
      conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ']
    calc ((2 * q + 1 : ℕ) : ZMod (2 ^ l)) * ((2 ^ (l - 1) : ℕ) : ZMod (2 ^ l))
        = (q : ZMod (2 ^ l)) * ((2 ^ l : ℕ) : ZMod (2 ^ l)) + ((2 ^ (l - 1) : ℕ) : ZMod (2 ^ l)) := by
            rw [hpow]; push_cast; ring
      _ = ((2 ^ (l - 1) : ℕ) : ZMod (2 ^ l)) := by rw [h0, mul_zero, zero_add]
  rw [harg]
  unfold addCharB e2Pow
  have hval : (((2 ^ (l - 1) : ℕ) : ZMod (2 ^ l)).val : ℝ) = (2 : ℝ) ^ (l - 1) := by
    have hlt : 2 ^ (l - 1) < 2 ^ l := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; push_cast; rfl
  have hpow_r : (2 : ℝ) ^ l = 2 * (2 : ℝ) ^ (l - 1) := by
    conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ']
  have hexp : 2 * ↑Real.pi * Complex.I * ((2 : ℝ) ^ (l - 1) : ℂ) / ((2 ^ l : ℕ) : ℂ) =
      ↑Real.pi * Complex.I := by
    push_cast; rw [show (2 : ℂ) ^ l = 2 * (2 : ℂ) ^ (l - 1) by exact_mod_cast hpow_r]
    field_simp [pow_ne_zero (l - 1) (two_ne_zero' ℂ)]
  rw [show 2 * ↑Real.pi * Complex.I *
      ((((2 ^ (l - 1) : ℕ) : ZMod (2 ^ l)).val : ℂ) / ((2 ^ l : ℕ) : ℂ)) =
      2 * ↑Real.pi * Complex.I * ((2 : ℝ) ^ (l - 1) : ℂ) / ((2 ^ l : ℕ) : ℂ) by
        rw [show (((2 ^ (l - 1) : ℕ) : ZMod (2 ^ l)).val : ℂ) = ((2 : ℝ) ^ (l - 1) : ℂ) by
          exact_mod_cast hval, mul_div_assoc]]
  rw [hexp, Complex.exp_pi_mul_I]

private lemma sum_addCharB_all (l : ℕ) (x : ZMod (2 ^ l)) :
    ∑ r ∈ Finset.range (2 ^ l), addCharB l ((r : ZMod (2 ^ l)) * x) =
      if x = 0 then ((2 ^ l : ℕ) : ℂ) else 0 := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  by_cases hx : x = 0
  · simp [hx, addCharB_zero]
  · simp only [hx, ↓reduceIte]
    set ζ : ℂ := addCharB l x
    have hζ_pow : ∀ r : ℕ, addCharB l ((r : ZMod (2 ^ l)) * x) = ζ ^ r := by
      intro r
      induction r with
      | zero => simp [addCharB_zero]
      | succ r ih =>
          rw [pow_succ, ← ih, ← addCharB_add]; congr 1; push_cast; ring
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      have harg : ∃ k : ℤ, 2 * Real.pi * ((x.val : ℝ) / ((2 ^ l : ℕ) : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
        unfold ζ addCharB e2Pow at h1
        rw [show 2 * ↑Real.pi * Complex.I * ((x.val : ℂ) / ((2 ^ l : ℕ) : ℂ)) =
          (((2 * Real.pi * ((x.val : ℝ) / ((2 ^ l : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) by
            push_cast; ring] at h1
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
        refine ⟨k, ?_⟩
        have him := congrArg Complex.im hk
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          show (k : ℂ) * (2 * ↑Real.pi * Complex.I) =
            ((k : ℝ) * (2 * Real.pi) : ℝ) * Complex.I by push_cast; ring,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at him
        linarith
      have hv_pos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
      have hv_lt : x.val < 2 ^ l := ZMod.val_lt x
      rcases harg with ⟨k, hk⟩
      have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hk_eq : (x.val : ℝ) / ((2 ^ l : ℕ) : ℝ) = (k : ℝ) :=
        mul_left_cancel₀ hpi.ne' (by linarith)
      have hlo : (0 : ℝ) < (k : ℝ) := by rw [← hk_eq]; positivity
      have hhi : (k : ℝ) < 1 := by
        rw [← hk_eq, div_lt_one (by positivity)]; exact_mod_cast hv_lt
      have hk0 : (0 : ℤ) < k := by exact_mod_cast hlo
      have hk1 : k < (1 : ℤ) := by exact_mod_cast hhi
      omega
    have hζ_n : ζ ^ (2 ^ l) = 1 := by
      rw [← hζ_pow (2 ^ l), ZMod.natCast_self, zero_mul, addCharB_zero]
    rw [Finset.sum_congr rfl fun r _ => hζ_pow r, geom_sum_eq hζ_ne1, hζ_n, sub_self, zero_div]

private lemma sum_addCharB_odd_eq {l : ℕ} (hl : 1 ≤ l) (x : ZMod (2 ^ l)) :
    ∑ r₀ ∈ (Finset.range (2 ^ l)).filter Odd, addCharB l ((r₀ : ZMod (2 ^ l)) * x) =
      (if x = 0 then ((2 ^ l : ℕ) : ℂ) else 0) -
      (if ZMod.castHom (pow_dvd_pow 2 (Nat.pred_le l)) (ZMod (2 ^ (l - 1))) x = 0 then
        ((2 ^ (l - 1) : ℕ) : ℂ) else 0) := by
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range (2 ^ l)) Odd
    (fun r => addCharB l ((r : ZMod (2 ^ l)) * x))).symm
  have heven : ∑ r ∈ (Finset.range (2 ^ l)).filter (fun r => ¬ Odd r),
      addCharB l ((r : ZMod (2 ^ l)) * x) =
      ∑ j ∈ Finset.range (2 ^ (l - 1)),
        addCharB (l - 1) ((j : ZMod (2 ^ (l - 1))) *
          ZMod.castHom (pow_dvd_pow 2 (Nat.pred_le l)) (ZMod (2 ^ (l - 1))) x) := by
    refine Finset.sum_bij (fun r _ => r / 2) ?_ ?_ ?_ ?_
    · intro r hr
      have hpow : 2 ^ l = 2 * 2 ^ (l - 1) := by
        conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ']
      simp only [Finset.mem_filter, Finset.mem_range, Nat.not_odd_iff_even] at hr ⊢
      rcases hr.2 with ⟨q, rfl⟩
      exact by omega
    · intro r₁ hr₁ r₂ hr₂ heq
      rcases (Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hr₁).2) with ⟨q₁, rfl⟩
      rcases (Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hr₂).2) with ⟨q₂, rfl⟩
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨2 * j, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range, Nat.not_odd_iff_even]
      have hpow : 2 ^ l = 2 * 2 ^ (l - 1) := by
        conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ']
      exact ⟨by omega, ⟨j, by omega⟩⟩
    · intro r hr
      rcases (Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hr).2) with ⟨j, rfl⟩
      rw [show (j + j) / 2 = j by omega]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      change addCharB k.succ (((j + j : ℕ) : ZMod (2 ^ k.succ)) * x) =
        addCharB k ((j : ZMod (2 ^ k)) *
          ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k)) x)
      let y : ZMod (2 ^ k) :=
        ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k)) x
      have hy_val : ((y.val : ℕ) : ZMod (2 ^ k)) = ((x.val : ℕ) : ZMod (2 ^ k)) := by
        rw [ZMod.natCast_zmod_val]
        dsimp only [y]
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        exact map_natCast _ x.val
      have hz0 : (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ZMod (2 ^ k)) = 0 := by
        push_cast; exact sub_eq_zero.mpr hy_val.symm
      obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ k)).mp hz0
      have hdiff : x = ((y.val : ℕ) : ZMod (2 ^ (k + 1))) +
          ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) * (q : ZMod (2 ^ (k + 1))) := by
        have hxi : (x.val : ℤ) = (y.val : ℤ) + ((2 ^ k : ℕ) : ℤ) * q := by linarith
        have := congrArg (Int.cast : ℤ → ZMod (2 ^ (k + 1))) hxi
        simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using this
      have h20 : (2 : ZMod (2 ^ (k + 1))) * ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) = 0 := by
        rw [show (2 : ZMod (2 ^ (k + 1))) * ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) =
            ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 1))) by
          push_cast; rw [pow_succ']; ring]
        exact ZMod.natCast_self _
      have harg : ((j + j : ℕ) : ZMod (2 ^ (k + 1))) * x =
          (2 : ZMod (2 ^ (k + 1))) * (j : ZMod (2 ^ (k + 1))) *
            ((y.val : ℕ) : ZMod (2 ^ (k + 1))) := by
        rw [hdiff]
        push_cast at h20 ⊢
        linear_combination (j : ZMod (2 ^ (k + 1))) * (q : ZMod (2 ^ (k + 1))) * h20
      rw [harg, addCharB_cast_two_mul k (j : ZMod (2 ^ (k + 1))) y, map_natCast]
  have hall := sum_addCharB_all l x
  have hsub := sum_addCharB_all (l - 1)
    (ZMod.castHom (pow_dvd_pow 2 (Nat.pred_le l)) (ZMod (2 ^ (l - 1))) x)
  rw [heven, hsub] at hpart
  have hsum_eq := hall.symm.trans hpart
  exact eq_sub_of_add_eq hsum_eq.symm

lemma zPreimage_injective (k : ℕ) : Function.Injective (zPreimage k) := by
  intro u v h
  have : ∀ n : ℕ, ∀ (a b : Fin n → Bool), zPreimage n a = zPreimage n b → a = b := by
    intro n
    induction n with
    | zero => intro a b _; funext i; exact Fin.elim0 i
    | succ n ih =>
        intro a b hab
        have ha : a = consWord (a 0) (fun i => a i.succ) := by
          funext i; cases i using Fin.cases <;> rfl
        have hb : b = consWord (b 0) (fun i => b i.succ) := by
          funext i; cases i using Fin.cases <;> rfl
        have hmod : (zPreimage (n + 1) a).val % 2 = (zPreimage (n + 1) b).val % 2 := by
          rw [hab]
        have hbit : ∀ w : Fin (n + 1) → Bool, (zPreimage (n + 1) w).val % 2 = if w 0 then 1 else 0 := by
          intro w
          have hw : w = consWord (w 0) (fun i => w i.succ) := by
            funext i; cases i using Fin.cases <;> rfl
          have hd2 : 2 ∣ 2 ^ (n + 1) := dvd_pow_self 2 (by omega)
          have hval2 : ((zPreimage (n + 1) w).val : ZMod 2) =
              ZMod.castHom hd2 (ZMod 2) (zPreimage (n + 1) w) := by
            conv_rhs => rw [← ZMod.natCast_zmod_val (zPreimage (n + 1) w)]
            exact (map_natCast _ _).symm
          have hcast_eq : ZMod.castHom hd2 (ZMod 2) (zPreimage (n + 1) w) =
              if w 0 then 1 else 0 := by
            conv_lhs => rw [hw]
            cases hb0 : w 0
            · rw [zPreimage_cons_false, map_mul,
                show ZMod.castHom hd2 (ZMod 2) (2 : ZMod (2 ^ (n + 1))) = 0 by
                  rw [map_ofNat]; decide, zero_mul]
              rfl
            · have hu : IsUnit (3 : ZMod (2 ^ (n + 1))) :=
                (ZMod.isUnit_iff_coprime 3 (2 ^ (n + 1))).mpr ((by decide : Nat.Coprime 3 2).pow_right _)
              have h3eq : (3 : ZMod (2 ^ (n + 1))) *
                  zPreimage (n + 1) (consWord true (fun i => w i.succ)) =
                  (2 : ZMod (2 ^ (n + 1))) *
                    (ZMod.cast (zPreimage n (fun i => w i.succ)) : ZMod (2 ^ (n + 1))) - 1 := by
                rw [zPreimage_cons_true, ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul,
                  ZMod.cast_eq_val]
              have hc := congrArg (ZMod.castHom hd2 (ZMod 2)) h3eq
              rw [map_mul, map_sub, map_mul, map_one,
                show ZMod.castHom hd2 (ZMod 2) (3 : ZMod (2 ^ (n + 1))) = 1 by
                  rw [map_ofNat]; decide,
                show ZMod.castHom hd2 (ZMod 2) (2 : ZMod (2 ^ (n + 1))) = 0 by
                  rw [map_ofNat]; decide,
                one_mul, zero_mul, zero_sub] at hc
              simpa using hc
          have hv2 : ((zPreimage (n + 1) w).val : ZMod 2) = if w 0 then 1 else 0 :=
            hval2.trans hcast_eq
          have := congrArg ZMod.val hv2
          rw [ZMod.val_natCast] at this
          cases hw0 : w 0 <;> simp [hw0] at this ⊢ <;> exact this
        rw [hbit a, hbit b] at hmod
        have h0 : a 0 = b 0 := by cases ha0 : a 0 <;> cases hb0 : b 0 <;> simp [ha0, hb0] at hmod ⊢
        rw [ha, hb, h0] at hab ⊢
        have hu : IsUnit (3 : ZMod (2 ^ (n + 1))) :=
          (ZMod.isUnit_iff_coprime 3 (2 ^ (n + 1))).mpr ((by decide : Nat.Coprime 3 2).pow_right _)
        have hcast_val : ∀ u : Fin n → Bool,
            (ZMod.cast (zPreimage n u) : ZMod (2 ^ (n + 1))) =
              ((zPreimage n u).val : ZMod (2 ^ (n + 1))) := fun u => by
          rw [ZMod.cast_eq_val]
        have htail_eq : (zPreimage n (fun i => a i.succ)).val = (zPreimage n (fun i => b i.succ)).val := by
          cases hb0 : b 0
          · simp only [hb0] at hab
            rw [zPreimage_cons_false, zPreimage_cons_false] at hab
            have hlt_a : (zPreimage n (fun i => a i.succ)).val < 2 ^ n := ZMod.val_lt _
            have hlt_b : (zPreimage n (fun i => b i.succ)).val < 2 ^ n := ZMod.val_lt _
            have hv := congrArg ZMod.val hab
            rw [show (2 : ZMod (2 ^ (n + 1))) * ((zPreimage n (fun i => a i.succ)).val : ZMod (2 ^ (n + 1))) =
              ((2 * (zPreimage n (fun i => a i.succ)).val : ℕ) : ZMod (2 ^ (n + 1))) by push_cast; rfl,
              show (2 : ZMod (2 ^ (n + 1))) * ((zPreimage n (fun i => b i.succ)).val : ZMod (2 ^ (n + 1))) =
              ((2 * (zPreimage n (fun i => b i.succ)).val : ℕ) : ZMod (2 ^ (n + 1))) by push_cast; rfl,
              ZMod.val_natCast, ZMod.val_natCast,
              Nat.mod_eq_of_lt (by rw [pow_succ']; omega),
              Nat.mod_eq_of_lt (by rw [pow_succ']; omega)] at hv
            omega
          · simp only [hb0] at hab
            rw [zPreimage_cons_true, zPreimage_cons_true] at hab
            have hmul3 := congrArg (fun x => (3 : ZMod (2 ^ (n + 1))) * x) hab
            have hsimp : ∀ y : ZMod (2 ^ (n + 1)),
                (3 : ZMod (2 ^ (n + 1))) * ((3 : ZMod (2 ^ (n + 1)))⁻¹ * y) = y := fun y => by
              rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]
            rw [hsimp, hsimp] at hmul3
            have hadd := congrArg (fun x => x + 1) hmul3
            simp only [sub_add_cancel] at hadd
            have hlt_a : (zPreimage n (fun i => a i.succ)).val < 2 ^ n := ZMod.val_lt _
            have hlt_b : (zPreimage n (fun i => b i.succ)).val < 2 ^ n := ZMod.val_lt _
            have hv := congrArg ZMod.val hadd
            rw [show (2 : ZMod (2 ^ (n + 1))) * ((zPreimage n (fun i => a i.succ)).val : ZMod (2 ^ (n + 1))) =
              ((2 * (zPreimage n (fun i => a i.succ)).val : ℕ) : ZMod (2 ^ (n + 1))) by push_cast; rfl,
              show (2 : ZMod (2 ^ (n + 1))) * ((zPreimage n (fun i => b i.succ)).val : ZMod (2 ^ (n + 1))) =
              ((2 * (zPreimage n (fun i => b i.succ)).val : ℕ) : ZMod (2 ^ (n + 1))) by push_cast; rfl,
              ZMod.val_natCast, ZMod.val_natCast,
              Nat.mod_eq_of_lt (by rw [pow_succ']; omega),
              Nat.mod_eq_of_lt (by rw [pow_succ']; omega)] at hv
            omega
        have htail : (fun i : Fin n => a i.succ) = (fun i : Fin n => b i.succ) :=
          ih _ _ (ZMod.val_injective (2 ^ n) htail_eq)
        rw [htail]
  exact this k u v h

/-- Exact conductor-shell Fourier sum formula on actual `C_L` (`L = k + 1 + s`, odd `r₀`). -/
theorem ballotFourierSum_conductor_shell_eq (k s r₀ : ℕ) (hodd : Odd r₀) :
    ballotFourierSum 0 0 (k + 1 + s) (((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (k + 1 + s)))) =
      -(∑ w' ∈ ballotFinset 0 0 k,
        (shellCountDiff (k + 1 + s) (k + 1) (finOnes k w') : ℂ) *
          addCharB (k + 1) ((r₀ : ZMod (2 ^ (k + 1))) *
            zPreimage (k + 1) (appendWord w' (fun _ : Fin 1 => false)))) := by
  have hiter_char : ∀ w : Fin (k + 1 + s) → Bool,
      addCharB (k + 1 + s) (((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (k + 1 + s))) * zPreimage (k + 1 + s) w) =
      addCharB (k + 1) ((r₀ : ZMod (2 ^ (k + 1))) * zPreimage (k + 1) (takePrefix w)) := by
    intro w
    have hw := appendWord_takePrefix_dropPrefix w
    conv_lhs => rw [← hw]
    have hcast : ((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (k + 1 + s))) *
          zPreimage (k + 1 + s) (appendWord (takePrefix w) (dropPrefix w)) =
        ((2 ^ s : ℕ) : ZMod (2 ^ (k + 1 + s))) * ((r₀ : ℤ) : ZMod (2 ^ (k + 1 + s))) *
          zPreimage (k + 1 + s) (appendWord (takePrefix w) (dropPrefix w)) := by push_cast; ring
    rw [hcast, addCharB_two_pow_mul_zPreimage_append (r₀ : ℤ)]
    push_cast; rfl
  unfold ballotFourierSum
  rw [Finset.sum_congr rfl fun w _ => hiter_char w, ballotSum_append 0 0 (k + 1) s]
  simp only [zero_add]
  have hinner : ∑ w₁ ∈ ballotFinset 0 0 (k + 1),
        ∑ w₂ ∈ ballotFinset (k + 1) (finOnes (k + 1) w₁) s,
          addCharB (k + 1) ((r₀ : ZMod (2 ^ (k + 1))) *
            zPreimage (k + 1) (takePrefix (appendWord w₁ w₂))) =
      ∑ w₁ ∈ ballotFinset 0 0 (k + 1),
        (ballotCount (k + 1) (finOnes (k + 1) w₁) s : ℂ) *
          addCharB (k + 1) ((r₀ : ZMod (2 ^ (k + 1))) * zPreimage (k + 1) w₁) := by
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    simp [takePrefix_appendWord, ballotCount]
  rw [hinner, ballotSum_append 0 0 k 1]
  simp only [zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w' _ => ?_
  have hbit_sum : ∑ b_w ∈ ballotFinset k (finOnes k w') 1,
        (ballotCount (k + 1) (finOnes (k + 1) (appendWord w' b_w)) s : ℂ) *
          addCharB (k + 1) ((r₀ : ZMod (2 ^ (k + 1))) *
            zPreimage (k + 1) (appendWord w' b_w)) =
      (if 2 ^ (k + 1) < 3 ^ finOnes k w' then
        (ballotCount (k + 1) (finOnes k w') s : ℂ) *
          addCharB (k + 1) ((r₀ : ZMod (2 ^ (k + 1))) *
            zPreimage (k + 1) (appendWord w' (fun _ : Fin 1 => false))) else 0) +
      (if 2 ^ (k + 1) < 3 ^ (finOnes k w' + 1) then
        (ballotCount (k + 1) (finOnes k w' + 1) s : ℂ) *
          addCharB (k + 1) ((r₀ : ZMod (2 ^ (k + 1))) *
            zPreimage (k + 1) (appendWord w' (fun _ : Fin 1 => true))) else 0) := by
    have hf1 := ballotSum_succ k (finOnes k w') 0 (fun b_w =>
      (ballotCount (k + 1) (finOnes (k + 1) (appendWord w' b_w)) s : ℂ) *
        addCharB (k + 1) ((r₀ : ZMod (2 ^ (k + 1))) *
          zPreimage (k + 1) (appendWord w' b_w)))
    rw [hf1]
    have ho_f : finOnes 1 (fun _ : Fin 1 => false) = 0 := by
      simp [finOnes, onesTotal, extWord]
    have ho_t : finOnes 1 (fun _ : Fin 1 => true) = 1 := by
      simp [finOnes, onesTotal, extWord]
    simp only [ballotFinset_zero]
    have hsing : ∀ g : (Fin 0 → Bool) → ℂ, ∑ u ∈ Finset.univ, g u = g default := fun g =>
      Finset.sum_eq_single default (fun b _ h => (h (Subsingleton.elim b default)).elim)
        (fun h => (h (Finset.mem_univ _)).elim)
    rw [hsing, hsing]
    have he0 : consWord false (default : Fin 0 → Bool) = (fun _ : Fin 1 => false) := by
      funext i; have : i.val = 0 := by omega
      rw [show i = 0 from Fin.ext this]; rfl
    have he1 : consWord true (default : Fin 0 → Bool) = (fun _ : Fin 1 => true) := by
      funext i; have : i.val = 0 := by omega
      rw [show i = 0 from Fin.ext this]; rfl
    simp only [he0, he1, finOnes_appendWord, ho_f, ho_t, add_zero]
  rw [hbit_sum, zPreimage_snoc_true_eq_false_add_half w', mul_add, addCharB_add]
  have hneg1 : addCharB (k + 1) ((r₀ : ZMod (2 ^ (k + 1))) * ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1)))) = -1 := by
    simpa only [Nat.add_sub_cancel] using addCharB_half_mul_odd (by omega : 1 ≤ k + 1) hodd
  rw [hneg1]
  unfold shellCountDiff
  rw [show (k + 1 + s) - (k + 1) = s by omega]
  split_ifs <;> push_cast <;> ring

private theorem exact_actual_ballot_conductor_shell_l2_parseval_aux (k s : ℕ) :
    ∑ r₀ ∈ (Finset.range (2 ^ (k + 1))).filter Odd,
        ‖ballotNu 0 0 (k + 1 + s) (((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (k + 1 + s))))‖ ^ 2 =
      ((2 ^ k : ℕ) : ℝ) / ((ballotCount 0 0 (k + 1 + s) : ℝ) ^ 2) *
        ∑ w' ∈ ballotFinset 0 0 k, (shellCountDiff (k + 1 + s) (k + 1) (finOnes k w') : ℝ) ^ 2 := by
  have hcnt_pos : (0 : ℝ) < (ballotCount 0 0 (k + 1 + s) : ℝ) := by
    exact_mod_cast ballotCount_pos_of_ge (by simp : 2 ^ 0 ≤ 3 ^ 0)
  have hconj : ∀ a : ZMod (2 ^ (k + 1)), starRingEnd ℂ (addCharB (k + 1) a) = addCharB (k + 1) (-a) := by
    intro a
    have hmul : addCharB (k + 1) a * addCharB (k + 1) (-a) = 1 := by
      rw [← addCharB_add, add_neg_cancel, addCharB_zero]
    have hnorm : ‖addCharB (k + 1) a‖ = 1 := by
      unfold addCharB e2Pow
      rw [show 2 * ↑Real.pi * Complex.I * ((a.val : ℂ) / ((2 ^ (k + 1) : ℕ) : ℂ)) =
        (((2 * Real.pi * ((a.val : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) by
          push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hc : starRingEnd ℂ (addCharB (k + 1) a) * addCharB (k + 1) a = 1 := by
      rw [mul_comm, Complex.mul_conj', hnorm]; simp
    have hne : addCharB (k + 1) a ≠ 0 := by intro h0; rw [h0, mul_zero] at hc; exact zero_ne_one hc
    exact mul_right_cancel₀ hne (hc.trans (by rw [mul_comm]; exact hmul.symm))
  have hfourier_eq : ∀ r₀ ∈ (Finset.range (2 ^ (k + 1))).filter Odd,
      ballotFourierSum 0 0 (k + 1 + s) (((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (k + 1 + s)))) =
      -(∑ w' ∈ ballotFinset 0 0 k,
        (shellCountDiff (k + 1 + s) (k + 1) (finOnes k w') : ℂ) *
          addCharB (k + 1) ((r₀ : ZMod (2 ^ (k + 1))) *
            zPreimage (k + 1) (appendWord w' (fun _ : Fin 1 => false)))) :=
    fun r₀ hr₀ => ballotFourierSum_conductor_shell_eq k s r₀ (Finset.mem_filter.mp hr₀).2
  have hsum_sq :
      ∑ r₀ ∈ (Finset.range (2 ^ (k + 1))).filter Odd,
        ‖ballotFourierSum 0 0 (k + 1 + s) (((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (k + 1 + s))))‖ ^ 2 =
      ((2 ^ k : ℕ) : ℝ) *
        ∑ w' ∈ ballotFinset 0 0 k, (shellCountDiff (k + 1 + s) (k + 1) (finOnes k w') : ℝ) ^ 2 := by
    have hc_eq : ((∑ r₀ ∈ (Finset.range (2 ^ (k + 1))).filter Odd,
          ‖ballotFourierSum 0 0 (k + 1 + s) (((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (k + 1 + s))))‖ ^ 2 : ℝ) : ℂ) =
        ((((2 ^ k : ℕ) : ℝ) *
          ∑ w' ∈ ballotFinset 0 0 k, (shellCountDiff (k + 1 + s) (k + 1) (finOnes k w') : ℝ) ^ 2 : ℝ) : ℂ) := by
      have hterm : ∀ r₀ ∈ (Finset.range (2 ^ (k + 1))).filter Odd,
          (‖ballotFourierSum 0 0 (k + 1 + s) (((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (k + 1 + s))))‖ ^ 2 : ℂ) =
          ∑ w₁ ∈ ballotFinset 0 0 k, ∑ w₂ ∈ ballotFinset 0 0 k,
            (shellCountDiff (k + 1 + s) (k + 1) (finOnes k w₁) : ℂ) *
            (shellCountDiff (k + 1 + s) (k + 1) (finOnes k w₂) : ℂ) *
            addCharB (k + 1) ((r₀ : ZMod (2 ^ (k + 1))) *
              (zPreimage (k + 1) (appendWord w₁ (fun _ : Fin 1 => false)) -
               zPreimage (k + 1) (appendWord w₂ (fun _ : Fin 1 => false)))) := by
        intro r₀ hr₀
        rw [hfourier_eq r₀ hr₀, norm_neg]
        set S := ∑ w' ∈ ballotFinset 0 0 k,
          (shellCountDiff (k + 1 + s) (k + 1) (finOnes k w') : ℂ) *
            addCharB (k + 1) ((r₀ : ZMod (2 ^ (k + 1))) *
              zPreimage (k + 1) (appendWord w' (fun _ : Fin 1 => false)))
        have hns : (‖S‖ ^ 2 : ℂ) = S * starRingEnd ℂ S := (Complex.mul_conj' S).symm
        rw [hns]
        dsimp only [S]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        rw [map_mul, map_intCast, hconj, mul_sub, sub_eq_add_neg, addCharB_add]
        ring
      rw [Complex.ofReal_sum, Finset.sum_congr rfl fun r₀ hr₀ => by
        simpa only [Complex.ofReal_pow] using hterm r₀ hr₀, Finset.sum_comm]
      have hcal : ∑ w₁ ∈ ballotFinset 0 0 k, ∑ r₀ ∈ (Finset.range (2 ^ (k + 1))).filter Odd,
            ∑ w₂ ∈ ballotFinset 0 0 k,
              (shellCountDiff (k + 1 + s) (k + 1) (finOnes k w₁) : ℂ) *
              (shellCountDiff (k + 1 + s) (k + 1) (finOnes k w₂) : ℂ) *
              addCharB (k + 1) ((r₀ : ZMod (2 ^ (k + 1))) *
                (zPreimage (k + 1) (appendWord w₁ (fun _ : Fin 1 => false)) -
                 zPreimage (k + 1) (appendWord w₂ (fun _ : Fin 1 => false)))) =
          ((2 ^ k : ℕ) : ℂ) *
            ∑ w₁ ∈ ballotFinset 0 0 k, (shellCountDiff (k + 1 + s) (k + 1) (finOnes k w₁) : ℂ) ^ 2 := by
        calc ∑ w₁ ∈ ballotFinset 0 0 k, ∑ r₀ ∈ (Finset.range (2 ^ (k + 1))).filter Odd,
              ∑ w₂ ∈ ballotFinset 0 0 k, _
            = ∑ w₁ ∈ ballotFinset 0 0 k, ∑ w₂ ∈ ballotFinset 0 0 k,
                (shellCountDiff (k + 1 + s) (k + 1) (finOnes k w₁) : ℂ) *
                (shellCountDiff (k + 1 + s) (k + 1) (finOnes k w₂) : ℂ) *
                ∑ r₀ ∈ (Finset.range (2 ^ (k + 1))).filter Odd,
                  addCharB (k + 1) ((r₀ : ZMod (2 ^ (k + 1))) *
                    (zPreimage (k + 1) (appendWord w₁ (fun _ : Fin 1 => false)) -
                     zPreimage (k + 1) (appendWord w₂ (fun _ : Fin 1 => false)))) := by
                refine Finset.sum_congr rfl fun w₁ _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w₂ _ => by rw [Finset.mul_sum]
          _ = ∑ w₁ ∈ ballotFinset 0 0 k,
                ((2 ^ k : ℕ) : ℂ) * (shellCountDiff (k + 1 + s) (k + 1) (finOnes k w₁) : ℂ) ^ 2 := by
                refine Finset.sum_congr rfl fun w₁ hw₁ => ?_
                refine (Finset.sum_eq_single w₁ ?_ (fun h => (h hw₁).elim)).trans ?_
                · intro w₂ _ hne
                  rw [sum_addCharB_odd_eq (by omega : 1 ≤ k + 1)]
                  set Δ : ZMod (2 ^ (k + 1)) :=
                    zPreimage (k + 1) (appendWord w₁ (fun _ : Fin 1 => false)) -
                    zPreimage (k + 1) (appendWord w₂ (fun _ : Fin 1 => false))
                  have hΔ_mod_ne : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k)) Δ ≠ 0 := by
                    intro h0
                    have hsub : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k))
                        (zPreimage (k + 1) (appendWord w₁ (fun _ : Fin 1 => false))) =
                        ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k))
                        (zPreimage (k + 1) (appendWord w₂ (fun _ : Fin 1 => false))) := by
                      simpa [Δ, map_sub, sub_eq_zero] using h0
                    have h1 := zPreimage_appendWord_mod (t₀ := k) (s := 1) w₁ (fun _ : Fin 1 => false)
                    have h2 := zPreimage_appendWord_mod (t₀ := k) (s := 1) w₂ (fun _ : Fin 1 => false)
                    rw [h1, h2] at hsub
                    exact hne (zPreimage_injective k hsub).symm
                  have hΔ_ne : Δ ≠ 0 := fun h0 => hΔ_mod_ne (by simp [h0])
                  rw [if_neg hΔ_ne, if_neg (show
                      (ZMod.castHom (pow_dvd_pow 2 (Nat.pred_le (k + 1))) (ZMod (2 ^ (k + 1 - 1)))) Δ ≠ 0
                      from hΔ_mod_ne), sub_zero, mul_zero]
                · rw [sub_self, sum_addCharB_odd_eq (by omega : 1 ≤ k + 1)]
                  simp only [↓reduceIte, map_zero, Nat.add_sub_cancel]
                  have hpow : (2 : ℂ) ^ (k + 1) = 2 * (2 : ℂ) ^ k := by rw [pow_succ']
                  push_cast; rw [hpow]; ring
          _ = ((2 ^ k : ℕ) : ℂ) *
                ∑ w₁ ∈ ballotFinset 0 0 k, (shellCountDiff (k + 1 + s) (k + 1) (finOnes k w₁) : ℂ) ^ 2 := by
                rw [Finset.mul_sum]
      exact hcal.trans (by push_cast; rfl)
    exact_mod_cast hc_eq
  calc ∑ r₀ ∈ (Finset.range (2 ^ (k + 1))).filter Odd,
        ‖ballotNu 0 0 (k + 1 + s) (((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (k + 1 + s))))‖ ^ 2
      = (∑ r₀ ∈ (Finset.range (2 ^ (k + 1))).filter Odd,
          ‖ballotFourierSum 0 0 (k + 1 + s) (((2 ^ s * r₀ : ℕ) : ZMod (2 ^ (k + 1 + s))))‖ ^ 2) /
          ((ballotCount 0 0 (k + 1 + s) : ℝ) ^ 2) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun r₀ _ => ?_
          unfold ballotNu
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hcnt_pos.le, div_pow]
    _ = (((2 ^ k : ℕ) : ℝ) *
          ∑ w' ∈ ballotFinset 0 0 k, (shellCountDiff (k + 1 + s) (k + 1) (finOnes k w') : ℝ) ^ 2) /
          ((ballotCount 0 0 (k + 1 + s) : ℝ) ^ 2) := by rw [hsum_sq]
    _ = ((2 ^ k : ℕ) : ℝ) / ((ballotCount 0 0 (k + 1 + s) : ℝ) ^ 2) *
          ∑ w' ∈ ballotFinset 0 0 k, (shellCountDiff (k + 1 + s) (k + 1) (finOnes k w') : ℝ) ^ 2 := by ring

/-- **Theorem 1 (`0` Axioms, Exact Closed-Form Conductor-Shell `L²` Parseval on Actual `C_L`):**
For every `L ≥ 1` and `1 ≤ l ≤ L`, the odd-shell `L²` energy at conductor `2^l` equals the exact
weighted variance of completion counts `shellCountDiff L l m` over `ballotFinset 0 0 (l - 1)`. -/
theorem exact_actual_ballot_conductor_shell_l2_parseval {L l : ℕ}
    (hL : 1 ≤ L) (hl1 : 1 ≤ l) (hlL : l ≤ L) :
    ∑ r₀ ∈ (Finset.range (2 ^ l)).filter Odd,
        ‖ballotNu 0 0 L (((2 ^ (L - l) * r₀ : ℕ) : ZMod (2 ^ L)))‖ ^ 2 =
      ((2 ^ (l - 1) : ℕ) : ℝ) / ((ballotCount 0 0 L : ℝ) ^ 2) *
        ∑ w' ∈ ballotFinset 0 0 (l - 1), (shellCountDiff L l (finOnes (l - 1) w') : ℝ) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hlL
  rw [show k.succ + s - k.succ = s by omega, show k.succ - 1 = k by omega]
  exact exact_actual_ballot_conductor_shell_l2_parseval_aux k s

/-- **Pure-Free Depth Corollary (`0` Axioms):**
Whenever `L ≥ 2` and `2^L < 3^{ballotMinM (L - 1)}`, every odd frequency at conductor `2^L`
vanishes. (At `L = 1`, `ballotMinM 0 = 1` satisfies `2^1 < 3^1` while `‖ballotNu 0 0 1 1‖^2 = 1`.) -/
theorem pure_free_depth_odd_shell_l2_eq_zero {L : ℕ} (hL : 2 ≤ L)
    (hfree : 2 ^ L < 3 ^ ballotMinM (L - 1)) :
    ∑ r₀ ∈ (Finset.range (2 ^ L)).filter Odd,
        ‖ballotNu 0 0 L ((r₀ : ZMod (2 ^ L)))‖ ^ 2 = 0 := by
  have h := exact_actual_ballot_conductor_shell_l2_parseval (by omega : 1 ≤ L) (by omega : 1 ≤ L) le_rfl
  simp only [Nat.sub_self, pow_zero, one_mul] at h
  rw [h]
  have hzero : ∑ w' ∈ ballotFinset 0 0 (L - 1),
      (shellCountDiff L L (finOnes (L - 1) w') : ℝ) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun w' hw' => ?_
    have hm_ge : ballotMinM (L - 1) ≤ finOnes (L - 1) w' := by
      simp only [ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        IsShiftedStrictBallot, zero_add] at hw'
      have hlast := hw' ⟨L - 2, by omega⟩
      have heq : L - 2 + 1 = L - 1 := by omega
      rw [heq] at hlast
      exact ballotMinM_le_of_lt (by simpa [finOnes] using hlast)
    have hlt0 : 2 ^ L < 3 ^ finOnes (L - 1) w' :=
      lt_of_lt_of_le hfree (Nat.pow_le_pow_right (by decide) hm_ge)
    have hlt1 : 2 ^ L < 3 ^ (finOnes (L - 1) w' + 1) :=
      lt_of_lt_of_le hlt0 (Nat.pow_le_pow_right (by decide) (by omega))
    unfold shellCountDiff
    simp [hlt0, hlt1, ballotCount_zero]
  rw [hzero, mul_zero]


end

end CollatzAnalytic.BallotShellParsevalBase

/- APAF Bioinformatics | BallotShellParsevalBase.lean | Approved | 2026-12-20 -/
