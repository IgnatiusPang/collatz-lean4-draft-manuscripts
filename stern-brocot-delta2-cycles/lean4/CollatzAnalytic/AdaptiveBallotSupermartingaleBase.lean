/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase


/-!
# Adaptive `Δ ∈ {2, 3, 4}` Ballot Supermartingale & `h = 7` Ridout Cap (`#602` Base 2)

Provides the pure-`ℕ` adaptive boundary-bypass supermartingale and `n = 1` Ridout streak cap on
the actual strict-ballot tree `C_L`:
1. **`h = 7` Quiet Predicate, Loud Contraction, & Adaptive Forcing (`0` axioms):**
   - `isQuiet7`, `abs_cos_le_of_not_isQuiet7` (`≤ cos(π / 128)`)
   - `h7_adaptive_parent_child_forcing` (`dn ∈ [2, 4]`, `dj ≤ dn`, `16 + 81 = 97 < 128`)
   - `lamBal := 1 - (2 / 11) * (1 - cos(π / 128))` (`0 < lamBal < 1`)
2. **Unified Odd/Even Adaptive Supermartingale `ballotAdaptU2` (`0` axioms):**
   - `addCharB_two_pow_mul_cast_eq`
   - `ballotAdaptU2`, `ballotAdaptU2_nonneg`, `ballotAdaptU2_le_one`,
     `norm_ballotNu_le_ballotAdaptU2`
3. **Adaptive Lookahead `qAh7`, Bounded-Streak Decay, & `n = 1` Ridout Cap:**
   - `qAh7`, `exists_quiet7_chain_of_qAh7`, `ballotAdaptU2_bounded_streak_decay`
   - `ridout_caps_qAh7_of_schlickewei` (reusing `#598`'s `SchlickeweiSAdicSubspaceProp` and
     public `padicValNat_three_bound_of_dvd`)
-/

namespace CollatzAnalytic.AdaptiveBallotSupermartingaleBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.PascalPhysicalSupermartingaleAndQuietForcingBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase

/-! ## 1. `h = 7` Quiet Predicate, Loud Contraction, & Adaptive Integer Forcing -/

/-- `h = 7` quiet-node predicate matching adaptive step jumps `dn ∈ {2, 3, 4}`. -/
def isQuiet7 (n j r : ℕ) : Bool :=
  decide (|signedRes n j r| < (2 : ℤ) ^ (n - 7))

/-- On every `h = 7` loud node (`n ≥ 8`), `|cos(π * nodeU n j r / 2^n)| ≤ cos(π / 128)`. -/
theorem abs_cos_le_of_not_isQuiet7 {n j r : ℕ} (hn : 8 ≤ n) (hloud : isQuiet7 n j r = false) :
    |Real.cos (Real.pi * (nodeU n j r : ℝ) / ((2 ^ n : ℕ) : ℝ))| ≤ Real.cos (Real.pi / 128) := by
  have habs_ge : (2 : ℤ) ^ (n - 7) ≤ |signedRes n j r| := by
    unfold isQuiet7 at hloud
    simp only [decide_eq_false_iff_not, not_lt] at hloud
    exact hloud
  have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have h2n7_pos : (0 : ℝ) < ((2 : ℝ) ^ (n - 7)) := by positivity
  have hratio_eq : ((2 : ℝ) ^ (n - 7)) / ((2 ^ n : ℕ) : ℝ) = (1 : ℝ) / 128 := by
    have hnat : 2 ^ n = 128 * 2 ^ (n - 7) := by
      conv_lhs => rw [show n = 7 + (n - 7) by omega, pow_add]; norm_num
    have hr : ((2 ^ n : ℕ) : ℝ) = 128 * (2 : ℝ) ^ (n - 7) := by exact_mod_cast hnat
    rw [hr]; field_simp [ne_of_gt h2n7_pos]
  set u : ℕ := nodeU n j r
  have hu_lt : u < 2 ^ n := ZMod.val_lt _
  have habs_le_half : |signedRes n j r| ≤ (2 : ℤ) ^ (n - 1) := by
    have h2n_eq : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have hu_z : (u : ℤ) < (2 : ℤ) ^ n := by exact_mod_cast hu_lt
    unfold signedRes; dsimp only
    split_ifs with hle
    · rw [abs_of_nonneg (by positivity)]; omega
    · rw [abs_of_neg (by omega)]; omega
  have hdiv_le_half : |(signedRes n j r : ℝ)| / ((2 ^ n : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ h2n_pos (by norm_num : (0 : ℝ) < 2)]
    have hcast : |(signedRes n j r : ℝ)| ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast habs_le_half
    have h2n_r : ((2 ^ n : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (n - 1) := by
      exact_mod_cast (show 2 ^ n = 2 * 2 ^ (n - 1) by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ'])
    linarith
  have hcos_eq : |Real.cos (Real.pi * (u : ℝ) / ((2 ^ n : ℕ) : ℝ))| =
      Real.cos (Real.pi * (|(signedRes n j r : ℝ)| / ((2 ^ n : ℕ) : ℝ))) := by
    have hcos_nn : 0 ≤ Real.cos (Real.pi * (|(signedRes n j r : ℝ)| / ((2 ^ n : ℕ) : ℝ))) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [Real.pi_pos, div_nonneg (abs_nonneg (signedRes n j r : ℝ)) h2n_pos.le],
          by nlinarith [Real.pi_pos]⟩
    unfold signedRes; dsimp only
    split_ifs with hle
    · change |Real.cos (Real.pi * (u : ℝ) / ((2 ^ n : ℕ) : ℝ))| =
        Real.cos (Real.pi * (|(u : ℝ)| / ((2 ^ n : ℕ) : ℝ)))
      have harg_eq : Real.pi * (u : ℝ) / ((2 ^ n : ℕ) : ℝ) =
          Real.pi * ((u : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by ring
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ)), harg_eq]
      have hsr : signedRes n j r = (u : ℤ) := by unfold signedRes; dsimp only; simp [hle]; rfl
      rw [hsr] at hcos_nn
      have hnn' : 0 ≤ Real.cos (Real.pi * ((u : ℝ) / ((2 ^ n : ℕ) : ℝ))) := by
        simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ))] using hcos_nn
      exact abs_of_nonneg hnn'
    · have hsr : signedRes n j r = (u : ℤ) - (2 : ℤ) ^ n := by
        unfold signedRes; dsimp only; simp [hle]; rfl
      have hneg : ((u : ℤ) - (2 : ℤ) ^ n : ℤ) < 0 := by
        have : (u : ℤ) < (2 : ℤ) ^ n := by exact_mod_cast hu_lt
        omega
      have habs_sub : |(((u : ℤ) - (2 : ℤ) ^ n : ℤ) : ℝ)| = ((2 ^ n : ℕ) : ℝ) - (u : ℝ) := by
        push_cast; rw [abs_of_neg (by exact_mod_cast hneg)]; ring
      rw [hsr] at hcos_nn; rw [habs_sub] at hcos_nn ⊢
      have harg_eq : Real.pi * ((((2 ^ n : ℕ) : ℝ) - (u : ℝ)) / ((2 ^ n : ℕ) : ℝ)) =
          Real.pi - Real.pi * (u : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
        field_simp [ne_of_gt h2n_pos]
      rw [harg_eq, Real.cos_pi_sub] at hcos_nn ⊢
      rw [abs_of_nonpos (by linarith)]
  rw [hcos_eq]
  refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ ?_
  · refine ⟨by positivity, by linarith [Real.pi_pos]⟩
  · refine ⟨by positivity, by nlinarith [Real.pi_pos]⟩
  · have hdiv_lo : (1 : ℝ) / 128 ≤ |(signedRes n j r : ℝ)| / ((2 ^ n : ℕ) : ℝ) := by
      rw [← hratio_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast habs_ge) h2n_pos.le
    nlinarith [Real.pi_pos]

/-- **Exact Adaptive `h = 7` Parent-Child Integer Forcing (`0` Axioms):**
For `dn ∈ [2, 4]`, `dj ≤ 4`, and `n_chi ≥ 9`, `isQuiet7 (n_chi + dn) j r = true` and
`isQuiet7 n_chi (j + dj) r = true` force `signedRes (n_chi + dn) j r = 3^dj * signedRes n_chi (j + dj) r`
(`2^4 + 3^4 = 16 + 81 = 97 < 128 = 2^7`). -/
theorem h7_adaptive_parent_child_forcing {n_chi dn dj j r : ℕ}
    (hn : 9 ≤ n_chi) (hdn : dn ≤ 4) (hdj : dj ≤ 4)
    (hpar : isQuiet7 (n_chi + dn) j r = true) (hchi : isQuiet7 n_chi (j + dj) r = true) :
    signedRes (n_chi + dn) j r = (3 : ℤ) ^ dj * signedRes n_chi (j + dj) r := by
  have hp_lt : |signedRes (n_chi + dn) j r| < (2 : ℤ) ^ (n_chi + dn - 7) := by
    unfold isQuiet7 at hpar; exact of_decide_eq_true hpar
  have hc_lt : |signedRes n_chi (j + dj) r| < (2 : ℤ) ^ (n_chi - 7) := by
    unfold isQuiet7 at hchi; exact of_decide_eq_true hchi
  have hd_p : (2 : ℤ) ^ n_chi ∣ ((3 : ℤ) ^ (1 + j) * signedRes (n_chi + dn) j r - (r : ℤ)) :=
    dvd_trans (pow_dvd_pow 2 (by omega : n_chi ≤ n_chi + dn))
      (two_pow_dvd_three_pow_mul_signedRes_sub (n_chi + dn) j r)
  have hd_c : (2 : ℤ) ^ n_chi ∣ ((3 : ℤ) ^ (1 + (j + dj)) * signedRes n_chi (j + dj) r - (r : ℤ)) :=
    two_pow_dvd_three_pow_mul_signedRes_sub n_chi (j + dj) r
  have hd_diff : (2 : ℤ) ^ n_chi ∣
      (3 : ℤ) ^ (1 + j) * (signedRes (n_chi + dn) j r - (3 : ℤ) ^ dj * signedRes n_chi (j + dj) r) := by
    have hsub := dvd_sub hd_p hd_c
    have heq : ((3 : ℤ) ^ (1 + j) * signedRes (n_chi + dn) j r - (r : ℤ)) -
        ((3 : ℤ) ^ (1 + (j + dj)) * signedRes n_chi (j + dj) r - (r : ℤ)) =
        (3 : ℤ) ^ (1 + j) * (signedRes (n_chi + dn) j r - (3 : ℤ) ^ dj * signedRes n_chi (j + dj) r) := by
      rw [show 1 + (j + dj) = (1 + j) + dj by omega, pow_add]; ring
    rwa [heq] at hsub
  have hd_res : (2 : ℤ) ^ n_chi ∣ (signedRes (n_chi + dn) j r - (3 : ℤ) ^ dj * signedRes n_chi (j + dj) r) := by
    have hcop : IsCoprime ((2 : ℤ) ^ n_chi) ((3 : ℤ) ^ (1 + j)) := by
      have hnc : Nat.Coprime (2 ^ n_chi) (3 ^ (1 + j)) :=
        (by decide : Nat.Coprime 2 3).pow n_chi (1 + j)
      exact Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_pow] using hnc)
    exact hcop.dvd_of_dvd_mul_left hd_diff
  have h2p_le : (2 : ℤ) ^ (n_chi + dn - 7) ≤ 16 * (2 : ℤ) ^ (n_chi - 7) := by
    calc (2 : ℤ) ^ (n_chi + dn - 7)
        ≤ (2 : ℤ) ^ ((n_chi - 7) + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 16 * (2 : ℤ) ^ (n_chi - 7) := by rw [pow_add]; ring
  have h3d_le : (3 : ℤ) ^ dj ≤ 81 := by
    calc (3 : ℤ) ^ dj ≤ (3 : ℤ) ^ 4 := pow_le_pow_right₀ (by norm_num) hdj
      _ = 81 := by norm_num
  have h2n : (2 : ℤ) ^ n_chi = 128 * (2 : ℤ) ^ (n_chi - 7) := by
    have : n_chi = (n_chi - 7) + 7 := by omega
    conv_lhs => rw [this]
    rw [pow_add]; ring
  have habs_bd : |signedRes (n_chi + dn) j r - (3 : ℤ) ^ dj * signedRes n_chi (j + dj) r| < (2 : ℤ) ^ n_chi := by
    have h3p : (0 : ℤ) ≤ (3 : ℤ) ^ dj := pow_nonneg (by norm_num) dj
    have h2_pos : (0 : ℤ) < (2 : ℤ) ^ (n_chi - 7) := pow_pos (by norm_num) (n_chi - 7)
    have hc_nn : 0 ≤ |signedRes n_chi (j + dj) r| := abs_nonneg _
    calc |signedRes (n_chi + dn) j r - (3 : ℤ) ^ dj * signedRes n_chi (j + dj) r|
        ≤ |signedRes (n_chi + dn) j r| + |(3 : ℤ) ^ dj * signedRes n_chi (j + dj) r| := abs_sub _ _
      _ = |signedRes (n_chi + dn) j r| + (3 : ℤ) ^ dj * |signedRes n_chi (j + dj) r| := by
            rw [abs_mul, abs_of_nonneg h3p]
      _ < 16 * (2 : ℤ) ^ (n_chi - 7) + 81 * (2 : ℤ) ^ (n_chi - 7) := by
            have h1 : |signedRes (n_chi + dn) j r| < 16 * (2 : ℤ) ^ (n_chi - 7) := lt_of_lt_of_le hp_lt h2p_le
            have h2 : (3 : ℤ) ^ dj * |signedRes n_chi (j + dj) r| ≤ 81 * (2 : ℤ) ^ (n_chi - 7) :=
              calc (3 : ℤ) ^ dj * |signedRes n_chi (j + dj) r|
                  ≤ 81 * |signedRes n_chi (j + dj) r| := mul_le_mul_of_nonneg_right h3d_le hc_nn
                _ ≤ 81 * (2 : ℤ) ^ (n_chi - 7) := mul_le_mul_of_nonneg_left hc_lt.le (by norm_num)
            linarith
      _ < 128 * (2 : ℤ) ^ (n_chi - 7) := by linarith
      _ = (2 : ℤ) ^ n_chi := h2n.symm
  have hzero : signedRes (n_chi + dn) j r - (3 : ℤ) ^ dj * signedRes n_chi (j + dj) r = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd_res (by
      have h1 : (((signedRes (n_chi + dn) j r - (3 : ℤ) ^ dj * signedRes n_chi (j + dj) r).natAbs : ℕ) : ℤ) <
          ((((2 : ℤ) ^ n_chi).natAbs : ℕ) : ℤ) := by
        simpa only [Int.natCast_natAbs, abs_of_pos (pow_pos (by norm_num : (0 : ℤ) < 2) n_chi)] using habs_bd
      exact Int.ofNat_lt.mp h1)
  linarith

/-- Universal strict-ballot loud contraction factor `λ_bal := 1 - (2/11) (1 - cos(π / 128))`. -/
def lamBal : ℝ :=
  1 - (2 / 11 : ℝ) * (1 - Real.cos (Real.pi / 128))

lemma cos_pi_div_128_lt_one : Real.cos (Real.pi / 128) < 1 := by
  have h0 : (0 : ℝ) < Real.pi / 128 := by positivity
  have hpi : Real.pi / 128 ≤ Real.pi := by linarith [Real.pi_pos]
  have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hpi⟩ h0
  simpa [Real.cos_zero] using h

lemma cos_pi_div_128_nonneg : 0 ≤ Real.cos (Real.pi / 128) :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

lemma lamBal_pos : 0 < lamBal := by
  unfold lamBal; linarith [cos_pi_div_128_nonneg]

lemma lamBal_lt_one : lamBal < 1 := by
  unfold lamBal; linarith [cos_pi_div_128_lt_one]

/-! ## 2. `2^v` Collapse & Adaptive Boundary-Bypass Supermartingale `ballotAdaptU2` -/

lemma addCharB_two_pow_mul_cast_eq (n v : ℕ) (u : ZMod (2 ^ (n + v))) :
    addCharB (n + v) (((2 ^ v : ℕ) : ZMod (2 ^ (n + v))) * u) =
      addCharB n (ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n + v)) (ZMod (2 ^ n)) u) := by
  induction v with
  | zero =>
      simp only [Nat.add_zero, pow_zero, Nat.cast_one, one_mul]
      have hid : ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n)) (ZMod (2 ^ n)) = RingHom.id _ :=
        Subsingleton.elim _ _
      rw [hid]; rfl
  | succ v ih =>
      have h1 : addCharB ((n + v) + 1)
          ((2 : ZMod (2 ^ ((n + v) + 1))) *
            (((2 ^ v : ℕ) : ZMod (2 ^ ((n + v) + 1))) * u)) =
          addCharB (n + v)
            (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (n + v))) (ZMod (2 ^ (n + v)))
              (((2 ^ v : ℕ) : ZMod (2 ^ ((n + v) + 1))) * u)) :=
        addCharB_two_mul_cast_eq (n + v) _
      have hmul_eq : (2 : ZMod (2 ^ ((n + v) + 1))) *
          (((2 ^ v : ℕ) : ZMod (2 ^ ((n + v) + 1))) * u) =
          ((2 ^ (v + 1) : ℕ) : ZMod (2 ^ ((n + v) + 1))) * u := by
        rw [← mul_assoc]; congr 1; push_cast [pow_succ']; ring
      rw [hmul_eq] at h1
      have hcast : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (n + v))) (ZMod (2 ^ (n + v)))
          (((2 ^ v : ℕ) : ZMod (2 ^ ((n + v) + 1))) * u) =
          ((2 ^ v : ℕ) : ZMod (2 ^ (n + v))) *
            ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (n + v))) (ZMod (2 ^ (n + v))) u := by
        rw [map_mul, map_natCast]
      rw [hcast, ih] at h1
      have hcomp : (ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n + v)) (ZMod (2 ^ n))).comp
          (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (n + v))) (ZMod (2 ^ (n + v)))) =
          ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ (n + v) + 1)) (ZMod (2 ^ n)) :=
        Subsingleton.elim _ _
      have happ := congrArg (fun f => f u) hcomp
      exact h1.trans (congrArg (addCharB n) happ)

lemma norm_cos_two_pow_mul_eq (n v j r : ℕ) :
    |Real.cos (Real.pi *
      (((3 : ZMod (2 ^ ((n + v))))⁻¹ *
        (((2 ^ v : ℕ) : ZMod (2 ^ (n + v))) *
          ((3 : ZMod (2 ^ (n + v)))⁻¹ ^ j * (r : ZMod (2 ^ (n + v)))))).val : ℝ) /
      ((2 ^ (n + v) : ℕ) : ℝ))| =
    |Real.cos (Real.pi * (nodeU n j r : ℝ) / ((2 ^ n : ℕ) : ℝ))| := by
  have hc : ∀ (x : ZMod (2 ^ (n + v))),
      ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n + v)) (ZMod (2 ^ n))
        ((3 : ZMod (2 ^ (n + v)))⁻¹ * x) =
      (3 : ZMod (2 ^ n))⁻¹ *
        ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n + v)) (ZMod (2 ^ n)) x := by
    intro x
    rw [map_mul]
    congr 1
    have hmul : (3 : ZMod (2 ^ n)) *
        ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n + v)) (ZMod (2 ^ n))
          ((3 : ZMod (2 ^ (n + v)))⁻¹) = 1 := by
      have h3 : (3 : ZMod (2 ^ n)) =
          ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n + v)) (ZMod (2 ^ n)) 3 :=
        (map_ofNat _ 3).symm
      rw [h3, ← map_mul, three_mul_inv_zmod, map_one]
    exact zmod_inv_three_mul_left_cancel (by rw [hmul, three_mul_inv_zmod])
  have hcast_pow : ∀ e : ℕ,
      ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n + v)) (ZMod (2 ^ n))
        ((3 : ZMod (2 ^ (n + v)))⁻¹ ^ e) = (3 : ZMod (2 ^ n))⁻¹ ^ e := fun e => by
    induction e with
    | zero => rw [pow_zero, pow_zero, map_one]
    | succ e ih => rw [pow_succ', pow_succ', hc, ih]
  set w : ZMod (2 ^ (n + v)) := (3 : ZMod (2 ^ (n + v)))⁻¹ ^ (1 + j) * (r : ZMod (2 ^ (n + v)))
  have hval_eq : (((3 : ZMod (2 ^ (n + v)))⁻¹ *
        (((2 ^ v : ℕ) : ZMod (2 ^ (n + v))) *
          ((3 : ZMod (2 ^ (n + v)))⁻¹ ^ j * (r : ZMod (2 ^ (n + v)))))).val) =
      2 ^ v * (ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n + v)) (ZMod (2 ^ n)) w).val := by
    have hrearr : (3 : ZMod (2 ^ (n + v)))⁻¹ *
        (((2 ^ v : ℕ) : ZMod (2 ^ (n + v))) *
          ((3 : ZMod (2 ^ (n + v)))⁻¹ ^ j * (r : ZMod (2 ^ (n + v))))) =
        ((2 ^ v : ℕ) : ZMod (2 ^ (n + v))) * w := by
      dsimp only [w]; rw [show 1 + j = j + 1 by omega, pow_succ]; ring
    rw [hrearr]
    have hmod : ((2 ^ v * (ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n + v)) (ZMod (2 ^ n)) w).val : ℕ) :
        ZMod (2 ^ (n + v))) = ((2 ^ v : ℕ) : ZMod (2 ^ (n + v))) * w := by
      set u0 := (ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n + v)) (ZMod (2 ^ n)) w).val
      have hcast_w : ((u0 : ℕ) : ZMod (2 ^ n)) = (w.val : ZMod (2 ^ n)) := by
        rw [ZMod.natCast_zmod_val]
        have : (w.val : ZMod (2 ^ (n + v))) = w := ZMod.natCast_zmod_val w
        conv_rhs => rw [← this]
        simp
      have hd_int : (2 : ℤ) ^ n ∣ ((u0 : ℤ) - (w.val : ℤ)) := by
        have hz : (((u0 : ℤ) - (w.val : ℤ) : ℤ) : ZMod (2 ^ n)) = 0 := by
          push_cast; rw [hcast_w, sub_self]
        rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
      have hd_big : (2 : ℤ) ^ (n + v) ∣ ((2 ^ v * u0 : ℤ) - (2 ^ v * w.val : ℤ)) := by
        rw [pow_add, mul_comm ((2 : ℤ) ^ n), ← mul_sub]
        exact mul_dvd_mul_left _ hd_int
      have hzeq : (((2 ^ v * u0 : ℤ) - (2 ^ v * w.val : ℤ) : ℤ) : ZMod (2 ^ (n + v))) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd_big
      push_cast at hzeq
      rw [ZMod.natCast_zmod_val] at hzeq
      have := sub_eq_zero.mp hzeq
      simpa [Nat.cast_mul] using this
    rw [← hmod]
    have : NeZero (2 ^ (n + v)) := ⟨by positivity⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    have hlt := ZMod.val_lt (ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n + v)) (ZMod (2 ^ n)) w)
    calc 2 ^ v * (ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n + v)) (ZMod (2 ^ n)) w).val
        < 2 ^ v * 2 ^ n := Nat.mul_lt_mul_of_pos_left hlt (by positivity)
      _ = 2 ^ (n + v) := by rw [pow_add, mul_comm]
  have hw_cast : ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n + v)) (ZMod (2 ^ n)) w =
      (3 : ZMod (2 ^ n))⁻¹ ^ (1 + j) * (r : ZMod (2 ^ n)) := by
    dsimp only [w]; rw [map_mul, hcast_pow, map_natCast]
  rw [hval_eq, hw_cast]
  change |Real.cos (Real.pi * ((2 ^ v * nodeU n j r : ℕ) : ℝ) / ((2 ^ (n + v) : ℕ) : ℝ))| =
    |Real.cos (Real.pi * (nodeU n j r : ℝ) / ((2 ^ n : ℕ) : ℝ))|
  have h2v : (0 : ℝ) < (2 : ℝ) ^ v := by positivity
  congr 2
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, pow_add, Nat.cast_ofNat]
  push_cast
  field_simp [ne_of_gt h2v]

/-- Adaptive boundary-bypass supermartingale `ballotAdaptU2 L L_eff t m r` by well-founded
recursion on `L_eff - t`. Handles both odd and even frequencies `r_full = 2^v * r` (`L = L_eff + v`). -/
def ballotAdaptU2 (L L_eff t m r : ℕ) : ℝ :=
  if h : t + 16 ≤ L_eff ∧ L_eff ≤ L then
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
    ((d00 : ℝ) / (cnt : ℝ)) * ballotAdaptU2 L L_eff t₂ m₁ r +
      (2 * ((d01 : ℝ) / (cnt : ℝ)) * c_val) * ballotAdaptU2 L L_eff t₂ (m₁ + 1) r +
      ((d11 : ℝ) / (cnt : ℝ)) * ballotAdaptU2 L L_eff t₂ (m₁ + 2) r
  else 1
termination_by L_eff - t
decreasing_by all_goals omega

lemma ballotAdaptU2_nonneg (L L_eff t m r : ℕ) : 0 ≤ ballotAdaptU2 L L_eff t m r := by
  unfold ballotAdaptU2
  split_ifs with h
  · have h0 := ballotAdaptU2_nonneg L L_eff (t + forcedOnes t m + 2) (m + forcedOnes t m) r
    have h1 := ballotAdaptU2_nonneg L L_eff (t + forcedOnes t m + 2) (m + forcedOnes t m + 1) r
    have h2 := ballotAdaptU2_nonneg L L_eff (t + forcedOnes t m + 2) (m + forcedOnes t m + 2) r
    positivity
  · norm_num
termination_by L_eff - t
decreasing_by all_goals omega

lemma ballotAdaptU2_le_one (L L_eff r t m : ℕ) (hle : 2 ^ t ≤ 3 ^ m) :
    ballotAdaptU2 L L_eff t m r ≤ 1 := by
  unfold ballotAdaptU2
  split_ifs with h
  · dsimp only
    set b := forcedOnes t m
    set t₁ := t + b
    set m₁ := m + b
    set t₂ := t₁ + 2
    have hb := forcedOnes_le_two t m
    have hint : 2 ^ (t₁ + 1) < 3 ^ m₁ := forcedOnes_interior hle
    have hle_m1 : 2 ^ t₂ ≤ 3 ^ (m₁ + 1) := by
      have h1 : 2 ^ t₂ < 3 ^ (m₁ + 1) := by
        rw [show t₂ = (t₁ + 1) + 1 by omega, pow_succ, pow_succ]; omega
      exact h1.le
    have hle_m2 : 2 ^ t₂ ≤ 3 ^ (m₁ + 2) := le_trans hle_m1 (Nat.pow_le_pow_right (by decide) (by omega))
    have ih1 := ballotAdaptU2_le_one L L_eff r t₂ (m₁ + 1) hle_m1
    have ih2 := ballotAdaptU2_le_one L L_eff r t₂ (m₁ + 2) hle_m2
    have hcnt_eq : ballotCount t₁ m₁ (L - t₁) =
        (if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0) +
        2 * ballotCount t₂ (m₁ + 1) (L - t₂) +
        ballotCount t₂ (m₁ + 2) (L - t₂) := by
      have hlen : L - t₁ = (L - t₂) + 2 := by omega
      rw [hlen]; exact ballotCount_two_step_interior hint
    have hcnt_pos : (0 : ℝ) < (ballotCount t₁ m₁ (L - t₁) : ℝ) := by
      exact_mod_cast ballotCount_pos_of_ge
        (le_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega : t₁ < t₁ + 1)) hint.le))
    have hcos : |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))| ≤ 1 :=
      Real.abs_cos_le_one _
    set w0 : ℝ := ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
    set w1 : ℝ := (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
    set w2 : ℝ := (ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
    have hsum_one : w0 + 2 * w1 + w2 = 1 := by
      have hcr : (ballotCount t₁ m₁ (L - t₁) : ℝ) =
          ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) +
          2 * (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) +
          (ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) := by exact_mod_cast hcnt_eq
      dsimp only [w0, w1, w2]; field_simp [ne_of_gt hcnt_pos]; linarith
    have hd00_bd : w0 * ballotAdaptU2 L L_eff t₂ m₁ r ≤ w0 := by
      dsimp only [w0]
      split_ifs with ha
      · exact mul_le_of_le_one_right (by positivity) (ballotAdaptU2_le_one L L_eff r t₂ m₁ ha.le)
      · simp
    have hd01_nn : 0 ≤ w1 := by dsimp only [w1]; positivity
    have hd11_nn : 0 ≤ w2 := by dsimp only [w2]; positivity
    have hu1_nn := ballotAdaptU2_nonneg L L_eff t₂ (m₁ + 1) r
    have hu2_nn := ballotAdaptU2_nonneg L L_eff t₂ (m₁ + 2) r
    calc w0 * ballotAdaptU2 L L_eff t₂ m₁ r +
          (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
            ballotAdaptU2 L L_eff t₂ (m₁ + 1) r +
          w2 * ballotAdaptU2 L L_eff t₂ (m₁ + 2) r
        ≤ w0 + 2 * w1 * 1 + w2 * 1 := by
            have h1 : (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
                ballotAdaptU2 L L_eff t₂ (m₁ + 1) r ≤ 2 * w1 * 1 := by
              calc _ ≤ (2 * w1 * 1) * ballotAdaptU2 L L_eff t₂ (m₁ + 1) r :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos (by positivity)) hu1_nn
                _ ≤ 2 * w1 * 1 := mul_le_of_le_one_right (by positivity) ih1
            have h2 : w2 * ballotAdaptU2 L L_eff t₂ (m₁ + 2) r ≤ w2 * 1 :=
              mul_le_mul_of_nonneg_left ih2 hd11_nn
            linarith
      _ = 1 := by linarith
  · norm_num
termination_by L_eff - t
decreasing_by all_goals omega

lemma norm_ballotNu_forced_step {t m n v : ℕ} (hle : 2 ^ t ≤ 3 ^ m)
    (r : ℕ) (hn : forcedOnes t m ≤ n) :
    let b := forcedOnes t m
    let t₁ := t + b
    let m₁ := m + b
    ballotCount t m n = ballotCount t₁ m₁ (n - b) ∧
    ‖ballotNu t m n (((2 ^ v : ℕ) : ZMod (2 ^ n)) *
        ((3 : ZMod (2 ^ n))⁻¹ ^ m * (r : ZMod (2 ^ n))))‖ =
      ‖ballotNu t₁ m₁ (n - b) (((2 ^ v : ℕ) : ZMod (2 ^ (n - b))) *
        ((3 : ZMod (2 ^ (n - b)))⁻¹ ^ m₁ * (r : ZMod (2 ^ (n - b)))))‖ := by
  have hstep : ∀ {t0 m0 n0 : ℕ} (hd : ¬ (2 ^ (t0 + 1) < 3 ^ m0))
      (ha : 2 ^ (t0 + 1) < 3 ^ (m0 + 1)),
      ballotCount t0 m0 (n0 + 1) = ballotCount (t0 + 1) (m0 + 1) n0 ∧
      ‖ballotNu t0 m0 (n0 + 1) (((2 ^ v : ℕ) : ZMod (2 ^ (n0 + 1))) *
          ((3 : ZMod (2 ^ (n0 + 1)))⁻¹ ^ m0 * (r : ZMod (2 ^ (n0 + 1)))))‖ =
        ‖ballotNu (t0 + 1) (m0 + 1) n0 (((2 ^ v : ℕ) : ZMod (2 ^ n0)) *
          ((3 : ZMod (2 ^ n0))⁻¹ ^ (m0 + 1) * (r : ZMod (2 ^ n0))))‖ := by
    intro t0 m0 n0 hd ha
    obtain ⟨hc, hf⟩ := ballotFourierSum_forced_one (n := n0) hd ha
      (((2 ^ v : ℕ) : ZMod (2 ^ (n0 + 1))) *
        ((3 : ZMod (2 ^ (n0 + 1)))⁻¹ ^ m0 * (r : ZMod (2 ^ (n0 + 1)))))
    refine ⟨hc, ?_⟩
    unfold ballotNu
    rw [norm_div, norm_div, hc, hf]
    have hfreq : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n0)) (ZMod (2 ^ n0))
        ((3 : ZMod (2 ^ (n0 + 1)))⁻¹ * (((2 ^ v : ℕ) : ZMod (2 ^ (n0 + 1))) *
          ((3 : ZMod (2 ^ (n0 + 1)))⁻¹ ^ m0 * (r : ZMod (2 ^ (n0 + 1)))))) =
      ((2 ^ v : ℕ) : ZMod (2 ^ n0)) *
        ((3 : ZMod (2 ^ n0))⁻¹ ^ (m0 + 1) * (r : ZMod (2 ^ n0))) := by
      rw [map_mul, castHom_three_inv, map_mul, map_natCast, map_mul, map_pow,
        castHom_three_inv, map_natCast, pow_succ']; ring
    rw [hfreq]
  intro b t₁ m₁
  have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 := by have := forcedOnes_le_two t m; omega
  rcases hb_cases with hb0 | hb1 | hb2
  · have ht1 : t₁ = t := by omega
    have hm1 : m₁ = m := by omega
    have hnb : n - b = n := by omega
    rw [ht1, hm1, hnb]; exact ⟨rfl, rfl⟩
  · have ⟨hd0, ha0⟩ := forcedOnes_step_alive hle (j := 0) (by omega)
    have hne : n = (n - 1) + 1 := by omega
    have ht1 : t₁ = t + 1 := by omega
    have hm1 : m₁ = m + 1 := by omega
    have hnb : n - b = n - 1 := by omega
    rw [ht1, hm1, hnb]; revert hne; generalize n - 1 = n0; rintro rfl
    exact hstep hd0 ha0
  · have ⟨hd0, ha0⟩ := forcedOnes_step_alive hle (j := 0) (by omega)
    have ⟨hd1, ha1⟩ := forcedOnes_step_alive hle (j := 1) (by omega)
    have hne : n = (n - 2) + 2 := by omega
    have ht1 : t₁ = t + 2 := by omega
    have hm1 : m₁ = m + 2 := by omega
    have hnb : n - b = n - 2 := by omega
    rw [ht1, hm1, hnb]; revert hne; generalize n - 2 = n0; rintro rfl
    obtain ⟨c1, f1⟩ := hstep (n0 := n0 + 1) hd0 ha0
    obtain ⟨c2, f2⟩ := hstep (n0 := n0) hd1 ha1
    exact ⟨c1.trans c2, f1.trans f2⟩

/-- **Unified Odd/Even Actual-Tree Supermartingale Bound (`0` Axioms):**
For `L = L_eff + v` (`v = v_2(r_full)`), every alive `(t, m)` obeys
`‖ballotNu t m (L - t) (2^v * 3^{-m} * r)‖ ≤ ballotAdaptU2 L L_eff t m r`. -/
theorem norm_ballotNu_le_ballotAdaptU2 (L L_eff v r : ℕ) (hL : L = L_eff + v)
    (t m : ℕ) (hle : 2 ^ t ≤ 3 ^ m) :
    ‖ballotNu t m (L - t) (((2 ^ v : ℕ) : ZMod (2 ^ (L - t))) *
      ((3 : ZMod (2 ^ (L - t)))⁻¹ ^ m * (r : ZMod (2 ^ (L - t)))))‖ ≤
    ballotAdaptU2 L L_eff t m r := by
  unfold ballotAdaptU2
  split_ifs with h
  · dsimp only
    set b := forcedOnes t m
    set t₁ := t + b
    set m₁ := m + b
    set t₂ := t₁ + 2
    have hb := forcedOnes_le_two t m
    have hint : 2 ^ (t₁ + 1) < 3 ^ m₁ := forcedOnes_interior hle
    have hnb : L - t - b = L - t₁ := by omega
    obtain ⟨hcnt_f, hnu_f⟩ := norm_ballotNu_forced_step (v := v) hle r (n := L - t) (by omega)
    rw [hnb] at hnu_f hcnt_f
    rw [hnu_f]
    have hlen : L - t₁ = (L - t₂) + 2 := by omega
    have hlen_eff : L_eff - t₁ = (L_eff - t₂) + 2 := by omega
    have hsub_eq : L - t₁ = (L_eff - t₁) + v := by omega
    set n0 : ℕ := L - t₂
    set r_cur : ZMod (2 ^ (n0 + 2)) :=
      ((2 ^ v : ℕ) : ZMod (2 ^ (n0 + 2))) *
        ((3 : ZMod (2 ^ (n0 + 2)))⁻¹ ^ m₁ * (r : ZMod (2 ^ (n0 + 2))))
    let c2 : ZMod (2 ^ (n0 + 2)) →+* ZMod (2 ^ n0) :=
      ZMod.castHom (pow_dvd_pow 2 (by omega : n0 ≤ n0 + 2)) (ZMod (2 ^ n0))
    have hc2_r : ∀ a : ℕ, c2 ((3 : ZMod (2 ^ (n0 + 2)))⁻¹ ^ a * r_cur) =
        ((2 ^ v : ℕ) : ZMod (2 ^ n0)) *
          ((3 : ZMod (2 ^ n0))⁻¹ ^ (m₁ + a) * (r : ZMod (2 ^ n0))) := fun a => by
      have hc3 : ZMod.castHom (pow_dvd_pow 2 (by omega : n0 ≤ n0 + 2)) (ZMod (2 ^ n0))
          ((3 : ZMod (2 ^ (n0 + 2)))⁻¹) = (3 : ZMod (2 ^ n0))⁻¹ := by
        have hmul : (3 : ZMod (2 ^ n0)) *
            ZMod.castHom (pow_dvd_pow 2 (by omega : n0 ≤ n0 + 2)) (ZMod (2 ^ n0))
              ((3 : ZMod (2 ^ (n0 + 2)))⁻¹) = 1 := by
          have h3 : (3 : ZMod (2 ^ n0)) =
              ZMod.castHom (pow_dvd_pow 2 (by omega : n0 ≤ n0 + 2)) (ZMod (2 ^ n0)) 3 :=
            (map_ofNat _ 3).symm
          rw [h3, ← map_mul, three_mul_inv_zmod, map_one]
        exact zmod_inv_three_mul_left_cancel (by rw [hmul, three_mul_inv_zmod])
      dsimp only [r_cur, c2]
      rw [map_mul, map_pow, hc3, map_mul, map_natCast, map_mul, map_pow, hc3, map_natCast, pow_add]
      ring
    have hcos_eq : |Real.cos (Real.pi * (((3 : ZMod (2 ^ (n0 + 2)))⁻¹ * r_cur).val : ℝ) /
          ((2 ^ (n0 + 2) : ℕ) : ℝ))| =
        |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))| := by
      have heq_m : n0 + 2 = (L_eff - t₁) + v := by omega
      have hgen : ∀ (M : ℕ) (hM : M = (L_eff - t₁) + v),
          |Real.cos (Real.pi *
            (((3 : ZMod (2 ^ M))⁻¹ *
              (((2 ^ v : ℕ) : ZMod (2 ^ M)) *
                ((3 : ZMod (2 ^ M))⁻¹ ^ m₁ * (r : ZMod (2 ^ M))))).val : ℝ) /
            ((2 ^ M : ℕ) : ℝ))| =
          |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))| := by
        rintro M rfl; exact norm_cos_two_pow_mul_eq (L_eff - t₁) v m₁ r
      exact hgen (n0 + 2) heq_m
    have h2step := norm_ballotFourierSum_two_step_interior_le hint r_cur
    have hcnt_pos : (0 : ℝ) < (ballotCount t₁ m₁ (n0 + 2) : ℝ) := by
      exact_mod_cast ballotCount_pos_of_ge
        (le_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega : t₁ < t₁ + 1)) hint.le))
    have hstep_nu : ‖ballotNu t₁ m₁ (n0 + 2) r_cur‖ ≤
        ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ n0 else 0 : ℕ) : ℝ) /
          (ballotCount t₁ m₁ (n0 + 2) : ℝ) *
          (if 2 ^ t₂ < 3 ^ m₁ then ‖ballotNu t₂ m₁ n0 (c2 r_cur)‖ else 0) +
        (2 * ((ballotCount t₂ (m₁ + 1) n0 : ℝ) / (ballotCount t₁ m₁ (n0 + 2) : ℝ)) *
          |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
          ‖ballotNu t₂ (m₁ + 1) n0 (c2 ((3 : ZMod (2 ^ (n0 + 2)))⁻¹ * r_cur))‖ +
        (ballotCount t₂ (m₁ + 2) n0 : ℝ) / (ballotCount t₁ m₁ (n0 + 2) : ℝ) *
          ‖ballotNu t₂ (m₁ + 2) n0 (c2 ((3 : ZMod (2 ^ (n0 + 2)))⁻¹ ^ 2 * r_cur))‖ := by
      conv_lhs => unfold ballotNu
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
        div_le_iff₀ hcnt_pos]
      have hterm0 : (if 2 ^ t₂ < 3 ^ m₁ then ‖ballotFourierSum t₂ m₁ n0 (c2 r_cur)‖ else 0) =
          ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ n0 else 0 : ℕ) : ℝ) *
            (if 2 ^ t₂ < 3 ^ m₁ then ‖ballotNu t₂ m₁ n0 (c2 r_cur)‖ else 0) := by
        split_ifs with ha
        · have hp : (ballotCount t₂ m₁ n0 : ℝ) ≠ 0 := by exact_mod_cast (ballotCount_pos_of_ge ha.le).ne'
          unfold ballotNu; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
          field_simp [hp]
        · simp
      have hle_m1 : 2 ^ t₂ ≤ 3 ^ (m₁ + 1) := by
        have h1 : 2 ^ t₂ < 3 ^ (m₁ + 1) := by
          rw [show t₂ = (t₁ + 1) + 1 by omega, pow_succ, pow_succ]; omega
        exact h1.le
      have hle_m2 : 2 ^ t₂ ≤ 3 ^ (m₁ + 2) := le_trans hle_m1 (Nat.pow_le_pow_right (by decide) (by omega))
      have hp1 : (ballotCount t₂ (m₁ + 1) n0 : ℝ) ≠ 0 := by
        exact_mod_cast (ballotCount_pos_of_ge hle_m1).ne'
      have hp2 : (ballotCount t₂ (m₁ + 2) n0 : ℝ) ≠ 0 := by
        exact_mod_cast (ballotCount_pos_of_ge hle_m2).ne'
      rw [hcos_eq] at h2step
      have hterm1 : ‖ballotFourierSum t₂ (m₁ + 1) n0 (c2 ((3 : ZMod (2 ^ (n0 + 2)))⁻¹ * r_cur))‖ =
          (ballotCount t₂ (m₁ + 1) n0 : ℝ) *
            ‖ballotNu t₂ (m₁ + 1) n0 (c2 ((3 : ZMod (2 ^ (n0 + 2)))⁻¹ * r_cur))‖ := by
        unfold ballotNu; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        field_simp [hp1]
      have hterm2 : ‖ballotFourierSum t₂ (m₁ + 2) n0 (c2 ((3 : ZMod (2 ^ (n0 + 2)))⁻¹ ^ 2 * r_cur))‖ =
          (ballotCount t₂ (m₁ + 2) n0 : ℝ) *
            ‖ballotNu t₂ (m₁ + 2) n0 (c2 ((3 : ZMod (2 ^ (n0 + 2)))⁻¹ ^ 2 * r_cur))‖ := by
        unfold ballotNu; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        field_simp [hp2]
      refine h2step.trans_eq ?_
      change _ = _
      rw [hterm0, hterm1, hterm2]
      field_simp [ne_of_gt hcnt_pos]
    have hle_m1 : 2 ^ t₂ ≤ 3 ^ (m₁ + 1) := by
      have h1 : 2 ^ t₂ < 3 ^ (m₁ + 1) := by
        rw [show t₂ = (t₁ + 1) + 1 by omega, pow_succ, pow_succ]; omega
      exact h1.le
    have hle_m2 : 2 ^ t₂ ≤ 3 ^ (m₁ + 2) := le_trans hle_m1 (Nat.pow_le_pow_right (by decide) (by omega))
    have hih0 : (if 2 ^ t₂ < 3 ^ m₁ then ‖ballotNu t₂ m₁ n0 (c2 r_cur)‖ else 0) ≤
        ballotAdaptU2 L L_eff t₂ m₁ r := by
      split_ifs with ha
      · have h0 := norm_ballotNu_le_ballotAdaptU2 L L_eff v r hL t₂ m₁ ha.le
        have := hc2_r 0; simp only [pow_zero, one_mul, add_zero] at this
        rwa [← this] at h0
      · exact ballotAdaptU2_nonneg L L_eff t₂ m₁ r
    have hih1 : ‖ballotNu t₂ (m₁ + 1) n0 (c2 ((3 : ZMod (2 ^ (n0 + 2)))⁻¹ * r_cur))‖ ≤
        ballotAdaptU2 L L_eff t₂ (m₁ + 1) r := by
      have h1 := norm_ballotNu_le_ballotAdaptU2 L L_eff v r hL t₂ (m₁ + 1) hle_m1
      have := hc2_r 1; simp only [pow_one] at this
      rwa [← this] at h1
    have hih2 : ‖ballotNu t₂ (m₁ + 2) n0 (c2 ((3 : ZMod (2 ^ (n0 + 2)))⁻¹ ^ 2 * r_cur))‖ ≤
        ballotAdaptU2 L L_eff t₂ (m₁ + 2) r := by
      have h2 := norm_ballotNu_le_ballotAdaptU2 L L_eff v r hL t₂ (m₁ + 2) hle_m2
      rwa [← hc2_r 2] at h2
    have hrw_len : ‖ballotNu t₁ m₁ (L - t₁) (((2 ^ v : ℕ) : ZMod (2 ^ (L - t₁))) *
        ((3 : ZMod (2 ^ (L - t₁)))⁻¹ ^ m₁ * (r : ZMod (2 ^ (L - t₁)))))‖ =
        ‖ballotNu t₁ m₁ (n0 + 2) r_cur‖ := by
      have hgen : ∀ (M : ℕ) (hM : M = n0 + 2),
          ‖ballotNu t₁ m₁ M (((2 ^ v : ℕ) : ZMod (2 ^ M)) *
            ((3 : ZMod (2 ^ M))⁻¹ ^ m₁ * (r : ZMod (2 ^ M))))‖ =
          ‖ballotNu t₁ m₁ (n0 + 2) r_cur‖ := by
        rintro M rfl; rfl
      exact hgen (L - t₁) hlen
    rw [hrw_len]
    refine hstep_nu.trans ?_
    have hd00_nn : 0 ≤ ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ n0 else 0 : ℕ) : ℝ) /
        (ballotCount t₁ m₁ (n0 + 2) : ℝ) := by positivity
    have hd01_nn : 0 ≤ 2 * ((ballotCount t₂ (m₁ + 1) n0 : ℝ) / (ballotCount t₁ m₁ (n0 + 2) : ℝ)) *
        |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))| := by positivity
    have hd11_nn : 0 ≤ (ballotCount t₂ (m₁ + 2) n0 : ℝ) / (ballotCount t₁ m₁ (n0 + 2) : ℝ) := by positivity
    have hbc_eq : ballotCount t₁ m₁ (L - t₁) = ballotCount t₁ m₁ (n0 + 2) := congrArg (ballotCount t₁ m₁) hlen
    rw [hbc_eq]
    have ht0 := mul_le_mul_of_nonneg_left hih0 hd00_nn
    have ht1 := mul_le_mul_of_nonneg_left hih1 hd01_nn
    have ht2 := mul_le_mul_of_nonneg_left hih2 hd11_nn
    linarith
  · exact norm_ballotNu_le_one hle _
termination_by L_eff - t
decreasing_by all_goals omega

end

end CollatzAnalytic.AdaptiveBallotSupermartingaleBase

/- APAF Bioinformatics | AdaptiveBallotSupermartingaleBase.lean | Approved | 2026-12-20 -/
