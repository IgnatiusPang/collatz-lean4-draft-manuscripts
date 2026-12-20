/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.AdelicTwoThreeBallotDualityBase

/-!
# `3`-Adic Ballot Transfer, `h₃ = 5` Adaptive Forcing, & Exact `O(L²)` Suffix DP (`#607` Base 3A)

Provides the unconditional (`0`-axiom) `3`-adic harmonic foundations on the actual unweighted
Collatz strict-ballot tree `C_L`:
1. `nodeU3 e k a := ((a : ZMod (3 ^ k)) * ((2 : ZMod (3 ^ k))⁻¹) ^ e).val` and centered
   signed residue `signedRes3 e k a ∈ (-3^k / 2, 3^k / 2]`, with exact divisibility
   `3^k ∣ 2^e * signedRes3 e k a - a` and `3 ∤ signedRes3 e k a` whenever `3 ∤ a` and `1 ≤ k`.
2. `h₃ = 5` quiet predicate `isQuiet3 e k a`, loud cosine contraction `≤ cos(π / 243)`,
   contraction factor `lamBal3 = 1 - (2 / 11) * (1 - cos(π / 243))`, and exact adaptive
   `h₃ = 5` parent-child integer forcing `h5_three_adic_adaptive_parent_child_forcing`
   (`Δt ∈ [0, 4]`, `Δm ∈ [0, 4]`, `2^4 + 3^4 = 16 + 81 = 97 < 243 = 3^5`).
3. Exact `O(L²)` `3`-adic suffix transfer (`stepPhase3`, `suffixPhase3`, `ballotFourierSum3`,
   `ballotNu3`), equality `ballotNu3_eq_ballotNu3Raw` (for `r = 2^u * a * 3^v`, `3 ∤ a`,
   `v < m_L`, `u ≤ L`), and coherent `D = 2` interior collapse
   `norm_ballotFourierSum3_two_step_interior_le`.
-/

namespace CollatzAnalytic.ThreeAdicBallotTransferAndForcingBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase

/-! ## 1. `3`-Adic Node Residue `nodeU3` & Centered Signed Residue `signedRes3` -/

/-- `3`-adic modular residue `a * 2^{-e} mod 3^k`. -/
def nodeU3 (e k a : ℕ) : ℕ :=
  letI : NeZero (3 ^ k) := ⟨by positivity⟩
  ((a : ZMod (3 ^ k)) * ((2 : ZMod (3 ^ k))⁻¹) ^ e).val

/-- Centered signed residue of `nodeU3 e k a` in `(-3^k / 2, 3^k / 2]`. -/
def signedRes3 (e k a : ℕ) : ℤ :=
  let u := nodeU3 e k a
  if 2 * u ≤ 3 ^ k then (u : ℤ) else (u : ℤ) - (3 : ℤ) ^ k

lemma nodeU3_lt (e k a : ℕ) : nodeU3 e k a < 3 ^ k := by
  haveI : NeZero (3 ^ k) := ⟨by positivity⟩
  unfold nodeU3
  exact ZMod.val_lt _

lemma zmod_two_mul_inv_three_pow (k : ℕ) :
    (2 : ZMod (3 ^ k)) * (2 : ZMod (3 ^ k))⁻¹ = 1 := by
  have hcop : Nat.Coprime 2 (3 ^ k) := (by decide : Nat.Coprime 2 3).pow_right k
  exact ZMod.mul_inv_of_unit _ (by
    exact (ZMod.isUnit_iff_coprime 2 (3 ^ k)).mpr hcop)

/-- Exact congruence `3^k ∣ (2^e * nodeU3 e k a - a)`. -/
lemma three_pow_dvd_two_pow_mul_nodeU3_sub (e k a : ℕ) :
    (3 : ℤ) ^ k ∣ ((2 : ℤ) ^ e * (nodeU3 e k a : ℤ) - (a : ℤ)) := by
  have : NeZero (3 ^ k) := ⟨by positivity⟩
  have hmod : (((2 : ℤ) ^ e * (nodeU3 e k a : ℤ) - (a : ℤ) : ℤ) : ZMod (3 ^ k)) = 0 := by
    push_cast
    unfold nodeU3
    rw [ZMod.natCast_zmod_val]
    have hmul : (2 : ZMod (3 ^ k)) ^ e * ((2 : ZMod (3 ^ k))⁻¹) ^ e = 1 := by
      rw [← mul_pow, zmod_two_mul_inv_three_pow, one_pow]
    calc (2 : ZMod (3 ^ k)) ^ e * ((a : ZMod (3 ^ k)) * ((2 : ZMod (3 ^ k))⁻¹) ^ e) -
            (a : ZMod (3 ^ k))
        = (a : ZMod (3 ^ k)) * ((2 : ZMod (3 ^ k)) ^ e * ((2 : ZMod (3 ^ k))⁻¹) ^ e) -
            (a : ZMod (3 ^ k)) := by ring
      _ = 0 := by rw [hmul, mul_one, sub_self]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ k)).mp hmod

/-- Exact congruence `3^k ∣ (2^e * signedRes3 e k a - a)`. -/
theorem three_pow_dvd_two_pow_mul_signedRes3_sub (e k a : ℕ) :
    (3 : ℤ) ^ k ∣ ((2 : ℤ) ^ e * signedRes3 e k a - (a : ℤ)) := by
  have h := three_pow_dvd_two_pow_mul_nodeU3_sub e k a
  unfold signedRes3
  dsimp only
  split_ifs
  · exact h
  · have heq : (2 : ℤ) ^ e * ((nodeU3 e k a : ℤ) - (3 : ℤ) ^ k) - (a : ℤ) =
        ((2 : ℤ) ^ e * (nodeU3 e k a : ℤ) - (a : ℤ)) - (3 : ℤ) ^ k * (2 : ℤ) ^ e := by ring
    rw [heq]
    exact dvd_sub h (dvd_mul_right _ _)

/-- Whenever `1 ≤ k` and `¬ (3 ∣ a)`, we have `¬ (3 ∣ signedRes3 e k a)` and `signedRes3 ≠ 0`. -/
theorem signedRes3_not_dvd_three {e k a : ℕ} (hk : 1 ≤ k) (ha3 : ¬ (3 ∣ a)) :
    ¬ ((3 : ℤ) ∣ signedRes3 e k a) := by
  intro h3
  have hd := (pow_dvd_pow (3 : ℤ) hk).trans (three_pow_dvd_two_pow_mul_signedRes3_sub e k a)
  rw [pow_one] at hd
  have h3m : (3 : ℤ) ∣ (2 : ℤ) ^ e * signedRes3 e k a := dvd_mul_of_dvd_right h3 _
  have h3a : (3 : ℤ) ∣ (a : ℤ) := by
    simpa using dvd_sub h3m hd
  exact ha3 (Int.natCast_dvd_natCast.mp h3a)

lemma signedRes3_ne_zero {e k a : ℕ} (hk : 1 ≤ k) (ha3 : ¬ (3 ∣ a)) :
    signedRes3 e k a ≠ 0 := by
  intro hz
  apply signedRes3_not_dvd_three (e := e) hk ha3
  rw [hz]; exact dvd_zero 3

/-! ## 2. `h₃ = 5` Quiet Predicate, Loud Contraction, & Adaptive Integer Forcing -/

/-- `h₃ = 5` quiet-node predicate matching adaptive step jumps `Δt ∈ {2, 3, 4}`, `Δm ∈ {0..4}`. -/
def isQuiet3 (e k a : ℕ) : Bool :=
  decide (|signedRes3 e k a| < (3 : ℤ) ^ (k - 5))

/-- Explicit contraction factor `lamBal3 = 1 - (2 / 11) * (1 - cos(π / 243))`. -/
def lamBal3 : ℝ := 1 - (2 / 11 : ℝ) * (1 - Real.cos (Real.pi / 243))

lemma cos_pi_div_243_lt_one : Real.cos (Real.pi / 243) < 1 := by
  have := Real.strictAntiOn_cos (a := 0) (b := Real.pi / 243)
    ⟨le_rfl, Real.pi_pos.le⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩
    (by positivity)
  simpa [Real.cos_zero] using this

lemma cos_pi_div_243_pos : 0 < Real.cos (Real.pi / 243) :=
  Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

lemma lamBal3_pos : 0 < lamBal3 := by
  unfold lamBal3; linarith [cos_pi_div_243_pos]

lemma lamBal3_lt_one : lamBal3 < 1 := by
  unfold lamBal3; linarith [cos_pi_div_243_lt_one]

/-- On every `h₃ = 5` loud node (`k ≥ 6`), `|cos(π * nodeU3 e k a / 3^k)| ≤ cos(π / 243)`. -/
theorem abs_cos_le_of_not_isQuiet3 {e k a : ℕ} (hk : 6 ≤ k) (hloud : isQuiet3 e k a = false) :
    |Real.cos (Real.pi * (nodeU3 e k a : ℝ) / ((3 ^ k : ℕ) : ℝ))| ≤ Real.cos (Real.pi / 243) := by
  have habs_ge : (3 : ℤ) ^ (k - 5) ≤ |signedRes3 e k a| := by
    unfold isQuiet3 at hloud
    simp only [decide_eq_false_iff_not, not_lt] at hloud
    exact hloud
  have h3k_pos : (0 : ℝ) < ((3 ^ k : ℕ) : ℝ) := by positivity
  have h3k5_pos : (0 : ℝ) < ((3 : ℝ) ^ (k - 5)) := by positivity
  have hratio_eq : ((3 : ℝ) ^ (k - 5)) / ((3 ^ k : ℕ) : ℝ) = (1 : ℝ) / 243 := by
    have hnat : 3 ^ k = 243 * 3 ^ (k - 5) := by
      conv_lhs => rw [show k = 5 + (k - 5) by omega, pow_add]; norm_num
    have hr : ((3 ^ k : ℕ) : ℝ) = 243 * (3 : ℝ) ^ (k - 5) := by exact_mod_cast hnat
    rw [hr]; field_simp [ne_of_gt h3k5_pos]
  set u : ℕ := nodeU3 e k a
  have hu_lt : u < 3 ^ k := nodeU3_lt e k a
  have hdiv_le_half : |(signedRes3 e k a : ℝ)| / ((3 ^ k : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ h3k_pos (by norm_num : (0 : ℝ) < 2)]
    have hbd : 2 * |signedRes3 e k a| ≤ (3 : ℤ) ^ k := by
      have hu_z : (u : ℤ) < (3 : ℤ) ^ k := by exact_mod_cast hu_lt
      unfold signedRes3; dsimp only
      split_ifs with hle
      · have hle_z : 2 * (u : ℤ) ≤ (3 : ℤ) ^ k := by exact_mod_cast hle
        rw [abs_of_nonneg (by positivity)]; omega
      · have hgt_z : (3 : ℤ) ^ k < 2 * (u : ℤ) := by exact_mod_cast (show 3 ^ k < 2 * u by omega)
        rw [abs_of_neg (by omega)]; omega
    have hbd_r : 2 * |(signedRes3 e k a : ℝ)| ≤ ((3 ^ k : ℕ) : ℝ) := by exact_mod_cast hbd
    linarith
  have hcos_eq : |Real.cos (Real.pi * (u : ℝ) / ((3 ^ k : ℕ) : ℝ))| =
      Real.cos (Real.pi * (|(signedRes3 e k a : ℝ)| / ((3 ^ k : ℕ) : ℝ))) := by
    have hcos_nn : 0 ≤ Real.cos (Real.pi * (|(signedRes3 e k a : ℝ)| / ((3 ^ k : ℕ) : ℝ))) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [Real.pi_pos, div_nonneg (abs_nonneg (signedRes3 e k a : ℝ)) h3k_pos.le],
          by nlinarith [Real.pi_pos]⟩
    unfold signedRes3; dsimp only
    split_ifs with hle
    · have hsr : signedRes3 e k a = (u : ℤ) := by unfold signedRes3; dsimp only; simp [hle]; rfl
      rw [hsr] at hcos_nn
      have harg_eq : Real.pi * (u : ℝ) / ((3 ^ k : ℕ) : ℝ) =
          Real.pi * ((u : ℝ) / ((3 ^ k : ℕ) : ℝ)) := by ring
      have hnn' : 0 ≤ Real.cos (Real.pi * ((u : ℝ) / ((3 ^ k : ℕ) : ℝ))) := by
        simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ))] using hcos_nn
      change |Real.cos (Real.pi * (u : ℝ) / ((3 ^ k : ℕ) : ℝ))| =
        Real.cos (Real.pi * (|(u : ℝ)| / ((3 ^ k : ℕ) : ℝ)))
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ)), harg_eq, abs_of_nonneg hnn']
    · have hsr : signedRes3 e k a = (u : ℤ) - (3 : ℤ) ^ k := by
        unfold signedRes3; dsimp only; simp [hle]; rfl
      have hneg : ((u : ℤ) - (3 : ℤ) ^ k : ℤ) < 0 := by
        have : (u : ℤ) < (3 : ℤ) ^ k := by exact_mod_cast hu_lt
        omega
      have habs_sub : |(((u : ℤ) - (3 : ℤ) ^ k : ℤ) : ℝ)| = ((3 ^ k : ℕ) : ℝ) - (u : ℝ) := by
        push_cast; rw [abs_of_neg (by exact_mod_cast hneg)]; ring
      rw [hsr] at hcos_nn; rw [habs_sub] at hcos_nn ⊢
      have harg_eq : Real.pi * ((((3 ^ k : ℕ) : ℝ) - (u : ℝ)) / ((3 ^ k : ℕ) : ℝ)) =
          Real.pi - Real.pi * (u : ℝ) / ((3 ^ k : ℕ) : ℝ) := by
        field_simp [ne_of_gt h3k_pos]
      rw [harg_eq, Real.cos_pi_sub] at hcos_nn ⊢
      rw [abs_of_nonpos (by linarith)]
  rw [hcos_eq]
  refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ ?_
  · refine ⟨by positivity, by linarith [Real.pi_pos]⟩
  · refine ⟨by positivity, by nlinarith [Real.pi_pos]⟩
  · have hdiv_lo : (1 : ℝ) / 243 ≤ |(signedRes3 e k a : ℝ)| / ((3 ^ k : ℕ) : ℝ) := by
      rw [← hratio_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast habs_ge) h3k_pos.le
    nlinarith [Real.pi_pos]

/-- **Exact Adaptive `h₃ = 5` Parent-Child Integer Forcing (`0` Axioms):**
For `de ≤ 4`, `dk ≤ 4`, and `k_par ≥ 6`, `isQuiet3 (e_chi + de) k_par a = true` and
`isQuiet3 e_chi (k_par + dk) a = true` force
`2^de * signedRes3 (e_chi + de) k_par a = signedRes3 e_chi (k_par + dk) a`
(`2^4 + 3^4 = 16 + 81 = 97 < 243 = 3^5`). -/
theorem h5_three_adic_adaptive_parent_child_forcing {e_chi k_par de dk a : ℕ}
    (hk : 6 ≤ k_par) (hde : de ≤ 4) (hdk : dk ≤ 4)
    (hpar : isQuiet3 (e_chi + de) k_par a = true)
    (hchi : isQuiet3 e_chi (k_par + dk) a = true) :
    (2 : ℤ) ^ de * signedRes3 (e_chi + de) k_par a = signedRes3 e_chi (k_par + dk) a := by
  have hp_lt : |signedRes3 (e_chi + de) k_par a| < (3 : ℤ) ^ (k_par - 5) := by
    unfold isQuiet3 at hpar; exact of_decide_eq_true hpar
  have hc_lt : |signedRes3 e_chi (k_par + dk) a| < (3 : ℤ) ^ (k_par + dk - 5) := by
    unfold isQuiet3 at hchi; exact of_decide_eq_true hchi
  have hd_p : (3 : ℤ) ^ k_par ∣ ((2 : ℤ) ^ (e_chi + de) * signedRes3 (e_chi + de) k_par a - (a : ℤ)) :=
    three_pow_dvd_two_pow_mul_signedRes3_sub (e_chi + de) k_par a
  have hd_c : (3 : ℤ) ^ k_par ∣ ((2 : ℤ) ^ e_chi * signedRes3 e_chi (k_par + dk) a - (a : ℤ)) :=
    (pow_dvd_pow (3 : ℤ) (by omega : k_par ≤ k_par + dk)).trans
      (three_pow_dvd_two_pow_mul_signedRes3_sub e_chi (k_par + dk) a)
  have hd_diff : (3 : ℤ) ^ k_par ∣
      (2 : ℤ) ^ e_chi * ((2 : ℤ) ^ de * signedRes3 (e_chi + de) k_par a -
        signedRes3 e_chi (k_par + dk) a) := by
    have hsub := dvd_sub hd_p hd_c
    have heq : ((2 : ℤ) ^ (e_chi + de) * signedRes3 (e_chi + de) k_par a - (a : ℤ)) -
        ((2 : ℤ) ^ e_chi * signedRes3 e_chi (k_par + dk) a - (a : ℤ)) =
        (2 : ℤ) ^ e_chi * ((2 : ℤ) ^ de * signedRes3 (e_chi + de) k_par a -
          signedRes3 e_chi (k_par + dk) a) := by
      rw [pow_add]; ring
    rwa [heq] at hsub
  have hd_res : (3 : ℤ) ^ k_par ∣
      ((2 : ℤ) ^ de * signedRes3 (e_chi + de) k_par a - signedRes3 e_chi (k_par + dk) a) := by
    have hcop : IsCoprime ((3 : ℤ) ^ k_par) ((2 : ℤ) ^ e_chi) := by
      have hnc : Nat.Coprime (3 ^ k_par) (2 ^ e_chi) :=
        (by decide : Nat.Coprime 3 2).pow k_par e_chi
      exact Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_pow] using hnc)
    exact hcop.dvd_of_dvd_mul_left hd_diff
  have h2d_le : (2 : ℤ) ^ de ≤ 16 := by
    calc (2 : ℤ) ^ de ≤ (2 : ℤ) ^ 4 := pow_le_pow_right₀ (by norm_num) hde
      _ = 16 := by norm_num
  have h3c_le : (3 : ℤ) ^ (k_par + dk - 5) ≤ 81 * (3 : ℤ) ^ (k_par - 5) := by
    calc (3 : ℤ) ^ (k_par + dk - 5)
        ≤ (3 : ℤ) ^ ((k_par - 5) + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 81 * (3 : ℤ) ^ (k_par - 5) := by rw [pow_add]; ring
  have h3k : (3 : ℤ) ^ k_par = 243 * (3 : ℤ) ^ (k_par - 5) := by
    conv_lhs => rw [show k_par = (k_par - 5) + 5 by omega, pow_add]
    ring
  have habs_bd : |(2 : ℤ) ^ de * signedRes3 (e_chi + de) k_par a -
      signedRes3 e_chi (k_par + dk) a| < (3 : ℤ) ^ k_par := by
    have h2p : (0 : ℤ) ≤ (2 : ℤ) ^ de := pow_nonneg (by norm_num) de
    have h3_pos : (0 : ℤ) < (3 : ℤ) ^ (k_par - 5) := pow_pos (by norm_num) (k_par - 5)
    have hp_nn : 0 ≤ |signedRes3 (e_chi + de) k_par a| := abs_nonneg _
    calc |(2 : ℤ) ^ de * signedRes3 (e_chi + de) k_par a - signedRes3 e_chi (k_par + dk) a|
        ≤ |(2 : ℤ) ^ de * signedRes3 (e_chi + de) k_par a| + |signedRes3 e_chi (k_par + dk) a| :=
            abs_sub _ _
      _ = (2 : ℤ) ^ de * |signedRes3 (e_chi + de) k_par a| + |signedRes3 e_chi (k_par + dk) a| := by
            rw [abs_mul, abs_of_nonneg h2p]
      _ < 16 * (3 : ℤ) ^ (k_par - 5) + 81 * (3 : ℤ) ^ (k_par - 5) := by
            have h1 : (2 : ℤ) ^ de * |signedRes3 (e_chi + de) k_par a| ≤ 16 * (3 : ℤ) ^ (k_par - 5) :=
              calc (2 : ℤ) ^ de * |signedRes3 (e_chi + de) k_par a|
                  ≤ 16 * |signedRes3 (e_chi + de) k_par a| := mul_le_mul_of_nonneg_right h2d_le hp_nn
                _ ≤ 16 * (3 : ℤ) ^ (k_par - 5) := mul_le_mul_of_nonneg_left hp_lt.le (by norm_num)
            linarith [lt_of_lt_of_le hc_lt h3c_le]
      _ < 243 * (3 : ℤ) ^ (k_par - 5) := by linarith
      _ = (3 : ℤ) ^ k_par := h3k.symm
  have hzero : (2 : ℤ) ^ de * signedRes3 (e_chi + de) k_par a -
      signedRes3 e_chi (k_par + dk) a = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd_res (by
      have h1 : (((2 : ℤ) ^ de * signedRes3 (e_chi + de) k_par a -
          signedRes3 e_chi (k_par + dk) a).natAbs : ℤ) < (((3 : ℤ) ^ k_par).natAbs : ℤ) := by
        simpa only [Int.natCast_natAbs, abs_of_pos (pow_pos (by norm_num : (0 : ℤ) < 3) k_par)] using habs_bd
      exact Int.ofNat_lt.mp h1)
  linarith

/-! ## 3. Exact `O(L²)` `3`-Adic Suffix Transfer & `D = 2` Interior Collapse -/

/-- Real phase contributed by a `1`-bit at node `(t, m)` for `r = 2^u * a * 3^v` (`t_stop = L - u`). -/
def stepPhase3 (t_stop v a t m : ℕ) : ℝ :=
  if m + 1 ≤ v then 0
  else
    let k := m + 1 - v
    if t < t_stop then (nodeU3 (t_stop - t) k a : ℝ) / ((3 ^ k : ℕ) : ℝ)
    else (((a * 2 ^ (t - t_stop) : ℕ) : ℝ) / ((3 ^ k : ℕ) : ℝ))

/-- Exact `3`-adic suffix phase sum for a word `w` starting at `(t, m)`. -/
def suffixPhase3 (t_stop v a t m : ℕ) : (n : ℕ) → (Fin n → Bool) → ℝ
  | 0, _ => 0
  | n + 1, w =>
      let b := w 0
      (if b then stepPhase3 t_stop v a t m else 0) +
        suffixPhase3 t_stop v a (t + 1) (m + if b then 1 else 0) n (fun i => w i.succ)

lemma suffixPhase3_cons (t_stop v a t m n : ℕ) (b : Bool) (w : Fin n → Bool) :
    suffixPhase3 t_stop v a t m (n + 1) (consWord b w) =
      (if b then stepPhase3 t_stop v a t m else 0) +
        suffixPhase3 t_stop v a (t + 1) (m + if b then 1 else 0) n w := by
  simp only [suffixPhase3, show consWord b w 0 = b by rfl,
    show (fun i : Fin n => consWord b w i.succ) = w by funext i; rfl]

/-- Exact `3`-adic pruned-tree Fourier sum starting from node `(t, m)`. -/
def ballotFourierSum3 (t_stop v a t m n : ℕ) : ℂ :=
  ∑ w ∈ ballotFinset t m n, eReal (suffixPhase3 t_stop v a t m n w)

/-- Normalised `3`-adic ballot transform from `(0, 0)` of length `L`. -/
def ballotNu3 (L u v a : ℕ) : ℂ :=
  ballotFourierSum3 (L - u) v a 0 0 L / ((ballotCount 0 0 L : ℝ) : ℂ)

lemma ballotFourierSum3_zero (t_stop v a t m : ℕ) :
    ballotFourierSum3 t_stop v a t m 0 = 1 := by
  simp [ballotFourierSum3, ballotFinset_zero, suffixPhase3, eReal_zero]

lemma norm_ballotFourierSum3_le_count (t_stop v a t m n : ℕ) :
    ‖ballotFourierSum3 t_stop v a t m n‖ ≤ (ballotCount t m n : ℝ) := by
  unfold ballotFourierSum3 ballotCount
  calc ‖∑ w ∈ ballotFinset t m n, eReal (suffixPhase3 t_stop v a t m n w)‖
      ≤ ∑ w ∈ ballotFinset t m n, ‖eReal (suffixPhase3 t_stop v a t m n w)‖ := norm_sum_le _ _
    _ = ((ballotFinset t m n).card : ℝ) := by simp [norm_eReal]

/-- Exact 1-step `3`-adic recursion. -/
lemma ballotFourierSum3_succ (t_stop v a t m n : ℕ) :
    ballotFourierSum3 t_stop v a t m (n + 1) =
      (if 2 ^ (t + 1) < 3 ^ m then
        ballotFourierSum3 t_stop v a (t + 1) m n else 0) +
      (if 2 ^ (t + 1) < 3 ^ (m + 1) then
        eReal (stepPhase3 t_stop v a t m) *
          ballotFourierSum3 t_stop v a (t + 1) (m + 1) n else 0) := by
  unfold ballotFourierSum3
  rw [ballotSum_succ]
  refine congrArg₂ (· + ·) ?_ ?_
  · split_ifs
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [suffixPhase3_cons]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
    · rfl
  · split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [suffixPhase3_cons]; simp only [↓reduceIte, eReal_add]
    · rfl

/-- Exact forced-prefix phase pull-out (`b = forcedOnes t m ∈ {0, 1, 2}`). -/
lemma norm_ballotFourierSum3_forced {t_stop v a t m n : ℕ} (hle : 2 ^ t ≤ 3 ^ m)
    (hb : forcedOnes t m ≤ n) :
    ‖ballotFourierSum3 t_stop v a t m n‖ =
      ‖ballotFourierSum3 t_stop v a (t + forcedOnes t m) (m + forcedOnes t m)
        (n - forcedOnes t m)‖ := by
  have hstep1 : ∀ {t' m' n' : ℕ}, 2 ^ (t' + 1) ≥ 3 ^ m' → 2 ^ (t' + 1) < 3 ^ (m' + 1) →
      1 ≤ n' →
      ‖ballotFourierSum3 t_stop v a t' m' n'‖ =
        ‖ballotFourierSum3 t_stop v a (t' + 1) (m' + 1) (n' - 1)‖ := by
    intro t' m' n' hdead halive hn'
    obtain ⟨k, rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    rw [ballotFourierSum3_succ]
    simp only [show ¬ (2 ^ (t' + 1) < 3 ^ m') by omega, ↓reduceIte, halive, zero_add,
      norm_mul, norm_eReal, one_mul, Nat.add_sub_cancel]
  by_cases h0 : 2 ^ (t + 1) < 3 ^ m
  · simp only [forcedOnes, h0, ↓reduceIte, add_zero, Nat.sub_zero]
  · have ha1 : 2 ^ (t + 1) < 3 ^ (m + 1) := by
      have hp : 2 ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
      have hq : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
      have hpos : 0 < 3 ^ m := by positivity
      omega
    by_cases h1 : 2 ^ (t + 2) < 3 ^ (m + 1)
    · simp only [forcedOnes, h0, h1, ↓reduceIte] at hb ⊢
      exact hstep1 (by omega) ha1 hb
    · simp only [forcedOnes, h0, h1, ↓reduceIte] at hb ⊢
      have ha2 : 2 ^ (t + 2) < 3 ^ (m + 2) := by
        have hp : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by
          rw [show t + 2 = (t + 1) + 1 by omega, pow_succ']
        have hq : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := by
          rw [show m + 2 = (m + 1) + 1 by omega, pow_succ']
        omega
      have h12 : 2 ^ (t + 1 + 1) ≥ 3 ^ (m + 1) := by
        rw [show t + 1 + 1 = t + 2 by omega]; omega
      have ha2' : 2 ^ (t + 1 + 1) < 3 ^ (m + 1 + 1) := by
        rw [show t + 1 + 1 = t + 2 by omega, show m + 1 + 1 = m + 2 by omega]; exact ha2
      rw [hstep1 (by omega) ha1 (by omega), hstep1 h12 ha2' (by omega)]
      rw [show t + 1 + 1 = t + 2 by omega, show m + 1 + 1 = m + 2 by omega,
        show n - 1 - 1 = n - 2 by omega]

lemma eReal_div_three_pow_eq_of_dvd {k : ℕ} {x y : ℤ}
    (h : (3 : ℤ) ^ k ∣ (x - y)) :
    eReal ((x : ℝ) / ((3 ^ k : ℕ) : ℝ)) = eReal ((y : ℝ) / ((3 ^ k : ℕ) : ℝ)) := by
  obtain ⟨q, hq⟩ := h
  have h3_pos : (0 : ℝ) < ((3 ^ k : ℕ) : ℝ) := by positivity
  have hx : (x : ℝ) / ((3 ^ k : ℕ) : ℝ) = (y : ℝ) / ((3 ^ k : ℕ) : ℝ) + (q : ℝ) := by
    have hqr : (x : ℝ) - (y : ℝ) = ((3 ^ k : ℕ) : ℝ) * (q : ℝ) := by
      have : (x : ℤ) - (y : ℤ) = ((3 ^ k : ℕ) : ℤ) * q := by simpa using hq
      exact_mod_cast this
    field_simp [h3_pos.ne']
    linarith
  rw [hx, eReal_add_int]

lemma eReal_stepPhase3_diff_eq {t_stop v a t m : ℕ} (ht : t + 1 < t_stop) (hm : v ≤ m) :
    eReal (stepPhase3 t_stop v a t m) * (eReal (stepPhase3 t_stop v a (t + 1) m))⁻¹ =
      eReal (-((nodeU3 (t_stop - t) (m + 1 - v) a : ℝ) / ((3 ^ (m + 1 - v) : ℕ) : ℝ))) := by
  have ht0 : t < t_stop := by omega
  have hm_n : ¬ (m + 1 ≤ v) := by omega
  simp only [stepPhase3, hm_n, ↓reduceIte, ht0, ht, ← eReal_sub]
  set k := m + 1 - v
  set e := t_stop - t
  have he_sub : t_stop - (t + 1) = e - 1 := by omega
  rw [he_sub]
  have he1 : 1 ≤ e := by omega
  have hd_diff : (3 : ℤ) ^ k ∣
      (((nodeU3 e k a : ℤ) - (nodeU3 (e - 1) k a : ℤ)) - (-(nodeU3 e k a : ℤ))) := by
    have h1 := three_pow_dvd_two_pow_mul_nodeU3_sub e k a
    have h2 := three_pow_dvd_two_pow_mul_nodeU3_sub (e - 1) k a
    have hsub := dvd_sub h2 h1
    have hpow : (2 : ℤ) ^ e = 2 * (2 : ℤ) ^ (e - 1) := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
    have hfac : ((2 : ℤ) ^ (e - 1) * (nodeU3 (e - 1) k a : ℤ) - (a : ℤ)) -
        ((2 : ℤ) ^ e * (nodeU3 e k a : ℤ) - (a : ℤ)) =
        (2 : ℤ) ^ (e - 1) * ((nodeU3 (e - 1) k a : ℤ) - 2 * (nodeU3 e k a : ℤ)) := by
      rw [hpow]; ring
    rw [hfac] at hsub
    have hcop : IsCoprime ((3 : ℤ) ^ k) ((2 : ℤ) ^ (e - 1)) :=
      Int.isCoprime_iff_nat_coprime.mpr (by
        simpa [Int.natAbs_pow] using ((by decide : Nat.Coprime 3 2).pow k (e - 1)))
    have hd0 := dvd_neg.mpr (hcop.dvd_of_dvd_mul_left hsub)
    have hEq : -((nodeU3 (e - 1) k a : ℤ) - 2 * (nodeU3 e k a : ℤ)) =
        ((nodeU3 e k a : ℤ) - (nodeU3 (e - 1) k a : ℤ)) - (-(nodeU3 e k a : ℤ)) := by ring
    rwa [hEq] at hd0
  have heq := eReal_div_three_pow_eq_of_dvd hd_diff
  simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, sub_div, neg_div] at heq
  exact heq

lemma norm_eReal_add_eReal_eq (x y : ℝ) :
    ‖eReal x + eReal y‖ = 2 * |Real.cos (Real.pi * (x - y))| := by
  have hf : eReal x + eReal y = eReal ((x + y) / 2) * (eReal ((x - y) / 2) + eReal (-((x - y) / 2))) := by
    rw [mul_add, ← eReal_add, ← eReal_add]
    have h1 : (x + y) / 2 + (x - y) / 2 = x := by ring
    have h2 : (x + y) / 2 + -((x - y) / 2) = y := by ring
    rw [h1, h2]
  rw [hf, norm_mul, norm_eReal, one_mul]
  set θ : ℝ := Real.pi * (x - y)
  have hce : eReal ((x - y) / 2) + eReal (-((x - y) / 2)) = (2 * Real.cos θ : ℝ) := by
    unfold eReal
    have hp : 2 * Real.pi * Complex.I * (((x - y) / 2 : ℝ) : ℂ) = (θ : ℂ) * Complex.I := by
      dsimp only [θ]; push_cast; ring
    have hn : 2 * Real.pi * Complex.I * ((-((x - y) / 2) : ℝ) : ℂ) = -((θ : ℂ) * Complex.I) := by
      dsimp only [θ]; push_cast; ring
    rw [hp, hn, Complex.exp_mul_I, show -((θ : ℂ) * Complex.I) = (-(θ : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  rw [hce, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Coherent `D = 2` interior collapse for the `3`-adic pruned-tree Fourier sum. -/
theorem norm_ballotFourierSum3_two_step_interior_le {t_stop v a t₁ m₁ n : ℕ}
    (hint : 2 ^ (t₁ + 1) < 3 ^ m₁) (ht : t₁ + 1 < t_stop) (hm : v ≤ m₁) :
    ‖ballotFourierSum3 t_stop v a t₁ m₁ (n + 2)‖ ≤
      (if 2 ^ (t₁ + 2) < 3 ^ m₁ then
        ‖ballotFourierSum3 t_stop v a (t₁ + 2) m₁ n‖ else 0) +
      (2 * |Real.cos (Real.pi * (nodeU3 (t_stop - t₁) (m₁ + 1 - v) a : ℝ) /
        ((3 ^ (m₁ + 1 - v) : ℕ) : ℝ))|) *
        ‖ballotFourierSum3 t_stop v a (t₁ + 2) (m₁ + 1) n‖ +
      ‖ballotFourierSum3 t_stop v a (t₁ + 2) (m₁ + 2) n‖ := by
  have hm1_alive : 2 ^ (t₁ + 1) < 3 ^ (m₁ + 1) :=
    hint.trans (Nat.pow_lt_pow_right (by decide) (by omega))
  have hm1_t2 : 2 ^ (t₁ + 2) < 3 ^ (m₁ + 1) := by
    rw [show t₁ + 2 = (t₁ + 1) + 1 by omega, pow_succ, pow_succ]; omega
  have hm2_t2 : 2 ^ (t₁ + 2) < 3 ^ (m₁ + 2) :=
    hm1_t2.trans (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [show n + 2 = (n + 1) + 1 by omega, ballotFourierSum3_succ,
    ite_eq_left hint, ite_eq_left hm1_alive,
    ballotFourierSum3_succ, ballotFourierSum3_succ]
  simp only [show t₁ + 1 + 1 = t₁ + 2 by omega, hm1_t2, hm2_t2, ↓reduceIte]
  have htri3 : ∀ x y z : ℂ, ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := fun x y z =>
    (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  generalize ballotFourierSum3 t_stop v a (t₁ + 2) m₁ n = A0
  generalize ballotFourierSum3 t_stop v a (t₁ + 2) (m₁ + 1) n = S1
  generalize ballotFourierSum3 t_stop v a (t₁ + 2) (m₁ + 2) n = S2
  set S0 : ℂ := if 2 ^ (t₁ + 2) < 3 ^ m₁ then A0 else 0
  set p0 : ℂ := eReal (stepPhase3 t_stop v a t₁ m₁)
  set p1 : ℂ := eReal (stepPhase3 t_stop v a (t₁ + 1) m₁)
  set p2 : ℂ := eReal (stepPhase3 t_stop v a (t₁ + 1) (m₁ + 1))
  have hgroup : (S0 + p1 * S1) + p0 * (S1 + p2 * S2) =
      S0 + (p0 + p1) * S1 + (p0 * p2) * S2 := by ring
  rw [hgroup]
  have hmid : ‖p0 + p1‖ =
      2 * |Real.cos (Real.pi * (nodeU3 (t_stop - t₁) (m₁ + 1 - v) a : ℝ) /
        ((3 ^ (m₁ + 1 - v) : ℕ) : ℝ))| := by
    have hp1_ne : p1 ≠ 0 := norm_ne_zero_iff.mp (by dsimp only [p1]; rw [norm_eReal]; norm_num)
    have hfactor : p0 + p1 = p1 * (p0 * p1⁻¹ + 1) := by field_simp [hp1_ne]
    rw [hfactor, norm_mul, show ‖p1‖ = 1 by dsimp only [p1]; exact norm_eReal _, one_mul]
    rw [show p0 * p1⁻¹ = eReal (-((nodeU3 (t_stop - t₁) (m₁ + 1 - v) a : ℝ) /
        ((3 ^ (m₁ + 1 - v) : ℕ) : ℝ))) from eReal_stepPhase3_diff_eq ht hm,
      ← eReal_zero, norm_eReal_add_eReal_eq, sub_zero]
    rw [show Real.pi * -((nodeU3 (t_stop - t₁) (m₁ + 1 - v) a : ℝ) / ((3 ^ (m₁ + 1 - v) : ℕ) : ℝ)) =
      -(Real.pi * (nodeU3 (t_stop - t₁) (m₁ + 1 - v) a : ℝ) / ((3 ^ (m₁ + 1 - v) : ℕ) : ℝ)) by ring,
      Real.cos_neg]
  calc ‖S0 + (p0 + p1) * S1 + (p0 * p2) * S2‖
      ≤ ‖S0‖ + ‖(p0 + p1) * S1‖ + ‖(p0 * p2) * S2‖ := htri3 _ _ _
    _ = ‖S0‖ + ‖p0 + p1‖ * ‖S1‖ + ‖S2‖ := by
          rw [norm_mul, norm_mul, norm_mul,
            show ‖p0‖ = 1 by dsimp only [p0]; exact norm_eReal _,
            show ‖p2‖ = 1 by dsimp only [p2]; exact norm_eReal _, one_mul, one_mul]
    _ = (if 2 ^ (t₁ + 2) < 3 ^ m₁ then ‖A0‖ else 0) +
          (2 * |Real.cos (Real.pi * (nodeU3 (t_stop - t₁) (m₁ + 1 - v) a : ℝ) /
            ((3 ^ (m₁ + 1 - v) : ℕ) : ℝ))|) * ‖S1‖ + ‖S2‖ := by
          have h1 : ‖S0‖ = if 2 ^ (t₁ + 2) < 3 ^ m₁ then ‖A0‖ else 0 := by
            dsimp only [S0]; split_ifs <;> simp
          rw [h1, hmid]

/-- Exact congruence between `suffixPhase3` and `(a * 2^u * C_L) / 3^{m_L - v}` on `C_L`. -/
lemma eReal_suffixPhase3_eq_wordC (L u v a : ℕ) (hL : 1 ≤ L) (hu : u ≤ L)
    {w : Fin L → Bool} (hw : w ∈ ballotFinset 0 0 L) (hv : v < finOnes L w) :
    eReal (suffixPhase3 (L - u) v a 0 0 L w) =
      eReal ((a : ℝ) * (z3Output L w : ℝ) * ((2 ^ u * 3 ^ v : ℕ) : ℝ) / (3 : ℝ) ^ finOnes L w) := by
  have : NeZero (3 ^ finOnes L w) := ⟨by positivity⟩
  set t_stop := L - u
  set mL := finOnes L w
  set kL := mL - v
  have hkL_pos : 1 ≤ kL := by omega
  have : NeZero (3 ^ kL) := ⟨by positivity⟩
  have hinv_dvd : ∀ (t m n : ℕ) (s : Fin n → Bool),
      t + n = L → m + onesTotal n (extWord n s) = mL →
      ∃ N : ℤ,
        eReal (suffixPhase3 t_stop v a t m n s) = eReal ((N : ℝ) / ((3 ^ kL : ℕ) : ℝ)) ∧
        (3 : ℤ) ^ kL ∣
          ((2 : ℤ) ^ t_stop * N -
            (a : ℤ) * (3 : ℤ) ^ (mL - (m + onesTotal n (extWord n s))) *
              ((wordC n (extWord n s) : ℤ) * (2 : ℤ) ^ t)) := by
    intro t m n s ht hm
    induction n generalizing t m with
    | zero =>
        refine ⟨0, by simp [suffixPhase3, eReal_zero], ?_⟩
        simp [wordC]
    | succ n ih =>
        set b := s 0
        set s' : Fin n → Bool := fun i => s i.succ
        have hones : onesTotal (n + 1) (extWord (n + 1) s) =
            (if b then 1 else 0) + onesTotal n (extWord n s') := by
          have hs_eq : s = consWord b s' := by funext i; cases i using Fin.cases <;> rfl
          conv_lhs => rw [hs_eq]
          exact onesTotal_extWord_cons_succ b s' n
        have hC_cons : wordC (n + 1) (extWord (n + 1) s) =
            (if b then 3 ^ onesTotal n (extWord n s') else 0) +
              2 * wordC n (extWord n s') := by
          have : ∀ k : ℕ, k ≤ n → wordC (k + 1) (extWord (n + 1) s) =
              (if b then 3 ^ onesTotal k (extWord n s') else 0) +
                2 * wordC k (extWord n s') := by
            intro k hk
            induction k with
            | zero =>
                rw [wordC_succ]
                simp only [wordC, onesTotal, extWord, Nat.zero_lt_succ, ↓reduceDIte,
                  pow_zero, b, s']
                cases hs0 : s 0 <;> simp [hs0]
            | succ k ihk =>
                have hk1 : k + 1 < n + 1 := by omega
                have hk0 : k < n := by omega
                have hbit : extWord (n + 1) s (k + 1) = extWord n s' k := by
                  simp only [extWord, hk1, hk0, ↓reduceDIte, s']
                  rfl
                calc wordC (k + 1 + 1) (extWord (n + 1) s)
                    = if extWord (n + 1) s (k + 1) then
                        3 * wordC (k + 1) (extWord (n + 1) s) + 2 ^ (k + 1)
                      else wordC (k + 1) (extWord (n + 1) s) := wordC_succ _ _
                  _ = if extWord n s' k then
                        3 * ((if b then 3 ^ onesTotal k (extWord n s') else 0) +
                          2 * wordC k (extWord n s')) + 2 ^ (k + 1)
                      else (if b then 3 ^ onesTotal k (extWord n s') else 0) +
                        2 * wordC k (extWord n s') := by rw [hbit, ihk (by omega)]
                  _ = (if b then 3 ^ onesTotal (k + 1) (extWord n s') else 0) +
                        2 * wordC (k + 1) (extWord n s') := by
                        rw [onesTotal_succ, wordC_succ]
                        cases b <;> cases extWord n s' k <;> simp [pow_succ] <;> ring
          exact this n le_rfl
        have h1_b : onesTotal (n + 1) (extWord (n + 1) s) =
            (if b then 1 else 0) + onesTotal n (extWord n s') := hones
        have hN'_all := ih (t + 1) (m + if b then 1 else 0) s' (by omega)
          (by rw [h1_b] at hm; omega)
        obtain ⟨N', hN'_eq, hN'_dvd⟩ := hN'_all
        have hstep_eq : suffixPhase3 t_stop v a t m (n + 1) s =
            (if b then stepPhase3 t_stop v a t m else 0) +
              suffixPhase3 t_stop v a (t + 1) (m + if b then 1 else 0) n s' := by
          simp only [suffixPhase3, s', b]
        cases hb : b with
        | false =>
            have hstep_f : suffixPhase3 t_stop v a t m (n + 1) s =
                suffixPhase3 t_stop v a (t + 1) m n s' := by
              rw [hstep_eq, hb]; simp
            have hN'_eq' : eReal (suffixPhase3 t_stop v a (t + 1) m n s') =
                eReal ((N' : ℝ) / ((3 ^ kL : ℕ) : ℝ)) := by simpa [hb] using hN'_eq
            have hN'_dvd' : (3 : ℤ) ^ kL ∣
                ((2 : ℤ) ^ t_stop * N' -
                  (a : ℤ) * (3 : ℤ) ^ (mL - (m + onesTotal n (extWord n s'))) *
                    ((wordC n (extWord n s') : ℤ) * (2 : ℤ) ^ (t + 1))) := by
              simpa [hb] using hN'_dvd
            have hC_eq : wordC (n + 1) (extWord (n + 1) s) = 2 * wordC n (extWord n s') := by
              simpa [hb] using hC_cons
            have hones_f : onesTotal (n + 1) (extWord (n + 1) s) = onesTotal n (extWord n s') := by
              simpa [hb] using hones
            refine ⟨N', by rw [hstep_f]; exact hN'_eq', ?_⟩
            rw [hones_f, hC_eq]
            convert hN'_dvd' using 1; push_cast; ring
        | true =>
            have hstep_t : suffixPhase3 t_stop v a t m (n + 1) s =
                stepPhase3 t_stop v a t m + suffixPhase3 t_stop v a (t + 1) (m + 1) n s' := by
              rw [hstep_eq, hb]; simp
            have hN'_eq' : eReal (suffixPhase3 t_stop v a (t + 1) (m + 1) n s') =
                eReal ((N' : ℝ) / ((3 ^ kL : ℕ) : ℝ)) := by simpa [hb] using hN'_eq
            have hN'_dvd' : (3 : ℤ) ^ kL ∣
                ((2 : ℤ) ^ t_stop * N' -
                  (a : ℤ) * (3 : ℤ) ^ (mL - (m + 1 + onesTotal n (extWord n s'))) *
                    ((wordC n (extWord n s') : ℤ) * (2 : ℤ) ^ (t + 1))) := by
              simpa [hb] using hN'_dvd
            have hC_eq : wordC (n + 1) (extWord (n + 1) s) =
                3 ^ onesTotal n (extWord n s') + 2 * wordC n (extWord n s') := by
              simpa [hb] using hC_cons
            have hones_t : onesTotal (n + 1) (extWord (n + 1) s) =
                1 + onesTotal n (extWord n s') := by simpa [hb] using hones
            have hm_t : m + 1 + onesTotal n (extWord n s') = mL := by
              rw [hones_t] at hm; omega
            have hm_le : m + 1 ≤ mL := by omega
            by_cases hmv : m + 1 ≤ v
            · refine ⟨N', by rw [hstep_t, stepPhase3, ite_eq_left hmv, zero_add, hN'_eq'], ?_⟩
              have hd_extra : (3 : ℤ) ^ kL ∣
                  ((a : ℤ) * (3 : ℤ) ^ onesTotal n (extWord n s') * (2 : ℤ) ^ t) := by
                have hk_le : kL ≤ onesTotal n (extWord n s') := by omega
                exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 3 hk_le) _) _
              rw [hones_t, hC_eq, show mL - (m + (1 + onesTotal n (extWord n s'))) = 0 by omega]
              rw [show mL - (m + 1 + onesTotal n (extWord n s')) = 0 by omega] at hN'_dvd'
              simp only [pow_zero, mul_one] at hN'_dvd' ⊢
              have hEq : (2 : ℤ) ^ t_stop * N' -
                  (a : ℤ) * (((3 ^ onesTotal n (extWord n s') + 2 * wordC n (extWord n s') : ℕ) : ℤ) *
                    (2 : ℤ) ^ t) =
                  ((2 : ℤ) ^ t_stop * N' - (a : ℤ) * ((wordC n (extWord n s') : ℤ) * (2 : ℤ) ^ (t + 1))) -
                  (a : ℤ) * (3 : ℤ) ^ onesTotal n (extWord n s') * (2 : ℤ) ^ t := by push_cast; ring
              rw [hEq]; exact dvd_sub hN'_dvd' hd_extra
            · set k := m + 1 - v
              have hk1 : 1 ≤ k := by omega
              have hkle : k ≤ kL := by omega
              set d_ex := kL - k
              have hpow_ex : 3 ^ kL = 3 ^ k * 3 ^ d_ex := by
                rw [← pow_add, show k + d_ex = kL by omega]
              have hstep_val : ∃ st : ℤ,
                  stepPhase3 t_stop v a t m = (st : ℝ) / ((3 ^ k : ℕ) : ℝ) ∧
                  (3 : ℤ) ^ k ∣ ((2 : ℤ) ^ t_stop * st - (a : ℤ) * (2 : ℤ) ^ t) := by
                unfold stepPhase3
                simp only [hmv, ↓reduceIte]
                by_cases htt : t < t_stop
                · simp only [htt, ↓reduceIte]
                  refine ⟨(nodeU3 (t_stop - t) k a : ℤ), by push_cast; rfl, ?_⟩
                  have hd := three_pow_dvd_two_pow_mul_nodeU3_sub (t_stop - t) k a
                  have hm_d := dvd_mul_of_dvd_right hd ((2 : ℤ) ^ t)
                  have heq : (2 : ℤ) ^ t * ((2 : ℤ) ^ (t_stop - t) * (nodeU3 (t_stop - t) k a : ℤ) - (a : ℤ)) =
                      (2 : ℤ) ^ t_stop * (nodeU3 (t_stop - t) k a : ℤ) - (a : ℤ) * (2 : ℤ) ^ t := by
                    have h2s : (2 : ℤ) ^ (t_stop - t) * (2 : ℤ) ^ t = (2 : ℤ) ^ t_stop := by
                      rw [← pow_add, show t_stop - t + t = t_stop by omega]
                    linear_combination (nodeU3 (t_stop - t) k a : ℤ) * h2s
                  rwa [heq] at hm_d
                · simp only [htt, ↓reduceIte]
                  refine ⟨((a * 2 ^ (t - t_stop) : ℕ) : ℤ), by push_cast; rfl, ?_⟩
                  have hzero : (2 : ℤ) ^ t_stop * ((a * 2 ^ (t - t_stop) : ℕ) : ℤ) -
                      (a : ℤ) * (2 : ℤ) ^ t = 0 := by
                    push_cast
                    have h2s : (2 : ℤ) ^ t_stop * (2 : ℤ) ^ (t - t_stop) = (2 : ℤ) ^ t := by
                      rw [← pow_add, show t_stop + (t - t_stop) = t by omega]
                    linear_combination (a : ℤ) * h2s
                  rw [hzero]; exact dvd_zero _
              obtain ⟨st, hst_r, hst_dvd⟩ := hstep_val
              refine ⟨st * (3 : ℤ) ^ d_ex + N', ?_, ?_⟩
              · rw [hstep_t, eReal_add, hst_r, hN'_eq', ← eReal_add]
                congr 1
                have h3p : (0 : ℝ) < ((3 ^ k : ℕ) : ℝ) := by positivity
                have h3d : (0 : ℝ) < ((3 ^ d_ex : ℕ) : ℝ) := by positivity
                have h3L_r : ((3 ^ kL : ℕ) : ℝ) = ((3 ^ k : ℕ) : ℝ) * ((3 ^ d_ex : ℕ) : ℝ) := by
                  exact_mod_cast hpow_ex
                rw [h3L_r]; push_cast; field_simp [h3p.ne', h3d.ne']
              · have hd_eq : d_ex = onesTotal n (extWord n s') := by omega
                have hst_lift : (3 : ℤ) ^ kL ∣
                    ((2 : ℤ) ^ t_stop * (st * (3 : ℤ) ^ d_ex) -
                      (a : ℤ) * (3 : ℤ) ^ onesTotal n (extWord n s') * (2 : ℤ) ^ t) := by
                  rw [← hd_eq]
                  have hfac : (2 : ℤ) ^ t_stop * (st * (3 : ℤ) ^ d_ex) -
                      (a : ℤ) * (3 : ℤ) ^ d_ex * (2 : ℤ) ^ t =
                      ((2 : ℤ) ^ t_stop * st - (a : ℤ) * (2 : ℤ) ^ t) * (3 : ℤ) ^ d_ex := by ring
                  rw [hfac, show (3 : ℤ) ^ kL = (3 : ℤ) ^ k * (3 : ℤ) ^ d_ex by exact_mod_cast hpow_ex]
                  exact mul_dvd_mul_right hst_dvd _
                rw [hones_t, hC_eq, show mL - (m + (1 + onesTotal n (extWord n s'))) = 0 by omega]
                rw [show mL - (m + 1 + onesTotal n (extWord n s')) = 0 by omega] at hN'_dvd'
                simp only [pow_zero, mul_one] at hN'_dvd' ⊢
                have hEq : (2 : ℤ) ^ t_stop * (st * (3 : ℤ) ^ d_ex + N') -
                    (a : ℤ) * (((3 ^ onesTotal n (extWord n s') + 2 * wordC n (extWord n s') : ℕ) : ℤ) *
                      (2 : ℤ) ^ t) =
                    ((2 : ℤ) ^ t_stop * (st * (3 : ℤ) ^ d_ex) -
                      (a : ℤ) * (3 : ℤ) ^ onesTotal n (extWord n s') * (2 : ℤ) ^ t) +
                    ((2 : ℤ) ^ t_stop * N' - (a : ℤ) * ((wordC n (extWord n s') : ℤ) * (2 : ℤ) ^ (t + 1))) := by
                  push_cast; ring
                rw [hEq]; exact dvd_add hst_lift hN'_dvd'
  obtain ⟨N, hN_eq, hN_dvd⟩ := hinv_dvd 0 0 L w (Nat.zero_add L) (by simp [mL, finOnes])
  have hexact := (z3Output_exact_and_no_wrap hL hw).1
  have hN_sub : (3 : ℤ) ^ kL ∣ (N - (a : ℤ) * (z3Output L w : ℤ) * (2 : ℤ) ^ u) := by
    have hcop : IsCoprime ((3 : ℤ) ^ kL) ((2 : ℤ) ^ t_stop) :=
      Int.isCoprime_iff_nat_coprime.mpr (by
        simpa [Int.natAbs_pow] using ((by decide : Nat.Coprime 3 2).pow kL t_stop))
    apply hcop.dvd_of_dvd_mul_left
    have h1 : (2 : ℤ) ^ t_stop * (N - (a : ℤ) * (z3Output L w : ℤ) * (2 : ℤ) ^ u) =
        ((2 : ℤ) ^ t_stop * N - (a : ℤ) * (finWordC L w : ℤ)) -
          (a : ℤ) * ((2 : ℤ) ^ L * (z3Output L w : ℤ) - (finWordC L w : ℤ)) := by
      have h2L : (2 : ℤ) ^ t_stop * (2 : ℤ) ^ u = (2 : ℤ) ^ L := by
        rw [← pow_add, show t_stop + u = L by omega]
      linear_combination -(a : ℤ) * (z3Output L w : ℤ) * h2L
    rw [h1]
    have hd1 : (3 : ℤ) ^ kL ∣ ((2 : ℤ) ^ t_stop * N - (a : ℤ) * (finWordC L w : ℤ)) := by
      simpa [finOnes, finWordC, mL, pow_zero, mul_one] using hN_dvd
    have hd2 : (3 : ℤ) ^ kL ∣ ((a : ℤ) * ((2 : ℤ) ^ L * (z3Output L w : ℤ) - (finWordC L w : ℤ))) := by
      have heq_z : (2 : ℤ) ^ L * (z3Output L w : ℤ) - (finWordC L w : ℤ) =
          (3 : ℤ) ^ mL * ((zPreimage L w).val : ℤ) := by
        have hx : (2 : ℤ) ^ L * (z3Output L w : ℤ) =
            (3 : ℤ) ^ mL * ((zPreimage L w).val : ℤ) + (finWordC L w : ℤ) := by
          exact_mod_cast hexact
        linarith
      rw [heq_z]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow 3 (Nat.sub_le mL v)) _) _
    exact dvd_sub hd1 hd2
  rw [hN_eq]
  have heq := eReal_div_three_pow_eq_of_dvd hN_sub
  rw [heq]
  congr 1
  have h3m : (3 : ℝ) ^ mL = ((3 ^ kL : ℕ) : ℝ) * (3 : ℝ) ^ v := by
    have : 3 ^ mL = 3 ^ kL * 3 ^ v := by
      rw [← pow_add, show kL + v = mL by dsimp only [kL]; omega]
    exact_mod_cast this
  rw [h3m]; push_cast
  have h3k_ne : ((3 ^ kL : ℕ) : ℝ) ≠ 0 := by positivity
  have h3v_ne : (3 : ℝ) ^ v ≠ 0 := by positivity
  field_simp [h3k_ne, h3v_ne]

/-- **Exact `O(L²)` `3`-Adic Suffix DP Equality (`0` Axioms):**
For every `L ≥ 1`, `u ≤ L`, `3^v ≤ 2^L`, and `a : ℕ`,
`ballotNu3 L u v a = ballotNu3Raw L ((2 ^ u * a * 3 ^ v : ℕ) : ℤ)`. -/
theorem ballotNu3_eq_ballotNu3Raw {L u v a : ℕ} (hL : 1 ≤ L) (hu : u ≤ L)
    (hv : 3 ^ v ≤ 2 ^ L) :
    ballotNu3 L u v a = ballotNu3Raw L ((2 ^ u * a * 3 ^ v : ℕ) : ℤ) := by
  unfold ballotNu3 ballotNu3Raw ballotFourierSum3
  exact congrArg (fun x : ℂ => x / ((ballotCount 0 0 L : ℝ) : ℂ))
    (Finset.sum_congr rfl fun w hw => by
      have hv_lt : v < finOnes L w := by
        have hballot : 2 ^ L < 3 ^ finOnes L w := by
          simp only [ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and,
            IsShiftedStrictBallot, zero_add] at hw
          have hlast := hw ⟨L - 1, by omega⟩
          simpa [finOnes, show L - 1 + 1 = L by omega] using hlast
        have h3lt : 3 ^ v < 3 ^ finOnes L w := lt_of_le_of_lt hv hballot
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp h3lt
      rw [eReal_suffixPhase3_eq_wordC L u v a hL hu hw hv_lt]
      congr 1
      push_cast; ring)

end

end CollatzAnalytic.ThreeAdicBallotTransferAndForcingBase

/- APAF Bioinformatics | ThreeAdicBallotTransferAndForcingBase.lean | Approved | 2026-12-20 -/
