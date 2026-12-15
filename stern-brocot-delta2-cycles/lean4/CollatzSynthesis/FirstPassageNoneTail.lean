/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.SyracuseCore
import CollatzAnalytic.SyracuseCharCore
import CollatzAnalytic.SyracuseValuationCylinders
import CollatzAnalytic.SyracuseGeomExpectation
import CollatzAnalytic.Section6PrefixInjectivity
import CollatzSynthesis.LogAveragingPassOpt
import CollatzSynthesis.FirstPassageBijection
import CollatzSynthesis.FirstPassageStabParams
import CollatzSynthesis.FirstPassageShellBadTail

/-!
# `CollatzSynthesis.FirstPassageNoneTail`
-/

namespace CollatzSynthesis

open scoped BigOperators
open Filter CollatzLean CollatzAnalytic
noncomputable section

theorem exp_dev_tDelta_1_le {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    2 * Real.exp (-(min ((tDelta_1 L : ℝ) ^ 2 / (32 * (tk_coarse L : ℝ))) ((tDelta_1 L : ℝ) / 8))) ≤
      2 * (1 / 2 : ℝ) ^ (96 * tt_log L) := by
  have h34 := tt_log_ge_34 hL
  have hsq := half_L_le_sq_tq_sqrt hL
  have hk_pos : 0 < tk_coarse L := by dsimp [tk_coarse]; omega
  have hk_r_pos : (0 : ℝ) < (tk_coarse L : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk_le : 200 * tk_coarse L ≤ L := by dsimp [tk_coarse]; exact Nat.mul_div_le L 200
  have hbranch1 : (96 * (tt_log L : ℝ)) ≤ (tDelta_1 L : ℝ) ^ 2 / (32 * (tk_coarse L : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hk_r : 200 * (tk_coarse L : ℝ) ≤ (L : ℝ) := by exact_mod_cast hk_le
    have hsq_r : (L : ℝ) ≤ 2 * (tq_sqrt L : ℝ) ^ 2 := by exact_mod_cast hsq
    have h34_r : (34 : ℝ) ≤ (tt_log L : ℝ) := by exact_mod_cast h34
    have hd1_eq : (tDelta_1 L : ℝ) ^ 2 = (tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ) ^ 2 := by
      dsimp [tDelta_1]; push_cast; ring
    rw [hd1_eq]
    nlinarith [sq_nonneg (tq_sqrt L : ℝ), sq_nonneg (tt_log L : ℝ)]
  have hbranch2 : (96 * (tt_log L : ℝ)) ≤ (tDelta_1 L : ℝ) / 8 := by
    dsimp [tDelta_1]
    have hsq_ge : 2 ^ 16 ≤ tq_sqrt L := by
      dsimp [tq_sqrt]; exact Nat.le_sqrt.mpr (by omega)
    have hsq_r : (65536 : ℝ) ≤ (tq_sqrt L : ℝ) := by exact_mod_cast hsq_ge
    push_cast
    nlinarith [show (0 : ℝ) ≤ (tt_log L : ℝ) by positivity]
  have hmin : (96 * tt_log L : ℕ) ≤
      min ((tDelta_1 L : ℝ) ^ 2 / (32 * (tk_coarse L : ℝ))) ((tDelta_1 L : ℝ) / 8) := by
    push_cast; exact le_min hbranch1 hbranch2
  have hexp : Real.exp (-(min ((tDelta_1 L : ℝ) ^ 2 / (32 * (tk_coarse L : ℝ))) ((tDelta_1 L : ℝ) / 8))) ≤
      Real.exp (-((96 * tt_log L : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr (neg_le_neg hmin)
  exact mul_le_mul_of_nonneg_left (le_trans hexp (exp_neg_nat_le_half_pow (96 * tt_log L))) (by norm_num)

theorem oddShellWeight_shell_ge {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    let L : ℕ := Nat.log 2 ⌊x⌋₊
    (1 / 400 : ℝ) * (L : ℝ) ≤ oddShellWeight Y α_stab ∧
      Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) / 2 ≤ 4 * oddShellWeight Y α_stab := by
  intro L
  set B : ℕ := ⌊x⌋₊
  have hf := two_pow_32_shell_facts hx hY_lo hY_hi
  have hL_ge : 2 ^ 32 ≤ L := hf.1
  have hB_ge : 2 ^ 32 ≤ B := hf.2.1
  have hY_ge2 : 2 ≤ Y := hf.2.2.1
  have hgap : ⌈Y⌉₊ + 4 ≤ ⌈Y ^ α_stab⌉₊ := hf.2.2.2.1
  have hwb := (oddShellWeight_bounds hY_ge2 (by norm_num [α_stab]) hgap).1
  have hY_pos : 0 < Y := by linarith
  have hlogY_ge : (L : ℝ) / 2 ≤ Real.log Y := by
    have h4_le_X0 : (4 : ℝ) ≤ X₀_stab := by
      dsimp [X₀_stab]
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hx_pos : 0 < x := by linarith
    have hx_ge_2L : (2 : ℝ) ^ L ≤ x := by
      have h2L : (2 : ℝ) ^ L ≤ (B : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      exact le_trans h2L (Nat.floor_le hx_pos.le)
    have hL_log : (L : ℝ) * Real.log 2 ≤ Real.log x := by
      calc (L : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ L) := (Real.log_pow 2 L).symm
        _ ≤ Real.log x := Real.log_le_log (by positivity) hx_ge_2L
    have hx_le_Y : x ≤ Y := by
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ α_stab := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab])
        _ ≤ Y := hY_lo
    have hlog_xy : Real.log x ≤ Real.log Y := Real.log_le_log hx_pos hx_le_Y
    have hhalf := half_le_log_two
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith
  have h4Y : 4 / Y ≤ 1 / 100 := by
    have h400 : 400 ≤ Y := by
      have h200 : (400 : ℝ) ≤ (2 : ℝ) ^ (200 : ℝ) := by
        calc (400 : ℝ) ≤ (2 : ℝ) ^ (9 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ (200 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h200x : (2 : ℝ) ^ (200 : ℝ) ≤ X₀_stab := by
        dsimp [X₀_stab]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hxy : x ≤ Y := by
        calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
          _ ≤ x ^ α_stab := Real.rpow_le_rpow_of_exponent_le (by linarith [h200, h200x]) (by norm_num [α_stab])
          _ ≤ Y := hY_lo
      linarith
    rw [div_le_iff₀ hY_pos]; linarith
  have hw_ge : (1 / 400 : ℝ) * (L : ℝ) ≤ oddShellWeight Y α_stab := by
    have hL_r : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
    have h50 : ((α_stab - 1) * Real.log Y) / 2 - 4 / Y ≥ (L : ℝ) / 200 - 1 / 100 := by
      norm_num [α_stab]; linarith
    linarith
  have hlog_ratio_le : Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) / 2 ≤ 4 * oddShellWeight Y α_stab := by
    have ha_pos : (0 : ℝ) < (⌈Y⌉₊ : ℝ) := by positivity
    have hb_pos : (0 : ℝ) < (⌈Y ^ α_stab⌉₊ : ℝ) := by positivity
    have hYa_pos : 0 < Y ^ α_stab := Real.rpow_pos_of_pos hY_pos _
    have hfrac : (⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ) ≤ 2 * (Y ^ α_stab / Y) := by
      calc (⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)
          ≤ (2 * Y ^ α_stab) / (⌈Y⌉₊ : ℝ) := div_le_div_of_nonneg_right hf.2.2.2.2.2.1 ha_pos.le
        _ ≤ (2 * Y ^ α_stab) / Y := div_le_div_of_nonneg_left (by positivity) hY_pos (Nat.le_ceil Y)
        _ = 2 * (Y ^ α_stab / Y) := by ring
    have hlog1 : Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) ≤
        Real.log 2 + (α_stab - 1) * Real.log Y := by
      calc Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ))
          ≤ Real.log (2 * (Y ^ α_stab / Y)) := Real.log_le_log (div_pos hb_pos ha_pos) hfrac
        _ = Real.log 2 + Real.log (Y ^ α_stab / Y) :=
            Real.log_mul (by norm_num) (div_pos hYa_pos hY_pos).ne'
        _ = Real.log 2 + (α_stab - 1) * Real.log Y := by
            rw [Real.log_div hYa_pos.ne' hY_pos.ne', Real.log_rpow hY_pos]; ring
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hwb_lo : ((α_stab - 1) * Real.log Y) / 2 ≤ oddShellWeight Y α_stab + 1 / 100 := by linarith
    have h1 : Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) / 2 ≤ oddShellWeight Y α_stab + 1 / 2 + 1 / 100 := by
      linarith
    have hw_1 : 1 ≤ oddShellWeight Y α_stab := by
      have hL_r : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
      linarith
    linarith
  exact ⟨hw_ge, hlog_ratio_le⟩

theorem geom_34_pow_96_le_half_pow_32 (t : ℕ) :
    (3 / 4 : ℝ) ^ (96 * t) ≤ (1 / 2 : ℝ) ^ (32 * t) := by
  have h1 : (3 / 4 : ℝ) ^ 3 ≤ (1 / 2 : ℝ) ^ 1 := by norm_num
  calc (3 / 4 : ℝ) ^ (96 * t) = ((3 / 4 : ℝ) ^ 3) ^ (32 * t) := by
        rw [← pow_mul]; congr 1; omega
    _ ≤ ((1 / 2 : ℝ) ^ 1) ^ (32 * t) := pow_le_pow_left₀ (by positivity) h1 _
    _ = (1 / 2 : ℝ) ^ (32 * t) := by simp

theorem tail_3M_plus_1_div_a_le {x Y : ℝ} (hx : X₀_stab ≤ x) (hY_lo : x ^ α_stab ≤ Y) :
    let B : ℕ := ⌊x⌋₊
    let L : ℕ := Nat.log 2 B
    (2 : ℝ) ^ (3 * tM_max L + 1) / (⌈Y⌉₊ : ℝ) ≤ (1 / 2 : ℝ) ^ tt_log L := by
  intro B L
  have h4_le_X0 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hx_pos : 0 < x := by linarith
  have hx_ge : (2 : ℝ) ^ ((2 : ℝ) ^ 33) ≤ x := hx
  have hB2_r : ((2 ^ 32 : ℕ) : ℝ) ≤ x := by
    have h1 : ((2 ^ 32 : ℕ) : ℝ) = (2 : ℝ) ^ (32 : ℝ) := by norm_num
    have h2 : (2 : ℝ) ^ (32 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    linarith [hx_ge, h1, h2]
  have hB_ge : 2 ^ 32 ≤ B := Nat.le_floor hB2_r
  have hx_lt_pow : x < (2 : ℝ) ^ (L + 1) := by
    have hB1 : x < (B : ℝ) + 1 := Nat.lt_floor_add_one x
    have hB_pow : B + 1 ≤ 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) B
    have hB_pow' : (B : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast hB_pow
    linarith
  have hL_ge : 2 ^ 32 ≤ L := by
    have hrpow_lt : (2 : ℝ) ^ ((2 : ℝ) ^ 33) < (2 : ℝ) ^ ((L + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact lt_of_le_of_lt hx_ge hx_lt_pow
    have hexp_lt : (2 : ℝ) ^ 33 < ((L + 1 : ℕ) : ℝ) :=
      (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hrpow_lt
    have hexp_nat : 2 ^ 33 < L + 1 := by
      have hcast : ((2 ^ 33 : ℕ) : ℝ) < ((L + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]; exact hexp_lt
      exact_mod_cast hcast
    omega
  have hx_le_Y : x ≤ Y := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ α_stab := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab])
      _ ≤ Y := hY_lo
  have hB_le : (B : ℝ) ≤ (⌈Y⌉₊ : ℝ) :=
    le_trans (Nat.floor_le hx_pos.le) (le_trans hx_le_Y (Nat.le_ceil Y))
  have h2L_le_B : (2 : ℝ) ^ L ≤ (B : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog2_le : tt_log L ≤ L / 30 := by
    set r : ℕ := Nat.log 2 L
    have hr_ge : 32 ≤ r := by
      have hlog := Nat.log_mono_right (b := 2) hL_ge
      have h32 : Nat.log 2 (2 ^ 32) = 32 := Nat.log_pow (by decide) 32
      omega
    have hr_pow : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by omega)
    have hL_lt : L < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) L
    have hlog2_r : tt_log L ≤ r + 3 := by
      dsimp [tt_log]
      have hL2_lt : L + 2 < 2 ^ (r + 2) := by
        have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
        have h2r : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (by omega) 2
        omega
      have hlt_log := (Nat.log_lt_iff_lt_pow (by decide) (by omega : L + 2 ≠ 0)).mpr hL2_lt
      omega
    have h30 : 30 * (r + 3) ≤ 2 ^ r := by
      have hstep := rpow_poly_decay_two_step r hr_ge
      have h2_le : 2 ^ (r - (r / 2 + 1)) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h30t : 30 * tt_log L ≤ L := le_trans (Nat.mul_le_mul_left 30 hlog2_r) (le_trans h30 hr_pow)
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 30)).mpr (by omega)
  have hexp : 3 * tM_max L + 1 + tt_log L ≤ L := by
    dsimp [tM_max]; omega
  have h2pow : (2 : ℝ) ^ (3 * tM_max L + 1) * (2 : ℝ) ^ tt_log L ≤ (⌈Y⌉₊ : ℝ) := by
    calc (2 : ℝ) ^ (3 * tM_max L + 1) * (2 : ℝ) ^ tt_log L
        = (2 : ℝ) ^ (3 * tM_max L + 1 + tt_log L) := (pow_add 2 _ _).symm
      _ ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hexp
      _ ≤ (B : ℝ) := h2L_le_B
      _ ≤ (⌈Y⌉₊ : ℝ) := hB_le
  have hceil_pos : (0 : ℝ) < (⌈Y⌉₊ : ℝ) := by
    have : (2 : ℝ) ≤ (⌈Y⌉₊ : ℝ) := le_trans (by linarith) (Nat.le_ceil Y)
    linarith
  rw [one_div, inv_pow, ← one_div, div_le_div_iff₀ hceil_pos (by positivity), one_mul]
  exact h2pow

theorem M_mul_2732_le {L : ℕ} (hL_ge : 2 ^ 32 ≤ L) :
    (tM_max L : ℝ) * (27 / 32 : ℝ) ^ tM_max L ≤ (1 / 2 : ℝ) ^ (2 * tt_log L) := by
  let M : ℕ := tM_max L
  have h2732_le : (27 / 32 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 5 : ℝ) := by
    have hpow5 : ((27 / 32 : ℝ) ^ (5 : ℕ)) ≤ ((1 / 2 : ℝ) ^ (1 : ℕ)) := by norm_num
    have h1 : (((27 / 32 : ℝ) ^ (5 : ℝ))) ^ (1 / 5 : ℝ) ≤ (((1 / 2 : ℝ) ^ (1 : ℝ))) ^ (1 / 5 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      simpa [Real.rpow_natCast] using hpow5
    rw [← Real.rpow_mul (by norm_num), show (5 : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one,
      Real.rpow_one] at h1
    exact h1
  have hM_ge_pow : 15 * tt_log L ≤ M := by
    set r : ℕ := Nat.log 2 L
    have hr_ge : 32 ≤ r := by
      have hlog := Nat.log_mono_right (b := 2) hL_ge
      have h32 : Nat.log 2 (2 ^ 32) = 32 := Nat.log_pow (by decide) 32
      omega
    have hr_pow : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by omega)
    have hL_lt : L < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) L
    have hlog2_r : tt_log L ≤ r + 3 := by
      dsimp [tt_log]
      have hL2_lt : L + 2 < 2 ^ (r + 2) := by
        have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
        have h2r : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (by omega) 2
        omega
      have hlt_log := (Nat.log_lt_iff_lt_pow (by decide) (by omega : L + 2 ≠ 0)).mpr hL2_lt
      omega
    have h800 : 800 * (r + 3) ≤ 2 ^ r := by
      have hstep := rpow_poly_decay_two_step r hr_ge
      have h2_le : 2 ^ (r - (r / 2 + 1)) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h33M : L ≤ 33 * (L / 33) + 32 := by have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); omega
    dsimp [M, tM_max]; omega
  have hhalf_M : (M : ℝ) * (27 / 32 : ℝ) ^ M ≤ (L : ℝ) * (1 / 2 : ℝ) ^ (3 * tt_log L) := by
    have hM_le_L : (M : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (by dsimp [M, tM_max]; omega : M ≤ L)
    have hpow_2732 : (27 / 32 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ (3 * tt_log L) := by
      calc (27 / 32 : ℝ) ^ M
          = (27 / 32 : ℝ) ^ (M : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ ((1 / 2 : ℝ) ^ (1 / 5 : ℝ)) ^ (M : ℝ) :=
            Real.rpow_le_rpow (by positivity) h2732_le (Nat.cast_nonneg M)
        _ = (1 / 2 : ℝ) ^ ((M : ℝ) / 5) := by
            rw [← Real.rpow_mul (by norm_num)]; ring_nf
        _ ≤ (1 / 2 : ℝ) ^ ((3 * tt_log L : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by
              have h' : ((15 * tt_log L : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_pow
              push_cast at h' ⊢; linarith)
        _ = (1 / 2 : ℝ) ^ (3 * tt_log L) := Real.rpow_natCast _ _
    exact mul_le_mul hM_le_L hpow_2732 (by positivity) (Nat.cast_nonneg L)
  have hhalf1 : (L : ℝ) * (1 / 2 : ℝ) ^ tt_log L ≤ 1 := by
    have hhp := half_pow_tt_log_le L
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    calc (L : ℝ) * (1 / 2 : ℝ) ^ tt_log L
        ≤ (L : ℝ) * (1 / (2 * ((L : ℝ) + 2))) := mul_le_mul_of_nonneg_left hhp hL_pos.le
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  calc (M : ℝ) * (27 / 32 : ℝ) ^ M
      ≤ (L : ℝ) * ((1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ (2 * tt_log L)) := by
        have : (1 / 2 : ℝ) ^ (3 * tt_log L) = (1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
          rw [← pow_add]; congr 1; omega
        rwa [← this]
    _ = ((L : ℝ) * (1 / 2 : ℝ) ^ tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by ring
    _ ≤ 1 * (1 / 2 : ℝ) ^ (2 * tt_log L) := mul_le_mul_of_nonneg_right hhalf1 (by positivity)
    _ = (1 / 2 : ℝ) ^ (2 * tt_log L) := one_mul _

theorem passDist_none_le_of_shell {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    passDist ⌊x⌋₊ (oddShellPMF Y α_stab) (oddShell Y α_stab) none ≤
      2000 * (Real.log x) ^ (-c_stab) := by
  let B : ℕ := ⌊x⌋₊
  let L : ℕ := Nat.log 2 B
  let M : ℕ := tM_max L
  let Δ : ℕ := tDelta_S L
  have hf := two_pow_32_shell_facts hx hY_lo hY_hi
  have hL_ge : 2 ^ 32 ≤ L := hf.1
  have hB_ge : 2 ^ 32 ≤ B := hf.2.1
  have hY_ge2 : 2 ≤ Y := hf.2.2.1
  have hgap : ⌈Y⌉₊ + 4 ≤ ⌈Y ^ α_stab⌉₊ := hf.2.2.2.1
  have ha_ge1 : 1 ≤ ⌈Y⌉₊ := by
    have : (2 : ℝ) ≤ (⌈Y⌉₊ : ℝ) := le_trans hY_ge2 (Nat.le_ceil Y)
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (⌈Y⌉₊ : ℝ))
  have hab : ⌈Y⌉₊ ≤ ⌈Y ^ α_stab⌉₊ := by omega
  have hnone_sub :
      (oddShell Y α_stab).filter (fun n => passOpt B n = none) ⊆
        (Finset.Ico ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊).filter
          (fun n => n % 2 = 1 ∧ sumSyracuseVal M n + Δ + 1 ≤ 2 * M) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_shell, hnone⟩
    have hn_parts := Finset.mem_filter.mp hn_shell
    refine Finset.mem_filter.mpr ⟨hn_parts.1, hn_parts.2, ?_⟩
    have hnot : ¬ ∃ t, iterSyracuse t n ≤ B := (passOpt_eq_none_iff B n).mp hnone
    have hgt : B < iterSyracuse M n := by
      by_contra hle
      exact hnot ⟨M, by omega⟩
    by_contra hge
    have hge' : 2 * M - Δ ≤ sumSyracuseVal M n := by omega
    have hle : iterSyracuse M n ≤ B := iterSyracuse_le_B_of_sum_ge hx hY_lo hY_hi hn_shell hge'
    omega
  have hw_pos : 0 < oddShellWeight Y α_stab := oddShellWeight_pos hY_ge2 (by omega)
  have hbad := oddShell_bad_tuple_weight_le (a := ⌈Y⌉₊) (b := ⌈Y ^ α_stab⌉₊)
    (m := M) (M_max := M) ha_ge1 hab le_rfl (fun l => l.sum + Δ + 1 ≤ 2 * M)
  have hexp_bad :
      geomRealTupleExpect M (fun l => if l.sum + Δ + 1 ≤ 2 * M then (1 : ℝ) else 0) ≤
        2 * (1 / 2 : ℝ) ^ (96 * tt_log L) := by
    have hle_dev :
        geomRealTupleExpect M (fun l => if l.sum + Δ + 1 ≤ 2 * M then (1 : ℝ) else 0) ≤
          geomRealTupleExpect M (fun l => if 2 * M + Δ ≤ l.sum ∨ l.sum + Δ ≤ 2 * M then (1 : ℝ) else 0) := by
      refine geomRealTupleExpect_mono_of_bd M 1 (by norm_num) _ _
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun _ _ _ => by split_ifs <;> norm_num)
        fun l _ _ => by
          by_cases h1 : l.sum + Δ + 1 ≤ 2 * M
          · have h2 : 2 * M + Δ ≤ l.sum ∨ l.sum + Δ ≤ 2 * M := Or.inr (by omega)
            simp [h1, h2]
          · simp [h1]; split_ifs <;> norm_num
    have hM_pos : 1 ≤ M := by dsimp [M, tM_max]; omega
    exact le_trans hle_dev (le_trans (geomRealTupleExpect_dev_two_mul_le M Δ hM_pos)
      (exp_dev_tDelta_S_le hL_ge))
  have hM_2732 : (M : ℝ) * (27 / 32 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ (2 * tt_log L) :=
    M_mul_2732_le hL_ge
  have hshell_w := oddShellWeight_shell_ge hx hY_lo hY_hi
  have hw4 : Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) / 2 ≤ 4 * oddShellWeight Y α_stab :=
    hshell_w.2
  have hw_ge1 : 1 ≤ oddShellWeight Y α_stab := by
    have hL_r : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
    have hw1 : (1 / 400 : ℝ) * (L : ℝ) ≤ oddShellWeight Y α_stab := hshell_w.1
    linarith
  have hsum_num :
      ∑ n ∈ (oddShell Y α_stab).filter (fun n => passOpt B n = none), (n : ℝ)⁻¹ ≤
        4 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1) := by
    have h1 :
        ∑ n ∈ (oddShell Y α_stab).filter (fun n => passOpt B n = none), (n : ℝ)⁻¹ ≤
          ∑ n ∈ (Finset.Ico ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊).filter
            (fun n => n % 2 = 1 ∧ sumSyracuseVal M n + Δ + 1 ≤ 2 * M), (n : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hnone_sub (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    have h2 : ∑ n ∈ (Finset.Ico ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊).filter
        (fun n => n % 2 = 1 ∧ sumSyracuseVal M n + Δ + 1 ≤ 2 * M), (n : ℝ)⁻¹ ≤
        ∑ n ∈ (Finset.Ico ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊).filter
          (fun n => n % 2 = 1 ∧ (syracuseValTuple M n).sum + Δ + 1 ≤ 2 * M), (n : ℝ)⁻¹ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨h1, h2, h3⟩
      refine Finset.mem_filter.mpr ⟨h1, h2, ?_⟩
      rwa [syracuseValTuple_sum]
    have hhalf_ge : (1 / 2 : ℝ) ^ (96 * tt_log L) ≤ (1 / 2 : ℝ) ^ tt_log L :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hhalf_2 : (1 / 2 : ℝ) ^ (2 * tt_log L) ≤ (1 / 2 : ℝ) ^ tt_log L :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have htail := tail_3M_plus_1_div_a_le hx hY_lo
    dsimp only at htail
    have hcoeff1 : (M : ℝ) * (27 / 32 : ℝ) ^ M +
        geomRealTupleExpect M (fun l => if l.sum + Δ + 1 ≤ 2 * M then (1 : ℝ) else 0) ≤
        3 * (1 / 2 : ℝ) ^ tt_log L := by linarith [hM_2732, hexp_bad, hhalf_ge, hhalf_2]
    have hcoeff2 : (1 + (M : ℝ) * (27 / 32 : ℝ) ^ M) * ((2 : ℝ) ^ (3 * M + 1) / (⌈Y⌉₊ : ℝ)) ≤
        2 * (1 / 2 : ℝ) ^ tt_log L := by
      have hM_le_1 : (M : ℝ) * (27 / 32 : ℝ) ^ M ≤ 1 :=
        le_trans hM_2732 (pow_le_one₀ (by norm_num) (by norm_num))
      exact mul_le_mul (by linarith) htail (by positivity) (by norm_num)
    have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) := by
      have ha_pos : (0 : ℝ) < (⌈Y⌉₊ : ℝ) := by positivity
      have h1ab : 1 ≤ (⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ) :=
        (one_le_div ha_pos).mpr (by exact_mod_cast hab)
      exact mul_nonneg (by norm_num) (Real.log_nonneg h1ab)
    have hprod1 :
        ((M : ℝ) * (27 / 32 : ℝ) ^ M +
          geomRealTupleExpect M (fun l => if l.sum + Δ + 1 ≤ 2 * M then (1 : ℝ) else 0)) *
            ((1 / 2 : ℝ) * Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ))) ≤
          3 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab) :=
      mul_le_mul hcoeff1 (by linarith) hlog_nn (by positivity)
    have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ tt_log L := by positivity
    have h34 : 3 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab) +
        2 * (1 / 2 : ℝ) ^ tt_log L ≤
        4 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1) := by
      have hA : 3 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab) ≤
          4 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab) := by
        exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by norm_num) hw_pos.le)
      have hB : 2 * (1 / 2 : ℝ) ^ tt_log L ≤ 4 * (1 / 2 : ℝ) ^ tt_log L := by linarith
      calc 3 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab) + 2 * (1 / 2 : ℝ) ^ tt_log L
          ≤ 4 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab) + 4 * (1 / 2 : ℝ) ^ tt_log L :=
            add_le_add hA hB
        _ = 4 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1) := by ring
    exact le_trans (le_trans h1 h2) (le_trans hbad (le_trans (add_le_add hprod1 hcoeff2) h34))
  have hpass_eq :
      passDist B (oddShellPMF Y α_stab) (oddShell Y α_stab) none =
        (∑ n ∈ (oddShell Y α_stab).filter (fun n => passOpt B n = none), (n : ℝ)⁻¹) /
          oddShellWeight Y α_stab := by
    unfold passDist oddShellPMF
    rw [Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [hn, ↓reduceIte]
    split_ifs <;> ring
  rw [hpass_eq]
  have hdiv1 :
      (4 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1)) / oddShellWeight Y α_stab ≤
        4 * (1 / 2 : ℝ) ^ tt_log L * 5 := by
    rw [div_le_iff₀ hw_pos]
    calc 4 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1)
        ≤ 4 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + oddShellWeight Y α_stab) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hw_ge1 (4 * oddShellWeight Y α_stab)) (by positivity)
      _ = 4 * (1 / 2 : ℝ) ^ tt_log L * 5 * oddShellWeight Y α_stab := by ring
  have hhp : (1 / 2 : ℝ) ^ tt_log L ≤ (L : ℝ)⁻¹ := by
    have h1 := half_pow_tt_log_le L
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have h2 : 1 / (2 * ((L : ℝ) + 2)) ≤ (L : ℝ)⁻¹ := by
      rw [← one_div]; exact one_div_le_one_div_of_le hL_pos (by linarith)
    exact le_trans h1 h2
  have hinvL := inv_L_le_log_pow_neg hx
  dsimp only at hinvL
  have hlogx_nonneg : 0 ≤ (Real.log x) ^ (-c_stab) := by
    have h4_le_X0 : (4 : ℝ) ≤ X₀_stab := by
      dsimp [X₀_stab]
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact Real.rpow_nonneg (Real.log_pos (by linarith)).le _
  have hstep1 :
      (∑ n ∈ (oddShell Y α_stab).filter (fun n => passOpt B n = none), (n : ℝ)⁻¹) / oddShellWeight Y α_stab ≤
        (4 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1)) / oddShellWeight Y α_stab :=
    div_le_div_of_nonneg_right hsum_num hw_pos.le
  have hstep2 : 4 * (1 / 2 : ℝ) ^ tt_log L * 5 ≤ 40 * (Real.log x) ^ (-c_stab) := by
    calc 4 * (1 / 2 : ℝ) ^ tt_log L * 5
        = 20 * (1 / 2 : ℝ) ^ tt_log L := by ring
      _ ≤ 20 * (L : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hhp (by norm_num)
      _ ≤ 20 * (2 * (Real.log x) ^ (-c_stab)) := mul_le_mul_of_nonneg_left hinvL (by norm_num)
      _ = 40 * (Real.log x) ^ (-c_stab) := by ring
  exact le_trans hstep1 (le_trans hdiv1 (le_trans hstep2
    (mul_le_mul_of_nonneg_right (by norm_num) hlogx_nonneg)))

def MaxJumpGood (D : ℕ) (l : List ℕ) : Prop := ∀ a ∈ l, a ≤ D

def FineTupleGood (L m' : ℕ) (l₂ : List ℕ) : Prop :=
  l₂.length = m' ∧ (∀ a ∈ l₂, 1 ≤ a) ∧ l₂.sum ≤ tK_sum L ∧
    PrefixGood (tD0 L) l₂ ∧ 2 * m' ≤ l₂.sum + tDelta_S L ∧ l₂.sum ≤ 2 * m' + tDelta_S L

def CoarseTupleGood (L : ℕ) (l₁ : List ℕ) : Prop :=
  l₁.length = tk_coarse L ∧ (∀ a ∈ l₁, 1 ≤ a) ∧ l₁.sum ≤ tK_sum L ∧
    PrefixGood (tD0 L) l₁ ∧ 2 * tk_coarse L ≤ l₁.sum + tDelta_1 L ∧
    l₁.sum ≤ 2 * tk_coarse L + tDelta_1 L

private theorem sum_range_three_pow_lt (m : ℕ) :
    ∑ r ∈ Finset.range m, 3 ^ r < 3 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private theorem syracIterScaledNat_lt_three_pow_mul_two_pow (l : List ℕ) :
    syracIterScaledNat l.sum l < 3 ^ l.length * 2 ^ l.sum := by
  rw [syracIterScaledNat_eq_sum]
  have hle : ∑ r ∈ Finset.range l.length, 3 ^ r * 2 ^ (l.sum - (l.take (r + 1)).sum) ≤
      ∑ r ∈ Finset.range l.length, 3 ^ r * 2 ^ l.sum := by
    refine Finset.sum_le_sum fun r _ => ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  rw [← Finset.sum_mul] at hle
  exact lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_right (sum_range_three_pow_lt l.length)
    (Nat.pow_pos (by decide)))

private theorem three_pow_le_two_pow_eight_fifth (k : ℕ) :
    3 ^ k ≤ 2 ^ (8 * (k / 5 + 1)) := by
  have hk : k ≤ 5 * (k / 5 + 1) := by have := Nat.lt_div_mul_add (by decide : 0 < 5) (a := k); omega
  have h243 : 3 ^ 5 ≤ 2 ^ 8 := by decide
  calc 3 ^ k ≤ 3 ^ (5 * (k / 5 + 1)) := Nat.pow_le_pow_right (by decide) hk
    _ = (3 ^ 5) ^ (k / 5 + 1) := by rw [pow_mul]
    _ ≤ (2 ^ 8) ^ (k / 5 + 1) := Nat.pow_le_pow_left h243 _
    _ = 2 ^ (8 * (k / 5 + 1)) := by rw [← pow_mul]

theorem million_mul_tt_log_le {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    1000000 * tt_log L ≤ L := by
  set r : ℕ := Nat.log 2 L
  have hr_ge : 32 ≤ r := by
    have hlog := Nat.log_mono_right (b := 2) hL
    have h32 : Nat.log 2 (2 ^ 32) = 32 := Nat.log_pow (by decide) 32
    omega
  have hr_pow : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hL_lt : L < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have hlog2_r : tt_log L ≤ r + 3 := by
    dsimp [tt_log]
    have hL2_lt : L + 2 < 2 ^ (r + 2) := by
      have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
      have h2r : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (by omega) 2
      omega
    have hlt_log := (Nat.log_lt_iff_lt_pow (by decide) (by omega : L + 2 ≠ 0)).mpr hL2_lt
    omega
  have hstep := rpow_poly_decay_two_step r hr_ge
  have h216 : 2 ^ 16 ≤ 2 ^ (r / 2 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  calc 1000000 * tt_log L ≤ 1000000 * (r + 3) := Nat.mul_le_mul_left _ hlog2_r
    _ ≤ (800 * (r + 3)) * 2 ^ 16 := by omega
    _ ≤ 2 ^ (r - (r / 2 + 1)) * 2 ^ (r / 2 + 1) := Nat.mul_le_mul hstep h216
    _ = 2 ^ r := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    _ ≤ L := hr_pow

private theorem coarseTupleGood_scale_gap {L : ℕ} (hL : 2 ^ 32 ≤ L) {l₁ : List ℕ}
    (hc : CoarseTupleGood L l₁) :
    3 ^ tk_coarse L * 2 ^ (tD_jump L + 2 * tD0 L + 18) ≤ 2 ^ l₁.sum := by
  have h1m := million_mul_tt_log_le hL
  have hΔ1 := tDelta_1_le_div_800 hL
  have h800Δ : 800 * tDelta_1 L ≤ L := le_trans (Nat.mul_le_mul_left 800 hΔ1) (Nat.mul_div_le L 800)
  have hk_lt : L ≤ 200 * tk_coarse L + 199 := by
    dsimp [tk_coarse]
    have hlt := Nat.lt_div_mul_add (by decide : 0 < 200) (a := L)
    omega
  have hk5 : 5 * (tk_coarse L / 5) ≤ tk_coarse L := Nat.mul_div_le _ 5
  have hsum_lo : 2 * tk_coarse L ≤ l₁.sum + tDelta_1 L := hc.2.2.2.2.1
  have hexp : 8 * (tk_coarse L / 5 + 1) + (tD_jump L + 2 * tD0 L + 18) ≤ l₁.sum := by
    dsimp [tD_jump, tD0] at *
    omega
  calc 3 ^ tk_coarse L * 2 ^ (tD_jump L + 2 * tD0 L + 18)
      ≤ 2 ^ (8 * (tk_coarse L / 5 + 1)) * 2 ^ (tD_jump L + 2 * tD0 L + 18) :=
        Nat.mul_le_mul_right _ (three_pow_le_two_pow_eight_fifth (tk_coarse L))
    _ = 2 ^ (8 * (tk_coarse L / 5 + 1) + (tD_jump L + 2 * tD0 L + 18)) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ l₁.sum := Nat.pow_le_pow_right (by decide) hexp

theorem three_pow_kc_add_Mmax_le_half_B {B : ℕ} (hL : 2 ^ 32 ≤ Nat.log 2 B) :
    3 ^ (tk_coarse (Nat.log 2 B) + tM_max (Nat.log 2 B)) ≤ B / 2 := by
  set L : ℕ := Nat.log 2 B
  have hB_pos : B ≠ 0 := by
    intro h0; have : Nat.log 2 B = 0 := by rw [h0]; rfl
    omega
  have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 hB_pos
  have h_km : tk_coarse L + tM_max L ≤ 31 * L / 100 := by
    dsimp [tk_coarse, tM_max]; omega
  have hexp : 8 * ((tk_coarse L + tM_max L) / 5 + 1) ≤ L - 1 := by omega
  have h2L1 : 2 ^ (L - 1) ≤ B / 2 := by
    have hL1 : 1 ≤ L := by omega
    have heq : 2 ^ L = 2 * 2 ^ (L - 1) := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
    omega
  calc 3 ^ (tk_coarse L + tM_max L)
      ≤ 2 ^ (8 * ((tk_coarse L + tM_max L) / 5 + 1)) := three_pow_le_two_pow_eight_fifth _
    _ ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) hexp
    _ ≤ B / 2 := h2L1

def zMidOf (L z : ℕ) (l₁ : List ℕ) : ℕ :=
  (2 ^ l₁.sum * z - syracIterScaledNat l₁.sum l₁) / 3 ^ tk_coarse L

def CoarseValid (B z : ℕ) (l₁ : List ℕ) : Prop :=
  let L := Nat.log 2 B
  letI := neZero_three_pow (tk_coarse L)
  1 ≤ z ∧ z ≤ B ∧ z % 2 = 1 ∧ 3 * B < 2 ^ tD_jump L * z ∧
    CoarseTupleGood L l₁ ∧
    (z : ZMod (3 ^ tk_coarse L)) = syracIterOffset (halfMod3Pow (tk_coarse L)) l₁ ∧
    ∀ j < tk_coarse L, B < iterSyracuse j (zMidOf L z l₁)

theorem coarseValid_zMid_props {B z : ℕ} {l₁ : List ℕ}
    (hL : 2 ^ 32 ≤ Nat.log 2 B) (hcv : CoarseValid B z l₁) :
    let L := Nat.log 2 B
    let k_c := tk_coarse L
    let z_mid := zMidOf L z l₁
    1 ≤ z_mid ∧ z_mid % 2 = 1 ∧
      (syracuseValTuple k_c z_mid).reverse = l₁ ∧
      iterSyracuse k_c z_mid = z ∧
      3 ^ k_c * z_mid + syracIterScaledNat l₁.sum l₁ = 2 ^ l₁.sum * z ∧
      2 ^ (2 * tD0 L + 14) * B ≤ z_mid ∧
      2 ^ l₁.sum * z ≤ 2 * 3 ^ k_c * z_mid := by
  dsimp only
  set L : ℕ := Nat.log 2 B
  set k_c : ℕ := tk_coarse L
  set z_mid : ℕ := zMidOf L z l₁
  rcases hcv with ⟨hz_pos, hz_le, hz_odd, hjump, hcg, hmod, _⟩
  have hk_pos : 1 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
  have hgap := coarseTupleGood_scale_gap hL hcg
  have hlt_sc := syracIterScaledNat_lt_three_pow_mul_two_pow l₁
  have hB_pos : B ≠ 0 := by
    intro h0; subst h0; exact absurd hL (by decide)
  have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 hB_pos
  have hk_le_L : 200 * k_c ≤ L := by
    dsimp [k_c, tk_coarse]; exact Nat.mul_div_le L 200
  have hk5 : 5 * (k_c / 5) ≤ k_c := Nat.mul_div_le k_c 5
  have h1m : 1000000 * tt_log L ≤ L := million_mul_tt_log_le hL
  have h3kc_le_z : 2 * 3 ^ k_c ≤ z := by
    have hexp_z : 1 + 8 * (k_c / 5 + 1) + tD_jump L ≤ L := by
      dsimp [tD_jump]; omega
    have hpow_z : 2 * 3 ^ k_c * 2 ^ tD_jump L ≤ z * 2 ^ tD_jump L := by
      change 3 * B < 2 ^ tD_jump L * z at hjump
      calc 2 * 3 ^ k_c * 2 ^ tD_jump L
          ≤ 2 * 2 ^ (8 * (k_c / 5 + 1)) * 2 ^ tD_jump L :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (three_pow_le_two_pow_eight_fifth k_c))
        _ = 2 ^ (1 + 8 * (k_c / 5 + 1) + tD_jump L) := by rw [pow_add, pow_add, pow_one]
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hexp_z
        _ ≤ B := h2L
        _ ≤ 3 * B := by omega
        _ ≤ z * 2 ^ tD_jump L := by rw [mul_comm z]; exact hjump.le
    exact Nat.le_of_mul_le_mul_right hpow_z (Nat.pow_pos (by decide))
  have hsc_lt_half : 2 * syracIterScaledNat l₁.sum l₁ ≤ 2 ^ l₁.sum * z := by
    have hlt1 : syracIterScaledNat l₁.sum l₁ < 3 ^ k_c * 2 ^ l₁.sum := by
      simpa [hcg.1] using hlt_sc
    calc 2 * syracIterScaledNat l₁.sum l₁
        ≤ 2 * (3 ^ k_c * 2 ^ l₁.sum) := Nat.mul_le_mul_left 2 hlt1.le
      _ = (2 * 3 ^ k_c) * 2 ^ l₁.sum := by ring
      _ ≤ z * 2 ^ l₁.sum := Nat.mul_le_mul_right _ h3kc_le_z
      _ = 2 ^ l₁.sum * z := by ring
  have hsc_lt : syracIterScaledNat l₁.sum l₁ < 2 ^ l₁.sum * z := by
    have hlt1 : syracIterScaledNat l₁.sum l₁ < 3 ^ k_c * 2 ^ l₁.sum := by
      simpa [hcg.1] using hlt_sc
    have h1z : 3 ^ k_c ≤ z := by omega
    rw [mul_comm (2 ^ l₁.sum) z]
    exact lt_of_lt_of_le hlt1 (Nat.mul_le_mul_right _ h1z)
  have hbij := backward_syracuse_bijection hk_pos hz_pos hz_odd l₁ hcg.1 hcg.2.1
  have hex : ∃ m : ℕ, 1 ≤ m ∧ m % 2 = 1 ∧ (syracuseValTuple k_c m).reverse = l₁ ∧
      iterSyracuse k_c m = z := hbij.1.mpr ⟨hmod, hsc_lt⟩
  rcases hex with ⟨m, hm_pos, hm_odd, hm_tup, hm_iter⟩
  have hm_eq : m = z_mid := hbij.2 m hm_pos hm_odd hm_tup hm_iter
  rw [hm_eq] at hm_pos hm_odd hm_tup hm_iter
  have hfwd := forward_syracuse_scaled_eq k_c z_mid
  have hsum_eq : sumSyracuseVal k_c z_mid = l₁.sum := by
    rw [← syracuseValTuple_sum, ← List.sum_reverse, hm_tup]
  rw [hm_iter, hm_tup, hsum_eq] at hfwd
  have h2zmid : 2 ^ l₁.sum * z ≤ 2 * 3 ^ k_c * z_mid := by
    have hsub_le : syracIterScaledNat l₁.sum l₁ ≤ 3 ^ k_c * z_mid := by
      have : 2 * syracIterScaledNat l₁.sum l₁ ≤ 3 ^ k_c * z_mid + syracIterScaledNat l₁.sum l₁ := by
        simpa [hfwd] using hsc_lt_half
      rw [two_mul] at this
      exact Nat.le_of_add_le_add_right this
    have h1 : 2 ^ l₁.sum * z ≤ 2 * (3 ^ k_c * z_mid) := by
      calc 2 ^ l₁.sum * z = 3 ^ k_c * z_mid + syracIterScaledNat l₁.sum l₁ := hfwd
        _ ≤ 3 ^ k_c * z_mid + 3 ^ k_c * z_mid := Nat.add_le_add_left hsub_le _
        _ = 2 * (3 ^ k_c * z_mid) := by ring
    simpa [mul_assoc] using h1
  have hzmid_big : 2 ^ (2 * tD0 L + 14) * B ≤ z_mid := by
    have hpos3 : 0 < 2 * 3 ^ k_c := by positivity
    have h16 : 2 * 2 ^ (2 * tD0 L + 14) ≤ 3 * 2 ^ (2 * tD0 L + 18) := by
      calc 2 * 2 ^ (2 * tD0 L + 14) ≤ 48 * 2 ^ (2 * tD0 L + 14) :=
            Nat.mul_le_mul_right _ (by decide)
        _ = 3 * (2 ^ (2 * tD0 L + 14) * 2 ^ 4) := by ring
        _ = 3 * 2 ^ (2 * tD0 L + 18) := by rw [← pow_add]
    have hstep : 2 * 3 ^ k_c * (2 ^ (2 * tD0 L + 14) * B) ≤ 2 * 3 ^ k_c * z_mid := by
      calc 2 * 3 ^ k_c * (2 ^ (2 * tD0 L + 14) * B)
          = 3 ^ k_c * (2 * 2 ^ (2 * tD0 L + 14) * B) := by ring
        _ ≤ 3 ^ k_c * (3 * 2 ^ (2 * tD0 L + 18) * B) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h16)
        _ = 3 ^ k_c * (2 ^ (2 * tD0 L + 18) * (3 * B)) := by ring
        _ ≤ 3 ^ k_c * (2 ^ (2 * tD0 L + 18) * (2 ^ tD_jump L * z)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hjump.le)
        _ = (3 ^ k_c * 2 ^ (tD_jump L + 2 * tD0 L + 18)) * z := by
            rw [pow_add, pow_add]; ring
        _ ≤ 2 ^ l₁.sum * z := Nat.mul_le_mul_right z hgap
        _ ≤ 2 * 3 ^ k_c * z_mid := h2zmid
    exact Nat.le_of_mul_le_mul_left hstep hpos3
  exact ⟨hm_pos, hm_odd, hm_tup, hm_iter, hfwd.symm, hzmid_big, h2zmid⟩

end
end CollatzSynthesis

/- APAF Bioinformatics | FirstPassageNoneTail.lean | Approved | 2026-12-07 -/
