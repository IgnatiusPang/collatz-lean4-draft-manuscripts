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
import CollatzSynthesis.FirstPassageNoneTail
import CollatzSynthesis.FirstPassageInteriorSteps

/-!
# `CollatzSynthesis.FirstPassageTrajGoodBackward`
-/

namespace CollatzSynthesis

open scoped BigOperators
open Filter CollatzLean CollatzAnalytic
noncomputable section

theorem interiorSteps_card_approx {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2))
    {z : ℕ} {l₁ : List ℕ} (hcv : CoarseValid ⌊x⌋₊ z l₁) :
    |((InteriorSteps ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊ (zMidOf (Nat.log 2 ⌊x⌋₊) z l₁) (Nat.log 2 ⌊x⌋₊)).card : ℝ) -
        Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) / Real.log (4 / 3)| ≤
      6 * (tDelta_S (Nat.log 2 ⌊x⌋₊) : ℝ) + 5 := by
  set B : ℕ := ⌊x⌋₊
  set L : ℕ := Nat.log 2 B
  set k_c : ℕ := tk_coarse L
  set M : ℕ := tM_max L
  set a : ℕ := ⌈Y⌉₊
  set b : ℕ := ⌈Y ^ α_stab⌉₊
  set z_mid : ℕ := zMidOf L z l₁
  have hf := two_pow_32_shell_facts hx hY_lo hY_hi
  dsimp only at hf
  have hL : 2 ^ 32 ≤ L := hf.1
  have hB : 2 ^ 32 ≤ B := hf.2.1
  have hY2 : 2 ≤ Y := hf.2.2.1
  have hgap : a + 4 ≤ b := hf.2.2.2.1
  have ha_pos : (0 : ℝ) < (a : ℝ) := by
    have : (2 : ℝ) ≤ (a : ℝ) := le_trans hY2 (Nat.le_ceil Y); linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by
    have hgap_r : (a : ℝ) + 4 ≤ (b : ℝ) := by exact_mod_cast hgap
    linarith
  have hzp := coarseValid_zMid_props hL hcv
  dsimp only at hzp
  have hz_pos : (0 : ℝ) < (z_mid : ℝ) := Nat.cast_pos.mpr hzp.1
  have h43_gt1 : (1 : ℝ) < (4 / 3 : ℝ) := by norm_num
  have hc43 : 0 < Real.log (4 / 3) := Real.log_pos h43_gt1
  have hlog2_le_343 : Real.log 2 ≤ 3 * Real.log (4 / 3) := by
    have h1 : (2 : ℝ) ≤ (4 / 3 : ℝ) ^ 3 := by norm_num
    have hlog := Real.log_le_log (by norm_num) h1
    rwa [Real.log_pow] at hlog
  have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 (by omega)
  have hB_lt : B < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) B
  have hcg := hcv.2.2.2.2.1
  have hΔ1 := tDelta_1_le_div_800 hL
  have hk_le : 200 * k_c ≤ L := by dsimp [k_c, tk_coarse]; exact Nat.mul_div_le L 200
  have hzmid_hi_sq : z_mid ^ 2 ≤ 2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2 := by
    have h3z : (3 ^ k_c * z_mid) ^ 2 ≤ (2 ^ (2 * k_c + tDelta_1 L) * B) ^ 2 := by
      have h1 : 3 ^ k_c * z_mid ≤ 2 ^ l₁.sum * z := by
        dsimp only [z_mid, k_c]
        exact le_trans (Nat.le_add_right _ _) hzp.2.2.2.2.1.le
      have h2 : 2 ^ l₁.sum * z ≤ 2 ^ (2 * k_c + tDelta_1 L) * B :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hcg.2.2.2.2.2) hcv.2.1
      exact Nat.pow_le_pow_left (le_trans h1 h2) 2
    have h2sq := nat_two_sq_pow_le k_c
    have hpow_z : (3 ^ k_c) ^ 2 * z_mid ^ 2 ≤ (3 ^ k_c) ^ 2 * (2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2) := by
      calc (3 ^ k_c) ^ 2 * z_mid ^ 2 = (3 ^ k_c * z_mid) ^ 2 := (mul_pow _ _ 2).symm
        _ ≤ (2 ^ (2 * k_c + tDelta_1 L) * B) ^ 2 := h3z
        _ = (2 ^ (2 * k_c)) ^ 2 * 2 ^ (2 * tDelta_1 L) * B ^ 2 := by
            rw [mul_pow, pow_add, mul_pow, ← pow_mul 2 (tDelta_1 L) 2, mul_comm (tDelta_1 L) 2]
        _ ≤ ((3 ^ k_c) ^ 2 * 2 ^ k_c) * 2 ^ (2 * tDelta_1 L) * B ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2sq)
        _ ≤ ((3 ^ k_c) ^ 2 * 2 ^ (k_c + 1)) * 2 ^ (2 * tDelta_1 L) * B ^ 2 := by
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))
        _ = (3 ^ k_c) ^ 2 * (2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2) := by
            rw [pow_add]; ring
    exact Nat.le_of_mul_le_mul_left hpow_z (pow_pos (pow_pos (by decide) _) 2)
  have h4_le_X0 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hx_pos : 0 < x := by linarith
  have hx_ge_2L : (2 : ℝ) ^ (L : ℝ) ≤ x := by
    rw [Real.rpow_natCast]
    exact le_trans (by exact_mod_cast h2L) (Nat.floor_le hx_pos.le)
  have ha_sq_ge : 2 ^ (L / 50) * B ^ 2 ≤ a ^ 2 := by
    have ha_r : (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) ≤ (a : ℝ) := by
      have h1 : (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) = ((2 : ℝ) ^ (L : ℝ)) ^ α_stab := by
        dsimp [α_stab]; rw [Real.rpow_mul (by norm_num)]
      calc (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) = ((2 : ℝ) ^ (L : ℝ)) ^ α_stab := h1
        _ ≤ x ^ α_stab := Real.rpow_le_rpow (by positivity) hx_ge_2L (by norm_num [α_stab])
        _ ≤ Y := hY_lo
        _ ≤ (a : ℝ) := Nat.le_ceil Y
    have ha_sq_r : (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * (B : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := by
      have hB_r : (B : ℝ) ≤ (2 : ℝ) ^ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast hB_lt.le
      have hL50 : ((L / 50 : ℕ) : ℝ) + 2 * ((L + 1 : ℕ) : ℝ) ≤ 2 * ((L : ℝ) * (51 / 50)) := by
        have h1 : ((L / 50 : ℕ) : ℝ) ≤ (L : ℝ) / 50 := by
          have : 50 * (L / 50) ≤ L := Nat.mul_div_le L 50
          have : (50 : ℝ) * ((L / 50 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
          linarith
        have hL_ge_r : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        push_cast; linarith
      calc (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * (B : ℝ) ^ 2
          ≤ (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * ((2 : ℝ) ^ ((L + 1 : ℕ) : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hB_r 2) (by positivity)
        _ = (2 : ℝ) ^ (((L / 50 : ℕ) : ℝ) + 2 * ((L + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; push_cast; ring
        _ ≤ (2 : ℝ) ^ (2 * ((L : ℝ) * (51 / 50))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hL50
        _ = ((2 : ℝ) ^ ((L : ℝ) * (51 / 50))) ^ 2 := by
            rw [mul_comm 2, Real.rpow_mul (by norm_num), show (2 : ℝ) = (2 : ℕ) by rfl, Real.rpow_natCast]
        _ ≤ (a : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) ha_r 2
    rw [← Real.rpow_natCast] at ha_sq_r
    exact_mod_cast ha_sq_r
  have hzmid_le_a : z_mid ≤ a := by
    have hexp_le : k_c + 1 + 2 * tDelta_1 L ≤ L / 50 := by
      have hL50 : L ≤ 50 * (L / 50) + 49 := by
        have := Nat.lt_div_mul_add (by decide : 0 < 50) (a := L); omega
      omega
    have hsq_le : z_mid ^ 2 ≤ a ^ 2 := by
      calc z_mid ^ 2 ≤ 2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2 := hzmid_hi_sq
        _ ≤ 2 ^ (L / 50) * B ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp_le)
        _ ≤ a ^ 2 := ha_sq_ge
    exact (Nat.mul_self_le_mul_self_iff).mp (by simpa [sq] using hsq_le)
  let lo_r : ℝ :=
    (Real.log ((a : ℝ) / (z_mid : ℝ)) + ((tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2) / Real.log (4 / 3)
  let hi_r : ℝ :=
    (Real.log ((b : ℝ) / (z_mid : ℝ)) - ((tDelta_S L : ℕ) : ℝ) * Real.log 2) / Real.log (4 / 3)
  have hpred_iff : ∀ m' : ℕ,
      (3 ^ m' * 2 ^ (tDelta_S L + 1) * a ≤ 2 ^ (2 * m') * z_mid ∧
        2 ^ (2 * m' + tDelta_S L) * z_mid < 3 ^ m' * b) ↔
      (lo_r ≤ (m' : ℝ) ∧ (m' : ℝ) < hi_r) := by
    intro m'
    have hpow43 : ((4 / 3 : ℝ) ^ m') = (2 : ℝ) ^ (2 * m') / (3 : ℝ) ^ m' := by
      calc ((4 / 3 : ℝ) ^ m') = (4 : ℝ) ^ m' / (3 : ℝ) ^ m' := div_pow 4 3 m'
        _ = ((2 : ℝ) ^ 2) ^ m' / (3 : ℝ) ^ m' := by norm_num
        _ = (2 : ℝ) ^ (2 * m') / (3 : ℝ) ^ m' := by rw [← pow_mul]
    have hlog43_eq : (m' : ℝ) * Real.log (4 / 3) = Real.log ((2 : ℝ) ^ (2 * m') / (3 : ℝ) ^ m') := by
      rw [← hpow43, Real.log_pow]
    have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m' := by positivity
    have hlo_iff :
        3 ^ m' * 2 ^ (tDelta_S L + 1) * a ≤ 2 ^ (2 * m') * z_mid ↔ lo_r ≤ (m' : ℝ) := by
      dsimp [lo_r]
      rw [div_le_iff₀ hc43, hlog43_eq]
      have h1 : Real.log ((a : ℝ) / (z_mid : ℝ)) + ((tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2 =
          Real.log ((2 : ℝ) ^ (tDelta_S L + 1) * (a : ℝ) / (z_mid : ℝ)) := by
        conv_rhs => rw [Real.log_div (by positivity) hz_pos.ne', Real.log_mul (by positivity) ha_pos.ne',
          Real.log_pow]
        rw [Real.log_div ha_pos.ne' hz_pos.ne']; ring
      rw [h1, Real.log_le_log_iff (by positivity) (by positivity)]
      rw [div_le_div_iff₀ hz_pos h3m_pos]
      constructor
      · intro hnat
        have hr : ((3 ^ m' * 2 ^ (tDelta_S L + 1) * a : ℕ) : ℝ) ≤ ((2 ^ (2 * m') * z_mid : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hr; linarith
      · intro hreal
        have hr : ((3 ^ m' * 2 ^ (tDelta_S L + 1) * a : ℕ) : ℝ) ≤ ((2 ^ (2 * m') * z_mid : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hr
    have hhi_iff :
        2 ^ (2 * m' + tDelta_S L) * z_mid < 3 ^ m' * b ↔ (m' : ℝ) < hi_r := by
      dsimp [hi_r]
      rw [lt_div_iff₀ hc43, hlog43_eq, lt_sub_iff_add_lt]
      have h1 : Real.log ((2 : ℝ) ^ (2 * m') / (3 : ℝ) ^ m') + ((tDelta_S L : ℕ) : ℝ) * Real.log 2 =
          Real.log ((2 : ℝ) ^ (2 * m' + tDelta_S L) / (3 : ℝ) ^ m') := by
        rw [Real.log_div (by positivity) h3m_pos.ne', Real.log_div (by positivity) h3m_pos.ne',
          Real.log_pow, Real.log_pow, Real.log_pow]; push_cast; ring
      rw [h1, Real.log_lt_log_iff (by positivity) (div_pos hb_pos hz_pos)]
      rw [div_lt_div_iff₀ h3m_pos hz_pos]
      constructor
      · intro hnat
        have hr : ((2 ^ (2 * m' + tDelta_S L) * z_mid : ℕ) : ℝ) < ((3 ^ m' * b : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hr; linarith
      · intro hreal
        have hr : ((2 ^ (2 * m' + tDelta_S L) * z_mid : ℕ) : ℝ) < ((3 ^ m' * b : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hr
    exact and_congr hlo_iff hhi_iff
  have hhi_sub_lo :
      hi_r - lo_r = Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) -
        (((2 * tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2) / Real.log (4 / 3) := by
    have hba : Real.log ((b : ℝ) / (z_mid : ℝ)) - Real.log ((a : ℝ) / (z_mid : ℝ)) =
        Real.log ((b : ℝ) / (a : ℝ)) := by
      rw [Real.log_div hb_pos.ne' hz_pos.ne', Real.log_div ha_pos.ne' hz_pos.ne',
        Real.log_div hb_pos.ne' ha_pos.ne']; ring
    dsimp [hi_r, lo_r]
    rw [← sub_div]
    have hnum : (Real.log ((b : ℝ) / (z_mid : ℝ)) - ((tDelta_S L : ℕ) : ℝ) * Real.log 2) -
        (Real.log ((a : ℝ) / (z_mid : ℝ)) + ((tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2) =
        Real.log ((b : ℝ) / (a : ℝ)) - ((2 * tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2 := by
      push_cast; linarith [hba]
    rw [hnum, sub_div]
  have hlo_ge0 : 0 ≤ lo_r := by
    have hza : (1 : ℝ) ≤ (a : ℝ) / (z_mid : ℝ) :=
      (one_le_div hz_pos).mpr (by exact_mod_cast hzmid_le_a)
    have hlog_nn : 0 ≤ Real.log ((a : ℝ) / (z_mid : ℝ)) := Real.log_nonneg hza
    have hlog2_nn : 0 ≤ ((tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2 := by positivity
    dsimp [lo_r]
    exact div_nonneg (add_nonneg hlog_nn hlog2_nn) hc43.le
  have hlo_lt_hi : lo_r ≤ hi_r := by
    have h200 := two_hundred_mul_tDelta_S_le hL
    have hYa_div_Y : (Y ^ α_stab) / Y = Y ^ (α_stab - 1) := by
      have hY_pos : 0 < Y := by linarith
      rw [← Real.rpow_sub_one hY_pos.ne']
    have hba_ge : (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) / 2 ≤ (b : ℝ) / (a : ℝ) := by
      have hY_rpow : (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) ≤ Y ^ (α_stab - 1) := by
        have h1 : ((L / 50 : ℕ) : ℝ) ≤ (L : ℝ) * (1 / 50) := by
          have : 50 * (L / 50) ≤ L := Nat.mul_div_le L 50
          have : (50 : ℝ) * ((L / 50 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
          linarith
        calc (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) * (1 / 50 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
          _ = ((2 : ℝ) ^ (L : ℝ)) ^ (α_stab - 1) := by
              rw [show α_stab - 1 = (1 / 50 : ℝ) by norm_num [α_stab], Real.rpow_mul (by norm_num)]
          _ ≤ x ^ (α_stab - 1) := Real.rpow_le_rpow (by positivity) hx_ge_2L (by norm_num [α_stab])
          _ ≤ Y ^ (α_stab - 1) := by
              have hx_le_Y : x ≤ Y := by
                calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
                  _ ≤ x ^ α_stab := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab])
                  _ ≤ Y := hY_lo
              exact Real.rpow_le_rpow hx_pos.le hx_le_Y (by norm_num [α_stab])
      have hY_pos : 0 < Y := by linarith
      have ha_lt_2Y : (a : ℝ) ≤ 2 * Y := by
        have := Nat.ceil_lt_add_one hY_pos.le
        linarith
      calc (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) / 2 ≤ Y ^ (α_stab - 1) / 2 :=
            div_le_div_of_nonneg_right hY_rpow (by norm_num)
        _ = Y ^ α_stab / (2 * Y) := by rw [← hYa_div_Y]; ring
        _ ≤ (b : ℝ) / (a : ℝ) :=
            div_le_div₀ (by positivity) (Nat.le_ceil _) ha_pos ha_lt_2Y
    have hlog_ba : ((2 * tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
      have hpow_le : (2 : ℝ) ^ ((2 * tDelta_S L + 1 : ℕ) : ℝ) ≤ (b : ℝ) / (a : ℝ) := by
        have hexp : (2 * tDelta_S L + 1 : ℕ) + 1 ≤ L / 50 := by omega
        have hexp_r : ((2 * tDelta_S L + 1 : ℕ) : ℝ) + 1 ≤ ((L / 50 : ℕ) : ℝ) := by exact_mod_cast hexp
        calc (2 : ℝ) ^ ((2 * tDelta_S L + 1 : ℕ) : ℝ)
            = (2 : ℝ) ^ (((2 * tDelta_S L + 1 : ℕ) : ℝ) + 1) / 2 := by
              rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
          _ ≤ (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) / 2 :=
              div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_r) (by norm_num)
          _ ≤ (b : ℝ) / (a : ℝ) := hba_ge
      have hlog := Real.log_le_log (by positivity) hpow_le
      rwa [Real.log_rpow (by norm_num)] at hlog
    rw [← sub_nonneg, hhi_sub_lo, ← sub_div]
    exact div_nonneg (sub_nonneg.mpr hlog_ba) hc43.le
  let n_lo : ℕ := Nat.ceil lo_r
  let n_hi : ℕ := Nat.ceil hi_r
  have hn_lo_le_hi : n_lo ≤ n_hi := Nat.ceil_mono hlo_lt_hi
  have hIco_eq : InteriorSteps a b z_mid L = Finset.Ico n_lo n_hi := by
    ext m'
    rw [InteriorSteps, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, hpred_iff m']
    constructor
    · rintro ⟨_, hlo, hhi⟩
      refine ⟨Nat.ceil_le.mpr hlo, ?_⟩
      by_contra hge
      have h1 : hi_r ≤ (m' : ℝ) := le_trans (Nat.le_ceil hi_r) (by exact_mod_cast (not_lt.mp hge))
      linarith
    · rintro ⟨hm_lo, hm_hi⟩
      have hlo : lo_r ≤ (m' : ℝ) := Nat.ceil_le.mp hm_lo
      have hhi : (m' : ℝ) < hi_r := by
        by_contra hge
        have hceil : n_hi ≤ m' := Nat.ceil_le.mpr (not_lt.mp hge)
        omega
      have hnat := (hpred_iff m').mpr ⟨hlo, hhi⟩
      have hrange := interiorSteps_range_auto hx hY_lo hY_hi hcv hnat.1 hnat.2
      exact ⟨⟨hrange.1, hrange.2⟩, hlo, hhi⟩
  rw [hIco_eq, Nat.card_Ico]
  have hcard_r : ((n_hi - n_lo : ℕ) : ℝ) = (n_hi : ℝ) - (n_lo : ℝ) := by
    rw [Nat.cast_sub hn_lo_le_hi]
  rw [hcard_r]
  have hlo_diff : lo_r ≤ (n_lo : ℝ) ∧ (n_lo : ℝ) < lo_r + 1 :=
    ⟨Nat.le_ceil lo_r, Nat.ceil_lt_add_one hlo_ge0⟩
  have hhi_diff : hi_r ≤ (n_hi : ℝ) ∧ (n_hi : ℝ) < hi_r + 1 :=
    ⟨Nat.le_ceil hi_r, Nat.ceil_lt_add_one (le_trans hlo_ge0 hlo_lt_hi)⟩
  have hdiff1 : |((n_hi : ℝ) - (n_lo : ℝ)) - (hi_r - lo_r)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have hdiff2 : |(hi_r - lo_r) - Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3)| ≤
      6 * (tDelta_S L : ℝ) + 3 := by
    rw [hhi_sub_lo, sub_sub_cancel_left, abs_neg]
    have hnn : 0 ≤ (((2 * tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2) / Real.log (4 / 3) := by positivity
    rw [abs_of_nonneg hnn, div_le_iff₀ hc43]
    calc ((2 * tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2
        ≤ ((2 * tDelta_S L + 1 : ℕ) : ℝ) * (3 * Real.log (4 / 3)) :=
          mul_le_mul_of_nonneg_left hlog2_le_343 (Nat.cast_nonneg _)
      _ = (6 * (tDelta_S L : ℝ) + 3) * Real.log (4 / 3) := by push_cast; ring
  have htri := abs_add_le (((n_hi : ℝ) - (n_lo : ℝ)) - (hi_r - lo_r))
    ((hi_r - lo_r) - Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3))
  have hsum_eq : (((n_hi : ℝ) - (n_lo : ℝ)) - (hi_r - lo_r)) +
      ((hi_r - lo_r) - Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3)) =
      ((n_hi : ℝ) - (n_lo : ℝ)) - Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) := by ring
  rw [hsum_eq] at htri
  linarith

theorem boundary_strips_weight_le {a b W : ℕ} (ha : 1 ≤ a) (_hab : a + 4 ≤ b) :
    ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ (n < 2 ^ W * a ∨ b ≤ 2 ^ W * n)), (n : ℝ)⁻¹ ≤
      2 * (W : ℝ) + 5 := by
  let S1 := Finset.Ico a (min b (2 ^ W * a))
  let S2 := Finset.Ico (max a (b / 2 ^ W)) b
  have hsub : (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ (n < 2 ^ W * a ∨ b ≤ 2 ^ W * n)) ⊆ S1 ∪ S2 := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_ico, _, hlt | hge⟩
    · rw [Finset.mem_Ico] at hn_ico
      exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hn_ico.1, lt_min hn_ico.2 hlt⟩)
    · rw [Finset.mem_Ico] at hn_ico
      have hdiv : b / 2 ^ W ≤ n :=
        (Nat.div_le_iff_le_mul_add_pred (Nat.pow_pos (by decide : 0 < 2))).mpr (by omega)
      exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨max_le hn_ico.1 hdiv, hn_ico.2⟩)
  have hS1 : ∑ n ∈ S1, (n : ℝ)⁻¹ ≤ (W : ℝ) + 2 := by
    by_cases h1 : a ≤ min b (2 ^ W * a)
    · have hsum := sum_Ico_inv_le_log_add ha h1
      have hmin_pos : (0 : ℝ) < ((min b (2 ^ W * a) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog : Real.log (((min b (2 ^ W * a) : ℕ) : ℝ) / (a : ℝ)) ≤ (W : ℝ) := by
        have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
        have hmin_le : ((min b (2 ^ W * a) : ℕ) : ℝ) ≤ (2 : ℝ) ^ W * (a : ℝ) := by
          calc ((min b (2 ^ W * a) : ℕ) : ℝ) ≤ ((2 ^ W * a : ℕ) : ℝ) := by exact_mod_cast min_le_right b (2 ^ W * a)
            _ = (2 : ℝ) ^ W * (a : ℝ) := by push_cast; rfl
        have hdiv_le : ((min b (2 ^ W * a) : ℕ) : ℝ) / (a : ℝ) ≤ (2 : ℝ) ^ W := by
          rw [div_le_iff₀ ha_pos]; exact hmin_le
        have hl2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        calc Real.log (((min b (2 ^ W * a) : ℕ) : ℝ) / (a : ℝ)) ≤ Real.log ((2 : ℝ) ^ W) :=
              Real.log_le_log (div_pos hmin_pos ha_pos) hdiv_le
          _ = (W : ℝ) * Real.log 2 := Real.log_pow 2 W
          _ ≤ (W : ℝ) * 1 := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg _)
          _ = (W : ℝ) := mul_one _
      have ha1 : (a : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast ha)
      linarith
    · have hS1_empty : S1 = ∅ := Finset.Ico_eq_empty_of_le (le_of_not_ge h1)
      rw [hS1_empty, Finset.sum_empty]
      linarith [show (0 : ℝ) ≤ (W : ℝ) by positivity]
  have hS2 : ∑ n ∈ S2, (n : ℝ)⁻¹ ≤ (W : ℝ) + 3 := by
    let c₀ := max a (b / 2 ^ W)
    by_cases h2 : c₀ ≤ b
    · have hc₀_ge1 : 1 ≤ c₀ := le_trans ha (le_max_left _ _)
      have hsum := sum_Ico_inv_le_log_add hc₀_ge1 h2
      have hdiv_le : (b : ℝ) / (c₀ : ℝ) ≤ (2 : ℝ) ^ (W + 1) := by
        have hc₀_pos : (0 : ℝ) < (c₀ : ℝ) := Nat.cast_pos.mpr hc₀_ge1
        have hdiv_lt : (b : ℝ) < (2 : ℝ) ^ W * ((c₀ : ℝ) + 1) := by
          have h1 : b < 2 ^ W * (b / 2 ^ W + 1) :=
            Nat.lt_mul_div_succ b (Nat.pow_pos (by decide))
          have h2' : b / 2 ^ W ≤ c₀ := le_max_right _ _
          have hnat : b < 2 ^ W * (c₀ + 1) := lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ (by omega))
          exact_mod_cast hnat
        have h2c : (c₀ : ℝ) + 1 ≤ 2 * (c₀ : ℝ) := by
          have hc_r : (1 : ℝ) ≤ (c₀ : ℝ) := by exact_mod_cast hc₀_ge1
          linarith
        rw [div_le_iff₀ hc₀_pos]
        calc (b : ℝ) ≤ (2 : ℝ) ^ W * ((c₀ : ℝ) + 1) := hdiv_lt.le
          _ ≤ (2 : ℝ) ^ W * (2 * (c₀ : ℝ)) := mul_le_mul_of_nonneg_left h2c (by positivity)
          _ = (2 : ℝ) ^ (W + 1) * (c₀ : ℝ) := by rw [pow_succ']; ring
      have hl2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hlog : Real.log ((b : ℝ) / (c₀ : ℝ)) ≤ (W : ℝ) + 1 := by
        have hc₀_pos : (0 : ℝ) < (c₀ : ℝ) := Nat.cast_pos.mpr hc₀_ge1
        have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
        calc Real.log ((b : ℝ) / (c₀ : ℝ)) ≤ Real.log ((2 : ℝ) ^ (W + 1)) :=
              Real.log_le_log (div_pos hb_pos hc₀_pos) hdiv_le
          _ = ((W + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (W + 1)
          _ ≤ ((W + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg _)
          _ = (W : ℝ) + 1 := by push_cast; ring
      have hc1 : (c₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hc₀_ge1)
      linarith
    · have hS2_empty : S2 = ∅ := Finset.Ico_eq_empty_of_le (le_of_not_ge h2)
      rw [hS2_empty, Finset.sum_empty]
      linarith [show (0 : ℝ) ≤ (W : ℝ) by positivity]
  calc ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ (n < 2 ^ W * a ∨ b ≤ 2 ^ W * n)), (n : ℝ)⁻¹
      ≤ ∑ n ∈ S1 ∪ S2, (n : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ ∑ n ∈ S1, (n : ℝ)⁻¹ + ∑ n ∈ S2, (n : ℝ)⁻¹ := by
        have := Finset.sum_union_inter (f := fun n : ℕ => (n : ℝ)⁻¹) (s₁ := S1) (s₂ := S2)
        have hinter : 0 ≤ ∑ n ∈ S1 ∩ S2, (n : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
        linarith
    _ ≤ ((W : ℝ) + 2) + ((W : ℝ) + 3) := add_le_add hS1 hS2
    _ = 2 * (W : ℝ) + 5 := by ring

theorem iterSyracuse_odd_local (k x : ℕ) (hx : x % 2 = 1) : iterSyracuse k x % 2 = 1 := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (syracuseStep x) (syracuseStep_odd x)

theorem passOpt_eq_some_find {B n z : ℕ} (h : passOpt B n = some z) :
    ∃ hex : ∃ t, iterSyracuse t n ≤ B,
      iterSyracuse (Nat.find hex) n = z ∧ z ≤ B ∧
      ∀ s < Nat.find hex, B < iterSyracuse s n := by
  classical
  have hex : ∃ t, iterSyracuse t n ≤ B := by
    by_contra hnot
    have hnone := (passOpt_eq_none_iff B n).mpr hnot
    rw [hnone] at h; cases h
  refine ⟨hex, ?_, passOpt_some_le h, fun s hs => ?_⟩
  · unfold passOpt at h
    simp only [hex, ↓reduceDIte, Option.some.injEq] at h
    exact h
  · exact not_le.mp (Nat.find_min hex hs)

private theorem oddShell_mem_of_lt {Y α : ℝ} {n : ℕ}
    (ha : ⌈Y⌉₊ ≤ n) (hb : n < ⌈Y ^ α⌉₊) (hodd : n % 2 = 1) :
    n ∈ oddShell Y α := by
  unfold oddShell
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha, hb⟩, hodd⟩

private theorem fineTupleGood_inv_approx_nBack {B z m' : ℕ} {l₁ l₂ : List ℕ}
    (hL : 2 ^ 32 ≤ Nat.log 2 B) (hcv : CoarseValid B z l₁)
    (hm_lo : 1 ≤ m') (hm_hi : m' ≤ tM_max (Nat.log 2 B))
    (hfg : FineTupleGood (Nat.log 2 B) m' l₂)
    (hmod : letI := neZero_three_pow m'; ((zMidOf (Nat.log 2 B) z l₁ : ℕ) : ZMod (3 ^ m')) =
      syracIterOffset (halfMod3Pow m') l₂) :
    let z_mid := zMidOf (Nat.log 2 B) z l₁
    let n := nBackOf z_mid m' l₂
    1 ≤ n ∧ n % 2 = 1 ∧ (syracuseValTuple m' n).reverse = l₂ ∧ iterSyracuse m' n = z_mid ∧
      3 ^ m' * n + syracIterScaledNat l₂.sum l₂ = 2 ^ l₂.sum * z_mid ∧
      passOpt B n = some z ∧
      (∀ s < m' + tk_coarse (Nat.log 2 B), B < iterSyracuse s n) ∧
      2 ^ l₂.sum * z_mid ≤ 2 * 3 ^ m' * n ∧
      3 ^ m' * n ≤ 2 ^ l₂.sum * z_mid ∧
      0 ≤ (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (z_mid : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ∧
      (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (z_mid : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ≤
        (1 / 2 : ℝ) ^ (90 * tt_log (Nat.log 2 B)) * (n : ℝ)⁻¹ := by
  set L : ℕ := Nat.log 2 B
  set k_c : ℕ := tk_coarse L
  set z_mid : ℕ := zMidOf L z l₁
  set n : ℕ := nBackOf z_mid m' l₂
  have hzp := coarseValid_zMid_props hL hcv
  dsimp only at hzp
  have hz_pos : 1 ≤ z_mid := hzp.1
  have hz_odd : z_mid % 2 = 1 := hzp.2.1
  have hB_pos : 1 ≤ B := by
    have : B ≠ 0 := by intro h0; subst h0; exact absurd hL (by decide)
    omega
  have hM_le_L : tM_max L ≤ L := by dsimp [tM_max]; have := Nat.mul_div_le L 33; omega
  have hL_pow : L + 2 < 2 ^ tt_log L := by
    dsimp [tt_log]
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (L + 2)
    have h4 : 2 ^ (Nat.log 2 (L + 2) + 1) ≤ 2 ^ (Nat.log 2 (L + 2) + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hm_pow : m' * 2 ^ tD0 L ≤ 2 ^ (tD0 L + tt_log L) := by
    calc m' * 2 ^ tD0 L ≤ L * 2 ^ tD0 L := Nat.mul_le_mul_right _ (le_trans hm_hi hM_le_L)
      _ ≤ 2 ^ tt_log L * 2 ^ tD0 L := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (tD0 L + tt_log L) := by rw [add_comm, pow_add]
  have htt_ge : 34 ≤ tt_log L := tt_log_ge_34 hL
  have hsc_lt : syracIterScaledNat l₂.sum l₂ < 2 ^ l₂.sum * z_mid := by
    have hsc1 := syracIterScaledNat_le_of_prefixGood hfg.2.2.2.1
    rw [hfg.1] at hsc1
    have h1 : m' * 2 ^ tD0 L < z_mid := by
      have hexp : tD0 L + tt_log L < 2 * tD0 L + 14 := by dsimp [tD0]; omega
      calc m' * 2 ^ tD0 L ≤ 2 ^ (tD0 L + tt_log L) := hm_pow
        _ < 2 ^ (2 * tD0 L + 14) := Nat.pow_lt_pow_right (by decide) hexp
        _ ≤ 2 ^ (2 * tD0 L + 14) * B := Nat.le_mul_of_pos_right _ hB_pos
        _ ≤ z_mid := hzp.2.2.2.2.2.1
    calc syracIterScaledNat l₂.sum l₂ ≤ m' * 2 ^ tD0 L * 2 ^ l₂.sum := hsc1
      _ < z_mid * 2 ^ l₂.sum := Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
      _ = 2 ^ l₂.sum * z_mid := by ring
  have hbij := backward_syracuse_bijection hm_lo hz_pos hz_odd l₂ hfg.1 hfg.2.1
  have hex : ∃ u : ℕ, 1 ≤ u ∧ u % 2 = 1 ∧ (syracuseValTuple m' u).reverse = l₂ ∧
      iterSyracuse m' u = z_mid := hbij.1.mpr ⟨hmod, hsc_lt⟩
  rcases hex with ⟨u, hu_pos, hu_odd, hu_tup, hu_iter⟩
  have hu_eq : u = n := hbij.2 u hu_pos hu_odd hu_tup hu_iter
  rw [hu_eq] at hu_pos hu_odd hu_tup hu_iter
  have hfwd := forward_syracuse_scaled_eq m' n
  have hsum : sumSyracuseVal m' n = l₂.sum := by
    rw [← syracuseValTuple_sum, ← List.sum_reverse, hu_tup]
  rw [hu_iter, hu_tup, hsum] at hfwd
  have hec := early_clearance_and_inv_approx hL hcv hm_lo hm_hi hfg hu_pos hu_odd hu_tup hu_iter
  have hmin : ∀ s < m' + k_c, B < iterSyracuse s n := by
    intro s hs
    by_cases hsm : s < m'
    · exact hec.1 s hsm
    · have hjm : s - m' < k_c := by omega
      have hadd_s : m' + (s - m') = s := by omega
      rw [← hadd_s, iterSyracuse_add, hu_iter]
      exact hcv.2.2.2.2.2.2 (s - m') hjm
  exact ⟨hu_pos, hu_odd, hu_tup, hu_iter, hfwd.symm, hec.2.1, hmin,
    hec.2.2.1, hec.2.2.2.1, hec.2.2.2.2.1, hec.2.2.2.2.2⟩

theorem interior_pair_forward {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2))
    {z m' : ℕ} {l₁ l₂ : List ℕ} (hcv : CoarseValid ⌊x⌋₊ z l₁)
    (hm_int : m' ∈ InteriorSteps ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊ (zMidOf (Nat.log 2 ⌊x⌋₊) z l₁) (Nat.log 2 ⌊x⌋₊))
    (hfg : FineTupleGood (Nat.log 2 ⌊x⌋₊) m' l₂)
    (hmod : letI := neZero_three_pow m'; ((zMidOf (Nat.log 2 ⌊x⌋₊) z l₁ : ℕ) : ZMod (3 ^ m')) =
      syracIterOffset (halfMod3Pow m') l₂) :
    let L := Nat.log 2 ⌊x⌋₊
    let n := nBackOf (zMidOf L z l₁) m' l₂
    n ∈ oddShell Y α_stab ∧ passOpt ⌊x⌋₊ n = some z ∧
      (∀ s < m' + tk_coarse L, ⌊x⌋₊ < iterSyracuse s n) ∧
      iterSyracuse m' n = zMidOf L z l₁ ∧
      (syracuseValTuple m' n).reverse = l₂ ∧
      0 ≤ (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ∧
      (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ≤
        (1 / 2 : ℝ) ^ (90 * tt_log L) * (n : ℝ)⁻¹ := by
  set B : ℕ := ⌊x⌋₊
  set L : ℕ := Nat.log 2 B
  set k_c : ℕ := tk_coarse L
  set a : ℕ := ⌈Y⌉₊
  set b : ℕ := ⌈Y ^ α_stab⌉₊
  set z_mid : ℕ := zMidOf L z l₁
  set n : ℕ := nBackOf z_mid m' l₂
  have hf := two_pow_32_shell_facts hx hY_lo hY_hi
  dsimp only at hf
  have hL : 2 ^ 32 ≤ L := hf.1
  rcases Finset.mem_filter.mp hm_int with ⟨hm_icc, hlo, hhi⟩
  rcases Finset.mem_Icc.mp hm_icc with ⟨hm_lo1, hm_hi1⟩
  have hres := fineTupleGood_inv_approx_nBack hL hcv (by omega) (le_trans hm_hi1 (Nat.sub_le _ _)) hfg hmod
  dsimp only at hres
  have hn_odd : n % 2 = 1 := hres.2.1
  have h2zm : 2 ^ l₂.sum * z_mid ≤ 2 * 3 ^ m' * n := hres.2.2.2.2.2.2.2.1
  have h3mn : 3 ^ m' * n ≤ 2 ^ l₂.sum * z_mid := hres.2.2.2.2.2.2.2.2.1
  have hsum_lo : 2 * m' ≤ l₂.sum + tDelta_S L := hfg.2.2.2.2.1
  have hsum_hi : l₂.sum ≤ 2 * m' + tDelta_S L := hfg.2.2.2.2.2
  have ha_le_n : a ≤ n := by
    have hpow_le : 3 ^ m' * 2 ^ (tDelta_S L + 1) * a ≤ 3 ^ m' * 2 ^ (tDelta_S L + 1) * n := by
      calc 3 ^ m' * 2 ^ (tDelta_S L + 1) * a
          ≤ 2 ^ (2 * m') * z_mid := hlo
        _ ≤ 2 ^ (l₂.sum + tDelta_S L) * z_mid :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hsum_lo)
        _ = 2 ^ tDelta_S L * (2 ^ l₂.sum * z_mid) := by rw [add_comm l₂.sum, pow_add]; ring
        _ ≤ 2 ^ tDelta_S L * (2 * 3 ^ m' * n) := Nat.mul_le_mul_left _ h2zm
        _ = 3 ^ m' * 2 ^ (tDelta_S L + 1) * n := by rw [pow_succ']; ring
    exact Nat.le_of_mul_le_mul_left hpow_le
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have hn_lt_b : n < b := by
    have hpow_lt : 3 ^ m' * n < 3 ^ m' * b := by
      calc 3 ^ m' * n ≤ 2 ^ l₂.sum * z_mid := h3mn
        _ ≤ 2 ^ (2 * m' + tDelta_S L) * z_mid :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hsum_hi)
        _ < 3 ^ m' * b := hhi
    exact Nat.lt_of_mul_lt_mul_left hpow_lt
  exact ⟨oddShell_mem_of_lt ha_le_n hn_lt_b hn_odd,
    hres.2.2.2.2.2.1, hres.2.2.2.2.2.2.1, hres.2.2.2.1, hres.2.2.1,
    hres.2.2.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.2.2⟩

end
end CollatzSynthesis

/- APAF Bioinformatics | FirstPassageTrajGoodBackward.lean | Approved | 2026-12-07 -/
