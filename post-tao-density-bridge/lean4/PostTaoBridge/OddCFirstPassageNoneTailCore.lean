/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
import PostTaoBridge.OddCFirstPassageShellBadTailCore

/-!
# Odd-`c` First-Passage `none`-Tail & Coarse-Valid Coupling (`1A-ii` Phase 2 / `#251`)

Ports `FirstPassageNoneTail.lean` into `PostTaoBridge` for arbitrary odd `c ≥ 1` (`3 ∤ c` for
`CoarseValidC` / `mulOddCEquiv`), defining `zMidOfC`, `CoarseValidC`, and proving
`passDistC_none_le_of_shell`, `c_mul_three_pow_kc_add_Mmax_le_half_B`, and
`coarseValidC_zMid_props`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCFirstPassageNoneTailCore

open scoped BigOperators
open Filter
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCLogAveragingPassOptBase
open PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore
open PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
open PostTaoBridge.OddCFirstPassageShellBadTailCore

noncomputable section

/-! ## 1. Coarse Deviation & Shell Weight Bounds -/

theorem exp_dev_tDelta_1_le {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    2 * Real.exp (-(min ((tDelta_1 L : ℝ) ^ 2 / (32 * (tk_coarse L : ℝ))) ((tDelta_1 L : ℝ) / 8))) ≤
      2 * (1 / 2 : ℝ) ^ (96 * tt_log L) := by
  have h34 := tt_log_ge_34 hL; have hsq := half_L_le_sq_tq_sqrt hL
  have hk_pos : 0 < tk_coarse L := by dsimp [tk_coarse]; omega
  have hk_le : 200 * tk_coarse L ≤ L := by dsimp [tk_coarse]; exact Nat.mul_div_le L 200
  have hb1 : (96 * (tt_log L : ℝ)) ≤ (tDelta_1 L : ℝ) ^ 2 / (32 * (tk_coarse L : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hk_r : 200 * (tk_coarse L : ℝ) ≤ (L : ℝ) := by exact_mod_cast hk_le
    have hsq_r : (L : ℝ) ≤ 2 * (tq_sqrt L : ℝ) ^ 2 := by exact_mod_cast hsq
    have h34_r : (34 : ℝ) ≤ (tt_log L : ℝ) := by exact_mod_cast h34
    have hdt : (tDelta_1 L : ℝ) ^ 2 = (tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ) ^ 2 := by
      dsimp [tDelta_1]; push_cast; ring
    rw [hdt]
    nlinarith [sq_nonneg (tq_sqrt L : ℝ), sq_nonneg (tt_log L : ℝ)]
  have hb2 : (96 * (tt_log L : ℝ)) ≤ (tDelta_1 L : ℝ) / 8 := by
    dsimp [tDelta_1]
    have hsq_r : (65536 : ℝ) ≤ (tq_sqrt L : ℝ) := by
      exact_mod_cast (show 2 ^ 16 ≤ tq_sqrt L by dsimp [tq_sqrt]; exact Nat.le_sqrt.mpr (by omega))
    push_cast; nlinarith [show (0 : ℝ) ≤ (tt_log L : ℝ) by positivity]
  have hmin : ((96 * tt_log L : ℕ) : ℝ) ≤
      min ((tDelta_1 L : ℝ) ^ 2 / (32 * (tk_coarse L : ℝ))) ((tDelta_1 L : ℝ) / 8) := by
    push_cast; exact le_min hb1 hb2
  exact mul_le_mul_of_nonneg_left
    ((Real.exp_le_exp.mpr (neg_le_neg hmin)).trans (exp_neg_nat_le_half_pow _)) (by norm_num)

theorem oddShellWeight_shell_ge {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    let L := Nat.log 2 ⌊x⌋₊
    (1 / 400 : ℝ) * (L : ℝ) ≤ oddShellWeight Y α_stab ∧
      Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) / 2 ≤ 4 * oddShellWeight Y α_stab := by
  intro L
  set B := ⌊x⌋₊
  have hf := two_pow_32_shell_facts hx hY_lo hY_hi
  have hL_ge : 2 ^ 32 ≤ L := hf.1; have hY_ge2 : 2 ≤ Y := hf.2.2.1
  have hgap : ⌈Y⌉₊ + 4 ≤ ⌈Y ^ α_stab⌉₊ := hf.2.2.2.1
  have hwb := (oddShellWeight_bounds (α := α_stab) hY_ge2 (by norm_num [α_stab]) hgap).1
  have hY_pos : 0 < Y := by linarith
  have h4_x0 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hx_pos : 0 < x := by linarith
  have hlogY_ge : (L : ℝ) / 2 ≤ Real.log Y := by
    have h2L : (2 : ℝ) ^ L ≤ x := le_trans (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : B ≠ 0))
      (Nat.floor_le hx_pos.le)
    have hL_log : (L : ℝ) * Real.log 2 ≤ Real.log x := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2L
    have hx_le_Y : x ≤ Y := le_trans (by
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ α_stab := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab])) hY_lo
    nlinarith [half_le_log_two, Real.log_le_log hx_pos hx_le_Y, Nat.cast_nonneg (α := ℝ) L]
  have h4Y : 4 / Y ≤ 1 / 100 := by
    have h200 : (400 : ℝ) ≤ (2 : ℝ) ^ (200 : ℝ) := by
      calc (400 : ℝ) ≤ (2 : ℝ) ^ (9 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (200 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h200x : (2 : ℝ) ^ (200 : ℝ) ≤ X₀_stab :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hx_le_Y : x ≤ Y := le_trans (by
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ α_stab := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab])) hY_lo
    rw [div_le_iff₀ hY_pos]; linarith
  have hw_ge : (1 / 400 : ℝ) * (L : ℝ) ≤ oddShellWeight Y α_stab := by
    have hL_r : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
    have : (L : ℝ) / 200 - 1 / 100 ≤ ((α_stab - 1) * Real.log Y) / 2 - 4 / Y := by
      norm_num [α_stab]; linarith
    linarith
  have hlog_ratio_le : Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) / 2 ≤ 4 * oddShellWeight Y α_stab := by
    have hYa_pos : 0 < Y ^ α_stab := Real.rpow_pos_of_pos hY_pos _
    have hfrac : (⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ) ≤ 2 * (Y ^ α_stab / Y) := by
      calc (⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)
          ≤ (2 * Y ^ α_stab) / (⌈Y⌉₊ : ℝ) := div_le_div_of_nonneg_right hf.2.2.2.2.2.1 (by positivity)
        _ ≤ (2 * Y ^ α_stab) / Y := div_le_div_of_nonneg_left (by positivity) hY_pos (Nat.le_ceil Y)
        _ = 2 * (Y ^ α_stab / Y) := by ring
    have hlog1 : Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) ≤
        Real.log 2 + (α_stab - 1) * Real.log Y := by
      calc Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ))
          ≤ Real.log (2 * (Y ^ α_stab / Y)) := Real.log_le_log (by positivity) hfrac
        _ = Real.log 2 + (α_stab - 1) * Real.log Y := by
            rw [Real.log_mul (by norm_num) (div_pos hYa_pos hY_pos).ne',
              Real.log_div hYa_pos.ne' hY_pos.ne', Real.log_rpow hY_pos]; ring
    have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hL_r : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
    linarith
  exact ⟨hw_ge, hlog_ratio_le⟩

theorem geom_34_pow_96_le_half_pow_32 (t : ℕ) :
    (3 / 4 : ℝ) ^ (96 * t) ≤ (1 / 2 : ℝ) ^ (32 * t) := by
  calc (3 / 4 : ℝ) ^ (96 * t) = ((3 / 4 : ℝ) ^ 3) ^ (32 * t) := by rw [← pow_mul]; congr 1; omega
    _ ≤ ((1 / 2 : ℝ) ^ 1) ^ (32 * t) := pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = (1 / 2 : ℝ) ^ (32 * t) := by simp

theorem million_mul_tt_log_le {L : ℕ} (hL : 2 ^ 32 ≤ L) : 1000000 * tt_log L ≤ L := by
  set r := Nat.log 2 L
  have hr_ge : 32 ≤ r := by
    have := Nat.log_mono_right (b := 2) hL; have h32 : Nat.log 2 (2 ^ 32) = 32 := Nat.log_pow (by decide) 32
    omega
  have hr_pow : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hL_lt : L < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have hlog2 : tt_log L ≤ r + 3 := by
    dsimp [tt_log]
    have hL2 : L + 2 < 2 ^ (r + 2) := by
      have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
      have : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (by omega) 2; omega
    have := (Nat.log_lt_iff_lt_pow (by decide) (by omega : L + 2 ≠ 0)).mpr hL2; omega
  have hstep := rpow_poly_decay_two_step r hr_ge
  have h216 : 2 ^ 16 ≤ 2 ^ (r / 2 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  calc 1000000 * tt_log L ≤ 1000000 * (r + 3) := Nat.mul_le_mul_left _ hlog2
    _ ≤ (800 * (r + 3)) * 2 ^ 16 := by omega
    _ ≤ 2 ^ (r - (r / 2 + 1)) * 2 ^ (r / 2 + 1) := Nat.mul_le_mul hstep h216
    _ = 2 ^ r := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    _ ≤ L := hr_pow

theorem tail_3M_plus_1_div_a_le {x Y : ℝ} (hx : X₀_stab ≤ x) (hY_lo : x ^ α_stab ≤ Y) :
    let B := ⌊x⌋₊
    let L := Nat.log 2 B
    (2 : ℝ) ^ (3 * tM_max L + 1) / (⌈Y⌉₊ : ℝ) ≤ (1 / 2 : ℝ) ^ tt_log L := by
  intro B L
  have h4 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hx_pos : 0 < x := by linarith
  have hx_lt : x < (2 : ℝ) ^ (L + 1) := by
    have hB1 : x < (B : ℝ) + 1 := Nat.lt_floor_add_one x
    have hBp : (B : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide) B
    linarith
  have hL_ge : 2 ^ 32 ≤ L := by
    have he : (2 : ℝ) ^ 33 < ((L + 1 : ℕ) : ℝ) :=
      (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp
        (by rw [Real.rpow_natCast]; exact lt_of_le_of_lt hx hx_lt)
    have hn : 2 ^ 33 < L + 1 := by
      have : ((2 ^ 33 : ℕ) : ℝ) < ((L + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]; exact he
      exact_mod_cast this
    omega
  have hx_le_Y : x ≤ Y := le_trans (by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ α_stab := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab])) hY_lo
  have h1m := million_mul_tt_log_le hL_ge
  have hexp : 3 * tM_max L + 1 + tt_log L ≤ L := by dsimp [tM_max]; omega
  have h2pow : (2 : ℝ) ^ (3 * tM_max L + 1) * (2 : ℝ) ^ tt_log L ≤ (⌈Y⌉₊ : ℝ) := by
    calc (2 : ℝ) ^ (3 * tM_max L + 1) * (2 : ℝ) ^ tt_log L
        = (2 : ℝ) ^ (3 * tM_max L + 1 + tt_log L) := (pow_add 2 _ _).symm
      _ ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hexp
      _ ≤ (B : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by
            intro h0; have : L = 0 := by dsimp [L]; rw [h0, Nat.log_zero_right]
            omega)
      _ ≤ (⌈Y⌉₊ : ℝ) := le_trans (Nat.floor_le hx_pos.le) (le_trans hx_le_Y (Nat.le_ceil Y))
  have hceil_pos : (0 : ℝ) < (⌈Y⌉₊ : ℝ) := by linarith [Nat.le_ceil Y]
  rw [one_div, inv_pow, ← one_div, div_le_div_iff₀ hceil_pos (by positivity), one_mul]
  exact h2pow

theorem M_mul_2732_le {L : ℕ} (hL_ge : 2 ^ 32 ≤ L) :
    (tM_max L : ℝ) * (27 / 32 : ℝ) ^ tM_max L ≤ (1 / 2 : ℝ) ^ (2 * tt_log L) := by
  let M := tM_max L
  have h2732_le : (27 / 32 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 5 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity)
      (show ((27 / 32 : ℝ) ^ (5 : ℝ)) ≤ (1 / 2 : ℝ) ^ (1 : ℝ) by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by rfl, Real.rpow_natCast, Real.rpow_one]; norm_num)
      (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_mul (by norm_num), show (5 : ℝ) * (1 / 5 : ℝ) = 1 by norm_num,
      Real.rpow_one, Real.rpow_one] at h1
    exact h1
  have h1m := million_mul_tt_log_le hL_ge
  have hM_ge : 15 * tt_log L ≤ M := by
    have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); dsimp [M, tM_max]; omega
  have hpow : (27 / 32 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ (3 * tt_log L) := by
    calc (27 / 32 : ℝ) ^ M = (27 / 32 : ℝ) ^ (M : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ ((1 / 2 : ℝ) ^ (1 / 5 : ℝ)) ^ (M : ℝ) := Real.rpow_le_rpow (by positivity) h2732_le (Nat.cast_nonneg _)
      _ = (1 / 2 : ℝ) ^ ((M : ℝ) / 5) := by rw [← Real.rpow_mul (by norm_num)]; ring_nf
      _ ≤ (1 / 2 : ℝ) ^ ((3 * tt_log L : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by
          have h' : ((15 * tt_log L : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
          push_cast at h' ⊢; linarith)
      _ = (1 / 2 : ℝ) ^ (3 * tt_log L) := Real.rpow_natCast _ _
  have hhalf1 : (L : ℝ) * (1 / 2 : ℝ) ^ tt_log L ≤ 1 := by
    calc (L : ℝ) * (1 / 2 : ℝ) ^ tt_log L ≤ (L : ℝ) * (1 / (2 * ((L : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left (half_pow_tt_log_le L) (Nat.cast_nonneg _)
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  calc (M : ℝ) * (27 / 32 : ℝ) ^ M
      ≤ (L : ℝ) * (1 / 2 : ℝ) ^ (3 * tt_log L) :=
        mul_le_mul (by exact_mod_cast (by dsimp [M, tM_max]; omega : M ≤ L)) hpow (by positivity) (Nat.cast_nonneg _)
    _ = ((L : ℝ) * (1 / 2 : ℝ) ^ tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
        rw [show 3 * tt_log L = tt_log L + 2 * tt_log L by omega, pow_add]; ring
    _ ≤ (1 / 2 : ℝ) ^ (2 * tt_log L) := by
        have h := mul_le_mul_of_nonneg_right hhalf1 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * tt_log L))
        linarith

/-! ## 2. Odd-`c` First-Passage `none`-Tail Bound -/

theorem passDistC_none_le_of_shell {c : ℕ} (hc_odd : c % 2 = 1) {x Y : ℝ}
    (hx : X₀_stab_c c ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    passDistC c ⌊x⌋₊ (oddShellPMF Y α_stab) (oddShell Y α_stab) none ≤
      2000 * (Real.log x) ^ (-c_stab) := by
  let B := ⌊x⌋₊; let L := Nat.log 2 B; let M := tM_max L; let Δ := tDelta_S L
  have hx0 : X₀_stab ≤ x := le_trans (X₀_stab_le_X₀_stab_c c) hx
  have hf := two_pow_32_shell_facts hx0 hY_lo hY_hi
  have hL_ge : 2 ^ 32 ≤ L := hf.1; have hY_ge2 : 2 ≤ Y := hf.2.2.1; have hgap := hf.2.2.2.1
  have ha_ge1 : 1 ≤ ⌈Y⌉₊ := by exact_mod_cast (by linarith [Nat.le_ceil Y] : (1 : ℝ) ≤ (⌈Y⌉₊ : ℝ))
  have hab : ⌈Y⌉₊ ≤ ⌈Y ^ α_stab⌉₊ := by omega
  have hnone_sub : (oddShell Y α_stab).filter (fun n => passOptC c B n = none) ⊆
      (Finset.Ico ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊).filter
        (fun n => n % 2 = 1 ∧ (syrHalvingTupleC c M n).sum + Δ + 1 ≤ 2 * M) := fun n hn => by
    rcases Finset.mem_filter.mp hn with ⟨hn_shell, hnone⟩
    have hp := Finset.mem_filter.mp hn_shell
    refine Finset.mem_filter.mpr ⟨hp.1, hp.2, ?_⟩
    have hgt : B < (syrOddStepC c)^[M] n := by
      by_contra hle; exact (passOptC_eq_none_iff c B n).mp hnone ⟨M, by dsimp [B] at hle ⊢; omega⟩
    by_contra hge
    have hge' : 2 * tM_max (Nat.log 2 ⌊x⌋₊) - tDelta_S (Nat.log 2 ⌊x⌋₊) ≤
        (syrHalvingTupleC c (tM_max (Nat.log 2 ⌊x⌋₊)) n).sum := by
      dsimp only [B, L, M, Δ] at hge; omega
    exact absurd (iterSyracuseC_le_B_of_sum_ge hx hY_lo hY_hi hn_shell hge') (not_le_of_gt hgt)
  have hw_pos : 0 < oddShellWeight Y α_stab := oddShellWeight_pos hY_ge2 (by omega)
  have hbad := oddShell_bad_tuple_weight_le_odd_c (c := c) (a := ⌈Y⌉₊) (b := ⌈Y ^ α_stab⌉₊)
    (m := M) (M_max := M) hc_odd ha_ge1 hab le_rfl (fun l => l.sum + Δ + 1 ≤ 2 * M)
  have hexp_bad : geomRealTupleExpect M (fun l => if l.sum + Δ + 1 ≤ 2 * M then (1 : ℝ) else 0) ≤
      2 * (1 / 2 : ℝ) ^ (96 * tt_log L) :=
    le_trans (geomRealTupleExpect_mono_of_bd M 1 (by norm_num) _ _
      (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
      (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
      fun l _ _ => by
        by_cases h1 : l.sum + Δ + 1 ≤ 2 * M
        · have h2 : 2 * M + Δ ≤ l.sum ∨ l.sum + Δ ≤ 2 * M := Or.inr (by omega)
          simp [h1, h2]
        · simp [h1]; split_ifs <;> norm_num)
      (le_trans (geomRealTupleExpect_dev_two_mul_le M Δ (by dsimp [M, tM_max]; omega))
        (exp_dev_tDelta_S_le hL_ge))
  have hM_2732 := M_mul_2732_le hL_ge
  have hshell_w := oddShellWeight_shell_ge hx0 hY_lo hY_hi
  have hw_ge1 : 1 ≤ oddShellWeight Y α_stab := by
    have : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
    linarith [hshell_w.1]
  have htail := tail_3M_plus_1_div_a_le hx0 hY_lo; dsimp only at htail
  have hhalf_ge : (1 / 2 : ℝ) ^ (96 * tt_log L) ≤ (1 / 2 : ℝ) ^ tt_log L :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hhalf_2 : (1 / 2 : ℝ) ^ (2 * tt_log L) ≤ (1 / 2 : ℝ) ^ tt_log L :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hcoeff1 : (M : ℝ) * (27 / 32 : ℝ) ^ M +
      geomRealTupleExpect M (fun l => if l.sum + Δ + 1 ≤ 2 * M then (1 : ℝ) else 0) ≤
      3 * (1 / 2 : ℝ) ^ tt_log L := by linarith
  have hcoeff2 : (1 + (M : ℝ) * (27 / 32 : ℝ) ^ M) * ((2 : ℝ) ^ (3 * M + 1) / (⌈Y⌉₊ : ℝ)) ≤
      2 * (1 / 2 : ℝ) ^ tt_log L :=
    mul_le_mul (by linarith [le_trans hM_2732 (pow_le_one₀ (by norm_num) (by norm_num))])
      htail (by positivity) (by norm_num)
  have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) :=
    mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr ha_ge1)).mpr (by exact_mod_cast hab)))
  have hsum_num : ∑ n ∈ (oddShell Y α_stab).filter (fun n => passOptC c B n = none), (n : ℝ)⁻¹ ≤
      4 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hnone_sub (fun _ _ _ => by positivity)) ?_
    refine le_trans hbad ?_
    have hprod1 := mul_le_mul hcoeff1 (show (1 / 2 : ℝ) * Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) ≤
        4 * oddShellWeight Y α_stab by linarith [hshell_w.2]) hlog_nn (by positivity)
    have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ tt_log L := by positivity
    linarith [mul_le_mul_of_nonneg_right (show 3 * (1 / 2 : ℝ) ^ tt_log L ≤ 4 * (1 / 2 : ℝ) ^ tt_log L by linarith)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hw_pos.le)]
  have hpass_eq : passDistC c B (oddShellPMF Y α_stab) (oddShell Y α_stab) none =
      (∑ n ∈ (oddShell Y α_stab).filter (fun n => passOptC c B n = none), (n : ℝ)⁻¹) /
        oddShellWeight Y α_stab := by
    unfold passDistC oddShellPMF; rw [Finset.sum_filter, Finset.sum_div]
    exact Finset.sum_congr rfl fun n hn => by simp only [hn, ↓reduceIte]; split_ifs <;> ring
  rw [hpass_eq]
  have hdiv1 : (4 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1)) /
      oddShellWeight Y α_stab ≤ 20 * (1 / 2 : ℝ) ^ tt_log L := by
    rw [div_le_iff₀ hw_pos]
    have := mul_le_mul_of_nonneg_left (show 4 * oddShellWeight Y α_stab + 1 ≤ 5 * oddShellWeight Y α_stab by linarith)
      (by positivity : (0 : ℝ) ≤ 4 * (1 / 2 : ℝ) ^ tt_log L)
    linarith
  have hhp : (1 / 2 : ℝ) ^ tt_log L ≤ (L : ℝ)⁻¹ :=
    le_trans (half_pow_tt_log_le L) (by
      rw [← one_div]; exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < L)) (by linarith))
  have hinvL := inv_L_le_log_pow_neg hx0; dsimp only at hinvL
  have h4_x0 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hlogx_nn : 0 ≤ (Real.log x) ^ (-c_stab) :=
    Real.rpow_nonneg (Real.log_pos (by linarith)).le _
  exact le_trans (div_le_div_of_nonneg_right hsum_num hw_pos.le) (by linarith)

/-! ## 3. Odd-`c` Good-Tuple Predicates, `zMidOfC`, & `CoarseValidC` -/

def MaxJumpGood (D : ℕ) (l : List ℕ) : Prop := ∀ a ∈ l, a ≤ D

def FineTupleGood (L m' : ℕ) (l₂ : List ℕ) : Prop :=
  l₂.length = m' ∧ (∀ a ∈ l₂, 1 ≤ a) ∧ l₂.sum ≤ tK_sum L ∧
    PrefixGood (tD0 L) l₂ ∧ 2 * m' ≤ l₂.sum + tDelta_S L ∧ l₂.sum ≤ 2 * m' + tDelta_S L

def CoarseTupleGood (L : ℕ) (l₁ : List ℕ) : Prop :=
  l₁.length = tk_coarse L ∧ (∀ a ∈ l₁, 1 ≤ a) ∧ l₁.sum ≤ tK_sum L ∧
    PrefixGood (tD0 L) l₁ ∧ 2 * tk_coarse L ≤ l₁.sum + tDelta_1 L ∧
    l₁.sum ≤ 2 * tk_coarse L + tDelta_1 L

theorem syracIterScaledNat_lt_three_pow_mul_two_pow (l : List ℕ) :
    syracIterScaledNat l.sum l < 3 ^ l.length * 2 ^ l.sum := by
  rw [syracIterScaledNat_eq_sum]
  have hle : ∑ r ∈ Finset.range l.length, 3 ^ r * 2 ^ (l.sum - (l.take (r + 1)).sum) ≤
      ∑ r ∈ Finset.range l.length, 3 ^ r * 2 ^ l.sum :=
    Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  rw [← Finset.sum_mul] at hle
  have h3 : ∑ r ∈ Finset.range l.length, 3 ^ r < 3 ^ l.length := by
    induction l.length with | zero => simp | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
  exact lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_right h3 (Nat.pow_pos (by decide)))

theorem three_pow_le_two_pow_eight_fifth (k : ℕ) : 3 ^ k ≤ 2 ^ (8 * (k / 5 + 1)) := by
  have hk : k ≤ 5 * (k / 5 + 1) := by have := Nat.lt_div_mul_add (by decide : 0 < 5) (a := k); omega
  calc 3 ^ k ≤ 3 ^ (5 * (k / 5 + 1)) := Nat.pow_le_pow_right (by decide) hk
    _ = (3 ^ 5) ^ (k / 5 + 1) := by rw [pow_mul]
    _ ≤ (2 ^ 8) ^ (k / 5 + 1) := Nat.pow_le_pow_left (by decide) _
    _ = 2 ^ (8 * (k / 5 + 1)) := by rw [← pow_mul]

private theorem coarseTupleGood_scale_gap_c {c L : ℕ} (hL : 2 ^ 32 ≤ L)
    (hc_L : 5000 * (Nat.log 2 c + 1) ≤ L) {l₁ : List ℕ} (hc : CoarseTupleGood L l₁) :
    c * 3 ^ tk_coarse L * 2 ^ (tD_jump L + 2 * tD0 L + 18) ≤ 2 ^ l₁.sum := by
  have h1m := million_mul_tt_log_le hL
  have h800Δ := le_trans (Nat.mul_le_mul_left 800 (tDelta_1_le_div_800 hL)) (Nat.mul_div_le L 800)
  have hk_lt : L ≤ 200 * tk_coarse L + 199 := by
    dsimp [tk_coarse]; have := Nat.lt_div_mul_add (by decide : 0 < 200) (a := L); omega
  have hk5 : 5 * (tk_coarse L / 5) ≤ tk_coarse L := Nat.mul_div_le _ 5
  have hsum_lo : 2 * tk_coarse L ≤ l₁.sum + tDelta_1 L := hc.2.2.2.2.1
  have hexp : (Nat.log 2 c + 1) + 8 * (tk_coarse L / 5 + 1) + (tD_jump L + 2 * tD0 L + 18) ≤ l₁.sum := by
    dsimp [tD_jump, tD0] at *; omega
  calc c * 3 ^ tk_coarse L * 2 ^ (tD_jump L + 2 * tD0 L + 18)
      ≤ 2 ^ (Nat.log 2 c + 1) * 2 ^ (8 * (tk_coarse L / 5 + 1)) * 2 ^ (tD_jump L + 2 * tD0 L + 18) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide) c).le
          (three_pow_le_two_pow_eight_fifth _))
    _ = 2 ^ ((Nat.log 2 c + 1) + 8 * (tk_coarse L / 5 + 1) + (tD_jump L + 2 * tD0 L + 18)) := by
        rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ l₁.sum := Nat.pow_le_pow_right (by decide) hexp

theorem c_mul_three_pow_kc_add_Mmax_le_half_B {c B : ℕ} (hL : 2 ^ 32 ≤ Nat.log 2 B)
    (hc_L : 5000 * (Nat.log 2 c + 1) ≤ Nat.log 2 B) :
    c * 3 ^ (tk_coarse (Nat.log 2 B) + tM_max (Nat.log 2 B)) ≤ B / 2 := by
  set L := Nat.log 2 B
  have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 (by intro h0; subst h0; exact absurd hL (by decide))
  have h_km : tk_coarse L + tM_max L ≤ 31 * L / 100 := by dsimp [tk_coarse, tM_max]; omega
  have h2L1 : 2 ^ (L - 1) ≤ B / 2 := by
    have : 2 ^ L = 2 * 2 ^ (L - 1) := by conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
    omega
  calc c * 3 ^ (tk_coarse L + tM_max L)
      ≤ 2 ^ (Nat.log 2 c + 1) * 2 ^ (8 * ((tk_coarse L + tM_max L) / 5 + 1)) :=
        Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide) c).le (three_pow_le_two_pow_eight_fifth _)
    _ = 2 ^ ((Nat.log 2 c + 1) + 8 * ((tk_coarse L + tM_max L) / 5 + 1)) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ B / 2 := h2L1

def zMidOfC (c L z : ℕ) (l₁ : List ℕ) : ℕ :=
  (2 ^ l₁.sum * z - c * syracIterScaledNat l₁.sum l₁) / 3 ^ tk_coarse L

def CoarseValidC (c B z : ℕ) (hc3 : c % 3 ≠ 0) (l₁ : List ℕ) : Prop :=
  let L := Nat.log 2 B
  letI := neZero_three_pow (tk_coarse L)
  1 ≤ z ∧ z ≤ B ∧ z % 2 = 1 ∧ 3 * B < 2 ^ tD_jump L * z ∧
    CoarseTupleGood L l₁ ∧
    (mulOddCEquiv (c : ℤ) (tk_coarse L) (by omega)).symm (z : ZMod (3 ^ tk_coarse L)) =
      syracIterOffset (halfMod3Pow (tk_coarse L)) l₁ ∧
    ∀ j < tk_coarse L, B < (syrOddStepC c)^[j] (zMidOfC c L z l₁)

theorem coarseValidC_zMid_props {c B z : ℕ} {l₁ : List ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hL : 2 ^ 32 ≤ Nat.log 2 B) (hc_L : 5000 * (Nat.log 2 c + 1) ≤ Nat.log 2 B)
    (hcv : CoarseValidC c B z hc3 l₁) :
    let L := Nat.log 2 B; let k_c := tk_coarse L; let z_mid := zMidOfC c L z l₁
    1 ≤ z_mid ∧ z_mid % 2 = 1 ∧
      (syrHalvingTupleC c k_c z_mid).reverse = l₁ ∧
      (syrOddStepC c)^[k_c] z_mid = z ∧
      3 ^ k_c * z_mid + c * syracIterScaledNat l₁.sum l₁ = 2 ^ l₁.sum * z ∧
      c * 2 ^ (2 * tD0 L + 14) * B ≤ z_mid ∧
      2 ^ l₁.sum * z ≤ 2 * 3 ^ k_c * z_mid := by
  dsimp only
  set L := Nat.log 2 B; set k_c := tk_coarse L; set z_mid := zMidOfC c L z l₁
  rcases hcv with ⟨hz_pos, hz_le, hz_odd, hjump, hcg, hmod, _⟩
  have hk_pos : 1 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
  have hgap := coarseTupleGood_scale_gap_c hL hc_L hcg
  have hlt_sc : syracIterScaledNat l₁.sum l₁ < 3 ^ k_c * 2 ^ l₁.sum := by
    simpa [hcg.1] using syracIterScaledNat_lt_three_pow_mul_two_pow l₁
  have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 (by intro h0; subst h0; exact absurd hL (by decide))
  have hk_le_L : 200 * k_c ≤ L := by dsimp [k_c, tk_coarse]; exact Nat.mul_div_le L 200
  have hk5 : 5 * (k_c / 5) ≤ k_c := Nat.mul_div_le k_c 5
  have h1m := million_mul_tt_log_le hL
  have h2c3kc_le_z : 2 * c * 3 ^ k_c ≤ z := by
    have hpow_z : 2 * c * 3 ^ k_c * 2 ^ tD_jump L ≤ z * 2 ^ tD_jump L := by
      calc 2 * c * 3 ^ k_c * 2 ^ tD_jump L
          ≤ 2 * 2 ^ (Nat.log 2 c + 1) * 2 ^ (8 * (k_c / 5 + 1)) * 2 ^ tD_jump L :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2
              (Nat.lt_pow_succ_log_self (by decide) c).le) (three_pow_le_two_pow_eight_fifth k_c))
        _ = 2 ^ (1 + (Nat.log 2 c + 1) + 8 * (k_c / 5 + 1) + tD_jump L) := by
            rw [show 2 * 2 ^ (Nat.log 2 c + 1) = 2 ^ (1 + (Nat.log 2 c + 1)) by rw [pow_add, pow_one]; ring,
              ← pow_add, ← pow_add]
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by dsimp [tD_jump]; omega)
        _ ≤ 3 * B := by omega
        _ ≤ z * 2 ^ tD_jump L := by rw [mul_comm z]; exact hjump.le
    exact Nat.le_of_mul_le_mul_right hpow_z (Nat.pow_pos (by decide))
  have hsc_lt_half : 2 * (c * syracIterScaledNat l₁.sum l₁) ≤ 2 ^ l₁.sum * z := by
    calc 2 * (c * syracIterScaledNat l₁.sum l₁) ≤ 2 * (c * (3 ^ k_c * 2 ^ l₁.sum)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left c hlt_sc.le)
      _ = (2 * c * 3 ^ k_c) * 2 ^ l₁.sum := by ring
      _ ≤ z * 2 ^ l₁.sum := Nat.mul_le_mul_right _ h2c3kc_le_z
      _ = 2 ^ l₁.sum * z := by ring
  have hsc_lt : syracuseTupleCC c l₁.reverse < 2 ^ l₁.reverse.sum * z := by
    rw [syracuseTupleCC_eq_mul_syracIterScaledNat_reverse, List.reverse_reverse, List.sum_reverse]
    have hlt1 : c * syracIterScaledNat l₁.sum l₁ < c * (3 ^ k_c * 2 ^ l₁.sum) :=
      Nat.mul_lt_mul_of_pos_left hlt_sc (by omega)
    rw [mul_comm (2 ^ l₁.sum) z]
    exact lt_of_lt_of_le hlt1 (by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by
        have h1 : c * 3 ^ k_c ≤ 2 * c * 3 ^ k_c := by
          rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
        exact le_trans h1 h2c3kc_le_z))
  have hbij := backward_syracuse_bijection_odd_c hc_odd hc3 hk_pos hz_pos hz_odd l₁.reverse
    (by rw [List.length_reverse, hcg.1]) (fun a ha => hcg.2.1 a (List.mem_reverse.mp ha))
  have hmod' : (mulOddCEquiv (c : ℤ) k_c (by omega)).symm (z : ZMod (3 ^ k_c)) =
      syracIterOffset (halfMod3Pow k_c) l₁.reverse.reverse := by simpa using hmod
  obtain ⟨m, hm_pos, hm_odd, hm_tup, hm_iter⟩ := hbij.1.mpr ⟨hmod', hsc_lt⟩
  have hm_eq : m = z_mid := by
    have := hbij.2 m hm_pos hm_odd hm_tup hm_iter
    simpa [syracuseTupleCC_eq_mul_syracIterScaledNat_reverse, z_mid, zMidOfC, k_c] using this
  rw [hm_eq] at hm_pos hm_odd hm_tup hm_iter
  have hm_tup_rev : (syrHalvingTupleC c k_c z_mid).reverse = l₁ := by simpa using congrArg List.reverse hm_tup
  have hfwd : 2 ^ l₁.sum * z = 3 ^ k_c * z_mid + c * syracIterScaledNat l₁.sum l₁ := by
    have h := forward_syracuse_scaled_eq_odd_c c k_c z_mid hm_pos
    rw [hm_tup, hm_iter, List.sum_reverse, syracuseTupleCC_eq_mul_syracIterScaledNat_reverse,
      List.sum_reverse, List.reverse_reverse] at h
    exact h
  have h2zmid : 2 ^ l₁.sum * z ≤ 2 * 3 ^ k_c * z_mid := by
    have hsub : c * syracIterScaledNat l₁.sum l₁ ≤ 3 ^ k_c * z_mid := by
      have : 2 * (c * syracIterScaledNat l₁.sum l₁) ≤
          3 ^ k_c * z_mid + c * syracIterScaledNat l₁.sum l₁ := by simpa [hfwd] using hsc_lt_half
      rw [two_mul] at this; exact Nat.le_of_add_le_add_right this
    calc 2 ^ l₁.sum * z = 3 ^ k_c * z_mid + c * syracIterScaledNat l₁.sum l₁ := hfwd
      _ ≤ 3 ^ k_c * z_mid + 3 ^ k_c * z_mid := Nat.add_le_add_left hsub _
      _ = 2 * 3 ^ k_c * z_mid := by ring
  have hzmid_big : c * 2 ^ (2 * tD0 L + 14) * B ≤ z_mid := by
    have h16 : 2 * 2 ^ (2 * tD0 L + 14) ≤ 3 * 2 ^ (2 * tD0 L + 18) := by
      calc 2 * 2 ^ (2 * tD0 L + 14) ≤ 48 * 2 ^ (2 * tD0 L + 14) := Nat.mul_le_mul_right _ (by decide)
        _ = 3 * 2 ^ (2 * tD0 L + 18) := by rw [pow_add]; ring
    have hstep : 2 * 3 ^ k_c * (c * 2 ^ (2 * tD0 L + 14) * B) ≤ 2 * 3 ^ k_c * z_mid := by
      calc 2 * 3 ^ k_c * (c * 2 ^ (2 * tD0 L + 14) * B)
          = c * 3 ^ k_c * (2 * 2 ^ (2 * tD0 L + 14) * B) := by ring
        _ ≤ c * 3 ^ k_c * (3 * 2 ^ (2 * tD0 L + 18) * B) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h16)
        _ = c * 3 ^ k_c * (2 ^ (2 * tD0 L + 18) * (3 * B)) := by ring
        _ ≤ c * 3 ^ k_c * (2 ^ (2 * tD0 L + 18) * (2 ^ tD_jump L * z)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hjump.le)
        _ = (c * 3 ^ k_c * 2 ^ (tD_jump L + 2 * tD0 L + 18)) * z := by rw [pow_add, pow_add]; ring
        _ ≤ 2 ^ l₁.sum * z := Nat.mul_le_mul_right z hgap
        _ ≤ 2 * 3 ^ k_c * z_mid := h2zmid
    exact Nat.le_of_mul_le_mul_left hstep (by positivity)
  exact ⟨hm_pos, hm_odd, hm_tup_rev, hm_iter, hfwd.symm, hzmid_big, h2zmid⟩

/-- **Principal Declaration (`PT #251`, Track `1A-ii` Phase 2):**
Odd-`c` first-passage `none`-tail decay under `X₀_stab_c c` together with the uniform
`c * 3 ^ (k_c + M_max) ≤ B / 2` bound and `CoarseValidC` backward `z_mid` specification. -/
theorem odd_c_first_passage_none_tail_and_coarse_valid_core {c : ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    (∀ x Y : ℝ, X₀_stab_c c ≤ x → x ^ α_stab ≤ Y → Y ≤ x ^ (α_stab ^ 2) →
      passDistC c ⌊x⌋₊ (oddShellPMF Y α_stab) (oddShell Y α_stab) none ≤
        2000 * (Real.log x) ^ (-c_stab)) ∧
    (∀ B : ℕ, 2 ^ 32 ≤ Nat.log 2 B → 5000 * (Nat.log 2 c + 1) ≤ Nat.log 2 B →
      c * 3 ^ (tk_coarse (Nat.log 2 B) + tM_max (Nat.log 2 B)) ≤ B / 2) ∧
    (∀ B z : ℕ, ∀ l₁ : List ℕ,
      2 ^ 32 ≤ Nat.log 2 B → 5000 * (Nat.log 2 c + 1) ≤ Nat.log 2 B →
      CoarseValidC c B z hc3 l₁ →
      let L := Nat.log 2 B; let k_c := tk_coarse L; let z_mid := zMidOfC c L z l₁
      1 ≤ z_mid ∧ z_mid % 2 = 1 ∧ (syrHalvingTupleC c k_c z_mid).reverse = l₁ ∧
        (syrOddStepC c)^[k_c] z_mid = z ∧ c * 2 ^ (2 * tD0 L + 14) * B ≤ z_mid) :=
  ⟨fun _ _ hx hlo hhi => passDistC_none_le_of_shell hc_odd hx hlo hhi,
   fun _ hL hc_L => c_mul_three_pow_kc_add_Mmax_le_half_B hL hc_L,
   fun _ _ _ hL hc_L hcv => by
     have hp := coarseValidC_zMid_props hc_odd hc3 hL hc_L hcv
     exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2.1⟩⟩

end
end PostTaoBridge.OddCFirstPassageNoneTailCore

/- APAF Bioinformatics | OddCFirstPassageNoneTailCore.lean | Approved | 2026-12-26 -/
