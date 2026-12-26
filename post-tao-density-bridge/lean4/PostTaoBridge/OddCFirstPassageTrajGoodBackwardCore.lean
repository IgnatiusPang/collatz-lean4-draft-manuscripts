/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCFirstPassageBadTrajAndInteriorCore

/-!
# Odd-`c` First-Passage Backward Trajectory Coupling (`1A-ii` Phase 3 / `#252`)

Ports `FirstPassageTrajGoodBackward.lean` into `PostTaoBridge` for arbitrary odd `c ≥ 1, 3 ∤ c`,
proving `interiorSteps_card_approx_odd_c`, `boundary_strips_weight_le`,
`fineTupleGood_inv_approx_nBackC`, `interior_pair_forward_odd_c`, and the Phase 3 principal
declaration `odd_c_first_passage_coarse_coupling_and_backward_core`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCFirstPassageTrajGoodBackwardCore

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
open PostTaoBridge.OddCFirstPassageNoneTailCore
open PostTaoBridge.OddCFirstPassageCoarseCouplingCore
open PostTaoBridge.OddCFirstPassageBadTrajAndInteriorCore

noncomputable section

/-! ## 1. `InteriorSteps` Cardinality Approximation & Boundary Strips -/

theorem interiorSteps_card_approx_odd_c {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {x Y : ℝ} (hx : X₀_stab_c c ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2))
    {z : ℕ} {l₁ : List ℕ} (hcv : CoarseValidC c ⌊x⌋₊ z hc3 l₁) :
    |((InteriorSteps ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊ (zMidOfC c (Nat.log 2 ⌊x⌋₊) z l₁) (Nat.log 2 ⌊x⌋₊)).card : ℝ) -
        Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) / Real.log (4 / 3)| ≤
      6 * (tDelta_S (Nat.log 2 ⌊x⌋₊) : ℝ) + 5 := by
  set B := ⌊x⌋₊; set L := Nat.log 2 B; set k_c := tk_coarse L
  set a := ⌈Y⌉₊; set b := ⌈Y ^ α_stab⌉₊; set z_mid := zMidOfC c L z l₁
  have hx0 : X₀_stab ≤ x := le_trans (X₀_stab_le_X₀_stab_c c) hx
  have hf := two_pow_32_shell_facts hx0 hY_lo hY_hi
  obtain ⟨hc_L, hL, _, _⟩ := c_shell_log_facts hx
  have hB : 2 ^ 32 ≤ B := hf.2.1; have hY2 : 2 ≤ Y := hf.2.2.1; have hgap : a + 4 ≤ b := hf.2.2.2.1
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith [Nat.le_ceil Y]
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith [show (a : ℝ) + 4 ≤ (b : ℝ) by exact_mod_cast hgap]
  have hzp := coarseValidC_zMid_props hc_odd hc3 hL hc_L hcv
  have hz_pos : (0 : ℝ) < (z_mid : ℝ) := Nat.cast_pos.mpr hzp.1
  have hc43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hlog2_le_343 : Real.log 2 ≤ 3 * Real.log (4 / 3) := by
    have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ (4 / 3 : ℝ) ^ 3 by norm_num)
    rwa [Real.log_pow] at this
  have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 (by omega)
  have hB_lt : B < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) B
  have hcg := hcv.2.2.2.2.1; have hΔ1 := tDelta_1_le_div_800 hL
  have hk_le : 200 * k_c ≤ L := by dsimp [k_c, tk_coarse]; exact Nat.mul_div_le L 200
  have hzmid_hi_sq : z_mid ^ 2 ≤ 2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2 := by
    have h3z : (3 ^ k_c * z_mid) ^ 2 ≤ (2 ^ (2 * k_c + tDelta_1 L) * B) ^ 2 :=
      Nat.pow_le_pow_left (le_trans (le_trans (Nat.le_add_right _ _) hzp.2.2.2.2.1.le)
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hcg.2.2.2.2.2) hcv.2.1)) 2
    have hmul : (3 ^ k_c) ^ 2 * z_mid ^ 2 ≤ (3 ^ k_c) ^ 2 * (2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2) :=
      calc (3 ^ k_c) ^ 2 * z_mid ^ 2 = (3 ^ k_c * z_mid) ^ 2 := (mul_pow _ _ 2).symm
        _ ≤ (2 ^ (2 * k_c)) ^ 2 * 2 ^ (2 * tDelta_1 L) * B ^ 2 := by
            simpa [mul_pow, pow_add, ← pow_mul, mul_comm] using h3z
        _ ≤ ((3 ^ k_c) ^ 2 * 2 ^ (k_c + 1)) * 2 ^ (2 * tDelta_1 L) * B ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (le_trans (nat_two_sq_pow_le k_c) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))))
        _ = (3 ^ k_c) ^ 2 * (2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2) := by rw [pow_add]; ring
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos (Nat.pow_pos (by decide : 0 < 3)) 2)
  have h4 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hx_pos : 0 < x := by linarith
  have hx_ge_2L : (2 : ℝ) ^ (L : ℝ) ≤ x := by
    rw [Real.rpow_natCast]; exact le_trans (by exact_mod_cast h2L) (Nat.floor_le hx_pos.le)
  have ha_sq_ge : 2 ^ (L / 50) * B ^ 2 ≤ a ^ 2 := by
    have ha_r : (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) ≤ (a : ℝ) :=
      calc (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) = ((2 : ℝ) ^ (L : ℝ)) ^ α_stab := by
            dsimp [α_stab]; rw [Real.rpow_mul (by norm_num)]
        _ ≤ x ^ α_stab := Real.rpow_le_rpow (by positivity) hx_ge_2L (by norm_num [α_stab])
        _ ≤ (a : ℝ) := le_trans hY_lo (Nat.le_ceil Y)
    have hL50 : ((L / 50 : ℕ) : ℝ) + 2 * ((L + 1 : ℕ) : ℝ) ≤ 2 * ((L : ℝ) * (51 / 50)) := by
      have : (50 : ℝ) * ((L / 50 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.mul_div_le L 50
      have : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      push_cast; linarith
    have ha_sq_r : (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * (B : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 :=
      calc (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * (B : ℝ) ^ 2
          ≤ (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * ((2 : ℝ) ^ ((L + 1 : ℕ) : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
              (by exact_mod_cast hB_lt.le : (B : ℝ) ≤ _) 2) (by positivity)
        _ = (2 : ℝ) ^ (((L / 50 : ℕ) : ℝ) + 2 * ((L + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; push_cast; ring
        _ ≤ ((2 : ℝ) ^ ((L : ℝ) * (51 / 50))) ^ 2 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hL50).trans_eq
              (by rw [mul_comm 2, Real.rpow_mul (by norm_num), show (2 : ℝ) = (2 : ℕ) by rfl, Real.rpow_natCast])
        _ ≤ (a : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) ha_r 2
    rw [Real.rpow_natCast] at ha_sq_r; exact_mod_cast ha_sq_r
  have hzmid_le_a : z_mid ≤ a := Nat.mul_self_le_mul_self_iff.mp (by
    have h50 := Nat.lt_div_mul_add (by decide : 0 < 50) (a := L)
    have hL_ge : 2 ^ 32 ≤ L := hL
    have h800 := Nat.mul_div_le L 800
    have hΔ1' : tDelta_1 L ≤ L / 800 := tDelta_1_le_div_800 hL_ge
    have h2 : k_c + 1 + 2 * tDelta_1 L ≤ L / 50 := by dsimp [k_c, tk_coarse] at *; omega
    simpa [sq] using le_trans hzmid_hi_sq
      (le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h2)) ha_sq_ge))
  let lo_r : ℝ := (Real.log ((a : ℝ) / (z_mid : ℝ)) + ((tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2) / Real.log (4 / 3)
  let hi_r : ℝ := (Real.log ((b : ℝ) / (z_mid : ℝ)) - ((tDelta_S L : ℕ) : ℝ) * Real.log 2) / Real.log (4 / 3)
  have hpred_iff : ∀ m' : ℕ,
      (3 ^ m' * 2 ^ (tDelta_S L + 1) * a ≤ 2 ^ (2 * m') * z_mid ∧
        2 ^ (2 * m' + tDelta_S L) * z_mid < 3 ^ m' * b) ↔ (lo_r ≤ (m' : ℝ) ∧ (m' : ℝ) < hi_r) := by
    intro m'
    have hlog43_eq : (m' : ℝ) * Real.log (4 / 3) = Real.log ((2 : ℝ) ^ (2 * m') / (3 : ℝ) ^ m') := by
      rw [← show ((4 / 3 : ℝ) ^ m') = (2 : ℝ) ^ (2 * m') / (3 : ℝ) ^ m' by
        rw [div_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul], Real.log_pow]
    have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m' := by positivity
    refine and_congr ?_ ?_
    · dsimp [lo_r]; rw [div_le_iff₀ hc43, hlog43_eq,
        show Real.log ((a : ℝ) / (z_mid : ℝ)) + ((tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2 =
          Real.log ((2 : ℝ) ^ (tDelta_S L + 1) * (a : ℝ) / (z_mid : ℝ)) by
          rw [Real.log_div (mul_pos (by positivity) ha_pos).ne' hz_pos.ne',
            Real.log_mul (by positivity) ha_pos.ne',
            Real.log_pow, Real.log_div ha_pos.ne' hz_pos.ne']; ring,
        Real.log_le_log_iff (by positivity) (by positivity), div_le_div_iff₀ hz_pos h3m_pos]
      exact ⟨fun h => by
          have hr : ((3 ^ m' * 2 ^ (tDelta_S L + 1) * a : ℕ) : ℝ) ≤ ((2 ^ (2 * m') * z_mid : ℕ) : ℝ) := by exact_mod_cast h
          push_cast at hr; linarith,
        fun h => by exact_mod_cast (show ((3 ^ m' * 2 ^ (tDelta_S L + 1) * a : ℕ) : ℝ) ≤ ((2 ^ (2 * m') * z_mid : ℕ) : ℝ) by push_cast; linarith)⟩
    · dsimp [hi_r]; rw [lt_div_iff₀ hc43, hlog43_eq, lt_sub_iff_add_lt,
        show Real.log ((2 : ℝ) ^ (2 * m') / (3 : ℝ) ^ m') + ((tDelta_S L : ℕ) : ℝ) * Real.log 2 =
          Real.log ((2 : ℝ) ^ (2 * m' + tDelta_S L) / (3 : ℝ) ^ m') by
          rw [Real.log_div (by positivity) h3m_pos.ne', Real.log_div (by positivity) h3m_pos.ne',
            Real.log_pow, Real.log_pow, Real.log_pow]; push_cast; ring,
        Real.log_lt_log_iff (by positivity) (div_pos hb_pos hz_pos), div_lt_div_iff₀ h3m_pos hz_pos]
      exact ⟨fun h => by
          have hr : ((2 ^ (2 * m' + tDelta_S L) * z_mid : ℕ) : ℝ) < ((3 ^ m' * b : ℕ) : ℝ) := by exact_mod_cast h
          push_cast at hr; linarith,
        fun h => by exact_mod_cast (show ((2 ^ (2 * m' + tDelta_S L) * z_mid : ℕ) : ℝ) < ((3 ^ m' * b : ℕ) : ℝ) by push_cast; linarith)⟩
  have hhi_sub_lo : hi_r - lo_r = Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) -
      (((2 * tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2) / Real.log (4 / 3) := by
    have hba : Real.log ((b : ℝ) / (z_mid : ℝ)) - Real.log ((a : ℝ) / (z_mid : ℝ)) =
        Real.log ((b : ℝ) / (a : ℝ)) := by
      rw [Real.log_div hb_pos.ne' hz_pos.ne', Real.log_div ha_pos.ne' hz_pos.ne',
        Real.log_div hb_pos.ne' ha_pos.ne']; ring
    dsimp [hi_r, lo_r]; rw [← sub_div, ← sub_div]; congr 1; push_cast; linarith
  have hlo_ge0 : 0 ≤ lo_r :=
    div_nonneg (add_nonneg (Real.log_nonneg ((one_le_div hz_pos).mpr (by exact_mod_cast hzmid_le_a)))
      (by positivity)) hc43.le
  have hlo_le_hi : lo_r ≤ hi_r := by
    have h200 := two_hundred_mul_tDelta_S_le hL
    have hY_pos : 0 < Y := by linarith
    have hx_le_Y : x ≤ Y := le_trans (by
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ α_stab := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab])) hY_lo
    have hba_ge : (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) / 2 ≤ (b : ℝ) / (a : ℝ) := by
      have hY_rpow : (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) ≤ Y ^ (α_stab - 1) :=
        calc (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) * (1 / 50 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                have h50r : (50 : ℝ) * ((L / 50 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.mul_div_le L 50
                linarith)
          _ = ((2 : ℝ) ^ (L : ℝ)) ^ (α_stab - 1) := by
              rw [show α_stab - 1 = (1 / 50 : ℝ) by norm_num [α_stab], Real.rpow_mul (by norm_num)]
          _ ≤ Y ^ (α_stab - 1) := Real.rpow_le_rpow (by positivity) (le_trans hx_ge_2L hx_le_Y) (by norm_num [α_stab])
      calc (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) / 2 ≤ Y ^ (α_stab - 1) / 2 :=
            div_le_div_of_nonneg_right hY_rpow (by norm_num)
        _ = Y ^ α_stab / (2 * Y) := by rw [Real.rpow_sub_one hY_pos.ne']; ring
        _ ≤ (b : ℝ) / (a : ℝ) := div_le_div₀ (by positivity) (Nat.le_ceil _) ha_pos
            (by linarith [Nat.ceil_lt_add_one hY_pos.le])
    have hlog_ba : ((2 * tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
      have := Real.log_le_log (by positivity) (show (2 : ℝ) ^ ((2 * tDelta_S L + 1 : ℕ) : ℝ) ≤ (b : ℝ) / (a : ℝ) from
        calc (2 : ℝ) ^ ((2 * tDelta_S L + 1 : ℕ) : ℝ) = (2 : ℝ) ^ (((2 * tDelta_S L + 1 : ℕ) : ℝ) + 1) / 2 := by
              rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
          _ ≤ (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) / 2 :=
              div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (by
                  have h50 := Nat.lt_div_mul_add (by decide : 0 < 50) (a := L)
                  have hL_ge : 2 ^ 32 ≤ L := hL
                  have h200' : 200 * tDelta_S L ≤ L := two_hundred_mul_tDelta_S_le hL_ge
                  exact_mod_cast (by omega : (2 * tDelta_S L + 1) + 1 ≤ L / 50))) (by norm_num)
          _ ≤ (b : ℝ) / (a : ℝ) := hba_ge)
      rwa [Real.log_rpow (by norm_num)] at this
    rw [← sub_nonneg, hhi_sub_lo, ← sub_div]; exact div_nonneg (sub_nonneg.mpr hlog_ba) hc43.le
  let n_lo := Nat.ceil lo_r; let n_hi := Nat.ceil hi_r
  have hIco_eq : InteriorSteps a b z_mid L = Finset.Ico n_lo n_hi := by
    ext m'; rw [InteriorSteps, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, hpred_iff m']
    constructor
    · rintro ⟨_, hlo, hhi⟩
      exact ⟨Nat.ceil_le.mpr hlo, by
        by_contra hge; linarith [le_trans (Nat.le_ceil hi_r) (by exact_mod_cast (not_lt.mp hge) : (n_hi : ℝ) ≤ (m' : ℝ))]⟩
    · rintro ⟨hlo, hhi⟩
      have h1 := Nat.ceil_le.mp hlo
      have h2 : (m' : ℝ) < hi_r := by
        by_contra hge; exact absurd (Nat.ceil_le.mpr (not_lt.mp hge)) (not_le_of_gt hhi)
      have hnat := (hpred_iff m').mpr ⟨h1, h2⟩
      exact ⟨interiorSteps_range_auto_odd_c hc_odd hc3 hx hY_lo hY_hi hcv hnat.1 hnat.2, h1, h2⟩
  rw [hIco_eq, Nat.card_Ico, Nat.cast_sub (Nat.ceil_mono hlo_le_hi)]
  have hdiff1 : |((n_hi : ℝ) - (n_lo : ℝ)) - (hi_r - lo_r)| ≤ 1 := by
    rw [abs_le]; constructor <;>
      linarith [Nat.le_ceil lo_r, Nat.ceil_lt_add_one hlo_ge0,
        Nat.le_ceil hi_r, Nat.ceil_lt_add_one (le_trans hlo_ge0 hlo_le_hi)]
  have hdiff2 : |(hi_r - lo_r) - Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3)| ≤
      6 * (tDelta_S L : ℝ) + 3 := by
    rw [hhi_sub_lo, sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ hc43]
    calc ((2 * tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((2 * tDelta_S L + 1 : ℕ) : ℝ) * (3 * Real.log (4 / 3)) :=
          mul_le_mul_of_nonneg_left hlog2_le_343 (Nat.cast_nonneg _)
      _ = _ := by push_cast; ring
  have htri := abs_add_le (((n_hi : ℝ) - (n_lo : ℝ)) - (hi_r - lo_r))
    ((hi_r - lo_r) - Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3))
  rw [show (((n_hi : ℝ) - (n_lo : ℝ)) - (hi_r - lo_r)) +
      ((hi_r - lo_r) - Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3)) =
      ((n_hi : ℝ) - (n_lo : ℝ)) - Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) by ring] at htri
  linarith

theorem boundary_strips_weight_le {a b W : ℕ} (ha : 1 ≤ a) (_hab : a + 4 ≤ b) :
    ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ (n < 2 ^ W * a ∨ b ≤ 2 ^ W * n)), (n : ℝ)⁻¹ ≤
      2 * (W : ℝ) + 5 := by
  let S1 := Finset.Ico a (min b (2 ^ W * a)); let S2 := Finset.Ico (max a (b / 2 ^ W)) b
  have hsub : (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ (n < 2 ^ W * a ∨ b ≤ 2 ^ W * n)) ⊆
      S1 ∪ S2 := fun n hn => by
    rcases Finset.mem_filter.mp hn with ⟨hi, _, hlt | hge⟩
    · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1, lt_min (Finset.mem_Ico.mp hi).2 hlt⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨max_le (Finset.mem_Ico.mp hi).1
        ((Nat.div_le_iff_le_mul_add_pred (Nat.pow_pos (by decide : 0 < 2))).mpr (by omega)),
        (Finset.mem_Ico.mp hi).2⟩)
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hS1 : ∑ n ∈ S1, (n : ℝ)⁻¹ ≤ (W : ℝ) + 2 := by
    by_cases h1 : a ≤ min b (2 ^ W * a)
    · have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
      have hlog : Real.log (((min b (2 ^ W * a) : ℕ) : ℝ) / (a : ℝ)) ≤ (W : ℝ) :=
        calc Real.log (((min b (2 ^ W * a) : ℕ) : ℝ) / (a : ℝ)) ≤ Real.log ((2 : ℝ) ^ W) :=
              Real.log_le_log (div_pos (Nat.cast_pos.mpr (by omega)) ha_pos) ((div_le_iff₀ ha_pos).mpr
                (by exact_mod_cast min_le_right b (2 ^ W * a)))
          _ = (W : ℝ) * Real.log 2 := Real.log_pow 2 W
          _ ≤ (W : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) W]
      linarith [sum_Ico_inv_le_log_add ha h1, inv_le_one_of_one_le₀ (by exact_mod_cast ha : (1 : ℝ) ≤ a)]
    · dsimp only [S1]; rw [Finset.Ico_eq_empty_of_le (le_of_not_ge h1), Finset.sum_empty]; positivity
  have hS2 : ∑ n ∈ S2, (n : ℝ)⁻¹ ≤ (W : ℝ) + 3 := by
    let c₀ := max a (b / 2 ^ W)
    by_cases h2 : c₀ ≤ b
    · have hc₀1 : 1 ≤ c₀ := le_trans ha (le_max_left _ _)
      have hc₀_pos : (0 : ℝ) < (c₀ : ℝ) := Nat.cast_pos.mpr hc₀1
      have hdiv : (b : ℝ) / (c₀ : ℝ) ≤ (2 : ℝ) ^ (W + 1) := by
        have hlt : (b : ℝ) < (2 : ℝ) ^ W * ((c₀ : ℝ) + 1) := by
          exact_mod_cast lt_of_lt_of_le (Nat.lt_mul_div_succ b (Nat.pow_pos (by decide)))
            (Nat.mul_le_mul_left _ (by have : b / 2 ^ W ≤ c₀ := le_max_right _ _; omega))
        rw [div_le_iff₀ hc₀_pos, pow_succ']
        nlinarith [show (1 : ℝ) ≤ (c₀ : ℝ) by exact_mod_cast hc₀1, show (0 : ℝ) ≤ (2 : ℝ) ^ W by positivity]
      have hlog : Real.log ((b : ℝ) / (c₀ : ℝ)) ≤ (W : ℝ) + 1 :=
        calc Real.log ((b : ℝ) / (c₀ : ℝ)) ≤ Real.log ((2 : ℝ) ^ (W + 1)) :=
              Real.log_le_log (div_pos (Nat.cast_pos.mpr (by omega)) hc₀_pos) hdiv
          _ = ((W + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (W + 1)
          _ ≤ (W : ℝ) + 1 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) W]
      linarith [sum_Ico_inv_le_log_add hc₀1 h2, inv_le_one_of_one_le₀ (by exact_mod_cast hc₀1 : (1 : ℝ) ≤ c₀)]
    · dsimp only [S2]; rw [Finset.Ico_eq_empty_of_le (le_of_not_ge h2), Finset.sum_empty]; positivity
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹) hsub (fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg n))
  have h2 := Finset.sum_union_inter (f := fun n : ℕ => (n : ℝ)⁻¹) (s₁ := S1) (s₂ := S2)
  have h3 : 0 ≤ ∑ n ∈ S1 ∩ S2, (n : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
  linarith

theorem passOptC_eq_some_find {c B n z : ℕ} (h : passOptC c B n = some z) :
    ∃ hex : ∃ t, (syrOddStepC c)^[t] n ≤ B,
      (syrOddStepC c)^[Nat.find hex] n = z ∧ z ≤ B ∧
      ∀ s < Nat.find hex, B < (syrOddStepC c)^[s] n := by
  classical
  have hex : ∃ t, (syrOddStepC c)^[t] n ≤ B := by
    by_contra hnot; have := (passOptC_eq_none_iff c B n).mpr hnot; rw [this] at h; cases h
  refine ⟨hex, ?_, passOptC_some_le h, fun s hs => not_le.mp (Nat.find_min hex hs)⟩
  unfold passOptC at h; simp only [hex, ↓reduceDIte, Option.some.injEq] at h; exact h

/-! ## 2. Odd-`c` Backward `nBackOfC` Bijection & Interior Forward Coupling -/

theorem fineTupleGood_inv_approx_nBackC {c B z m' : ℕ} {l₁ l₂ : List ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hL : 2 ^ 32 ≤ Nat.log 2 B) (hc_L : 5000 * (Nat.log 2 c + 1) ≤ Nat.log 2 B)
    (hcv : CoarseValidC c B z hc3 l₁) (hm_lo : 1 ≤ m') (hm_hi : m' ≤ tM_max (Nat.log 2 B))
    (hfg : FineTupleGood (Nat.log 2 B) m' l₂)
    (hmod : letI := neZero_three_pow m';
      (mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c (Nat.log 2 B) z l₁ : ℕ) : ZMod (3 ^ m')) =
        syracIterOffset (halfMod3Pow m') l₂) :
    let z_mid := zMidOfC c (Nat.log 2 B) z l₁; let n := nBackOfC c z_mid m' l₂
    1 ≤ n ∧ n % 2 = 1 ∧ (syrHalvingTupleC c m' n).reverse = l₂ ∧ (syrOddStepC c)^[m'] n = z_mid ∧
      3 ^ m' * n + c * syracIterScaledNat l₂.sum l₂ = 2 ^ l₂.sum * z_mid ∧
      passOptC c B n = some z ∧ (∀ s < m' + tk_coarse (Nat.log 2 B), B < (syrOddStepC c)^[s] n) ∧
      2 ^ l₂.sum * z_mid ≤ 2 * 3 ^ m' * n ∧ 3 ^ m' * n ≤ 2 ^ l₂.sum * z_mid ∧
      0 ≤ (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (z_mid : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ∧
      (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (z_mid : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ≤
        (1 / 2 : ℝ) ^ (90 * tt_log (Nat.log 2 B)) * (n : ℝ)⁻¹ := by
  set L := Nat.log 2 B; set k_c := tk_coarse L
  set z_mid := zMidOfC c L z l₁; set n := nBackOfC c z_mid m' l₂
  have hzp := coarseValidC_zMid_props hc_odd hc3 hL hc_L hcv
  have hB_pos : 1 ≤ B := Nat.pos_of_ne_zero (by intro h0; subst h0; exact absurd hL (by decide))
  have hM_le_L : tM_max L ≤ L := by dsimp [tM_max]; have := Nat.mul_div_le L 33; omega
  have hL_pow : L + 2 < 2 ^ tt_log L := by
    dsimp [tt_log]
    exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) (L + 2))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have htt := tt_log_ge_34 hL
  have hsc_lt : syracuseTupleCC c l₂.reverse < 2 ^ l₂.reverse.sum * z_mid := by
    rw [syracuseTupleCC_eq_mul_syracIterScaledNat_reverse, List.reverse_reverse, List.sum_reverse]
    have hsc1 : syracIterScaledNat l₂.sum l₂ ≤ m' * 2 ^ tD0 L * 2 ^ l₂.sum := by
      simpa [hfg.1] using syracIterScaledNat_le_of_prefixGood hfg.2.2.2.1
    have h1 : c * (m' * 2 ^ tD0 L) < z_mid :=
      calc c * (m' * 2 ^ tD0 L) ≤ c * (2 ^ tt_log L * 2 ^ tD0 L) :=
            Nat.mul_le_mul_left c (Nat.mul_le_mul_right _ (by omega))
        _ < c * 2 ^ (2 * tD0 L + 14) := Nat.mul_lt_mul_of_pos_left
            (by rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by dsimp [tD0]; omega)) (by omega)
        _ ≤ c * 2 ^ (2 * tD0 L + 14) * B := Nat.le_mul_of_pos_right _ hB_pos
        _ ≤ z_mid := hzp.2.2.2.2.2.1
    calc c * syracIterScaledNat l₂.sum l₂ ≤ c * (m' * 2 ^ tD0 L) * 2 ^ l₂.sum := by
          have := Nat.mul_le_mul_left c hsc1; linarith
      _ < z_mid * 2 ^ l₂.sum := Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
      _ = _ := by ring
  have hbij := backward_syracuse_bijection_odd_c hc_odd hc3 hm_lo hzp.1 hzp.2.1 l₂.reverse
    (by rw [List.length_reverse, hfg.1]) (fun a ha => hfg.2.1 a (List.mem_reverse.mp ha))
  obtain ⟨u, hu_pos, hu_odd, hu_tup, hu_iter⟩ := hbij.1.mpr ⟨by simpa using hmod, hsc_lt⟩
  have hu_eq : u = n := by
    simpa [syracuseTupleCC_eq_mul_syracIterScaledNat_reverse, n, nBackOfC] using
      hbij.2 u hu_pos hu_odd hu_tup hu_iter
  rw [hu_eq] at hu_pos hu_odd hu_tup hu_iter
  have hu_tup_rev : (syrHalvingTupleC c m' n).reverse = l₂ := by simpa using congrArg List.reverse hu_tup
  have hfwd : 3 ^ m' * n + c * syracIterScaledNat l₂.sum l₂ = 2 ^ l₂.sum * z_mid := by
    have h := forward_syracuse_scaled_eq_odd_c c m' n hu_pos
    rw [hu_tup, hu_iter, List.sum_reverse, syracuseTupleCC_eq_mul_syracIterScaledNat_reverse,
      List.sum_reverse, List.reverse_reverse] at h
    exact h.symm
  have hec := early_clearance_and_inv_approx_odd_c hc_odd hc3 hL hc_L hcv hm_lo hm_hi hfg
    hu_pos hu_tup_rev hu_iter
  have hmin : ∀ s < m' + k_c, B < (syrOddStepC c)^[s] n := fun s hs => by
    by_cases hsm : s < m'
    · exact hec.1 s hsm
    · rw [show s = (s - m') + m' by omega, Function.iterate_add_apply, hu_iter]
      exact hcv.2.2.2.2.2.2 (s - m') (by
        show s - m' < tk_coarse (Nat.log 2 B)
        have hk_eq : tk_coarse (Nat.log 2 B) = k_c := rfl
        omega)
  exact ⟨hu_pos, hu_odd, hu_tup_rev, hu_iter, hfwd, hec.2.1, hmin,
    hec.2.2.1, hec.2.2.2.1, hec.2.2.2.2.1, hec.2.2.2.2.2⟩

theorem interior_pair_forward_odd_c {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {x Y : ℝ} (hx : X₀_stab_c c ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2))
    {z m' : ℕ} {l₁ l₂ : List ℕ} (hcv : CoarseValidC c ⌊x⌋₊ z hc3 l₁)
    (hm_int : m' ∈ InteriorSteps ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊ (zMidOfC c (Nat.log 2 ⌊x⌋₊) z l₁) (Nat.log 2 ⌊x⌋₊))
    (hfg : FineTupleGood (Nat.log 2 ⌊x⌋₊) m' l₂)
    (hmod : letI := neZero_three_pow m';
      (mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c (Nat.log 2 ⌊x⌋₊) z l₁ : ℕ) : ZMod (3 ^ m')) =
        syracIterOffset (halfMod3Pow m') l₂) :
    let L := Nat.log 2 ⌊x⌋₊; let n := nBackOfC c (zMidOfC c L z l₁) m' l₂
    n ∈ oddShell Y α_stab ∧ passOptC c ⌊x⌋₊ n = some z ∧
      (∀ s < m' + tk_coarse L, ⌊x⌋₊ < (syrOddStepC c)^[s] n) ∧
      (syrOddStepC c)^[m'] n = zMidOfC c L z l₁ ∧
      (syrHalvingTupleC c m' n).reverse = l₂ ∧
      0 ≤ (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ∧
      (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ≤
        (1 / 2 : ℝ) ^ (90 * tt_log L) * (n : ℝ)⁻¹ := by
  set B := ⌊x⌋₊; set L := Nat.log 2 B; set a := ⌈Y⌉₊; set b := ⌈Y ^ α_stab⌉₊
  set z_mid := zMidOfC c L z l₁; set n := nBackOfC c z_mid m' l₂
  obtain ⟨hc_L, hL, _, _⟩ := c_shell_log_facts hx
  rcases Finset.mem_filter.mp hm_int with ⟨hm_icc, hlo, hhi⟩
  rcases Finset.mem_Icc.mp hm_icc with ⟨hm_lo1, hm_hi1⟩
  have hres := fineTupleGood_inv_approx_nBackC hc_odd hc3 hL hc_L hcv
    (by omega) (le_trans hm_hi1 (Nat.sub_le _ _)) hfg hmod
  have ha_le_n : a ≤ n := Nat.le_of_mul_le_mul_left (by
    calc 3 ^ m' * 2 ^ (tDelta_S L + 1) * a ≤ 2 ^ (2 * m') * z_mid := hlo
      _ ≤ 2 ^ tDelta_S L * (2 ^ l₂.sum * z_mid) := by
          rw [← mul_assoc, ← pow_add]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by have := hfg.2.2.2.2.1; omega))
      _ ≤ 2 ^ tDelta_S L * (2 * 3 ^ m' * n) := Nat.mul_le_mul_left _ hres.2.2.2.2.2.2.2.1
      _ = 3 ^ m' * 2 ^ (tDelta_S L + 1) * n := by rw [pow_succ']; ring)
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have hn_lt_b : n < b := Nat.lt_of_mul_lt_mul_left (
    calc 3 ^ m' * n ≤ 2 ^ l₂.sum * z_mid := hres.2.2.2.2.2.2.2.2.1
      _ ≤ 2 ^ (2 * m' + tDelta_S L) * z_mid :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hfg.2.2.2.2.2)
      _ < 3 ^ m' * b := hhi)
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha_le_n, hn_lt_b⟩, hres.2.1⟩,
    hres.2.2.2.2.2.1, hres.2.2.2.2.2.2.1, hres.2.2.2.1, hres.2.2.1,
    hres.2.2.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.2.2⟩

/-- **Principal Declaration (`PT #252`, Track `1A-ii` Phase 3):**
Odd-`c` coarse coupling bound (`sum_K_coarseC_le`), interior step cardinality approximation,
and backward `nBackOfC` / `interior_pair_forward_odd_c` coupling for every odd `c ≥ 1, 3 ∤ c`. -/
theorem odd_c_first_passage_coarse_coupling_and_backward_core {c : ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    (∀ B : ℕ, 2 ^ 32 ≤ Nat.log 2 B → 5000 * (Nat.log 2 c + 1) ≤ Nat.log 2 B →
      ∑ z ∈ Finset.Icc 0 B, K_coarseC c B z hc3 ≤ 50 * (tt_log (Nat.log 2 B) : ℝ)) ∧
    (∀ x Y : ℝ, ∀ z : ℕ, ∀ l₁ : List ℕ,
      X₀_stab_c c ≤ x → x ^ α_stab ≤ Y → Y ≤ x ^ (α_stab ^ 2) →
      CoarseValidC c ⌊x⌋₊ z hc3 l₁ →
      |((InteriorSteps ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊ (zMidOfC c (Nat.log 2 ⌊x⌋₊) z l₁)
          (Nat.log 2 ⌊x⌋₊)).card : ℝ) -
          Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) / Real.log (4 / 3)| ≤
        6 * (tDelta_S (Nat.log 2 ⌊x⌋₊) : ℝ) + 5) ∧
    (∀ x Y : ℝ, ∀ z m' : ℕ, ∀ l₁ l₂ : List ℕ,
      X₀_stab_c c ≤ x → x ^ α_stab ≤ Y → Y ≤ x ^ (α_stab ^ 2) →
      CoarseValidC c ⌊x⌋₊ z hc3 l₁ →
      m' ∈ InteriorSteps ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊ (zMidOfC c (Nat.log 2 ⌊x⌋₊) z l₁) (Nat.log 2 ⌊x⌋₊) →
      FineTupleGood (Nat.log 2 ⌊x⌋₊) m' l₂ →
      (letI := neZero_three_pow m';
        (mulOddCEquiv (c : ℤ) m' (by omega)).symm
          ((zMidOfC c (Nat.log 2 ⌊x⌋₊) z l₁ : ℕ) : ZMod (3 ^ m')) =
          syracIterOffset (halfMod3Pow m') l₂) →
      let n := nBackOfC c (zMidOfC c (Nat.log 2 ⌊x⌋₊) z l₁) m' l₂
      n ∈ oddShell Y α_stab ∧ passOptC c ⌊x⌋₊ n = some z ∧
        (syrOddStepC c)^[m'] n = zMidOfC c (Nat.log 2 ⌊x⌋₊) z l₁) :=
  ⟨fun _ hL hc_L => sum_K_coarseC_le hc_odd hc3 hL hc_L,
   fun _ _ _ _ hx hlo hhi hcv => interiorSteps_card_approx_odd_c hc_odd hc3 hx hlo hhi hcv,
   fun _ _ _ _ _ _ hx hlo hhi hcv hm hfg hmod => by
     have h := interior_pair_forward_odd_c hc_odd hc3 hx hlo hhi hcv hm hfg hmod
     exact ⟨h.1, h.2.1, h.2.2.2.1⟩⟩

end
end PostTaoBridge.OddCFirstPassageTrajGoodBackwardCore

/- APAF Bioinformatics | OddCFirstPassageTrajGoodBackwardCore.lean | Approved | 2026-12-26 -/
