/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCFirstPassageTrajGoodBackwardCore

/-!
# Odd-`c` First-Passage Fine Oscillation & Interior Triples (`1A-ii` Phase 4 / `#253`)

Ports `FirstPassageFineOscillation.lean` into `PostTaoBridge` for arbitrary odd `c ≥ 1, 3 ∤ c`,
proving `trajGood_passOptC_backward`, defining `InteriorFineListsC` and `InteriorTriplesC`,
and proving `sum_interiorTriplesC_eq_image`, `shell_hit_sub_interiorTriplesC_le`, and
`tt_log_sq_mul_tq_sqrt_div_le`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCFirstPassageFineOscillationCore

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
open PostTaoBridge.OddCFirstPassageTrajGoodBackwardCore

noncomputable section

/-! ## 1. Backward Extraction from `TrajTupleGood` & `passOptC` -/

private theorem trajGood_passOptC_backward {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {x Y : ℝ} (hx : X₀_stab_c c ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2))
    {n z : ℕ} (hn_shell : n ∈ oddShell Y α_stab) (hpass : passOptC c ⌊x⌋₊ n = some z)
    (htg : TrajTupleGood (Nat.log 2 ⌊x⌋₊) (syrHalvingTupleC c (tM_max (Nat.log 2 ⌊x⌋₊)) n)) :
    let B := ⌊x⌋₊; let L := Nat.log 2 B; let k_c := tk_coarse L
    let a := ⌈Y⌉₊; let b := ⌈Y ^ α_stab⌉₊
    ∃ (l₁ : List ℕ) (m' : ℕ) (l₂ : List ℕ),
      l₁ ∈ GoodCoarseFinsetC c B z hc3 ∧
      k_c + 1 ≤ m' ∧ m' ≤ tM_max L - k_c ∧
      l₂ ∈ boundedLists m' (tK_sum L) ∧ FineTupleGood L m' l₂ ∧
      (letI := neZero_three_pow m';
        (mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) =
          syracIterOffset (halfMod3Pow m') l₂) ∧
      n = nBackOfC c (zMidOfC c L z l₁) m' l₂ ∧
      (syrOddStepC c)^[m'] n = zMidOfC c L z l₁ ∧
      (∀ s < m' + k_c, B < (syrOddStepC c)^[s] n) ∧
      (m' ∉ InteriorSteps a b (zMidOfC c L z l₁) L →
        n < 2 ^ (2 * tDelta_S L + 1) * a ∨ b ≤ 2 ^ (2 * tDelta_S L + 1) * n) := by
  set B := ⌊x⌋₊; set L := Nat.log 2 B; set k_c := tk_coarse L; set M := tM_max L
  set a := ⌈Y⌉₊; set b := ⌈Y ^ α_stab⌉₊; set l := syrHalvingTupleC c M n
  have hx0 : X₀_stab ≤ x := le_trans (X₀_stab_le_X₀_stab_c c) hx
  have hf := two_pow_32_shell_facts hx0 hY_lo hY_hi
  obtain ⟨hc_L, hL, _, _⟩ := c_shell_log_facts hx
  have hB : 2 ^ 32 ≤ B := hf.2.1; have hB_pos : 1 ≤ B := by omega
  have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 (by omega)
  have hB_lt : B < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) B
  have ha_le_n : a ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn_shell).1).1
  have hn_odd : n % 2 = 1 := (Finset.mem_filter.mp hn_shell).2
  have h4 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hx_pos : 0 < x := by linarith
  have hBa : B + 4 ≤ a := by
    have hx02 : (2 : ℝ) ^ 4 ≤ x ^ (α_stab - 1) := by
      calc (2 : ℝ) ^ 4 = ((2 : ℝ) ^ (200 : ℝ)) ^ (1 / 50 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num), show (200 : ℝ) * (1 / 50 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
        _ ≤ x ^ (α_stab - 1) := by
            rw [show α_stab - 1 = (1 / 50 : ℝ) by norm_num [α_stab]]
            exact Real.rpow_le_rpow (by positivity)
              (le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) hx0) (by norm_num)
    have h16x : 16 * x ≤ x ^ α_stab := by
      calc 16 * x = (2 : ℝ) ^ 4 * x ^ (1 : ℝ) := by rw [Real.rpow_one]; norm_num
        _ ≤ x ^ (α_stab - 1) * x ^ (1 : ℝ) := mul_le_mul_of_nonneg_right hx02 (Real.rpow_nonneg hx_pos.le _)
        _ = x ^ α_stab := by rw [← Real.rpow_add hx_pos]; norm_num
    exact_mod_cast (by linarith [Nat.floor_le hx_pos.le, Nat.le_ceil Y] : (B : ℝ) + 4 ≤ (a : ℝ))
  have hn_pos : 1 ≤ n := by omega
  obtain ⟨hex, ht_eq, hz_le, ht_min⟩ := passOptC_eq_some_find hpass
  let t := Nat.find hex
  have ht_le_M : t ≤ M := Nat.find_min' hex
    (iterSyracuseC_le_B_of_sum_ge hx hY_lo hY_hi hn_shell
      (by
        have hs : 2 * M ≤ (syrHalvingTupleC c M n).sum + tDelta_S L := htg.2.2.1.1
        change 2 * tM_max (Nat.log 2 ⌊x⌋₊) - tDelta_S (Nat.log 2 ⌊x⌋₊) ≤ (syrHalvingTupleC c (tM_max (Nat.log 2 ⌊x⌋₊)) n).sum
        dsimp only [B, L, M] at hs; omega))
  have ht_ne0 : t ≠ 0 := by
    intro h0; have h0eq : n = z := by simpa [t, h0] using ht_eq
    omega
  have hΔ1 := tDelta_1_le_div_800 hL
  have hk_le : 200 * k_c ≤ L := by dsimp [k_c, tk_coarse]; exact Nat.mul_div_le L 200
  have ht_gt_2kc : 2 * k_c + 1 ≤ t := by
    by_contra hle
    have hsum_t : (syrHalvingTupleC c t n).sum ≤ 2 * t + 2 * tDelta_1 L := by
      have htup_take : l.take t = syrHalvingTupleC c t n := by
        rw [show l = syrHalvingTupleC c (t + (M - t)) n by
          dsimp [l]; rw [Nat.add_sub_of_le ht_le_M], syrHalvingTupleC_add]
        have hlen : (syrHalvingTupleC c t n).length = t := syrHalvingTupleC_length c t n
        rw [List.take_append_of_le_length hlen.ge, List.take_of_length_le hlen.le]
      rw [← htup_take]
      have htle : t ≤ 2 * tk_coarse L := by change t ≤ 2 * k_c; omega
      exact htg.2.2.2.1 t (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero ht_ne0, htle⟩)
    have h3n_le : 3 ^ t * n ≤ 2 ^ (2 * t + 2 * tDelta_1 L) * B := by
      have hfwd := forward_syracuse_scaled_eq_odd_c c t n hn_pos; rw [ht_eq] at hfwd
      calc 3 ^ t * n ≤ 2 ^ (syrHalvingTupleC c t n).sum * z := by omega
        _ ≤ 2 ^ (2 * t + 2 * tDelta_1 L) * B :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hsum_t) hz_le
    have ha_sq : 2 ^ (L / 50) * B ^ 2 ≤ n ^ 2 := by
      have ha_r : (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) ≤ (a : ℝ) :=
        calc (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) = ((2 : ℝ) ^ (L : ℝ)) ^ α_stab := by
              dsimp [α_stab]; rw [Real.rpow_mul (by norm_num)]
          _ ≤ x ^ α_stab := Real.rpow_le_rpow (by positivity)
              (by rw [Real.rpow_natCast]; exact le_trans (by exact_mod_cast h2L) (Nat.floor_le hx_pos.le))
              (by norm_num [α_stab])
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
      rw [Real.rpow_natCast] at ha_sq_r
      exact le_trans (by exact_mod_cast ha_sq_r : 2 ^ (L / 50) * B ^ 2 ≤ a ^ 2) (Nat.pow_le_pow_left ha_le_n 2)
    have hpow_n : (3 ^ t) ^ 2 * (2 ^ (L / 50) * B ^ 2) ≤ (3 ^ t) ^ 2 * (2 ^ (t + 4 * tDelta_1 L) * B ^ 2) :=
      calc (3 ^ t) ^ 2 * (2 ^ (L / 50) * B ^ 2)
          ≤ (3 ^ t * n) ^ 2 := by rw [mul_pow]; exact Nat.mul_le_mul_left _ ha_sq
        _ ≤ (2 ^ (2 * t)) ^ 2 * 2 ^ (4 * tDelta_1 L) * B ^ 2 := by
            simpa [mul_pow, pow_add, ← pow_mul, show 2 * tDelta_1 L * 2 = 4 * tDelta_1 L by ring]
              using Nat.pow_le_pow_left h3n_le 2
        _ ≤ ((3 ^ t) ^ 2 * 2 ^ t) * 2 ^ (4 * tDelta_1 L) * B ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (nat_two_sq_pow_le t))
        _ = _ := by rw [pow_add]; ring
    have hexp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left hpow_n
        (pow_pos (Nat.pow_pos (by decide : 0 < 3)) 2)) (pow_pos hB_pos 2))
    have h50 := Nat.lt_div_mul_add (by decide : 0 < 50) (a := L)
    have h800 := Nat.mul_div_le L 800
    have hΔ1' : tDelta_1 L ≤ L / 800 := tDelta_1_le_div_800 hL
    have h200 := Nat.mul_div_le L 200
    dsimp [k_c, tk_coarse] at *; omega
  set m' := t - k_c
  have hm_lo : k_c + 1 ≤ m' := by dsimp [m', k_c] at *; omega
  have hm_hi : m' ≤ M - k_c := by dsimp [m', k_c] at *; omega
  have hmk : m' + k_c = t := by dsimp [m', k_c] at *; omega
  have hcf := htg.2.2.2.2 t (Finset.mem_Icc.mpr ⟨ht_gt_2kc, ht_le_M⟩)
  have hl2_eq : l.take m' = syrHalvingTupleC c m' n := by
    have hMeq : M = m' + (M - m') := by dsimp [m']; omega
    rw [show l = syrHalvingTupleC c (m' + (M - m')) n by rw [← hMeq], syrHalvingTupleC_add]
    have hlen : (syrHalvingTupleC c m' n).length = m' := syrHalvingTupleC_length c m' n
    rw [List.take_append_of_le_length hlen.ge, List.take_of_length_le hlen.le]
  have hl1_eq : (l.drop m').take k_c = syrHalvingTupleC c k_c ((syrOddStepC c)^[m'] n) := by
    have hlen : (syrHalvingTupleC c m' n).length = m' := syrHalvingTupleC_length c m' n
    have hlen_kc : (syrHalvingTupleC c k_c ((syrOddStepC c)^[m'] n)).length = k_c :=
      syrHalvingTupleC_length c k_c _
    have hMeq : M = m' + (M - m') := by dsimp [m']; omega
    rw [show l = syrHalvingTupleC c (m' + (M - m')) n by rw [← hMeq], syrHalvingTupleC_add,
      List.drop_append_of_le_length hlen.ge, List.drop_eq_nil_of_le hlen.le, List.nil_append,
      show M - m' = k_c + (M - t) by omega, syrHalvingTupleC_add,
      List.take_append_of_le_length hlen_kc.ge, List.take_of_length_le hlen_kc.le]
  set l₂ := (syrHalvingTupleC c m' n).reverse
  set l₁ := (syrHalvingTupleC c k_c ((syrOddStepC c)^[m'] n)).reverse
  have hcg : CoarseTupleGood L l₁ := by simpa [l₁, hl1_eq, m', k_c] using hcf.1
  have hfg : FineTupleGood L m' l₂ := by simpa [l₂, hl2_eq, m', k_c] using hcf.2
  have hz_odd : z % 2 = 1 := by rw [← ht_eq]; exact syrOddStepC_iter_odd hn_pos hn_odd
  have hprev_gt : B < (syrOddStepC c)^[t - 1] n := ht_min (t - 1) (by omega)
  have hv_mem : v2 (3 * (syrOddStepC c)^[t - 1] n + c) ∈ l := by
    have htake : ∀ u k x, (hk : k < u) →
        (syrHalvingTupleC c u x)[k]'(by simp [hk]) = v2 (3 * (syrOddStepC c)^[k] x + c) := by
      intro u; induction u with
      | zero => intro _ _ hk; omega
      | succ u ih =>
        intro k x hk; cases k with
        | zero => rfl
        | succ k => simp only [syrHalvingTupleC, List.getElem_cons_succ, Function.iterate_succ_apply]; exact ih k _ (by omega)
    rw [← htake M (t - 1) n (by omega)]; exact List.getElem_mem _
  have hjump_B : 3 * B < 2 ^ tD_jump L * z := by
    have hfwd1 := forward_syracuse_scaled_eq_odd_c c 1 ((syrOddStepC c)^[t - 1] n) (syrOddStepC_iter_pos hn_pos)
    rw [show (syrOddStepC c)^[1] ((syrOddStepC c)^[t - 1] n) = z by
      rw [← Function.iterate_add_apply, show 1 + (t - 1) = t by omega]; exact ht_eq,
      show (syrHalvingTupleC c 1 ((syrOddStepC c)^[t - 1] n)).sum = v2 (3 * (syrOddStepC c)^[t - 1] n + c) by
        simp [syrHalvingTupleC]] at hfwd1
    have h3y_le : 3 * (syrOddStepC c)^[t - 1] n ≤ 2 ^ v2 (3 * (syrOddStepC c)^[t - 1] n + c) * z := by
      rw [pow_one] at hfwd1; omega
    calc 3 * B < 3 * (syrOddStepC c)^[t - 1] n := Nat.mul_lt_mul_of_pos_left hprev_gt (by decide)
      _ ≤ 2 ^ v2 (3 * (syrOddStepC c)^[t - 1] n + c) * z := h3y_le
      _ ≤ 2 ^ tD_jump L * z := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide) (htg.2.1 _ hv_mem))
  have hz_pos : 1 ≤ z := by by_contra h0; rw [show z = 0 by omega, mul_zero] at hjump_B; omega
  have hkc_pos : 1 ≤ k_c := by
    have hL_ge : 2 ^ 32 ≤ L := hL
    have h200 := Nat.mul_div_le L 200
    dsimp [k_c, tk_coarse]; omega
  have hbij_kc := backward_syracuse_bijection_odd_c hc_odd hc3 hkc_pos
    hz_pos hz_odd l₁.reverse (by rw [List.length_reverse, hcg.1]) (fun a ha => hcg.2.1 a (List.mem_reverse.mp ha))
  have hzmid_pos : 1 ≤ (syrOddStepC c)^[m'] n := le_trans (by omega : 1 ≤ B + 1) (ht_min m' (by omega))
  have hzmid_odd : ((syrOddStepC c)^[m'] n) % 2 = 1 := syrOddStepC_iter_odd hn_pos hn_odd
  have hkc_iter : (syrOddStepC c)^[k_c] ((syrOddStepC c)^[m'] n) = z := by
    rw [← Function.iterate_add_apply, add_comm, hmk]; exact ht_eq
  have hkc_out := hbij_kc.1.mp ⟨(syrOddStepC c)^[m'] n, hzmid_pos, hzmid_odd, by simp [l₁], hkc_iter⟩
  have hzmid_eq : (syrOddStepC c)^[m'] n = zMidOfC c L z l₁ := by
    simpa [syracuseTupleCC_eq_mul_syracIterScaledNat_reverse, zMidOfC, k_c] using
      hbij_kc.2 _ hzmid_pos hzmid_odd (by simp [l₁]) hkc_iter
  have hcv : CoarseValidC c B z hc3 l₁ :=
    ⟨hz_pos, hz_le, hz_odd, hjump_B, hcg, by simpa using hkc_out.1, fun j hj => by
      have hj' : j < k_c := hj
      rw [← hzmid_eq, ← Function.iterate_add_apply]; exact ht_min (j + m') (by dsimp [m', k_c] at *; omega)⟩
  have hl1_mem : l₁ ∈ GoodCoarseFinsetC c B z hc3 := mem_goodCoarseFinsetC_iff.mpr
    ⟨(boundedLists_mem_iff k_c (tK_sum L) l₁).mpr
      ⟨hcg.1, fun x hx => ⟨hcg.2.1 x hx, le_trans (List.le_sum_of_mem hx) hcg.2.2.1⟩⟩, hcv⟩
  have hzp := coarseValidC_zMid_props hc_odd hc3 hL hc_L hcv
  have hbij_m' := backward_syracuse_bijection_odd_c hc_odd hc3 (by omega : 1 ≤ m')
    hzp.1 hzp.2.1 l₂.reverse (by rw [List.length_reverse, hfg.1]) (fun a ha => hfg.2.1 a (List.mem_reverse.mp ha))
  have hm'_out := hbij_m'.1.mp ⟨n, hn_pos, hn_odd, by simp [l₂], by rw [hzmid_eq]⟩
  have hn_eq : n = nBackOfC c (zMidOfC c L z l₁) m' l₂ := by
    simpa [syracuseTupleCC_eq_mul_syracIterScaledNat_reverse, nBackOfC] using
      hbij_m'.2 n hn_pos hn_odd (by simp [l₂]) (by rw [hzmid_eq])
  have hl2_mem : l₂ ∈ boundedLists m' (tK_sum L) := (boundedLists_mem_iff m' (tK_sum L) l₂).mpr
    ⟨hfg.1, fun x hx => ⟨hfg.2.1 x hx, le_trans (List.le_sum_of_mem hx) hfg.2.2.1⟩⟩
  refine ⟨l₁, m', l₂, hl1_mem, hm_lo, hm_hi, hl2_mem, hfg, by simpa using hm'_out.1, hn_eq, hzmid_eq,
    fun s hs => ht_min s (by
      have hs' : s < m' + k_c := hs; omega), fun hnot_int => ?_⟩
  have hfail : ¬ (3 ^ m' * 2 ^ (tDelta_S L + 1) * a ≤ 2 ^ (2 * m') * zMidOfC c L z l₁ ∧
      2 ^ (2 * m' + tDelta_S L) * zMidOfC c L z l₁ < 3 ^ m' * b) :=
    fun hp => hnot_int (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩, hp⟩)
  have hec := early_clearance_and_inv_approx_odd_c hc_odd hc3 hL hc_L hcv
    (by omega : 1 ≤ m') (le_trans hm_hi (Nat.sub_le _ _)) hfg hn_pos rfl hzmid_eq
  rw [not_and_or, not_le, not_lt] at hfail
  rcases hfail with hlo_lt | hhi_le
  · left; exact Nat.lt_of_mul_lt_mul_left (
      calc 3 ^ m' * n ≤ 2 ^ l₂.sum * zMidOfC c L z l₁ := hec.2.2.2.1
        _ ≤ 2 ^ (2 * m' + tDelta_S L) * zMidOfC c L z l₁ :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hfg.2.2.2.2.2)
        _ = 2 ^ tDelta_S L * (2 ^ (2 * m') * zMidOfC c L z l₁) := by rw [add_comm (2 * m'), pow_add]; ring
        _ < 2 ^ tDelta_S L * (3 ^ m' * 2 ^ (tDelta_S L + 1) * a) :=
            Nat.mul_lt_mul_of_pos_left hlo_lt (Nat.pow_pos (by decide))
        _ = 3 ^ m' * (2 ^ (2 * tDelta_S L + 1) * a) := by
            rw [show 2 ^ (2 * tDelta_S L + 1) = 2 ^ tDelta_S L * 2 ^ (tDelta_S L + 1) by
              rw [← pow_add]; congr 1; omega]; ring)
  · right; exact Nat.le_of_mul_le_mul_left (
      calc 3 ^ m' * b ≤ 2 ^ (2 * m' + tDelta_S L) * zMidOfC c L z l₁ := hhi_le
        _ ≤ 2 ^ (l₂.sum + 2 * tDelta_S L) * zMidOfC c L z l₁ :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by have := hfg.2.2.2.2.1; omega))
        _ = 2 ^ (2 * tDelta_S L) * (2 ^ l₂.sum * zMidOfC c L z l₁) := by
            rw [add_comm l₂.sum, pow_add]; ring
        _ ≤ 2 ^ (2 * tDelta_S L) * (2 * 3 ^ m' * n) := Nat.mul_le_mul_left _ hec.2.2.1
        _ = 3 ^ m' * (2 ^ (2 * tDelta_S L + 1) * n) := by rw [pow_add, pow_one]; ring)
      (Nat.pow_pos (by decide))

/-! ## 2. `InteriorFineListsC`, `InteriorTriplesC`, & Shell Difference Bound -/

def InteriorFineListsC (c B m' z_mid : ℕ) (hc3 : c % 3 ≠ 0) : Finset (List ℕ) :=
  open Classical in
  let L := Nat.log 2 B; letI := neZero_three_pow m'
  (boundedLists m' (tK_sum L)).filter fun l₂ =>
    FineTupleGood L m' l₂ ∧
      (mulOddCEquiv (c : ℤ) m' (by omega)).symm ((z_mid : ℕ) : ZMod (3 ^ m')) =
        syracIterOffset (halfMod3Pow m') l₂

theorem mem_interiorFineListsC_iff {c B m' z_mid : ℕ} {hc3 : c % 3 ≠ 0} {l₂ : List ℕ} :
    l₂ ∈ InteriorFineListsC c B m' z_mid hc3 ↔
      l₂ ∈ boundedLists m' (tK_sum (Nat.log 2 B)) ∧ FineTupleGood (Nat.log 2 B) m' l₂ ∧
        (have := neZero_three_pow m';
          (mulOddCEquiv (c : ℤ) m' (by omega)).symm ((z_mid : ℕ) : ZMod (3 ^ m')) =
            syracIterOffset (halfMod3Pow m') l₂) := by
  classical
  unfold InteriorFineListsC
  simp

def InteriorTriplesC (c B a b z : ℕ) (hc3 : c % 3 ≠ 0) :
    Finset (Σ (_ : List ℕ) (_ : ℕ), List ℕ) :=
  (GoodCoarseFinsetC c B z hc3).sigma fun l₁ =>
    (InteriorSteps a b (zMidOfC c (Nat.log 2 B) z l₁) (Nat.log 2 B)).sigma fun m' =>
      InteriorFineListsC c B m' (zMidOfC c (Nat.log 2 B) z l₁) hc3

private theorem interiorTriplesC_injOn {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {x Y : ℝ} (hx : X₀_stab_c c ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) (z : ℕ) :
    let L := Nat.log 2 ⌊x⌋₊
    Set.InjOn (fun p : Σ (_ : List ℕ) (_ : ℕ), List ℕ =>
      nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2)
      ((InteriorTriplesC c ⌊x⌋₊ ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊ z hc3 : Finset _) : Set _) := by
  intro L p₁ hp₁ p₂ hp₂ heq
  rw [Finset.mem_coe, InteriorTriplesC] at hp₁ hp₂
  rcases Finset.mem_sigma.mp hp₁ with ⟨hl1_1, hp1'⟩
  rcases Finset.mem_sigma.mp hp1' with ⟨hm_1, hl2_1⟩
  rcases Finset.mem_sigma.mp hp₂ with ⟨hl1_2, hp2'⟩
  rcases Finset.mem_sigma.mp hp2' with ⟨hm_2, hl2_2⟩
  obtain ⟨hc_L, hL, _, _⟩ := c_shell_log_facts hx
  have hcv1 := (mem_goodCoarseFinsetC_iff.mp hl1_1).2
  have hcv2 := (mem_goodCoarseFinsetC_iff.mp hl1_2).2
  have hfl1 := mem_interiorFineListsC_iff.mp hl2_1
  have hfl2 := mem_interiorFineListsC_iff.mp hl2_2
  have hf1 := interior_pair_forward_odd_c hc_odd hc3 hx hY_lo hY_hi hcv1 hm_1 hfl1.2.1 hfl1.2.2
  have hf2 := interior_pair_forward_odd_c hc_odd hc3 hx hY_lo hY_hi hcv2 hm_2 hfl2.2.1 hfl2.2.2
  dsimp only at hf1 hf2 heq; rw [← heq] at hf2
  have hm_eq : p₁.2.1 = p₂.2.1 := by
    have hhit1 : (syrOddStepC c)^[p₁.2.1 + tk_coarse L] (nBackOfC c (zMidOfC c L z p₁.1) p₁.2.1 p₁.2.2) ≤ ⌊x⌋₊ := by
      have hzp := coarseValidC_zMid_props hc_odd hc3 hL hc_L hcv1
      rw [add_comm, Function.iterate_add_apply, hf1.2.2.2.1, hzp.2.2.2.1]; exact hcv1.2.1
    have hhit2 : (syrOddStepC c)^[p₂.2.1 + tk_coarse L] (nBackOfC c (zMidOfC c L z p₁.1) p₁.2.1 p₁.2.2) ≤ ⌊x⌋₊ := by
      have hzp := coarseValidC_zMid_props hc_odd hc3 hL hc_L hcv2
      rw [add_comm, Function.iterate_add_apply, hf2.2.2.2.1, hzp.2.2.2.1]; exact hcv2.2.1
    have h1 : p₁.2.1 + tk_coarse L ≤ p₂.2.1 + tk_coarse L := by
      by_contra hgt
      exact absurd hhit2 (not_le_of_gt (hf1.2.2.1 _ (by change p₂.2.1 + tk_coarse L < p₁.2.1 + tk_coarse L; omega)))
    have h2 : p₂.2.1 + tk_coarse L ≤ p₁.2.1 + tk_coarse L := by
      by_contra hgt
      exact absurd hhit1 (not_le_of_gt (hf2.2.2.1 _ (by change p₁.2.1 + tk_coarse L < p₂.2.1 + tk_coarse L; omega)))
    omega
  have hl2_eq : p₁.2.2 = p₂.2.2 := by rw [← hf1.2.2.2.2.1, ← hf2.2.2.2.2.1, hm_eq]
  have hzmid_eq : zMidOfC c L z p₁.1 = zMidOfC c L z p₂.1 := by
    rw [← hf1.2.2.2.1, ← hf2.2.2.2.1, hm_eq]
  have hl1_eq : p₁.1 = p₂.1 := by
    rw [← (coarseValidC_zMid_props hc_odd hc3 hL hc_L hcv1).2.2.1,
      ← (coarseValidC_zMid_props hc_odd hc3 hL hc_L hcv2).2.2.1, hzmid_eq]
  rcases p₁ with ⟨_, ⟨_, _⟩⟩; rcases p₂ with ⟨_, ⟨_, _⟩⟩
  dsimp only at hl1_eq hm_eq hl2_eq; subst hl1_eq; subst hm_eq; subst hl2_eq; rfl

theorem sum_interiorTriplesC_eq_image {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {x Y : ℝ} (hx : X₀_stab_c c ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) (z : ℕ) :
    let B := ⌊x⌋₊; let L := Nat.log 2 B; let a := ⌈Y⌉₊; let b := ⌈Y ^ α_stab⌉₊
    ∑ l₁ ∈ GoodCoarseFinsetC c B z hc3, ∑ m' ∈ InteriorSteps a b (zMidOfC c L z l₁) L,
      ∑ l₂ ∈ InteriorFineListsC c B m' (zMidOfC c L z l₁) hc3,
        (nBackOfC c (zMidOfC c L z l₁) m' l₂ : ℝ)⁻¹ =
      ∑ n ∈ (InteriorTriplesC c B a b z hc3).image
        (fun p => nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2), (n : ℝ)⁻¹ := by
  intro B L a b
  rw [Finset.sum_image (fun p₁ hp₁ p₂ hp₂ heq => interiorTriplesC_injOn hc_odd hc3 hx hY_lo hY_hi z hp₁ hp₂ heq)]
  unfold InteriorTriplesC; rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  symm
  exact Finset.sum_sigma (InteriorSteps a b (zMidOfC c L z l₁) L)
    (fun m' => InteriorFineListsC c B m' (zMidOfC c L z l₁) hc3)
    (fun p => (nBackOfC c (zMidOfC c L z l₁) p.1 p.2 : ℝ)⁻¹)

theorem shell_hit_sub_interiorTriplesC_le {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {x Y : ℝ} (hx : X₀_stab_c c ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    open Classical in
    let B := ⌊x⌋₊; let L := Nat.log 2 B; let M := tM_max L
    let a := ⌈Y⌉₊; let b := ⌈Y ^ α_stab⌉₊
    (∀ z ∈ Finset.Icc 0 B,
      ∑ n ∈ (InteriorTriplesC c B a b z hc3).image
          (fun p => nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2), (n : ℝ)⁻¹ ≤
        ∑ n ∈ (oddShell Y α_stab).filter (fun n => passOptC c B n = some z), (n : ℝ)⁻¹) ∧
    ∑ z ∈ Finset.Icc 0 B,
      |∑ n ∈ (oddShell Y α_stab).filter (fun n => passOptC c B n = some z), (n : ℝ)⁻¹ -
        ∑ n ∈ (InteriorTriplesC c B a b z hc3).image
          (fun p => nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2), (n : ℝ)⁻¹| ≤
      ∑ n ∈ (oddShell Y α_stab).filter (fun n => ¬ TrajTupleGood L (syrHalvingTupleC c M n)), (n : ℝ)⁻¹ +
      ∑ n ∈ (Finset.Ico a b).filter
        (fun n => n % 2 = 1 ∧ (n < 2 ^ (2 * tDelta_S L + 1) * a ∨ b ≤ 2 ^ (2 * tDelta_S L + 1) * n)),
        (n : ℝ)⁻¹ := by
  classical
  intro B L M a b
  let ImZ : ℕ → Finset ℕ := fun z =>
    (InteriorTriplesC c B a b z hc3).image (fun p => nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2)
  let HitZ : ℕ → Finset ℕ := fun z => (oddShell Y α_stab).filter (fun n => passOptC c B n = some z)
  have him_sub : ∀ z, ImZ z ⊆ HitZ z := fun z n hn => by
    rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
    rw [InteriorTriplesC] at hp
    rcases Finset.mem_sigma.mp hp with ⟨hl1, hp'⟩
    rcases Finset.mem_sigma.mp hp' with ⟨hm, hl2⟩
    have hf := interior_pair_forward_odd_c hc_odd hc3 hx hY_lo hY_hi
      (mem_goodCoarseFinsetC_iff.mp hl1).2 hm
      (mem_interiorFineListsC_iff.mp hl2).2.1 (mem_interiorFineListsC_iff.mp hl2).2.2
    exact Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩
  have hle_z : ∀ z ∈ Finset.Icc 0 B, ∑ n ∈ ImZ z, (n : ℝ)⁻¹ ≤ ∑ n ∈ HitZ z, (n : ℝ)⁻¹ :=
    fun z _ => Finset.sum_le_sum_of_subset_of_nonneg (him_sub z) (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  refine ⟨hle_z, ?_⟩
  let BadT := (oddShell Y α_stab).filter (fun n => ¬ TrajTupleGood L (syrHalvingTupleC c M n))
  let Strip := (Finset.Ico a b).filter
    (fun n => n % 2 = 1 ∧ (n < 2 ^ (2 * tDelta_S L + 1) * a ∨ b ≤ 2 ^ (2 * tDelta_S L + 1) * n))
  have hdiff_sub : ∀ z ∈ Finset.Icc 0 B, HitZ z \ ImZ z ⊆ HitZ z ∩ (BadT ∪ Strip) := fun z _ n hn => by
    rcases Finset.mem_sdiff.mp hn with ⟨hn_hit, hn_not_im⟩
    rcases Finset.mem_filter.mp hn_hit with ⟨hn_shell, hpass⟩
    refine Finset.mem_inter.mpr ⟨hn_hit, ?_⟩; rw [Finset.mem_union]
    by_cases htg : TrajTupleGood L (syrHalvingTupleC c M n)
    · right
      obtain ⟨l₁, m', l₂, hl1, _, _, hl2, hfg, hmod, hn_eq, _, _, hstrip⟩ :=
        trajGood_passOptC_backward hc_odd hc3 hx hY_lo hY_hi hn_shell hpass htg
      have hm_not : m' ∉ InteriorSteps a b (zMidOfC c L z l₁) L := fun hm_int => hn_not_im
        (Finset.mem_image.mpr ⟨⟨l₁, ⟨m', l₂⟩⟩, by
          rw [InteriorTriplesC]
          exact Finset.mem_sigma.mpr ⟨hl1, Finset.mem_sigma.mpr ⟨hm_int,
            mem_interiorFineListsC_iff.mpr ⟨hl2, hfg, hmod⟩⟩⟩, hn_eq.symm⟩)
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn_shell).1,
        (Finset.mem_filter.mp hn_shell).2, hstrip hm_not⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨hn_shell, htg⟩)
  have hstep1 : ∑ z ∈ Finset.Icc 0 B, |∑ n ∈ HitZ z, (n : ℝ)⁻¹ - ∑ n ∈ ImZ z, (n : ℝ)⁻¹| ≤
      ∑ z ∈ Finset.Icc 0 B, ∑ n ∈ HitZ z ∩ (BadT ∪ Strip), (n : ℝ)⁻¹ :=
    Finset.sum_le_sum fun z hz => by
      rw [abs_of_nonneg (sub_nonneg.mpr (hle_z z hz)),
        show ∑ n ∈ HitZ z, (n : ℝ)⁻¹ - ∑ n ∈ ImZ z, (n : ℝ)⁻¹ = ∑ n ∈ HitZ z \ ImZ z, (n : ℝ)⁻¹ by
          linarith [Finset.sum_sdiff (him_sub z) (f := fun n : ℕ => (n : ℝ)⁻¹)]]
      exact Finset.sum_le_sum_of_subset_of_nonneg (hdiff_sub z hz) (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  have hdisj : (Finset.Icc 0 B : Set ℕ).PairwiseDisjoint (fun z => HitZ z ∩ (BadT ∪ Strip)) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ hn₁ hn₂ => by
      have hp1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hn₁).1).2
      have hp2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hn₂).1).2
      rw [hp1] at hp2; exact hne (Option.some.inj hp2)
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹)
    (Finset.biUnion_subset.mpr fun z (_ : z ∈ Finset.Icc 0 B) => Finset.inter_subset_right
      (s₁ := HitZ z) (s₂ := BadT ∪ Strip)) (fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [Finset.sum_biUnion hdisj] at h2
  have h3 := Finset.sum_union_inter (f := fun n : ℕ => (n : ℝ)⁻¹) (s₁ := BadT) (s₂ := Strip)
  have h4 : 0 ≤ ∑ n ∈ BadT ∩ Strip, (n : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
  linarith

theorem tt_log_sq_mul_tq_sqrt_div_le {x : ℝ} (hx : X₀_stab ≤ x) :
    let L := Nat.log 2 ⌊x⌋₊
    ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ) ≤ 1024 * (Real.log x) ^ (-c_stab) := by
  intro L; set B := ⌊x⌋₊
  have h4 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hL_ge := (two_pow_32_shell_facts hx (le_rfl : x ^ α_stab ≤ x ^ α_stab)
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab]))).1
  set r := Nat.log 2 L
  have hr_ge : 32 ≤ r := by
    have hlm : Nat.log 2 (2 ^ 32) ≤ Nat.log 2 L := Nat.log_mono_right hL_ge
    have h32 : Nat.log 2 (2 ^ 32) = 32 := Nat.log_pow (by decide) 32
    dsimp [r]; omega
  have hr_pow : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hL_lt : L < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have hlog2 : tt_log L ≤ r + 3 := by
    dsimp [tt_log]
    have hL2 : L + 2 < 2 ^ (r + 2) := by
      have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
      have : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (by omega) 2; omega
    have := (Nat.log_lt_iff_lt_pow (by decide) (by omega : L + 2 ≠ 0)).mpr hL2; omega
  have hsqrt : tq_sqrt L < 2 ^ (r / 2 + 1) := by
    dsimp [tq_sqrt]; refine Nat.sqrt_lt'.mpr ?_
    calc L < 2 ^ (r + 1) := hL_lt
      _ ≤ 2 ^ (2 * (r / 2 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ (r / 2 + 1)) ^ 2 := by rw [Nat.pow_mul']
  have hlin_r8 : ∀ k : ℕ, k + 35 ≤ 4 * 2 ^ (k / 8 + 4) := fun k => by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases lt_or_ge k 8 with hk | hk
      · interval_cases k <;> decide
      · have ih8 := ih (k - 8) (by omega)
        rw [show k / 8 + 4 = ((k - 8) / 8 + 4) + 1 by omega, pow_succ]; omega
  have htt_bd : tt_log L ≤ 2 ^ (r / 8 + 6) := by
    set k := r - 32
    have h1 := hlin_r8 k
    rw [show 4 * 2 ^ (k / 8 + 4) = 2 ^ (k / 8 + 6) by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega] at h1
    exact le_trans (by omega : tt_log L ≤ k + 35) (le_trans h1 (Nat.pow_le_pow_right (by decide) (by omega)))
  have hnat8 : (tt_log L ^ 2 * tq_sqrt L) ^ 8 ≤ (2 ^ 13) ^ 8 * L ^ 6 := by
    have hsq : tt_log L ^ 2 ≤ 2 ^ (r / 4 + 12) :=
      calc tt_log L ^ 2 ≤ (2 ^ (r / 8 + 6)) ^ 2 := Nat.pow_le_pow_left htt_bd 2
        _ = 2 ^ (2 * (r / 8 + 6)) := by rw [← pow_mul, mul_comm (r / 8 + 6) 2]
        _ ≤ 2 ^ (r / 4 + 12) := Nat.pow_le_pow_right (by decide) (by omega)
    calc (tt_log L ^ 2 * tq_sqrt L) ^ 8 ≤ (2 ^ (r / 4 + 12 + (r / 2 + 1))) ^ 8 :=
          Nat.pow_le_pow_left (by rw [pow_add]; exact Nat.mul_le_mul hsq (Nat.le_of_lt hsqrt)) 8
      _ = 2 ^ (8 * (r / 4 + 12 + (r / 2 + 1))) := by rw [← pow_mul, mul_comm _ 8]
      _ ≤ 2 ^ (8 * 13 + 6 * r) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ 13) ^ 8 * (2 ^ r) ^ 6 := by rw [pow_add, ← pow_mul, ← pow_mul, mul_comm 13 8, mul_comm r 6]
      _ ≤ (2 ^ 13) ^ 8 * L ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr_pow 6)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hprod_le : (tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ) ≤ (2 ^ 13 : ℝ) * (L : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hnat8 : ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) ^ (8 : ℕ) ≤
        ((2 ^ 13 : ℝ) ^ 8 * (L : ℝ) ^ (6 : ℕ))) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ 13) 8,
      ← Real.rpow_natCast (L : ℝ) 6, ← Real.rpow_natCast ((tt_log L : ℝ) ^ 2 * _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), ← Real.rpow_mul hL_pos.le] at h1
    have h1' : (tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ) ≤ (2 : ℝ) ^ 13 * (L : ℝ) ^ (3 / 4 : ℝ) := by
      norm_num at h1 ⊢; exact h1
    exact h1'
  have hdiv_le : ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ) ≤ (2 ^ 13 : ℝ) * (L : ℝ) ^ (-1 / 4 : ℝ) :=
    calc ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ)
        ≤ ((2 ^ 13 : ℝ) * (L : ℝ) ^ (3 / 4 : ℝ)) / (L : ℝ) := div_le_div_of_nonneg_right hprod_le hL_pos.le
      _ = (2 ^ 13 : ℝ) * ((L : ℝ) ^ (3 / 4 : ℝ) * (L : ℝ) ^ (-1 : ℝ)) := by
          rw [div_eq_mul_inv, Real.rpow_neg_one]; ring
      _ = (2 ^ 13 : ℝ) * (L : ℝ) ^ (-1 / 4 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
  have h16 : (L : ℝ) ^ (-1 / 8 : ℝ) ≤ (1 / 16 : ℝ) :=
    (Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast hL_ge : ((2 : ℝ) ^ (32 : ℕ)) ≤ (L : ℝ)) (by norm_num)).trans_eq
      (by rw [← Real.rpow_natCast (2 : ℝ) 32, ← Real.rpow_mul (by norm_num)]; norm_num)
  have h512 : (2 ^ 13 : ℝ) * (L : ℝ) ^ (-1 / 4 : ℝ) ≤ 512 * (L : ℝ) ^ (-c_stab) := by
    rw [show (L : ℝ) ^ (-1 / 4 : ℝ) = (L : ℝ) ^ (-1 / 8 : ℝ) * (L : ℝ) ^ (-c_stab) by
      rw [← Real.rpow_add hL_pos]; norm_num [c_stab]]
    nlinarith [mul_le_mul_of_nonneg_right h16 (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ (-c_stab))]
  have hlogx_le : Real.log x ≤ 2 * (L : ℝ) := by
    have hx_lt : x < (2 : ℝ) ^ (L + 1) := by
      have hBp : (B : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by
        exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) B)
      linarith [Nat.lt_floor_add_one x]
    have hl1 := Real.log_le_log (by linarith) hx_lt.le; rw [Real.log_pow] at hl1
    calc Real.log x ≤ ((L + 1 : ℕ) : ℝ) * Real.log 2 := hl1
      _ ≤ (2 * (L : ℝ)) * 1 := mul_le_mul (by exact_mod_cast (by omega : L + 1 ≤ 2 * L))
          (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
          (Real.log_pos (by norm_num)).le (by positivity)
      _ = 2 * (L : ℝ) := mul_one _
  have hmono := Real.rpow_le_rpow_of_nonpos (Real.log_pos (by linarith)) hlogx_le
    (show (-c_stab : ℝ) ≤ 0 by norm_num [c_stab])
  rw [Real.mul_rpow (by norm_num) hL_pos.le] at hmono
  have h2neg : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-c_stab) :=
    (show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num).le.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [c_stab]))
  have hrpow : (L : ℝ) ^ (-c_stab) ≤ 2 * (Real.log x) ^ (-c_stab) := by
    linarith [mul_le_mul_of_nonneg_right h2neg (Real.rpow_nonneg hL_pos.le (-c_stab))]
  linarith

end
end PostTaoBridge.OddCFirstPassageFineOscillationCore

/- APAF Bioinformatics | OddCFirstPassageFineOscillationCore.lean | Approved | 2026-12-26 -/
