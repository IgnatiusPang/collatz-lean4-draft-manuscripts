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
import CollatzSynthesis.FirstPassageCoarseCoupling
import CollatzSynthesis.FirstPassageBadTrajBound
import CollatzSynthesis.FirstPassageInteriorSteps
import CollatzSynthesis.FirstPassageTrajGoodBackward

/-!
# `CollatzSynthesis.FirstPassageFineOscillation`
-/

namespace CollatzSynthesis

open scoped BigOperators
open Filter CollatzLean CollatzAnalytic
noncomputable section

private theorem trajGood_passOpt_backward {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2))
    {n z : ℕ} (hn_shell : n ∈ oddShell Y α_stab)
    (hpass : passOpt ⌊x⌋₊ n = some z)
    (htg : TrajTupleGood (Nat.log 2 ⌊x⌋₊) (syracuseValTuple (tM_max (Nat.log 2 ⌊x⌋₊)) n)) :
    let B := ⌊x⌋₊
    let L := Nat.log 2 B
    let k_c := tk_coarse L
    let a := ⌈Y⌉₊
    let b := ⌈Y ^ α_stab⌉₊
    ∃ (l₁ : List ℕ) (m' : ℕ) (l₂ : List ℕ),
      l₁ ∈ GoodCoarseFinset B z ∧
      k_c + 1 ≤ m' ∧ m' ≤ tM_max L - k_c ∧
      l₂ ∈ boundedLists m' (tK_sum L) ∧
      FineTupleGood L m' l₂ ∧
      (letI := neZero_three_pow m';
        ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = syracIterOffset (halfMod3Pow m') l₂) ∧
      n = nBackOf (zMidOf L z l₁) m' l₂ ∧
      iterSyracuse m' n = zMidOf L z l₁ ∧
      (∀ s < m' + k_c, B < iterSyracuse s n) ∧
      (m' ∉ InteriorSteps a b (zMidOf L z l₁) L →
        n < 2 ^ (2 * tDelta_S L + 1) * a ∨ b ≤ 2 ^ (2 * tDelta_S L + 1) * n) := by
  set B : ℕ := ⌊x⌋₊
  set L : ℕ := Nat.log 2 B
  set k_c : ℕ := tk_coarse L
  set M : ℕ := tM_max L
  set a : ℕ := ⌈Y⌉₊
  set b : ℕ := ⌈Y ^ α_stab⌉₊
  set l : List ℕ := syracuseValTuple M n
  have hf := two_pow_32_shell_facts hx hY_lo hY_hi
  dsimp only at hf
  have hL : 2 ^ 32 ≤ L := hf.1
  have hB : 2 ^ 32 ≤ B := hf.2.1
  have hB_pos : 1 ≤ B := by omega
  have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 (by omega)
  have hB_lt : B < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) B
  have hn_ico := (Finset.mem_filter.mp hn_shell).1
  have hn_odd : n % 2 = 1 := (Finset.mem_filter.mp hn_shell).2
  have ha_le_n : a ≤ n := (Finset.mem_Ico.mp hn_ico).1
  have hn_lt_b : n < b := (Finset.mem_Ico.mp hn_ico).2
  have hBa : B + 4 ≤ a := by
    have ha_ge : Y ≤ (a : ℝ) := Nat.le_ceil Y
    have h4 : (4 : ℝ) ≤ Y - x := by
      have hx_ge : (2 : ℝ) ^ ((2 : ℝ) ^ 33) ≤ x := hx
      have h1 : 16 * x ≤ x ^ α_stab := by
        have h4x : (2 : ℝ) ^ (200 : ℝ) ≤ x := by
          have : (2 : ℝ) ^ (200 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          linarith
        have hx02 : (2 : ℝ) ^ 4 ≤ x ^ (α_stab - 1) := by
          calc (2 : ℝ) ^ 4 = ((2 : ℝ) ^ (200 : ℝ)) ^ (1 / 50 : ℝ) := by
                rw [← Real.rpow_mul (by norm_num), show (200 : ℝ) * (1 / 50 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
            _ ≤ x ^ (α_stab - 1) := by
                rw [show α_stab - 1 = (1 / 50 : ℝ) by norm_num [α_stab]]
                exact Real.rpow_le_rpow (by positivity) h4x (by norm_num)
        have hxpos : 0 < x := by linarith
        calc 16 * x = (2 : ℝ) ^ 4 * x ^ (1 : ℝ) := by rw [Real.rpow_one]; norm_num
          _ ≤ x ^ (α_stab - 1) * x ^ (1 : ℝ) := mul_le_mul_of_nonneg_right hx02 (Real.rpow_nonneg hxpos.le _)
          _ = x ^ α_stab := by rw [← Real.rpow_add hxpos]; norm_num
      have hxge2 : (2 : ℝ) ≤ x := by
        have : (2 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        linarith
      linarith
    have hx0 : 0 ≤ x := le_trans (by dsimp [X₀_stab]; positivity) hx
    have hBr : (B : ℝ) ≤ x := Nat.floor_le hx0
    exact_mod_cast (by linarith : (B : ℝ) + 4 ≤ (a : ℝ))
  have hn_pos : 1 ≤ n := by omega
  obtain ⟨hex, ht_eq, hz_le, ht_min⟩ := passOpt_eq_some_find hpass
  let t : ℕ := Nat.find hex
  have ht_le_M : t ≤ M := by
    refine Nat.find_min' hex ?_
    refine iterSyracuse_le_B_of_sum_ge hx hY_lo hY_hi hn_shell ?_
    have hsum_tg := htg.2.2.1.1
    change 2 * M ≤ (syracuseValTuple M n).sum + tDelta_S L at hsum_tg
    rw [syracuseValTuple_sum] at hsum_tg
    change 2 * M - tDelta_S L ≤ sumSyracuseVal M n
    omega
  have ht_ne0 : t ≠ 0 := by
    intro h0
    have hz0 : n ≤ B := by
      have h00 : iterSyracuse 0 n = n := rfl
      have : iterSyracuse 0 n = z := by simpa [t, h0] using ht_eq
      omega
    omega
  have hΔ1 := tDelta_1_le_div_800 hL
  have hk_le : 200 * k_c ≤ L := by dsimp [k_c, tk_coarse]; exact Nat.mul_div_le L 200
  have ht_gt_2kc : 2 * k_c + 1 ≤ t := by
    by_contra hle
    have ht_lo : 1 ≤ t := by omega
    have ht_hi : t ≤ 2 * k_c := by omega
    have hearly : (l.take t).sum ≤ 2 * t + 2 * tDelta_1 L :=
      htg.2.2.2.1 t (Finset.mem_Icc.mpr ⟨ht_lo, ht_hi⟩)
    have htup_take : l.take t = syracuseValTuple t n := by
      change (syracuseValTuple M n).take t = syracuseValTuple t n
      rw [show M = t + (M - t) by omega, syracuseValTuple_add]
      have hlen : (syracuseValTuple t n).length = t := syracuseValTuple_length t n
      rw [List.take_append_of_le_length hlen.ge, List.take_of_length_le hlen.le]
    have hsum_t : sumSyracuseVal t n ≤ 2 * t + 2 * tDelta_1 L := by
      rw [← syracuseValTuple_sum, ← htup_take]; exact hearly
    have hfwd_t := forward_syracuse_scaled_eq t n
    have h3n_le : 3 ^ t * n ≤ 2 ^ (2 * t + 2 * tDelta_1 L) * B := by
      calc 3 ^ t * n ≤ 3 ^ t * n + syracIterScaledNat (sumSyracuseVal t n) (syracuseValTuple t n).reverse :=
            Nat.le_add_right _ _
        _ = 2 ^ sumSyracuseVal t n * iterSyracuse t n := hfwd_t.symm
        _ = 2 ^ sumSyracuseVal t n * z := by rw [ht_eq]
        _ ≤ 2 ^ (2 * t + 2 * tDelta_1 L) * B :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hsum_t) hz_le
    have h2sq := nat_two_sq_pow_le t
    have ha_sq : 2 ^ (L / 50) * B ^ 2 ≤ n ^ 2 := by
      have ha_r : (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) ≤ (a : ℝ) := by
        have h4_le_X0 : (4 : ℝ) ≤ X₀_stab := by
          dsimp [X₀_stab]
          calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
            _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have hx_pos : 0 < x := by linarith
        have hx_ge : (2 : ℝ) ^ (L : ℝ) ≤ x := by
          rw [Real.rpow_natCast]; exact le_trans (by exact_mod_cast h2L) (Nat.floor_le hx_pos.le)
        calc (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) = ((2 : ℝ) ^ (L : ℝ)) ^ α_stab := by
              dsimp [α_stab]; rw [Real.rpow_mul (by norm_num)]
          _ ≤ x ^ α_stab := Real.rpow_le_rpow (by positivity) hx_ge (by norm_num [α_stab])
          _ ≤ Y := hY_lo
          _ ≤ (a : ℝ) := Nat.le_ceil Y
      have hB_r : (B : ℝ) ≤ (2 : ℝ) ^ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast hB_lt.le
      have hL50 : ((L / 50 : ℕ) : ℝ) + 2 * ((L + 1 : ℕ) : ℝ) ≤ 2 * ((L : ℝ) * (51 / 50)) := by
        have h1 : ((L / 50 : ℕ) : ℝ) ≤ (L : ℝ) / 50 := by
          have : 50 * (L / 50) ≤ L := Nat.mul_div_le L 50
          have : (50 : ℝ) * ((L / 50 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
          linarith
        have hL_ge_r : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        push_cast; linarith
      have ha_sq_r : (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * (B : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := by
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
      have ha2 : 2 ^ (L / 50) * B ^ 2 ≤ a ^ 2 := by exact_mod_cast ha_sq_r
      exact le_trans ha2 (Nat.pow_le_pow_left ha_le_n 2)
    have hpow_n : (3 ^ t) ^ 2 * (2 ^ (L / 50) * B ^ 2) ≤ (3 ^ t) ^ 2 * (2 ^ (t + 4 * tDelta_1 L) * B ^ 2) := by
      calc (3 ^ t) ^ 2 * (2 ^ (L / 50) * B ^ 2)
          ≤ (3 ^ t) ^ 2 * n ^ 2 := Nat.mul_le_mul_left _ ha_sq
        _ = (3 ^ t * n) ^ 2 := (mul_pow _ _ 2).symm
        _ ≤ (2 ^ (2 * t + 2 * tDelta_1 L) * B) ^ 2 := Nat.pow_le_pow_left h3n_le 2
        _ = (2 ^ (2 * t)) ^ 2 * 2 ^ (4 * tDelta_1 L) * B ^ 2 := by
            rw [mul_pow, pow_add, mul_pow, ← pow_mul 2 (2 * tDelta_1 L) 2,
              show 2 * tDelta_1 L * 2 = 4 * tDelta_1 L by ring]
        _ ≤ ((3 ^ t) ^ 2 * 2 ^ t) * 2 ^ (4 * tDelta_1 L) * B ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2sq)
        _ = (3 ^ t) ^ 2 * (2 ^ (t + 4 * tDelta_1 L) * B ^ 2) := by rw [pow_add]; ring
    have hpow_B : 2 ^ (L / 50) * B ^ 2 ≤ 2 ^ (t + 4 * tDelta_1 L) * B ^ 2 :=
      Nat.le_of_mul_le_mul_left hpow_n (pow_pos (Nat.pow_pos (by decide : 0 < 3)) 2)
    have hpow_exp : 2 ^ (L / 50) ≤ 2 ^ (t + 4 * tDelta_1 L) :=
      Nat.le_of_mul_le_mul_right hpow_B (pow_pos hB_pos 2)
    have hexp_le : L / 50 ≤ t + 4 * tDelta_1 L :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_exp
    have hL50 : L ≤ 50 * (L / 50) + 49 := by
      have := Nat.lt_div_mul_add (by decide : 0 < 50) (a := L); omega
    omega
  set m' : ℕ := t - k_c
  have hm_lo : k_c + 1 ≤ m' := by omega
  have hm_hi : m' ≤ M - k_c := by omega
  have hmk : m' + k_c = t := by omega
  have ht_mem : t ∈ Finset.Icc (2 * k_c + 1) M := Finset.mem_Icc.mpr ⟨ht_gt_2kc, ht_le_M⟩
  have hcf := htg.2.2.2.2 t ht_mem
  have hl2_eq : (l.take m').reverse = (syracuseValTuple m' n).reverse := by
    congr 1
    change (syracuseValTuple M n).take m' = syracuseValTuple m' n
    rw [show M = m' + (M - m') by omega, syracuseValTuple_add]
    have hlen : (syracuseValTuple m' n).length = m' := syracuseValTuple_length m' n
    rw [List.take_append_of_le_length hlen.ge, List.take_of_length_le hlen.le]
  have hl1_eq : ((l.drop m').take k_c).reverse = (syracuseValTuple k_c (iterSyracuse m' n)).reverse := by
    congr 1
    change ((syracuseValTuple M n).drop m').take k_c = syracuseValTuple k_c (iterSyracuse m' n)
    have hlen : (syracuseValTuple m' n).length = m' := syracuseValTuple_length m' n
    have hlen_kc : (syracuseValTuple k_c (iterSyracuse m' n)).length = k_c := syracuseValTuple_length k_c _
    rw [show M = m' + (M - m') by omega, syracuseValTuple_add,
      List.drop_append_of_le_length hlen.ge, List.drop_eq_nil_of_le hlen.le, List.nil_append]
    rw [show M - m' = k_c + (M - t) by omega, syracuseValTuple_add,
      List.take_append_of_le_length hlen_kc.ge, List.take_of_length_le hlen_kc.le]
  set l₂ : List ℕ := (syracuseValTuple m' n).reverse
  set l₁ : List ℕ := (syracuseValTuple k_c (iterSyracuse m' n)).reverse
  have hcg : CoarseTupleGood L l₁ := by simpa [l₁, hl1_eq, m', k_c] using hcf.1
  have hfg : FineTupleGood L m' l₂ := by simpa [l₂, hl2_eq, m', k_c] using hcf.2
  have hz_odd : z % 2 = 1 := by
    rw [← ht_eq]; exact iterSyracuse_odd_local t n hn_odd
  have hprev_gt : B < iterSyracuse (t - 1) n := ht_min (t - 1) (by omega)
  have hv_mem : val2 (3 * iterSyracuse (t - 1) n + 1) ∈ l := by
    have ht_lt_M : t - 1 < M := by omega
    have htake : ∀ u k x, (hk : k < u) →
        (syracuseValTuple u x)[k]'(by simp [syracuseValTuple_length, hk]) =
          val2 (3 * iterSyracuse k x + 1) := by
      intro u
      induction u with
      | zero => intro k x hk; omega
      | succ u ih =>
        intro k x hk
        cases k with
        | zero => rfl
        | succ k =>
          simp only [syracuseValTuple, List.getElem_cons_succ, iterSyracuse]
          exact ih k (syracuseStep x) (by omega)
    have hval_eq : l[t - 1]'(by simp [l, syracuseValTuple_length, ht_lt_M]) =
        val2 (3 * iterSyracuse (t - 1) n + 1) := htake M (t - 1) n ht_lt_M
    rw [← hval_eq]
    exact List.getElem_mem _
  have hv_le_D : val2 (3 * iterSyracuse (t - 1) n + 1) ≤ tD_jump L := htg.2.1 _ hv_mem
  have hjump_B : 3 * B < 2 ^ tD_jump L * z := by
    have hfwd1 := forward_syracuse_scaled_eq 1 (iterSyracuse (t - 1) n)
    have hsum1 : sumSyracuseVal 1 (iterSyracuse (t - 1) n) = val2 (3 * iterSyracuse (t - 1) n + 1) := by
      rw [← syracuseValTuple_sum]; rfl
    have hiter1 : iterSyracuse 1 (iterSyracuse (t - 1) n) = z := by
      rw [← iterSyracuse_add, show t - 1 + 1 = t by omega]; exact ht_eq
    rw [hsum1, hiter1] at hfwd1
    have h3y_le : 3 * iterSyracuse (t - 1) n ≤ 2 ^ val2 (3 * iterSyracuse (t - 1) n + 1) * z := by
      calc 3 * iterSyracuse (t - 1) n
          ≤ 3 ^ 1 * iterSyracuse (t - 1) n + syracIterScaledNat (val2 (3 * iterSyracuse (t - 1) n + 1))
              (syracuseValTuple 1 (iterSyracuse (t - 1) n)).reverse := by
            rw [pow_one]; exact Nat.le_add_right _ _
        _ = 2 ^ val2 (3 * iterSyracuse (t - 1) n + 1) * z := hfwd1.symm
    have hz_pos : 1 ≤ z := by
      by_contra hz0
      have : z = 0 := by omega
      rw [this, mul_zero] at h3y_le; omega
    calc 3 * B < 3 * iterSyracuse (t - 1) n := Nat.mul_lt_mul_of_pos_left hprev_gt (by decide)
      _ ≤ 2 ^ val2 (3 * iterSyracuse (t - 1) n + 1) * z := h3y_le
      _ ≤ 2 ^ tD_jump L * z :=
          Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide) hv_le_D)
  have hz_pos : 1 ≤ z := by
    by_contra hz0
    have : z = 0 := by omega
    rw [this, mul_zero] at hjump_B; omega
  have hk_c_pos : 1 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
  have hbij_kc := backward_syracuse_bijection hk_c_pos hz_pos hz_odd l₁ hcg.1 hcg.2.1
  have hzmid_pos : 1 ≤ iterSyracuse m' n := by
    calc 1 ≤ B + 1 := by omega
      _ ≤ iterSyracuse m' n := ht_min m' (by omega)
  have hzmid_odd : iterSyracuse m' n % 2 = 1 := iterSyracuse_odd_local m' n hn_odd
  have hkc_iter : iterSyracuse k_c (iterSyracuse m' n) = z := by
    rw [← iterSyracuse_add, hmk]; exact ht_eq
  have hbij_kc_out := hbij_kc.1.mp ⟨iterSyracuse m' n, hzmid_pos, hzmid_odd, rfl, hkc_iter⟩
  have hzmid_eq : iterSyracuse m' n = zMidOf L z l₁ :=
    hbij_kc.2 (iterSyracuse m' n) hzmid_pos hzmid_odd rfl hkc_iter
  have hcv : CoarseValid B z l₁ := by
    refine ⟨hz_pos, hz_le, hz_odd, hjump_B, hcg, hbij_kc_out.1, fun j hj => ?_⟩
    dsimp only [L] at hzmid_eq
    rw [← hzmid_eq, ← iterSyracuse_add, add_comm m' j]
    exact ht_min (j + m') (by dsimp only [k_c, L] at hmk; omega)
  have hl1_mem : l₁ ∈ GoodCoarseFinset B z :=
    mem_goodCoarseFinset_iff.mpr ⟨(boundedLists_mem_iff k_c (tK_sum L) l₁).mpr
      ⟨hcg.1, fun x hx => ⟨hcg.2.1 x hx, le_trans (List.le_sum_of_mem hx) hcg.2.2.1⟩⟩, hcv⟩
  have hzp := coarseValid_zMid_props hL hcv
  dsimp only at hzp
  have hm'_pos : 1 ≤ m' := by omega
  have hbij_m' := backward_syracuse_bijection hm'_pos hzp.1 hzp.2.1 l₂ hfg.1 hfg.2.1
  have hbij_m'_out := hbij_m'.1.mp ⟨n, hn_pos, hn_odd, rfl, hzmid_eq⟩
  have hn_eq : n = nBackOf (zMidOf L z l₁) m' l₂ :=
    hbij_m'.2 n hn_pos hn_odd rfl hzmid_eq
  have hl2_mem : l₂ ∈ boundedLists m' (tK_sum L) :=
    (boundedLists_mem_iff m' (tK_sum L) l₂).mpr
      ⟨hfg.1, fun x hx => ⟨hfg.2.1 x hx, le_trans (List.le_sum_of_mem hx) hfg.2.2.1⟩⟩
  refine ⟨l₁, m', l₂, hl1_mem, hm_lo, hm_hi, hl2_mem, hfg, hbij_m'_out.1,
    hn_eq, hzmid_eq,
    fun s hs => ht_min s (by dsimp only [k_c, L] at hmk; omega), fun hnot_int => ?_⟩
  have hm_icc : m' ∈ Finset.Icc (k_c + 1) (M - k_c) := Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩
  have hfail : ¬ (3 ^ m' * 2 ^ (tDelta_S L + 1) * a ≤ 2 ^ (2 * m') * zMidOf L z l₁ ∧
      2 ^ (2 * m' + tDelta_S L) * zMidOf L z l₁ < 3 ^ m' * b) := by
    intro hpair
    exact hnot_int (Finset.mem_filter.mpr ⟨hm_icc, hpair⟩)
  have hM_ge : m' ≤ M := by omega
  have hec := early_clearance_and_inv_approx hL hcv hm'_pos hM_ge hfg hn_pos hn_odd rfl hzmid_eq
  have h2zm : 2 ^ l₂.sum * zMidOf L z l₁ ≤ 2 * 3 ^ m' * n := hec.2.2.1
  have h3mn : 3 ^ m' * n ≤ 2 ^ l₂.sum * zMidOf L z l₁ := hec.2.2.2.1
  have hsum_lo : 2 * m' ≤ l₂.sum + tDelta_S L := hfg.2.2.2.2.1
  have hsum_hi : l₂.sum ≤ 2 * m' + tDelta_S L := hfg.2.2.2.2.2
  rw [not_and_or, not_le, not_lt] at hfail
  rcases hfail with hlo_lt | hhi_le
  · left
    have hpow_lt : 3 ^ m' * n < 3 ^ m' * (2 ^ (2 * tDelta_S L + 1) * a) := by
      calc 3 ^ m' * n ≤ 2 ^ l₂.sum * zMidOf L z l₁ := h3mn
        _ ≤ 2 ^ (2 * m' + tDelta_S L) * zMidOf L z l₁ :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hsum_hi)
        _ = 2 ^ tDelta_S L * (2 ^ (2 * m') * zMidOf L z l₁) := by rw [add_comm (2 * m'), pow_add]; ring
        _ < 2 ^ tDelta_S L * (3 ^ m' * 2 ^ (tDelta_S L + 1) * a) :=
            Nat.mul_lt_mul_of_pos_left hlo_lt (Nat.pow_pos (by decide))
        _ = 3 ^ m' * ((2 ^ tDelta_S L * 2 ^ (tDelta_S L + 1)) * a) := by ring
        _ = 3 ^ m' * (2 ^ (2 * tDelta_S L + 1) * a) := by
            rw [← pow_add, show tDelta_S L + (tDelta_S L + 1) = 2 * tDelta_S L + 1 by omega]
    exact Nat.lt_of_mul_lt_mul_left hpow_lt
  · right
    have hpow_le : 3 ^ m' * b ≤ 3 ^ m' * (2 ^ (2 * tDelta_S L + 1) * n) := by
      calc 3 ^ m' * b ≤ 2 ^ (2 * m' + tDelta_S L) * zMidOf L z l₁ := hhi_le
        _ ≤ 2 ^ (l₂.sum + 2 * tDelta_S L) * zMidOf L z l₁ :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 2 ^ (2 * tDelta_S L) * (2 ^ l₂.sum * zMidOf L z l₁) := by
            rw [add_comm l₂.sum, pow_add]; ring
        _ ≤ 2 ^ (2 * tDelta_S L) * (2 * 3 ^ m' * n) := Nat.mul_le_mul_left _ h2zm
        _ = 3 ^ m' * ((2 ^ (2 * tDelta_S L) * 2) * n) := by ring
        _ = 3 ^ m' * (2 ^ (2 * tDelta_S L + 1) * n) := by rw [pow_add, pow_one]
    exact Nat.le_of_mul_le_mul_left hpow_le (Nat.pow_pos (by decide))

def InteriorFineLists (B m' z_mid : ℕ) : Finset (List ℕ) :=
  open Classical in
  let L := Nat.log 2 B
  letI := neZero_three_pow m'
  (boundedLists m' (tK_sum L)).filter
    (fun l₂ => FineTupleGood L m' l₂ ∧
      ((z_mid : ℕ) : ZMod (3 ^ m')) = syracIterOffset (halfMod3Pow m') l₂)

theorem mem_interiorFineLists_iff {B m' z_mid : ℕ} {l₂ : List ℕ} :
    l₂ ∈ InteriorFineLists B m' z_mid ↔
      l₂ ∈ boundedLists m' (tK_sum (Nat.log 2 B)) ∧
        FineTupleGood (Nat.log 2 B) m' l₂ ∧
        (have := neZero_three_pow m';
          ((z_mid : ℕ) : ZMod (3 ^ m')) = syracIterOffset (halfMod3Pow m') l₂) := by
  classical
  unfold InteriorFineLists
  simp

def InteriorTriples (B a b z : ℕ) : Finset (Σ (_ : List ℕ) (_ : ℕ), List ℕ) :=
  (GoodCoarseFinset B z).sigma fun l₁ =>
    (InteriorSteps a b (zMidOf (Nat.log 2 B) z l₁) (Nat.log 2 B)).sigma fun m' =>
      InteriorFineLists B m' (zMidOf (Nat.log 2 B) z l₁)

private theorem interiorTriples_injOn {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) (z : ℕ) :
    let L := Nat.log 2 ⌊x⌋₊
    Set.InjOn
      (fun p : Σ (_ : List ℕ) (_ : ℕ), List ℕ =>
        nBackOf (zMidOf L z p.1) p.2.1 p.2.2)
      ((InteriorTriples ⌊x⌋₊ ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊ z : Finset (Σ (_ : List ℕ) (_ : ℕ), List ℕ)) : Set _) := by
  intro L p₁ hp₁ p₂ hp₂ heq
  rw [Finset.mem_coe, InteriorTriples] at hp₁ hp₂
  rcases Finset.mem_sigma.mp hp₁ with ⟨hl1_1, hp1'⟩
  rcases Finset.mem_sigma.mp hp1' with ⟨hm_1, hl2_1⟩
  rcases Finset.mem_sigma.mp hp₂ with ⟨hl1_2, hp2'⟩
  rcases Finset.mem_sigma.mp hp2' with ⟨hm_2, hl2_2⟩
  have hcv1 := (mem_goodCoarseFinset_iff.mp hl1_1).2
  have hcv2 := (mem_goodCoarseFinset_iff.mp hl1_2).2
  have hfl1 := mem_interiorFineLists_iff.mp hl2_1
  have hfl2 := mem_interiorFineLists_iff.mp hl2_2
  have hf1 := interior_pair_forward hx hY_lo hY_hi hcv1 hm_1 hfl1.2.1 hfl1.2.2
  have hf2 := interior_pair_forward hx hY_lo hY_hi hcv2 hm_2 hfl2.2.1 hfl2.2.2
  dsimp only at hf1 hf2 heq
  rw [← heq] at hf2
  set n := nBackOf (zMidOf L z p₁.1) p₁.2.1 p₁.2.2
  have hm_eq : p₁.2.1 = p₂.2.1 := by
    have ht1 : ∀ s < p₁.2.1 + tk_coarse L, ⌊x⌋₊ < iterSyracuse s n := hf1.2.2.1
    have ht2 : ∀ s < p₂.2.1 + tk_coarse L, ⌊x⌋₊ < iterSyracuse s n := hf2.2.2.1
    have hhit1 : iterSyracuse (p₁.2.1 + tk_coarse L) n ≤ ⌊x⌋₊ := by
      have hzp := coarseValid_zMid_props (two_pow_32_shell_facts hx hY_lo hY_hi).1 hcv1
      rw [iterSyracuse_add, hf1.2.2.2.1, hzp.2.2.2.1]; exact hcv1.2.1
    have hhit2 : iterSyracuse (p₂.2.1 + tk_coarse L) n ≤ ⌊x⌋₊ := by
      have hzp := coarseValid_zMid_props (two_pow_32_shell_facts hx hY_lo hY_hi).1 hcv2
      rw [iterSyracuse_add, hf2.2.2.2.1, hzp.2.2.2.1]; exact hcv2.2.1
    have hle1 : p₁.2.1 + tk_coarse L ≤ p₂.2.1 + tk_coarse L := by
      by_contra hgt; exact absurd hhit2 (not_le_of_gt (ht1 _ (by omega)))
    have hle2 : p₂.2.1 + tk_coarse L ≤ p₁.2.1 + tk_coarse L := by
      by_contra hgt; exact absurd hhit1 (not_le_of_gt (ht2 _ (by omega)))
    omega
  have hl2_eq : p₁.2.2 = p₂.2.2 := by
    rw [← hf1.2.2.2.2.1, ← hf2.2.2.2.2.1, hm_eq]
  have hzmid_eq : zMidOf L z p₁.1 = zMidOf L z p₂.1 := by
    rw [← hf1.2.2.2.1, ← hf2.2.2.2.1, hm_eq]
  have hl1_eq : p₁.1 = p₂.1 := by
    have hzp1 := coarseValid_zMid_props (two_pow_32_shell_facts hx hY_lo hY_hi).1 hcv1
    have hzp2 := coarseValid_zMid_props (two_pow_32_shell_facts hx hY_lo hY_hi).1 hcv2
    rw [← hzp1.2.2.1, ← hzp2.2.2.1, hzmid_eq]
  rcases p₁ with ⟨l1a, ⟨m1a, l2a⟩⟩
  rcases p₂ with ⟨l1b, ⟨m1b, l2b⟩⟩
  dsimp only at hl1_eq hm_eq hl2_eq
  subst hl1_eq; subst hm_eq; subst hl2_eq; rfl

theorem sum_interiorTriples_eq_image {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) (z : ℕ) :
    let B := ⌊x⌋₊
    let L := Nat.log 2 B
    let a := ⌈Y⌉₊
    let b := ⌈Y ^ α_stab⌉₊
    ∑ l₁ ∈ GoodCoarseFinset B z, ∑ m' ∈ InteriorSteps a b (zMidOf L z l₁) L,
      ∑ l₂ ∈ InteriorFineLists B m' (zMidOf L z l₁), (nBackOf (zMidOf L z l₁) m' l₂ : ℝ)⁻¹ =
      ∑ n ∈ (InteriorTriples B a b z).image (fun p => nBackOf (zMidOf L z p.1) p.2.1 p.2.2), (n : ℝ)⁻¹ := by
  intro B L a b
  have himg := Finset.sum_image (f := fun n : ℕ => (n : ℝ)⁻¹)
    (s := InteriorTriples B a b z) (g := fun p => nBackOf (zMidOf L z p.1) p.2.1 p.2.2)
    (fun p₁ hp₁ p₂ hp₂ heq => interiorTriples_injOn hx hY_lo hY_hi z hp₁ hp₂ heq)
  rw [himg]
  unfold InteriorTriples
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  rw [Finset.sum_sigma]

theorem shell_hit_sub_interiorTriples_le {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    open Classical in
    let B := ⌊x⌋₊
    let L := Nat.log 2 B
    let M := tM_max L
    let a := ⌈Y⌉₊
    let b := ⌈Y ^ α_stab⌉₊
    (∀ z ∈ Finset.Icc 0 B,
      ∑ n ∈ (InteriorTriples B a b z).image (fun p => nBackOf (zMidOf L z p.1) p.2.1 p.2.2), (n : ℝ)⁻¹ ≤
        ∑ n ∈ (oddShell Y α_stab).filter (fun n => passOpt B n = some z), (n : ℝ)⁻¹) ∧
    ∑ z ∈ Finset.Icc 0 B,
      |∑ n ∈ (oddShell Y α_stab).filter (fun n => passOpt B n = some z), (n : ℝ)⁻¹ -
        ∑ n ∈ (InteriorTriples B a b z).image (fun p => nBackOf (zMidOf L z p.1) p.2.1 p.2.2), (n : ℝ)⁻¹| ≤
      ∑ n ∈ (oddShell Y α_stab).filter (fun n => ¬ TrajTupleGood L (syracuseValTuple M n)), (n : ℝ)⁻¹ +
      ∑ n ∈ (Finset.Ico a b).filter
        (fun n => n % 2 = 1 ∧ (n < 2 ^ (2 * tDelta_S L + 1) * a ∨ b ≤ 2 ^ (2 * tDelta_S L + 1) * n)),
        (n : ℝ)⁻¹ := by
  classical
  intro B L M a b
  let ImZ : ℕ → Finset ℕ := fun z =>
    (InteriorTriples B a b z).image (fun p => nBackOf (zMidOf L z p.1) p.2.1 p.2.2)
  let HitZ : ℕ → Finset ℕ := fun z => (oddShell Y α_stab).filter (fun n => passOpt B n = some z)
  have him_sub : ∀ z, ImZ z ⊆ HitZ z := by
    intro z n hn
    rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
    rw [InteriorTriples] at hp
    rcases Finset.mem_sigma.mp hp with ⟨hl1, hp'⟩
    rcases Finset.mem_sigma.mp hp' with ⟨hm, hl2⟩
    have hcv := (mem_goodCoarseFinset_iff.mp hl1).2
    have hfl := mem_interiorFineLists_iff.mp hl2
    have hf := interior_pair_forward hx hY_lo hY_hi hcv hm hfl.2.1 hfl.2.2
    exact Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩
  have hle_z : ∀ z ∈ Finset.Icc 0 B, ∑ n ∈ ImZ z, (n : ℝ)⁻¹ ≤ ∑ n ∈ HitZ z, (n : ℝ)⁻¹ :=
    fun z _ => Finset.sum_le_sum_of_subset_of_nonneg (him_sub z) (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  refine ⟨hle_z, ?_⟩
  let BadT := (oddShell Y α_stab).filter (fun n => ¬ TrajTupleGood L (syracuseValTuple M n))
  let Strip := (Finset.Ico a b).filter
    (fun n => n % 2 = 1 ∧ (n < 2 ^ (2 * tDelta_S L + 1) * a ∨ b ≤ 2 ^ (2 * tDelta_S L + 1) * n))
  have hdiff_sub : ∀ z ∈ Finset.Icc 0 B, HitZ z \ ImZ z ⊆ HitZ z ∩ (BadT ∪ Strip) := by
    intro z _ n hn
    rcases Finset.mem_sdiff.mp hn with ⟨hn_hit, hn_not_im⟩
    rcases Finset.mem_filter.mp hn_hit with ⟨hn_shell, hpass⟩
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hn_shell, hpass⟩, ?_⟩
    rw [Finset.mem_union]
    by_cases htg : TrajTupleGood L (syracuseValTuple M n)
    · right
      obtain ⟨l₁, m', l₂, hl1, _, _, hl2, hfg, hmod, hn_eq, _, _, hstrip⟩ :=
        trajGood_passOpt_backward hx hY_lo hY_hi hn_shell hpass htg
      have hm_not_int : m' ∉ InteriorSteps a b (zMidOf L z l₁) L := by
        intro hm_int
        apply hn_not_im
        refine Finset.mem_image.mpr ⟨⟨l₁, ⟨m', l₂⟩⟩, ?_, hn_eq.symm⟩
        rw [InteriorTriples]
        exact Finset.mem_sigma.mpr ⟨hl1, Finset.mem_sigma.mpr ⟨hm_int,
          mem_interiorFineLists_iff.mpr ⟨hl2, hfg, hmod⟩⟩⟩
      have hn_parts := Finset.mem_filter.mp hn_shell
      exact Finset.mem_filter.mpr ⟨hn_parts.1, hn_parts.2, hstrip hm_not_int⟩
    · left; exact Finset.mem_filter.mpr ⟨hn_shell, htg⟩
  have hterm_eq : ∀ z ∈ Finset.Icc 0 B,
      |∑ n ∈ HitZ z, (n : ℝ)⁻¹ - ∑ n ∈ ImZ z, (n : ℝ)⁻¹| = ∑ n ∈ HitZ z \ ImZ z, (n : ℝ)⁻¹ := by
    intro z hz
    rw [abs_of_nonneg (sub_nonneg.mpr (hle_z z hz))]
    have hsdiff := Finset.sum_sdiff (him_sub z) (f := fun n : ℕ => (n : ℝ)⁻¹)
    linarith
  have hstep1 : ∑ z ∈ Finset.Icc 0 B, |∑ n ∈ HitZ z, (n : ℝ)⁻¹ - ∑ n ∈ ImZ z, (n : ℝ)⁻¹| ≤
      ∑ z ∈ Finset.Icc 0 B, ∑ n ∈ HitZ z ∩ (BadT ∪ Strip), (n : ℝ)⁻¹ := by
    refine Finset.sum_le_sum fun z hz => ?_
    rw [hterm_eq z hz]
    exact Finset.sum_le_sum_of_subset_of_nonneg (hdiff_sub z hz)
      (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  have hdisj_eq : ∑ z ∈ Finset.Icc 0 B, ∑ n ∈ HitZ z ∩ (BadT ∪ Strip), (n : ℝ)⁻¹ ≤
      ∑ n ∈ BadT ∪ Strip, (n : ℝ)⁻¹ := by
    have hdisj : (Finset.Icc 0 B : Set ℕ).PairwiseDisjoint (fun z => HitZ z ∩ (BadT ∪ Strip)) := by
      intro z₁ _ z₂ _ hne
      refine Finset.disjoint_left.mpr fun n hn₁ hn₂ => ?_
      have hp1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hn₁).1).2
      have hp2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hn₂).1).2
      rw [hp1] at hp2
      exact hne (Option.some.inj hp2)
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
      (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  have hunion_le : ∑ n ∈ BadT ∪ Strip, (n : ℝ)⁻¹ ≤ ∑ n ∈ BadT, (n : ℝ)⁻¹ + ∑ n ∈ Strip, (n : ℝ)⁻¹ := by
    have := Finset.sum_union_inter (f := fun n : ℕ => (n : ℝ)⁻¹) (s₁ := BadT) (s₂ := Strip)
    have hinter : 0 ≤ ∑ n ∈ BadT ∩ Strip, (n : ℝ)⁻¹ :=
      Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
    linarith
  exact le_trans hstep1 (le_trans hdisj_eq hunion_le)

theorem tt_log_sq_mul_tq_sqrt_div_le {x : ℝ} (hx : X₀_stab ≤ x) :
    let L : ℕ := Nat.log 2 ⌊x⌋₊
    ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ) ≤ 1024 * (Real.log x) ^ (-c_stab) := by
  intro L
  set B : ℕ := ⌊x⌋₊
  have h4_le_X0 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h1x : 1 ≤ x := by linarith
  have hf := two_pow_32_shell_facts hx (le_rfl : x ^ α_stab ≤ x ^ α_stab)
    (Real.rpow_le_rpow_of_exponent_le h1x (by norm_num [α_stab]))
  have hL_ge : 2 ^ 32 ≤ L := hf.1
  set r : ℕ := Nat.log 2 L
  have hr_ge : 32 ≤ r := by
    have hlog := Nat.log_mono_right (b := 2) hL_ge
    have h32 : Nat.log 2 (2 ^ 32) = 32 := Nat.log_pow (by decide) 32
    omega
  have hr_pow_le : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hL_lt : L < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have hlog2_le : tt_log L ≤ r + 3 := by
    dsimp [tt_log]
    have hL2_lt : L + 2 < 2 ^ (r + 2) := by
      have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
      have h2r : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (by omega) 2
      omega
    have hlt_log := (Nat.log_lt_iff_lt_pow (by decide) (by omega : L + 2 ≠ 0)).mpr hL2_lt
    omega
  have hsqrt_lt : tq_sqrt L < 2 ^ (r / 2 + 1) := by
    dsimp [tq_sqrt]
    refine Nat.sqrt_lt'.mpr ?_
    calc L < 2 ^ (r + 1) := hL_lt
      _ ≤ 2 ^ (2 * (r / 2 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ (r / 2 + 1)) ^ 2 := by rw [Nat.pow_mul']
  have hlin_r8 : ∀ k : ℕ, k + 35 ≤ 4 * 2 ^ (k / 8 + 4) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases lt_or_ge k 8 with hk | hk
      · interval_cases k <;> decide
      · have ih8 := ih (k - 8) (by omega)
        have hdiv : k / 8 + 4 = ((k - 8) / 8 + 4) + 1 := by omega
        rw [hdiv, pow_succ]
        omega
  have htt_bd : tt_log L ≤ 2 ^ (r / 8 + 6) := by
    set k := r - 32
    have h1 := hlin_r8 k
    rw [show 4 * 2 ^ (k / 8 + 4) = 2 ^ (k / 8 + 6) by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega] at h1
    have hexp : k / 8 + 6 ≤ r / 8 + 6 := by omega
    calc tt_log L ≤ r + 3 := hlog2_le
      _ = k + 35 := by omega
      _ ≤ 2 ^ (k / 8 + 6) := h1
      _ ≤ 2 ^ (r / 8 + 6) := Nat.pow_le_pow_right (by decide) hexp
  have hnat8 : (tt_log L ^ 2 * tq_sqrt L) ^ 8 ≤ (2 ^ 13) ^ 8 * L ^ 6 := by
    have hmul : tt_log L ^ 2 * tq_sqrt L ≤ 2 ^ (r / 4 + 12 + (r / 2 + 1)) := by
      have hsq : tt_log L ^ 2 ≤ 2 ^ (r / 4 + 12) := by
        calc tt_log L ^ 2 ≤ (2 ^ (r / 8 + 6)) ^ 2 := Nat.pow_le_pow_left htt_bd 2
          _ = 2 ^ (2 * (r / 8 + 6)) := by rw [← pow_mul, mul_comm (r / 8 + 6) 2]
          _ ≤ 2 ^ (r / 4 + 12) := Nat.pow_le_pow_right (by decide) (by omega)
      calc tt_log L ^ 2 * tq_sqrt L ≤ 2 ^ (r / 4 + 12) * 2 ^ (r / 2 + 1) :=
            Nat.mul_le_mul hsq (Nat.le_of_lt hsqrt_lt)
        _ = 2 ^ (r / 4 + 12 + (r / 2 + 1)) := (pow_add 2 _ _).symm
    calc (tt_log L ^ 2 * tq_sqrt L) ^ 8
        ≤ (2 ^ (r / 4 + 12 + (r / 2 + 1))) ^ 8 := Nat.pow_le_pow_left hmul 8
      _ = 2 ^ (8 * (r / 4 + 12 + (r / 2 + 1))) := by rw [← pow_mul, mul_comm _ 8]
      _ ≤ 2 ^ (8 * 13 + 6 * r) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ 13) ^ 8 * (2 ^ r) ^ 6 := by rw [pow_add, ← pow_mul, ← pow_mul, mul_comm 13 8, mul_comm r 6]
      _ ≤ (2 ^ 13) ^ 8 * L ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr_pow_le 6)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hpow8_r : (((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) ^ 8 : ℝ) ≤ (2 ^ 13 : ℝ) ^ 8 * (L : ℝ) ^ 6 := by
    exact_mod_cast hnat8
  have hprod_le : (tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ) ≤ (2 ^ 13 : ℝ) * (L : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 : (((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) ≤
        (((2 ^ 13 : ℝ) ^ 8 * (L : ℝ) ^ (6 : ℕ))) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hpow8_r (by norm_num)
    have hrhs : (((2 ^ 13 : ℝ) ^ 8 * (L : ℝ) ^ (6 : ℕ))) ^ (1 / 8 : ℝ) = (2 ^ 13 : ℝ) * (L : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ 13) 8,
        ← Real.rpow_natCast (L : ℝ) 6, ← Real.rpow_mul (by positivity), ← Real.rpow_mul hL_pos.le]
      norm_num
    rw [← Real.rpow_natCast ((tt_log L : ℝ) ^ 2 * _), ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    linarith
  have hdiv_le : ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ) ≤ (2 ^ 13 : ℝ) * (L : ℝ) ^ (-c_stab) := by
    have hL14 : (L : ℝ) ^ (-1 / 4 : ℝ) ≤ (L : ℝ) ^ (-c_stab) := by
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num [c_stab])
    calc ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ)
        ≤ ((2 ^ 13 : ℝ) * (L : ℝ) ^ (3 / 4 : ℝ)) / (L : ℝ) := div_le_div_of_nonneg_right hprod_le hL_pos.le
      _ = (2 ^ 13 : ℝ) * ((L : ℝ) ^ (3 / 4 : ℝ) * (L : ℝ) ^ (-1 : ℝ)) := by rw [div_eq_mul_inv, Real.rpow_neg_one]; ring
      _ = (2 ^ 13 : ℝ) * (L : ℝ) ^ (-1 / 4 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
      _ ≤ (2 ^ 13 : ℝ) * (L : ℝ) ^ (-c_stab) := mul_le_mul_of_nonneg_left hL14 (by norm_num)
  -- Check coefficient: Wait, we had 2^13 = 8192; let's use 16384 or compute (L : ℝ) ^ (-1 / 4) tighter? No, wait!
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_le : Real.log x ≤ 2 * (L : ℝ) := by
    have hx_lt : x < (2 : ℝ) ^ (L + 1) := by
      have hB1 : x < (B : ℝ) + 1 := Nat.lt_floor_add_one x
      have hB_pow : B + 1 ≤ 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) B
      have hB_pow' : (B : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast hB_pow
      linarith
    have hx_pos : 0 < x := by linarith
    have hl1 : Real.log x ≤ Real.log ((2 : ℝ) ^ (L + 1)) := Real.log_le_log hx_pos hx_lt.le
    rw [Real.log_pow] at hl1
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hL1 : ((L + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
      have : 1 ≤ L := by omega
      exact_mod_cast (by omega : L + 1 ≤ 2 * L)
    calc Real.log x ≤ ((L + 1 : ℕ) : ℝ) * Real.log 2 := hl1
      _ ≤ (2 * (L : ℝ)) * 1 := mul_le_mul hL1 hl2 (Real.log_pos (by norm_num)).le (by positivity)
      _ = 2 * (L : ℝ) := mul_one _
  -- Wait: notice 2^13 * L^(-1/4) <= 64 * (Real.log x)^(-1/8) BECAUSE L >= 2^32, so L^(-1/8) <= (2^32)^(-1/8) = 2^(-4) = 1/16!Wait: 8192 / 16 = 512! So let's state `≤ 1024 * (Real.log x) ^ (-c_stab)` or `16384 * ...` cleanly!
  have hrpow_log : (L : ℝ) ^ (-c_stab) ≤ 2 * (Real.log x) ^ (-c_stab) := by
    have hmono : (2 * (L : ℝ)) ^ (-c_stab) ≤ (Real.log x) ^ (-c_stab) :=
      Real.rpow_le_rpow_of_nonpos hlogx_pos hlogx_le (by norm_num [c_stab])
    have hsplit : (2 * (L : ℝ)) ^ (-c_stab) = (2 : ℝ) ^ (-c_stab) * (L : ℝ) ^ (-c_stab) :=
      Real.mul_rpow (by norm_num) hL_pos.le
    rw [hsplit] at hmono
    have h2neg : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-c_stab) := by
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (-c_stab) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [c_stab])
    calc (L : ℝ) ^ (-c_stab) = 2 * ((1 / 2 : ℝ) * (L : ℝ) ^ (-c_stab)) := by ring
      _ ≤ 2 * ((2 : ℝ) ^ (-c_stab) * (L : ℝ) ^ (-c_stab)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2neg (by positivity)) (by norm_num)
      _ ≤ 2 * (Real.log x) ^ (-c_stab) := mul_le_mul_of_nonneg_left hmono (by norm_num)
  have h16 : (L : ℝ) ^ (-1 / 8 : ℝ) ≤ (1 / 16 : ℝ) := by
    have hL32 : ((2 : ℝ) ^ (32 : ℕ)) ≤ (L : ℝ) := by exact_mod_cast hL_ge
    have h1 : (L : ℝ) ^ (-1 / 8 : ℝ) ≤ ((2 : ℝ) ^ (32 : ℕ)) ^ (-1 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hL32 (by norm_num)
    have h2 : ((2 : ℝ) ^ (32 : ℕ)) ^ (-1 / 8 : ℝ) = (1 / 16 : ℝ) := by
      rw [← Real.rpow_natCast (2 : ℝ) 32, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have h512 : (2 ^ 13 : ℝ) * (L : ℝ) ^ (-1 / 4 : ℝ) ≤ 512 * (L : ℝ) ^ (-c_stab) := by
    have hL14 : (L : ℝ) ^ (-1 / 4 : ℝ) = (L : ℝ) ^ (-1 / 8 : ℝ) * (L : ℝ) ^ (-c_stab) := by
      rw [← Real.rpow_add hL_pos]; norm_num [c_stab]
    rw [hL14]
    calc (2 ^ 13 : ℝ) * ((L : ℝ) ^ (-1 / 8 : ℝ) * (L : ℝ) ^ (-c_stab))
        ≤ (2 ^ 13 : ℝ) * ((1 / 16 : ℝ) * (L : ℝ) ^ (-c_stab)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h16 (by positivity)) (by positivity)
      _ = 512 * (L : ℝ) ^ (-c_stab) := by ring
  have hdiv_le2 : ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ) ≤ (2 ^ 13 : ℝ) * (L : ℝ) ^ (-1 / 4 : ℝ) := by
    calc ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ)
        ≤ ((2 ^ 13 : ℝ) * (L : ℝ) ^ (3 / 4 : ℝ)) / (L : ℝ) := div_le_div_of_nonneg_right hprod_le hL_pos.le
      _ = (2 ^ 13 : ℝ) * ((L : ℝ) ^ (3 / 4 : ℝ) * (L : ℝ) ^ (-1 : ℝ)) := by rw [div_eq_mul_inv, Real.rpow_neg_one]; ring
      _ = (2 ^ 13 : ℝ) * (L : ℝ) ^ (-1 / 4 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
  exact le_trans hdiv_le2 (le_trans h512 (by linarith [hrpow_log]))

end
end CollatzSynthesis

/- APAF Bioinformatics | FirstPassageFineOscillation.lean | Approved | 2026-12-07 -/
