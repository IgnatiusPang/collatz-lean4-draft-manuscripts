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
import CollatzSynthesis.FirstPassageBadTrajBound

/-!
# `CollatzSynthesis.FirstPassageInteriorSteps`
-/

namespace CollatzSynthesis

open scoped BigOperators
open Filter CollatzLean CollatzAnalytic
noncomputable section

theorem oddShell_bad_traj_le {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    open Classical in
    let B : ℕ := ⌊x⌋₊
    let L : ℕ := Nat.log 2 B
    let M : ℕ := tM_max L
    (∑ n ∈ (oddShell Y α_stab).filter (fun n => ¬ TrajTupleGood L (syracuseValTuple M n)),
        (n : ℝ)⁻¹) / oddShellWeight Y α_stab ≤ 25 * (Real.log x) ^ (-c_stab) := by
  classical
  dsimp only
  set B : ℕ := ⌊x⌋₊
  set L : ℕ := Nat.log 2 B
  set M : ℕ := tM_max L
  have hf := two_pow_32_shell_facts hx hY_lo hY_hi
  have hL_ge : 2 ^ 32 ≤ L := hf.1
  have hY_ge2 : 2 ≤ Y := hf.2.2.1
  have hgap : ⌈Y⌉₊ + 4 ≤ ⌈Y ^ α_stab⌉₊ := hf.2.2.2.1
  have ha_ge1 : 1 ≤ ⌈Y⌉₊ := by
    have : (2 : ℝ) ≤ (⌈Y⌉₊ : ℝ) := le_trans hY_ge2 (Nat.le_ceil Y)
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (⌈Y⌉₊ : ℝ))
  have hab : ⌈Y⌉₊ ≤ ⌈Y ^ α_stab⌉₊ := by omega
  have hw_pos : 0 < oddShellWeight Y α_stab := oddShellWeight_pos hY_ge2 (by omega)
  have hbad := oddShell_bad_tuple_weight_le (a := ⌈Y⌉₊) (b := ⌈Y ^ α_stab⌉₊)
    (m := M) (M_max := M) ha_ge1 hab le_rfl (fun l => ¬ TrajTupleGood L l)
  have hexp_bad := geomRealTupleExpect_trajTupleBad_le hL_ge
  have hM_2732 : (M : ℝ) * (27 / 32 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ (2 * tt_log L) := M_mul_2732_le hL_ge
  have hshell_w := oddShellWeight_shell_ge hx hY_lo hY_hi
  have hw4 : Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) / 2 ≤ 4 * oddShellWeight Y α_stab := hshell_w.2
  have hw_ge1 : 1 ≤ oddShellWeight Y α_stab := by
    have hL_r : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
    have hw1 : (1 / 400 : ℝ) * (L : ℝ) ≤ oddShellWeight Y α_stab := hshell_w.1
    linarith
  have hhalf_2 : (1 / 2 : ℝ) ^ (2 * tt_log L) ≤ (1 / 2 : ℝ) ^ tt_log L :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have htail := tail_3M_plus_1_div_a_le hx hY_lo
  dsimp only at htail
  have hcoeff1 : (M : ℝ) * (27 / 32 : ℝ) ^ M +
      geomRealTupleExpect M (fun l => if ¬ TrajTupleGood L l then (1 : ℝ) else 0) ≤
      2 * (1 / 2 : ℝ) ^ tt_log L := by linarith [hM_2732, hexp_bad, hhalf_2]
  have hcoeff2 : (1 + (M : ℝ) * (27 / 32 : ℝ) ^ M) * ((2 : ℝ) ^ (3 * M + 1) / (⌈Y⌉₊ : ℝ)) ≤
      2 * (1 / 2 : ℝ) ^ tt_log L := by
    have hM_le_1 : (M : ℝ) * (27 / 32 : ℝ) ^ M ≤ 1 :=
      le_trans hM_2732 (pow_le_one₀ (by norm_num) (by norm_num))
    exact mul_le_mul (by linarith) htail (by positivity) (by norm_num)
  have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) := by
    have ha_pos : (0 : ℝ) < (⌈Y⌉₊ : ℝ) := Nat.cast_pos.mpr ha_ge1
    have h1ab : 1 ≤ (⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ) :=
      (one_le_div ha_pos).mpr (by exact_mod_cast hab)
    exact mul_nonneg (by norm_num) (Real.log_nonneg h1ab)
  have hprod1 :
      ((M : ℝ) * (27 / 32 : ℝ) ^ M +
        geomRealTupleExpect M (fun l => if ¬ TrajTupleGood L l then (1 : ℝ) else 0)) *
          ((1 / 2 : ℝ) * Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ))) ≤
        2 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab) :=
    mul_le_mul hcoeff1 (by linarith) hlog_nn (by positivity)
  have hsum_num :
      ∑ n ∈ (oddShell Y α_stab).filter (fun n => ¬ TrajTupleGood L (syracuseValTuple M n)), (n : ℝ)⁻¹ ≤
        2 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1) := by
    have heq_f : (oddShell Y α_stab).filter (fun n => ¬ TrajTupleGood L (syracuseValTuple M n)) =
        (Finset.Ico ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊).filter (fun n => n % 2 = 1 ∧ ¬ TrajTupleGood L (syracuseValTuple M n)) := by
      ext n; unfold oddShell; simp only [Finset.mem_filter]; tauto
    rw [heq_f]
    refine le_trans hbad ?_
    calc ((M : ℝ) * (27 / 32 : ℝ) ^ M +
          geomRealTupleExpect M (fun l => if ¬ TrajTupleGood L l then (1 : ℝ) else 0)) *
            ((1 / 2 : ℝ) * Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ))) +
          (1 + (M : ℝ) * (27 / 32 : ℝ) ^ M) * ((2 : ℝ) ^ (3 * M + 1) / (⌈Y⌉₊ : ℝ))
        ≤ 2 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab) + 2 * (1 / 2 : ℝ) ^ tt_log L :=
          add_le_add hprod1 hcoeff2
      _ = 2 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1) := by ring
  have hdiv1 :
      (2 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1)) / oddShellWeight Y α_stab ≤
        2 * (1 / 2 : ℝ) ^ tt_log L * 5 := by
    rw [div_le_iff₀ hw_pos]
    calc 2 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1)
        ≤ 2 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + oddShellWeight Y α_stab) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hw_ge1 _) (by positivity)
      _ = 2 * (1 / 2 : ℝ) ^ tt_log L * 5 * oddShellWeight Y α_stab := by ring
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
  calc (∑ n ∈ (oddShell Y α_stab).filter (fun n => ¬ TrajTupleGood L (syracuseValTuple M n)),
          (n : ℝ)⁻¹) / oddShellWeight Y α_stab
      ≤ (2 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1)) / oddShellWeight Y α_stab :=
        div_le_div_of_nonneg_right hsum_num hw_pos.le
    _ ≤ 2 * (1 / 2 : ℝ) ^ tt_log L * 5 := hdiv1
    _ = 10 * (1 / 2 : ℝ) ^ tt_log L := by ring
    _ ≤ 10 * (L : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hhp (by norm_num)
    _ ≤ 10 * (2 * (Real.log x) ^ (-c_stab)) := mul_le_mul_of_nonneg_left hinvL (by norm_num)
    _ ≤ 25 * (Real.log x) ^ (-c_stab) := by linarith

private theorem passOpt_eq_some_of_first {B n t z : ℕ}
    (ht : iterSyracuse t n = z) (hz : z ≤ B) (hmin : ∀ s < t, B < iterSyracuse s n) :
    passOpt B n = some z := by
  classical
  have hex : ∃ u, iterSyracuse u n ≤ B := ⟨t, ht ▸ hz⟩
  have hfind : Nat.find hex = t := by
    refine le_antisymm (Nat.find_min' hex (ht ▸ hz)) ?_
    by_contra hlt
    exact absurd (Nat.find_spec hex) (not_le_of_gt (hmin _ (by omega)))
  unfold passOpt
  simp only [hex, ↓reduceDIte, hfind, ht]

private theorem syracuseValTuple_reverse_sub_take {s u n : ℕ} :
    (syracuseValTuple u (iterSyracuse s n)).reverse =
      ((syracuseValTuple (s + u) n).reverse).take u := by
  rw [syracuseValTuple_add, List.reverse_append]
  have hlen : (syracuseValTuple u (iterSyracuse s n)).reverse.length = u := by
    simp [syracuseValTuple_length]
  have hle1 : u ≤ (syracuseValTuple u (iterSyracuse s n)).reverse.length := hlen.ge
  have hle2 : (syracuseValTuple u (iterSyracuse s n)).reverse.length ≤ u := hlen.le
  rw [List.take_append_of_le_length hle1, List.take_of_length_le hle2]

private theorem prefixGood_take {D₀ u : ℕ} {l : List ℕ} (hpg : PrefixGood D₀ l) :
    PrefixGood D₀ (l.take u) := by
  intro r hr
  rw [List.length_take] at hr
  obtain ⟨hru, hr_l⟩ := Nat.lt_min.mp hr
  rw [List.take_take, min_eq_left hru]
  exact hpg r hr_l

private theorem pow_le_pow_two_of_prefixGood {D₀ : ℕ} {l : List ℕ}
    (hpg : PrefixGood D₀ l) (hl : l ≠ []) :
    3 ^ l.length ≤ 2 ^ D₀ * 2 ^ l.sum := by
  have hlen_pos : 0 < l.length := List.length_pos_of_ne_nil hl
  have hpg_last := hpg (l.length - 1) (by omega)
  rw [Nat.sub_add_cancel hlen_pos, List.take_length] at hpg_last
  have h81 : 3 ^ 4 ≤ 2 ^ 7 := by decide
  have hpow4 : (3 ^ l.length) ^ 4 ≤ (2 ^ (D₀ + l.sum)) ^ 4 := by
    calc (3 ^ l.length) ^ 4 = (3 ^ 4) ^ l.length := by rw [← pow_mul, ← pow_mul, mul_comm l.length 4]
      _ ≤ (2 ^ 7) ^ l.length := Nat.pow_le_pow_left h81 _
      _ = 2 ^ (7 * l.length) := by rw [← pow_mul]
      _ ≤ 2 ^ (4 * (D₀ + l.sum)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ (D₀ + l.sum)) ^ 4 := by rw [← pow_mul, mul_comm]
  have hle : 3 ^ l.length ≤ 2 ^ (D₀ + l.sum) :=
    (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp hpow4
  simpa [pow_add] using hle

def nBackOf (z_mid m' : ℕ) (l₂ : List ℕ) : ℕ :=
  (2 ^ l₂.sum * z_mid - syracIterScaledNat l₂.sum l₂) / 3 ^ m'

theorem early_clearance_and_inv_approx {B z m' n : ℕ} {l₁ l₂ : List ℕ}
    (hL : 2 ^ 32 ≤ Nat.log 2 B) (hcv : CoarseValid B z l₁)
    (hm_lo : 1 ≤ m') (hm_hi : m' ≤ tM_max (Nat.log 2 B))
    (hfg : FineTupleGood (Nat.log 2 B) m' l₂)
    (hn_pos : 1 ≤ n) (_hn_odd : n % 2 = 1)
    (hn_tup : (syracuseValTuple m' n).reverse = l₂)
    (hn_iter : iterSyracuse m' n = zMidOf (Nat.log 2 B) z l₁) :
    (∀ s < m', B < iterSyracuse s n) ∧
      passOpt B n = some z ∧
      2 ^ l₂.sum * zMidOf (Nat.log 2 B) z l₁ ≤ 2 * 3 ^ m' * n ∧
      3 ^ m' * n ≤ 2 ^ l₂.sum * zMidOf (Nat.log 2 B) z l₁ ∧
      0 ≤ (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (zMidOf (Nat.log 2 B) z l₁ : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ∧
      (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (zMidOf (Nat.log 2 B) z l₁ : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ≤
        (1 / 2 : ℝ) ^ (90 * tt_log (Nat.log 2 B)) * (n : ℝ)⁻¹ := by
  set L : ℕ := Nat.log 2 B
  set k_c : ℕ := tk_coarse L
  set z_mid : ℕ := zMidOf L z l₁
  have hzp := coarseValid_zMid_props hL hcv
  dsimp only at hzp
  have hzmid_big : 2 ^ (2 * tD0 L + 14) * B ≤ z_mid := hzp.2.2.2.2.2.1
  have hzmid_pos : 1 ≤ z_mid := hzp.1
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
  have htt_ge34 : 34 ≤ tt_log L := tt_log_ge_34 hL
  have hm_pow : m' * 2 ^ tD0 L ≤ 2 ^ (tD0 L + tt_log L) := by
    calc m' * 2 ^ tD0 L ≤ L * 2 ^ tD0 L := Nat.mul_le_mul_right _ (le_trans hm_hi hM_le_L)
      _ ≤ 2 ^ tt_log L * 2 ^ tD0 L := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (tD0 L + tt_log L) := by rw [add_comm, pow_add]
  have hu_step : ∀ u : ℕ, 1 ≤ u → u ≤ m' →
      let l_u := l₂.take u
      l_u.length = u ∧ PrefixGood (tD0 L) l_u ∧
        syracIterScaledNat l_u.sum l_u ≤ u * 2 ^ tD0 L * 2 ^ l_u.sum ∧
        3 ^ u ≤ 2 ^ tD0 L * 2 ^ l_u.sum := by
    intro u hu1 hum
    have hlu_len : (l₂.take u).length = u := List.length_take_of_le (by rw [hfg.1]; exact hum)
    have hpg_u : PrefixGood (tD0 L) (l₂.take u) := prefixGood_take hfg.2.2.2.1
    have hsc_u := syracIterScaledNat_le_of_prefixGood hpg_u
    rw [hlu_len] at hsc_u
    have hne : l₂.take u ≠ [] := by
      intro h0; rw [h0] at hlu_len; simp at hlu_len; omega
    have h3u := pow_le_pow_two_of_prefixGood hpg_u hne
    rw [hlu_len] at h3u
    exact ⟨hlu_len, hpg_u, hsc_u, h3u⟩
  have hclear : ∀ s < m', B < iterSyracuse s n := by
    intro s hs
    let u := m' - s
    have hu1 : 1 ≤ u := by omega
    have hum : u ≤ m' := by omega
    have hs_add : s + u = m' := by omega
    have hus := hu_step u hu1 hum
    dsimp only at hus
    have hiter_u : iterSyracuse u (iterSyracuse s n) = z_mid := by
      rw [← iterSyracuse_add, hs_add, hn_iter]
    have htup_u : (syracuseValTuple u (iterSyracuse s n)).reverse = l₂.take u := by
      rw [syracuseValTuple_reverse_sub_take, hs_add, hn_tup]
    have hfwd := forward_syracuse_scaled_eq u (iterSyracuse s n)
    have hsum_u : sumSyracuseVal u (iterSyracuse s n) = (l₂.take u).sum := by
      rw [← syracuseValTuple_sum, ← List.sum_reverse, htup_u]
    rw [hiter_u, htup_u, hsum_u] at hfwd
    have h2sc : 2 * syracIterScaledNat (l₂.take u).sum (l₂.take u) ≤ 2 ^ (l₂.take u).sum * z_mid := by
      have hu2 : 2 * u * 2 ^ tD0 L ≤ z_mid := by
        have h1 : 2 * u * 2 ^ tD0 L ≤ 2 * (m' * 2 ^ tD0 L) := by
          calc 2 * u * 2 ^ tD0 L = 2 * (u * 2 ^ tD0 L) := by ring
            _ ≤ 2 * (m' * 2 ^ tD0 L) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hum)
        have h2 : 2 * 2 ^ (tD0 L + tt_log L) ≤ 2 ^ (2 * tD0 L + 14) := by
          rw [← pow_succ']
          refine Nat.pow_le_pow_right (by decide) ?_
          dsimp [tD0]; omega
        calc 2 * u * 2 ^ tD0 L ≤ 2 * (m' * 2 ^ tD0 L) := h1
          _ ≤ 2 * 2 ^ (tD0 L + tt_log L) := Nat.mul_le_mul_left 2 hm_pow
          _ ≤ 2 ^ (2 * tD0 L + 14) := h2
          _ ≤ 2 ^ (2 * tD0 L + 14) * B := Nat.le_mul_of_pos_right _ hB_pos
          _ ≤ z_mid := hzmid_big
      calc 2 * syracIterScaledNat (l₂.take u).sum (l₂.take u)
          ≤ 2 * (u * 2 ^ tD0 L * 2 ^ (l₂.take u).sum) := Nat.mul_le_mul_left 2 hus.2.2.1
        _ = (2 * u * 2 ^ tD0 L) * 2 ^ (l₂.take u).sum := by ring
        _ ≤ z_mid * 2 ^ (l₂.take u).sum := Nat.mul_le_mul_right _ hu2
        _ = 2 ^ (l₂.take u).sum * z_mid := by ring
    have h3uy : 2 ^ (l₂.take u).sum * z_mid ≤ 2 * 3 ^ u * iterSyracuse s n := by
      have hsc_le : syracIterScaledNat (l₂.take u).sum (l₂.take u) ≤ 3 ^ u * iterSyracuse s n := by
        have h' : 2 * syracIterScaledNat (l₂.take u).sum (l₂.take u) ≤
            3 ^ u * iterSyracuse s n + syracIterScaledNat (l₂.take u).sum (l₂.take u) := by
          simpa [hfwd] using h2sc
        rw [two_mul] at h'; exact Nat.le_of_add_le_add_right h'
      calc 2 ^ (l₂.take u).sum * z_mid = 3 ^ u * iterSyracuse s n + syracIterScaledNat (l₂.take u).sum (l₂.take u) := hfwd
        _ ≤ 3 ^ u * iterSyracuse s n + 3 ^ u * iterSyracuse s n := Nat.add_le_add_left hsc_le _
        _ = 2 * 3 ^ u * iterSyracuse s n := by ring
    have hlt_B : 2 * 3 ^ u * B < 2 ^ (l₂.take u).sum * z_mid := by
      have h2t : 2 ^ (tD0 L + 1) < 2 ^ (2 * tD0 L + 14) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      calc 2 * 3 ^ u * B ≤ 2 * (2 ^ tD0 L * 2 ^ (l₂.take u).sum) * B :=
            Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 hus.2.2.2)
        _ = 2 ^ (tD0 L + 1) * B * 2 ^ (l₂.take u).sum := by rw [pow_succ']; ring
        _ < 2 ^ (2 * tD0 L + 14) * B * 2 ^ (l₂.take u).sum :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h2t hB_pos) (Nat.pow_pos (by decide))
        _ ≤ z_mid * 2 ^ (l₂.take u).sum := Nat.mul_le_mul_right _ hzmid_big
        _ = 2 ^ (l₂.take u).sum * z_mid := by ring
    have hmul_lt : 2 * 3 ^ u * B < 2 * 3 ^ u * iterSyracuse s n := lt_of_lt_of_le hlt_B h3uy
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hpass : passOpt B n = some z := by
    refine passOpt_eq_some_of_first (t := m' + k_c) ?_ hcv.2.1 ?_
    · rw [iterSyracuse_add, hn_iter, hzp.2.2.2.1]
    · intro s hs
      by_cases hsm : s < m'
      · exact hclear s hsm
      · have hjm : s - m' < k_c := by omega
        have hadd_s : m' + (s - m') = s := by omega
        rw [← hadd_s, iterSyracuse_add, hn_iter]
        exact hcv.2.2.2.2.2.2 (s - m') hjm
  have hfwd0 := forward_syracuse_scaled_eq m' n
  have hsum0 : sumSyracuseVal m' n = l₂.sum := by
    rw [← syracuseValTuple_sum, ← List.sum_reverse, hn_tup]
  rw [hn_iter, hn_tup, hsum0] at hfwd0
  have hum0 := hu_step m' hm_lo le_rfl
  dsimp only at hum0
  rw [List.take_of_length_le (by rw [hfg.1])] at hum0
  have h2sc0 : 2 * syracIterScaledNat l₂.sum l₂ ≤ 2 ^ l₂.sum * z_mid := by
    have hm2 : 2 * m' * 2 ^ tD0 L ≤ z_mid := by
      have h2 : 2 * 2 ^ (tD0 L + tt_log L) ≤ 2 ^ (2 * tD0 L + 14) := by
        rw [← pow_succ']; refine Nat.pow_le_pow_right (by decide) ?_; dsimp [tD0]; omega
      calc 2 * m' * 2 ^ tD0 L = 2 * (m' * 2 ^ tD0 L) := by ring
        _ ≤ 2 * 2 ^ (tD0 L + tt_log L) := Nat.mul_le_mul_left 2 hm_pow
        _ ≤ 2 ^ (2 * tD0 L + 14) := h2
        _ ≤ 2 ^ (2 * tD0 L + 14) * B := Nat.le_mul_of_pos_right _ hB_pos
        _ ≤ z_mid := hzmid_big
    calc 2 * syracIterScaledNat l₂.sum l₂ ≤ 2 * (m' * 2 ^ tD0 L * 2 ^ l₂.sum) := Nat.mul_le_mul_left 2 hum0.2.2.1
      _ = (2 * m' * 2 ^ tD0 L) * 2 ^ l₂.sum := by ring
      _ ≤ z_mid * 2 ^ l₂.sum := Nat.mul_le_mul_right _ hm2
      _ = 2 ^ l₂.sum * z_mid := by ring
  have h2zm0 : 2 ^ l₂.sum * z_mid ≤ 2 * 3 ^ m' * n := by
    have hsc_le : syracIterScaledNat l₂.sum l₂ ≤ 3 ^ m' * n := by
      have h' : 2 * syracIterScaledNat l₂.sum l₂ ≤ 3 ^ m' * n + syracIterScaledNat l₂.sum l₂ := by
        simpa [hfwd0] using h2sc0
      rw [two_mul] at h'; exact Nat.le_of_add_le_add_right h'
    calc 2 ^ l₂.sum * z_mid = 3 ^ m' * n + syracIterScaledNat l₂.sum l₂ := hfwd0
      _ ≤ 3 ^ m' * n + 3 ^ m' * n := Nat.add_le_add_left hsc_le _
      _ = 2 * 3 ^ m' * n := by ring
  have h3mn0 : 3 ^ m' * n ≤ 2 ^ l₂.sum * z_mid := by
    rw [hfwd0]; exact Nat.le_add_right _ _
  have hz_r_pos : (0 : ℝ) < (z_mid : ℝ) := Nat.cast_pos.mpr hzmid_pos
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ l₂.sum := by positivity
  have hdiff_eq : (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (z_mid : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum =
      ((syracIterScaledNat l₂.sum l₂ : ℝ) / ((2 : ℝ) ^ l₂.sum * (z_mid : ℝ))) * (n : ℝ)⁻¹ := by
    have hfwd_r : (2 : ℝ) ^ l₂.sum * (z_mid : ℝ) = (3 : ℝ) ^ m' * (n : ℝ) + (syracIterScaledNat l₂.sum l₂ : ℝ) := by
      exact_mod_cast hfwd0
    rw [one_div, inv_pow]
    field_simp [hn_r_pos.ne', hz_r_pos.ne', h2s_pos.ne']
    linarith [hfwd_r]
  have h0_le : 0 ≤ (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (z_mid : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum := by
    rw [hdiff_eq]; positivity
  have h_err_le : (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (z_mid : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ≤
      (1 / 2 : ℝ) ^ (90 * tt_log L) * (n : ℝ)⁻¹ := by
    rw [hdiff_eq]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hrat_nat : m' * 2 ^ tD0 L * 2 ^ (90 * tt_log L) ≤ z_mid := by
      have hexp90 : tD0 L + tt_log L + 90 * tt_log L ≤ 2 * tD0 L + 14 := by
        dsimp [tD0]; omega
      calc m' * 2 ^ tD0 L * 2 ^ (90 * tt_log L)
          ≤ 2 ^ (tD0 L + tt_log L) * 2 ^ (90 * tt_log L) := Nat.mul_le_mul_right _ hm_pow
        _ = 2 ^ (tD0 L + tt_log L + 90 * tt_log L) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (2 * tD0 L + 14) := Nat.pow_le_pow_right (by decide) hexp90
        _ ≤ 2 ^ (2 * tD0 L + 14) * B := Nat.le_mul_of_pos_right _ hB_pos
        _ ≤ z_mid := hzmid_big
    have hsc_r : (syracIterScaledNat l₂.sum l₂ : ℝ) ≤ (m' : ℝ) * (2 : ℝ) ^ tD0 L * (2 : ℝ) ^ l₂.sum := by
      exact_mod_cast hum0.2.2.1
    have hrat_r : (m' : ℝ) * (2 : ℝ) ^ tD0 L * (2 : ℝ) ^ (90 * tt_log L) ≤ (z_mid : ℝ) := by
      exact_mod_cast hrat_nat
    have hcancel : (1 / 2 : ℝ) ^ (90 * tt_log L) * (2 : ℝ) ^ (90 * tt_log L) = 1 := by
      rw [← mul_pow]; norm_num
    rw [div_le_iff₀ (mul_pos h2s_pos hz_r_pos)]
    calc (syracIterScaledNat l₂.sum l₂ : ℝ)
        ≤ (m' : ℝ) * (2 : ℝ) ^ tD0 L * (2 : ℝ) ^ l₂.sum := hsc_r
      _ = ((1 / 2 : ℝ) ^ (90 * tt_log L) * (2 : ℝ) ^ (90 * tt_log L)) *
            ((m' : ℝ) * (2 : ℝ) ^ tD0 L * (2 : ℝ) ^ l₂.sum) := by rw [hcancel, one_mul]
      _ = (1 / 2 : ℝ) ^ (90 * tt_log L) * ((2 : ℝ) ^ l₂.sum * ((m' : ℝ) * (2 : ℝ) ^ tD0 L * (2 : ℝ) ^ (90 * tt_log L))) := by
          ring
      _ ≤ (1 / 2 : ℝ) ^ (90 * tt_log L) * ((2 : ℝ) ^ l₂.sum * (z_mid : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrat_r h2s_pos.le) (by positivity)
  exact ⟨hclear, hpass, h2zm0, h3mn0, h0_le, h_err_le⟩

def InteriorSteps (a b z_mid L : ℕ) : Finset ℕ :=
  (Finset.Icc (tk_coarse L + 1) (tM_max L - tk_coarse L)).filter
    (fun m' => 3 ^ m' * 2 ^ (tDelta_S L + 1) * a ≤ 2 ^ (2 * m') * z_mid ∧
      2 ^ (2 * m' + tDelta_S L) * z_mid < 3 ^ m' * b)

theorem nat_two_sq_pow_le (m : ℕ) :
    (2 ^ (2 * m)) ^ 2 ≤ (3 ^ m) ^ 2 * 2 ^ m := by
  have h16 : (2 ^ 4 : ℕ) ≤ 3 ^ 2 * 2 := by decide
  calc (2 ^ (2 * m)) ^ 2 = (2 ^ 4) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm (2 * m) 2]; ring_nf
    _ ≤ (3 ^ 2 * 2) ^ m := Nat.pow_le_pow_left h16 m
    _ = (3 ^ m) ^ 2 * 2 ^ m := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 m]

private theorem nat_three_pow_five_mul_le (m : ℕ) :
    (3 ^ m) ^ 5 * 2 ^ (2 * m) ≤ (2 ^ (2 * m)) ^ 5 := by
  have h972 : (3 ^ 5 * 2 ^ 2 : ℕ) ≤ 2 ^ 10 := by decide
  calc (3 ^ m) ^ 5 * 2 ^ (2 * m)
      = (3 ^ 5) ^ m * (2 ^ 2) ^ m := by rw [← pow_mul (3 : ℕ) m 5, ← pow_mul (3 : ℕ) 5 m, ← pow_mul (2 : ℕ) 2 m, mul_comm 5 m]
    _ = (3 ^ 5 * 2 ^ 2) ^ m := (mul_pow _ _ m).symm
    _ ≤ (2 ^ 10) ^ m := Nat.pow_le_pow_left h972 m
    _ = (2 ^ (2 * m)) ^ 5 := by rw [← pow_mul, ← pow_mul]; congr 1; omega

theorem interiorSteps_range_auto {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2))
    {z m' : ℕ} {l₁ : List ℕ} (hcv : CoarseValid ⌊x⌋₊ z l₁)
    (hlo : 3 ^ m' * 2 ^ (tDelta_S (Nat.log 2 ⌊x⌋₊) + 1) * ⌈Y⌉₊ ≤
      2 ^ (2 * m') * zMidOf (Nat.log 2 ⌊x⌋₊) z l₁)
    (hhi : 2 ^ (2 * m' + tDelta_S (Nat.log 2 ⌊x⌋₊)) * zMidOf (Nat.log 2 ⌊x⌋₊) z l₁ <
      3 ^ m' * ⌈Y ^ α_stab⌉₊) :
    tk_coarse (Nat.log 2 ⌊x⌋₊) + 1 ≤ m' ∧ m' ≤ tM_max (Nat.log 2 ⌊x⌋₊) - tk_coarse (Nat.log 2 ⌊x⌋₊) := by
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
  have hB_pos : 1 ≤ B := by omega
  have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 (by omega)
  have hB_lt : B < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) B
  have hzp := coarseValid_zMid_props hL hcv
  dsimp only at hzp
  have hcg := hcv.2.2.2.2.1
  have hΔS := tDelta_S_le_div_50 hL
  have hΔ1 := tDelta_1_le_div_800 hL
  have hk_le : 200 * k_c ≤ L := by dsimp [k_c, tk_coarse]; exact Nat.mul_div_le L 200
  have hM_ge : 10 * L ≤ 33 * M + 320 := by
    dsimp [M, tM_max]; have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); omega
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
  have ha_sq_ge : 2 ^ (L / 50) * B ^ 2 ≤ a ^ 2 := by
    have h4_le_X0 : (4 : ℝ) ≤ X₀_stab := by
      dsimp [X₀_stab]
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hx_pos : 0 < x := by linarith
    have hx_ge : (2 : ℝ) ^ (L : ℝ) ≤ x := by
      rw [Real.rpow_natCast]
      exact le_trans (by exact_mod_cast h2L) (Nat.floor_le hx_pos.le)
    have ha_r : (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) ≤ (a : ℝ) := by
      have h1 : (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) = ((2 : ℝ) ^ (L : ℝ)) ^ α_stab := by
        dsimp [α_stab]; rw [Real.rpow_mul (by norm_num)]
      have hx_pos : (0 : ℝ) ≤ x := by positivity
      calc (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) = ((2 : ℝ) ^ (L : ℝ)) ^ α_stab := h1
        _ ≤ x ^ α_stab := Real.rpow_le_rpow (by positivity) hx_ge (by norm_num [α_stab])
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
  have hm_lo_ge : k_c + 1 ≤ m' := by
    have hpow2 : (3 ^ m') ^ 2 * (2 ^ (L / 50) * B ^ 2) ≤ (3 ^ m') ^ 2 * (2 ^ m' * (2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2)) := by
      calc (3 ^ m') ^ 2 * (2 ^ (L / 50) * B ^ 2)
          ≤ (3 ^ m') ^ 2 * a ^ 2 := Nat.mul_le_mul_left _ ha_sq_ge
        _ ≤ (3 ^ m' * 2 ^ (tDelta_S L + 1) * a) ^ 2 := by
            rw [mul_pow, mul_pow, mul_comm ((3 ^ m') ^ 2) ((2 ^ (tDelta_S L + 1)) ^ 2)]
            exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
        _ ≤ (2 ^ (2 * m') * z_mid) ^ 2 := Nat.pow_le_pow_left hlo 2
        _ = (2 ^ (2 * m')) ^ 2 * z_mid ^ 2 := mul_pow _ _ 2
        _ ≤ ((3 ^ m') ^ 2 * 2 ^ m') * (2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2) :=
            Nat.mul_le_mul (nat_two_sq_pow_le m') hzmid_hi_sq
        _ = (3 ^ m') ^ 2 * (2 ^ m' * (2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2)) := by ring
    have hpow_B : 2 ^ (L / 50) * B ^ 2 ≤ 2 ^ (m' + (k_c + 1 + 2 * tDelta_1 L)) * B ^ 2 := by
      rw [← mul_assoc (2 ^ m'), ← pow_add] at hpow2
      exact Nat.le_of_mul_le_mul_left hpow2 (pow_pos (Nat.pow_pos (by decide : 0 < 3)) 2)
    have hpow_exp : 2 ^ (L / 50) ≤ 2 ^ (m' + (k_c + 1 + 2 * tDelta_1 L)) :=
      Nat.le_of_mul_le_mul_right hpow_B (pow_pos hB_pos 2)
    have hexp_le : L / 50 ≤ m' + (k_c + 1 + 2 * tDelta_1 L) :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_exp
    have hL50 : L ≤ 50 * (L / 50) + 49 := by
      have := Nat.lt_div_mul_add (by decide : 0 < 50) (a := L); omega
    omega
  have hm_hi_le : m' ≤ M - k_c := by
    have hb_5 : b ^ 5 ≤ 2 ^ (54 * L / 10 + 16) := by
      have hbp : (b : ℝ) ≤ (2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ) + 1) := by
        calc (b : ℝ) ≤ 2 * Y ^ α_stab := hf.2.2.2.2.2.1
          _ ≤ 2 * (2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ)) :=
              mul_le_mul_of_nonneg_left hf.2.2.2.2.2.2 (by norm_num)
          _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ)) := by norm_num
          _ = (2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ) + 1) := by
              rw [← Real.rpow_add (by norm_num)]; ring_nf
      have h5_exp : 5 * ((L + 1 : ℝ) * (1062 / 1000 : ℝ) + 1) ≤ ((54 * L / 10 + 16 : ℕ) : ℝ) := by
        have hdiv10 : (54 * (L : ℝ)) / 10 ≤ ((54 * L / 10 : ℕ) : ℝ) + 1 := by
          have hlt10 := Nat.lt_div_mul_add (by decide : 0 < 10) (a := 54 * L)
          have : (54 * (L : ℝ)) < ((54 * L / 10 : ℕ) : ℝ) * 10 + 10 := by exact_mod_cast hlt10
          linarith
        have hL_r : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        push_cast; linarith
      have hb_5_r : (b : ℝ) ^ 5 ≤ (2 : ℝ) ^ ((54 * L / 10 + 16 : ℕ) : ℝ) := by
        calc (b : ℝ) ^ 5 ≤ ((2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ) + 1)) ^ 5 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hbp 5
          _ = (2 : ℝ) ^ (5 * ((L + 1 : ℝ) * (1062 / 1000 : ℝ) + 1)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; ring
          _ ≤ (2 : ℝ) ^ ((54 * L / 10 + 16 : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) h5_exp
      rw [Real.rpow_natCast] at hb_5_r
      exact_mod_cast hb_5_r
    have hz_5 : 2 ^ (5 * L) ≤ z_mid ^ 5 := by
      have hBz : B ≤ z_mid := le_trans (Nat.le_mul_of_pos_left B (Nat.pow_pos (by decide))) hzp.2.2.2.2.2.1
      have hL_B : 2 ^ L ≤ z_mid := le_trans h2L hBz
      calc 2 ^ (5 * L) = (2 ^ L) ^ 5 := by rw [← pow_mul, mul_comm L 5]
        _ ≤ z_mid ^ 5 := Nat.pow_le_pow_left hL_B 5
    have hpow5 : (3 ^ m') ^ 5 * (2 ^ (2 * m') * z_mid ^ 5) < (3 ^ m') ^ 5 * b ^ 5 := by
      calc (3 ^ m') ^ 5 * (2 ^ (2 * m') * z_mid ^ 5)
          = ((3 ^ m') ^ 5 * 2 ^ (2 * m')) * z_mid ^ 5 := by ring
        _ ≤ (2 ^ (2 * m')) ^ 5 * z_mid ^ 5 := Nat.mul_le_mul_right _ (nat_three_pow_five_mul_le m')
        _ = (2 ^ (2 * m') * z_mid) ^ 5 := (mul_pow _ _ 5).symm
        _ ≤ (2 ^ (2 * m' + tDelta_S L) * z_mid) ^ 5 := by
            refine Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))) 5
        _ < (3 ^ m' * b) ^ 5 := Nat.pow_lt_pow_left hhi (by decide)
        _ = (3 ^ m') ^ 5 * b ^ 5 := mul_pow _ _ 5
    have hlt2 : 2 ^ (2 * m') * 2 ^ (5 * L) < 2 ^ (54 * L / 10 + 16) := by
      have h1 : 2 ^ (2 * m') * z_mid ^ 5 < b ^ 5 := Nat.lt_of_mul_lt_mul_left hpow5
      have h2 : 2 ^ (2 * m') * 2 ^ (5 * L) ≤ 2 ^ (2 * m') * z_mid ^ 5 := Nat.mul_le_mul_left _ hz_5
      exact lt_of_le_of_lt h2 (lt_of_lt_of_le h1 hb_5)
    rw [← pow_add] at hlt2
    have hexp_lt : 2 * m' + 5 * L < 54 * L / 10 + 16 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2
    have hdiv54 : 10 * (54 * L / 10) ≤ 54 * L := Nat.mul_div_le (54 * L) 10
    omega
  exact ⟨hm_lo_ge, hm_hi_le⟩

theorem two_hundred_mul_tDelta_S_le {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    200 * tDelta_S L ≤ L := by
  have hlog := Nat.log_mono_right (b := 2) hL
  have h32 : Nat.log 2 (2 ^ 32) = 32 := Nat.log_pow (by decide) 32
  set r : ℕ := Nat.log 2 L
  have hr_ge : 32 ≤ r := by omega
  have hr_pow : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hL_lt : L < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have htt_le : tt_log L ≤ r + 3 := by
    dsimp [tt_log]
    have hL2 : L + 2 < 2 ^ (r + 2) := by
      have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
      have h2r : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (by omega) 2
      omega
    have := (Nat.log_lt_iff_lt_pow (by decide) (by omega : L + 2 ≠ 0)).mpr hL2
    omega
  have hsq : tq_sqrt L * tq_sqrt L ≤ L := by dsimp [tq_sqrt]; exact Nat.sqrt_le L
  have hlin : (1600 * tt_log L) ≤ 2 ^ (r / 2) := by
    have hstep : ∀ k : ℕ, 1600 * (2 * (k + 16) + 4) ≤ 2 ^ (k + 16) := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
        rw [pow_succ']
        omega
    calc 1600 * tt_log L ≤ 1600 * (2 * (r / 2) + 4) := by
          refine Nat.mul_le_mul_left 1600 ?_; omega
      _ = 1600 * (2 * ((r / 2 - 16) + 16) + 4) := by congr 2; omega
      _ ≤ 2 ^ ((r / 2 - 16) + 16) := hstep (r / 2 - 16)
      _ = 2 ^ (r / 2) := by congr 1; omega
  have hsq_step : (200 * tDelta_S L) * (200 * tDelta_S L) ≤ L * L := by
    dsimp [tDelta_S]
    have h2r : 2 ^ (r / 2) * 2 ^ (r / 2) ≤ L := by
      rw [← pow_add]
      exact le_trans (Nat.pow_le_pow_right (by decide) (by omega : r / 2 + r / 2 ≤ r)) hr_pow
    calc (200 * (8 * tt_log L * tq_sqrt L)) * (200 * (8 * tt_log L * tq_sqrt L))
        = (1600 * tt_log L * (1600 * tt_log L)) * (tq_sqrt L * tq_sqrt L) := by ring
      _ ≤ (2 ^ (r / 2) * 2 ^ (r / 2)) * L := Nat.mul_le_mul (Nat.mul_le_mul hlin hlin) hsq
      _ ≤ L * L := Nat.mul_le_mul_right L h2r
  exact (Nat.mul_self_le_mul_self_iff).mp hsq_step

end
end CollatzSynthesis

/- APAF Bioinformatics | FirstPassageInteriorSteps.lean | Approved | 2026-12-07 -/
