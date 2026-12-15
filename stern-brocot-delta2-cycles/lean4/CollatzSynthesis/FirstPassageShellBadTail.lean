/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.SyracuseCore
import CollatzAnalytic.SyracuseValuationCylinders
import CollatzAnalytic.SyracuseGeomExpectation
import CollatzSynthesis.LogAveragingPassOpt
import CollatzSynthesis.FirstPassageCylinderChernoff
import CollatzSynthesis.FirstPassageStabParams

/-!
# `CollatzSynthesis.FirstPassageShellBadTail`
-/

namespace CollatzSynthesis

open scoped BigOperators
open Filter CollatzLean CollatzAnalytic
noncomputable section

private theorem boundedLists_reverse_bij (m K : ℕ) (G : List ℕ → ℝ) :
    ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G l.reverse =
      ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G l := by
  refine Finset.sum_bij (fun l _ => l.reverse) ?_ ?_ ?_ ?_
  · intro l hl
    rw [boundedLists_mem_iff] at hl ⊢
    exact ⟨by simp [hl.1], fun a ha => hl.2 a (List.mem_reverse.mp ha)⟩
  · intro l₁ _ l₂ _ h
    simpa using congrArg List.reverse h
  · intro l hl
    refine ⟨l.reverse, ?_, List.reverse_reverse l⟩
    rw [boundedLists_mem_iff] at hl ⊢
    exact ⟨by simp [hl.1], fun a ha => hl.2 a (List.mem_reverse.mp ha)⟩
  · intro l _; rw [List.sum_reverse]

theorem geomRealTupleExpect_reverse (m : ℕ) (G : List ℕ → ℝ)
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → 0 ≤ G l ∧ G l ≤ 1) :
    geomRealTupleExpect m (fun l => G l.reverse) = geomRealTupleExpect m G := by
  have hG_rev : ∀ (l : List ℕ), l.length = m → (∀ a ∈ l, 1 ≤ a) → 0 ≤ G l.reverse ∧ G l.reverse ≤ 1 :=
    fun (l : List ℕ) hl hpos => hG l.reverse (by rw [List.length_reverse, hl]) fun a ha =>
      hpos a (List.mem_reverse.mp ha)
  by_contra hne
  have hdiff_pos : 0 < |geomRealTupleExpect m (fun l => G l.reverse) - geomRealTupleExpect m G| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one
    (show 0 < |geomRealTupleExpect m (fun l => G l.reverse) - geomRealTupleExpect m G| /
      (2 * ((m : ℝ) + 1)) by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have h1 := abs_geomRealTupleExpect_sub_boundedLists m K (fun l => G l.reverse) hG_rev
  have h2 := abs_geomRealTupleExpect_sub_boundedLists m K G hG
  rw [boundedLists_reverse_bij] at h1
  have htri : |geomRealTupleExpect m (fun l => G l.reverse) - geomRealTupleExpect m G| ≤
      2 * ((m : ℝ) * (1 / 2 : ℝ) ^ K) := by
    have htri' := abs_sub_le (geomRealTupleExpect m (fun l => G l.reverse))
      (∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G l) (geomRealTupleExpect m G)
    rw [abs_sub_comm (∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G l) (geomRealTupleExpect m G)] at htri'
    linarith
  have hm_le : 2 * ((m : ℝ) * (1 / 2 : ℝ) ^ K) <
      |geomRealTupleExpect m (fun l => G l.reverse) - geomRealTupleExpect m G| := by
    have hpos_m : 0 < 2 * ((m : ℝ) + 1) := by positivity
    have hmul := mul_lt_mul_of_pos_left hK hpos_m
    rw [mul_div_cancel₀ _ hpos_m.ne'] at hmul
    have hle_m : 2 * ((m : ℝ) * (1 / 2 : ℝ) ^ K) ≤ 2 * ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ K := by
      have : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
      have : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
      nlinarith
    linarith
  linarith

theorem oddShell_bad_tuple_weight_le {a b m M_max : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hm : m ≤ M_max) (Bad : List ℕ → Prop) [DecidablePred Bad] :
    ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ Bad (syracuseValTuple m n)), (n : ℝ)⁻¹ ≤
      ((m : ℝ) * (27 / 32 : ℝ) ^ M_max + geomRealTupleExpect m (fun l => if Bad l then 1 else 0)) *
          ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ))) +
        (1 + (m : ℝ) * (27 / 32 : ℝ) ^ M_max) * ((2 : ℝ) ^ (3 * M_max + 1) / (a : ℝ)) := by
  classical
  let K : ℕ := 3 * M_max
  let S_hi := (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ K + 1 ≤ sumSyracuseVal m n)
  let S_lo := (Finset.Ico a b).filter
    (fun n => n % 2 = 1 ∧ sumSyracuseVal m n ≤ K ∧ Bad (syracuseValTuple m n))
  have hsub_part :
      (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ Bad (syracuseValTuple m n)) ⊆ S_hi ∪ S_lo := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_ico, hn_odd, hn_bad⟩
    rw [Finset.mem_union]
    by_cases hgt : K + 1 ≤ sumSyracuseVal m n
    · left; exact Finset.mem_filter.mpr ⟨hn_ico, hn_odd, hgt⟩
    · right; exact Finset.mem_filter.mpr ⟨hn_ico, hn_odd, by omega, hn_bad⟩
  have hsplit_sum :
      ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ Bad (syracuseValTuple m n)), (n : ℝ)⁻¹ ≤
        ∑ n ∈ S_hi, (n : ℝ)⁻¹ + ∑ n ∈ S_lo, (n : ℝ)⁻¹ := by
    calc
      ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ Bad (syracuseValTuple m n)), (n : ℝ)⁻¹
          ≤ ∑ n ∈ S_hi ∪ S_lo, (n : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_part (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ ∑ n ∈ S_hi, (n : ℝ)⁻¹ + ∑ n ∈ S_lo, (n : ℝ)⁻¹ := by
            have := Finset.sum_union_inter (f := fun x : ℕ => (x : ℝ)⁻¹) (s₁ := S_hi) (s₂ := S_lo)
            have hinter_nn : 0 ≤ ∑ x ∈ S_hi ∩ S_lo, (x : ℝ)⁻¹ :=
              Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
            linarith
  have hhi_bd : ∑ n ∈ S_hi, (n : ℝ)⁻¹ ≤
      (m : ℝ) * (27 / 32 : ℝ) ^ M_max *
        ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ)) + (2 : ℝ) ^ (3 * M_max + 1) / (a : ℝ)) :=
    oddShell_sumSyracuseVal_gt_le ha hab hm
  let L_bad : Finset (List ℕ) := S_lo.image (syracuseValTuple m)
  let fib (l : List ℕ) : Finset ℕ :=
    (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ syracuseValTuple m n = l)
  have hS_lo_sub : S_lo ⊆ L_bad.biUnion fib := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_ico, hn_odd, _, _⟩
    exact Finset.mem_biUnion.mpr
      ⟨syracuseValTuple m n, Finset.mem_image_of_mem _ hn,
        Finset.mem_filter.mpr ⟨hn_ico, hn_odd, rfl⟩⟩
  have hL_props : ∀ l ∈ L_bad,
      l.length = m ∧ (∀ x ∈ l, 1 ≤ x) ∧ l.sum ≤ K ∧ Bad l := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨n, hn, rfl⟩
    rcases Finset.mem_filter.mp hn with ⟨_, hn_odd, hsum_le, hbad⟩
    exact ⟨syracuseValTuple_length m n, syracuseValTuple_pos hn_odd,
      by rw [syracuseValTuple_sum]; exact hsum_le, hbad⟩
  have hfib_le : ∀ l ∈ L_bad,
      ∑ n ∈ fib l, (n : ℝ)⁻¹ ≤
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l.sum) * Real.log ((b : ℝ) / (a : ℝ)) + 2 / (a : ℝ) := by
    intro l hl
    obtain ⟨hlen, hpos, _, _⟩ := hL_props l hl
    have hcyl := oddShell_cylinder_weight_le ha hab l hpos
    rwa [hlen] at hcyl
  have hsum_geom_le : ∑ l ∈ L_bad, (1 / 2 : ℝ) ^ l.sum ≤
      geomRealTupleExpect m (fun l => if Bad l then 1 else 0) :=
    finset_sum_geomRealWeight_le_expect m K Bad L_bad hL_props
  have hcard_le : (L_bad.card : ℝ) ≤ (2 : ℝ) ^ K :=
    lists_sum_le_card_le_two_pow K L_bad fun l hl =>
      let h := hL_props l hl; ⟨h.2.1, h.2.2.1⟩
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hlog_nn : 0 ≤ Real.log ((b : ℝ) / (a : ℝ)) :=
    Real.log_nonneg ((one_le_div ha_pos).mpr (by exact_mod_cast hab))
  have hlo_bd : ∑ n ∈ S_lo, (n : ℝ)⁻¹ ≤
      geomRealTupleExpect m (fun l => if Bad l then 1 else 0) *
          ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ))) +
        (2 : ℝ) ^ (3 * M_max + 1) / (a : ℝ) := by
    calc
      ∑ n ∈ S_lo, (n : ℝ)⁻¹ ≤ ∑ n ∈ L_bad.biUnion fib, (n : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_lo_sub (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ ∑ l ∈ L_bad, ∑ n ∈ fib l, (n : ℝ)⁻¹ :=
        sum_biUnion_le_of_nonneg L_bad fib (fun n => (n : ℝ)⁻¹)
          (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ ∑ l ∈ L_bad, ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l.sum) * Real.log ((b : ℝ) / (a : ℝ)) + 2 / (a : ℝ)) :=
        Finset.sum_le_sum hfib_le
      _ = (∑ l ∈ L_bad, (1 / 2 : ℝ) ^ l.sum) * ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ))) +
            (L_bad.card : ℝ) * (2 / (a : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun l _ => by ring
      _ ≤ geomRealTupleExpect m (fun l => if Bad l then 1 else 0) *
            ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ))) +
          (2 : ℝ) ^ K * (2 / (a : ℝ)) :=
          add_le_add
            (mul_le_mul_of_nonneg_right hsum_geom_le (by positivity))
            (mul_le_mul_of_nonneg_right hcard_le (by positivity))
      _ = geomRealTupleExpect m (fun l => if Bad l then 1 else 0) *
            ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ))) +
          (2 : ℝ) ^ (3 * M_max + 1) / (a : ℝ) := by
          have hpow : (2 : ℝ) ^ (3 * M_max + 1) = (2 : ℝ) ^ K * 2 := by
            dsimp [K]; rw [pow_succ]
          rw [hpow]; ring
  linarith [hsplit_sum, hhi_bd, hlo_bd]

theorem two_pow_32_shell_facts {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    let B : ℕ := ⌊x⌋₊
    let L : ℕ := Nat.log 2 B
    2 ^ 32 ≤ L ∧ 2 ^ 32 ≤ B ∧ 2 ≤ Y ∧ ⌈Y⌉₊ + 4 ≤ ⌈Y ^ α_stab⌉₊ ∧
      (B : ℝ) ≤ (⌈Y⌉₊ : ℝ) ∧ ((⌈Y ^ α_stab⌉₊ : ℝ) ≤ 2 * Y ^ α_stab) ∧
      Y ^ α_stab ≤ (2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ)) := by
  intro B L
  have hx_ge : (2 : ℝ) ^ ((2 : ℝ) ^ 33) ≤ x := hx
  have h4_le_X0 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hx_pos : 0 < x := by linarith
  have hx_gt2 : 2 ≤ x := by linarith
  have hB2_r : ((2 ^ 32 : ℕ) : ℝ) ≤ x := by
    have h1 : ((2 ^ 32 : ℕ) : ℝ) = (2 : ℝ) ^ (32 : ℝ) := by norm_num
    have h2 : (2 : ℝ) ^ (32 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    linarith
  have hB_ge : 2 ^ 32 ≤ B := Nat.le_floor hB2_r
  have hx_lt_pow : x < (2 : ℝ) ^ (L + 1) := by
    have hB1 : x < (B : ℝ) + 1 := Nat.lt_floor_add_one x
    have hB_pow : B + 1 ≤ 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) B
    have hB_pow' : (B : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast hB_pow
    linarith
  have hL_ge : 2 ^ 32 ≤ L := by
    have hrpow_lt : (2 : ℝ) ^ ((2 : ℝ) ^ 33) < (2 : ℝ) ^ ((L + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact lt_of_le_of_lt hx_ge hx_lt_pow
    have hexp_lt : (2 : ℝ) ^ 33 < ((L + 1 : ℕ) : ℝ) :=
      (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hrpow_lt
    have hexp_nat : 2 ^ 33 < L + 1 := by
      have hcast : ((2 ^ 33 : ℕ) : ℝ) < ((L + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        exact hexp_lt
      exact_mod_cast hcast
    omega
  have hY_ge_x : x ≤ Y := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ α_stab := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab])
      _ ≤ Y := hY_lo
  have hY_ge2 : 2 ≤ Y := le_trans hx_gt2 hY_ge_x
  have hB_le_Y : (B : ℝ) ≤ (⌈Y⌉₊ : ℝ) :=
    le_trans (Nat.floor_le hx_pos.le) (le_trans hY_ge_x (Nat.le_ceil Y))
  have hY_pos : 0 < Y := by linarith
  have hYa_ge : 16 * Y ≤ Y ^ α_stab := by
    have h1 : (2 : ℝ) ^ (200 : ℝ) ≤ Y := by
      have h200 : (2 : ℝ) ^ (200 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      linarith
    have h02 : (2 : ℝ) ^ 4 ≤ Y ^ (α_stab - 1) := by
      calc (2 : ℝ) ^ 4 = ((2 : ℝ) ^ (200 : ℝ)) ^ (1 / 50 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num), show (200 : ℝ) * (1 / 50 : ℝ) = (4 : ℕ) by norm_num,
              Real.rpow_natCast]
        _ ≤ Y ^ (α_stab - 1) := by
            rw [show α_stab - 1 = (1 / 50 : ℝ) by norm_num [α_stab]]
            exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    calc 16 * Y = (2 : ℝ) ^ 4 * Y := by norm_num
      _ ≤ Y ^ (α_stab - 1) * Y ^ (1 : ℝ) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right h02 hY_pos.le
      _ = Y ^ α_stab := by
            rw [← Real.rpow_add hY_pos]; norm_num
  have hgap : ⌈Y⌉₊ + 4 ≤ ⌈Y ^ α_stab⌉₊ := by
    have h1 : (⌈Y⌉₊ : ℝ) + 4 < Y + 5 := by linarith [Nat.ceil_lt_add_one hY_pos.le]
    have h2 : Y + 5 ≤ Y ^ α_stab := by linarith
    have h3 : ((⌈Y⌉₊ + 4 : ℕ) : ℝ) < (⌈Y ^ α_stab⌉₊ : ℝ) := by
      push_cast; exact lt_of_lt_of_le h1 (le_trans h2 (Nat.le_ceil _))
    exact_mod_cast h3.le
  have hYa_pos : 0 < Y ^ α_stab := Real.rpow_pos_of_pos hY_pos _
  have hYa_ge2 : 2 ≤ Y ^ α_stab := by linarith
  have hceil_Ya_le : (⌈Y ^ α_stab⌉₊ : ℝ) ≤ 2 * Y ^ α_stab := by
    linarith [Nat.ceil_lt_add_one hYa_pos.le]
  have hYa_pow : Y ^ α_stab ≤ (2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ)) := by
    have hY3 : Y ^ α_stab ≤ x ^ (α_stab ^ 2 * α_stab) := by
      calc Y ^ α_stab ≤ (x ^ (α_stab ^ 2)) ^ α_stab :=
            Real.rpow_le_rpow hY_pos.le hY_hi (by norm_num [α_stab])
        _ = x ^ (α_stab ^ 2 * α_stab) := by rw [← Real.rpow_mul hx_pos.le]
    have hexp_le : α_stab ^ 2 * α_stab ≤ (1062 / 1000 : ℝ) := by norm_num [α_stab]
    have h1x : 1 ≤ x := by linarith
    have hx_le_pow3 : x ^ (α_stab ^ 2 * α_stab) ≤ x ^ (1062 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1x hexp_le
    have hpow_mono : x ^ (1062 / 1000 : ℝ) ≤ ((2 : ℝ) ^ (L + 1)) ^ (1062 / 1000 : ℝ) :=
      Real.rpow_le_rpow hx_pos.le hx_lt_pow.le (by norm_num)
    have hpow_rw : ((2 : ℝ) ^ (L + 1)) ^ (1062 / 1000 : ℝ) =
        (2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; rfl
    linarith [hY3, hx_le_pow3, hpow_mono]
  exact ⟨hL_ge, hB_ge, hY_ge2, hgap, hB_le_Y, hceil_Ya_le, hYa_pow⟩

theorem iterSyracuse_le_B_of_sum_ge {x Y : ℝ} {n : ℕ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2))
    (hn : n ∈ oddShell Y α_stab)
    (hsum : 2 * tM_max (Nat.log 2 ⌊x⌋₊) - tDelta_S (Nat.log 2 ⌊x⌋₊) ≤
      sumSyracuseVal (tM_max (Nat.log 2 ⌊x⌋₊)) n) :
    iterSyracuse (tM_max (Nat.log 2 ⌊x⌋₊)) n ≤ ⌊x⌋₊ := by
  set B : ℕ := ⌊x⌋₊
  set L : ℕ := Nat.log 2 B
  set M : ℕ := tM_max L
  set Δ : ℕ := tDelta_S L
  have hf := two_pow_32_shell_facts hx hY_lo hY_hi
  have hL_ge : 2 ^ 32 ≤ L := hf.1
  have hB_ge : 2 ^ 32 ≤ B := hf.2.1
  have hY_ge2 : 2 ≤ Y := hf.2.2.1
  have hY_pos : 0 < Y := by linarith
  have hceil_Ya := hf.2.2.2.2.2.1
  have hYa_pow := hf.2.2.2.2.2.2
  have h2L_le_B : (2 : ℝ) ^ L ≤ (B : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : B ≠ 0)
  have h3M_le : (3 : ℝ) ^ M ≤ (B : ℝ) / 2 := by
    have h310 : (3 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 16 := by norm_num
    have hpow : (3 : ℝ) ^ M = ((3 : ℝ) ^ 10) ^ (L / 33) := by
      dsimp [M, tM_max]; rw [pow_mul]
    have hle16 : ((2 : ℝ) ^ 16) ^ (L / 33) = (2 : ℝ) ^ (16 * (L / 33)) := by rw [← pow_mul]
    have hexp : 16 * (L / 33) ≤ L - 1 := by omega
    have h2L1 : (2 : ℝ) ^ (L - 1) = (2 : ℝ) ^ L / 2 := by
      have : L = (L - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      ring
    calc (3 : ℝ) ^ M ≤ ((2 : ℝ) ^ 16) ^ (L / 33) := by
          rw [hpow]; exact pow_le_pow_left₀ (by positivity) h310 _
      _ = (2 : ℝ) ^ (16 * (L / 33)) := hle16
      _ ≤ (2 : ℝ) ^ (L - 1) := pow_le_pow_right₀ (by norm_num) hexp
      _ = (2 : ℝ) ^ L / 2 := h2L1
      _ ≤ (B : ℝ) / 2 := by linarith
  have hn_lt : (n : ℝ) ≤ 2 * Y ^ α_stab := by
    have hnb := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2
    have hn_r : (n : ℝ) ≤ (⌈Y ^ α_stab⌉₊ : ℝ) := by exact_mod_cast hnb.le
    linarith
  have haff := iterSyracuse_le_affine M n
  let S : ℕ := sumSyracuseVal M n
  have haff_r : (2 : ℝ) ^ S * (iterSyracuse M n : ℝ) ≤ (3 : ℝ) ^ M * (n : ℝ) + (3 : ℝ) ^ M * (2 : ℝ) ^ S := by
    exact_mod_cast haff
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hΔ_le : Δ ≤ L / 50 := tDelta_S_le_div_50 hL_ge
  have h34_pow : (3 / 4 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ (4 * (L / 33)) := by
    have h34 : (3 / 4 : ℝ) ^ 10 ≤ (1 / 2 : ℝ) ^ 4 := by norm_num
    have hpow : (3 / 4 : ℝ) ^ M = ((3 / 4 : ℝ) ^ 10) ^ (L / 33) := by
      dsimp [M, tM_max]; rw [pow_mul]
    rw [hpow, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h34 _
  have h2M_diff : 2 * M ≤ S + Δ := by omega
  have hterm1 : (3 : ℝ) ^ M * (n : ℝ) / (2 : ℝ) ^ S ≤ (B : ℝ) / 2 := by
    have hpow_S : (2 : ℝ) ^ (2 * M) ≤ (2 : ℝ) ^ S * (2 : ℝ) ^ Δ := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) h2M_diff
    have hfrac : (3 : ℝ) ^ M / (2 : ℝ) ^ S ≤ (3 / 4 : ℝ) ^ M * (2 : ℝ) ^ Δ := by
      have h4 : (2 : ℝ) ^ (2 * M) = (4 : ℝ) ^ M := by rw [pow_mul]; norm_num
      rw [div_le_iff₀ h2S_pos]
      calc (3 : ℝ) ^ M = (3 / 4 : ℝ) ^ M * (4 : ℝ) ^ M := by rw [← mul_pow]; norm_num
        _ = (3 / 4 : ℝ) ^ M * (2 : ℝ) ^ (2 * M) := by rw [h4]
        _ ≤ (3 / 4 : ℝ) ^ M * ((2 : ℝ) ^ S * (2 : ℝ) ^ Δ) :=
            mul_le_mul_of_nonneg_left hpow_S (by positivity)
        _ = (3 / 4 : ℝ) ^ M * (2 : ℝ) ^ Δ * (2 : ℝ) ^ S := by ring
    have hexp_cmp : (Δ : ℝ) + (L + 1 : ℝ) * (1062 / 1000 : ℝ) + 1 - ((4 * (L / 33) : ℕ) : ℝ) ≤
        (L - 1 : ℕ) := by
      have h50 : 50 * Δ ≤ L := le_trans (Nat.mul_le_mul_left 50 hΔ_le) (Nat.mul_div_le L 50)
      have h50_r : 50 * (Δ : ℝ) ≤ (L : ℝ) := by exact_mod_cast h50
      have h33 : L ≤ 33 * (L / 33) + 32 := by
        have hlt := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L)
        omega
      have h33_r : (L : ℝ) ≤ 33 * ((L / 33 : ℕ) : ℝ) + 32 := by exact_mod_cast h33
      have hL_r : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
      have h1L : 1 ≤ L := by omega
      have hLm1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub h1L, Nat.cast_one]
      have hcast4 : ((4 * (L / 33) : ℕ) : ℝ) = 4 * ((L / 33 : ℕ) : ℝ) := by push_cast; rfl
      rw [hLm1, hcast4]
      linarith
    have hrpow_bd : (1 / 2 : ℝ) ^ (4 * (L / 33)) * (2 : ℝ) ^ Δ * (2 * Y ^ α_stab) ≤ (2 : ℝ) ^ (L - 1) := by
      calc (1 / 2 : ℝ) ^ (4 * (L / 33)) * (2 : ℝ) ^ Δ * (2 * Y ^ α_stab)
          ≤ (2 : ℝ) ^ (-((4 * (L / 33) : ℕ) : ℝ)) * (2 : ℝ) ^ (Δ : ℝ) *
              ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ))) := by
            have h12 : (1 / 2 : ℝ) ^ (4 * (L / 33)) = (2 : ℝ) ^ (-((4 * (L / 33) : ℕ) : ℝ)) := by
              rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
            rw [h12, Real.rpow_natCast, Real.rpow_one]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYa_pow (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ ((Δ : ℝ) + (L + 1 : ℝ) * (1062 / 1000 : ℝ) + 1 - ((4 * (L / 33) : ℕ) : ℝ)) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            ring_nf
        _ ≤ (2 : ℝ) ^ ((L - 1 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_cmp
        _ = (2 : ℝ) ^ (L - 1) := Real.rpow_natCast _ _
    have h2L1 : (2 : ℝ) ^ (L - 1) ≤ (B : ℝ) / 2 := by
      have : L = (L - 1) + 1 := by omega
      have h2eq : (2 : ℝ) ^ (L - 1) = (2 : ℝ) ^ L / 2 := by
        conv_rhs => rw [this, pow_succ]
        ring
      linarith
    calc (3 : ℝ) ^ M * (n : ℝ) / (2 : ℝ) ^ S
        = ((3 : ℝ) ^ M / (2 : ℝ) ^ S) * (n : ℝ) := by ring
      _ ≤ ((3 / 4 : ℝ) ^ M * (2 : ℝ) ^ Δ) * (2 * Y ^ α_stab) :=
          mul_le_mul hfrac hn_lt (Nat.cast_nonneg _) (by positivity)
      _ ≤ ((1 / 2 : ℝ) ^ (4 * (L / 33)) * (2 : ℝ) ^ Δ) * (2 * Y ^ α_stab) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h34_pow (by positivity)) (by positivity)
      _ ≤ (2 : ℝ) ^ (L - 1) := hrpow_bd
      _ ≤ (B : ℝ) / 2 := h2L1
  have hiter_le : (iterSyracuse M n : ℝ) ≤ (B : ℝ) := by
    have hdiv : (iterSyracuse M n : ℝ) ≤ (3 : ℝ) ^ M * (n : ℝ) / (2 : ℝ) ^ S + (3 : ℝ) ^ M := by
      have hmul : (iterSyracuse M n : ℝ) * (2 : ℝ) ^ S ≤
          ((3 : ℝ) ^ M * (n : ℝ) / (2 : ℝ) ^ S + (3 : ℝ) ^ M) * (2 : ℝ) ^ S := by
        rw [add_mul, div_mul_cancel₀ _ h2S_pos.ne']
        linarith [haff_r]
      exact le_of_mul_le_mul_right hmul h2S_pos
    linarith [hterm1, h3M_le]
  exact_mod_cast hiter_le

theorem tt_log_ge_34 {L : ℕ} (hL : 2 ^ 32 ≤ L) : 34 ≤ tt_log L := by
  dsimp [tt_log]
  have h1 : 2 ^ 32 ≤ L + 2 := by omega
  have h2 := Nat.log_mono_right (b := 2) h1
  have h32 : Nat.log 2 (2 ^ 32) = 32 := Nat.log_pow (by decide) 32
  omega

theorem half_L_le_sq_tq_sqrt {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    L ≤ 2 * (tq_sqrt L) ^ 2 := by
  dsimp [tq_sqrt]
  have h1 : 2 ≤ Nat.sqrt L := Nat.le_sqrt.mpr (by omega)
  have hlt : L < (Nat.sqrt L + 1) ^ 2 := by
    rw [sq]; exact Nat.lt_succ_sqrt L
  nlinarith

theorem tDelta_1_le_div_800 {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    tDelta_1 L ≤ L / 800 := by
  set r : ℕ := Nat.log 2 L
  have hr_ge : 32 ≤ r := by
    have hlog := Nat.log_mono_right (b := 2) hL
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
    rw [Nat.sqrt_lt']
    have he : r + 1 ≤ 2 * (r / 2 + 1) := by omega
    calc L < 2 ^ (r + 1) := hL_lt
      _ ≤ 2 ^ (2 * (r / 2 + 1)) := Nat.pow_le_pow_right (by decide) he
      _ = (2 ^ (r / 2 + 1)) ^ 2 := by rw [Nat.pow_mul']
  have hstep := rpow_poly_decay_two_step r hr_ge
  have h800 : 800 * tDelta_1 L ≤ L := by
    dsimp [tDelta_1]
    calc 800 * (tt_log L * tq_sqrt L)
        = (800 * tt_log L) * tq_sqrt L := by ring
      _ ≤ (800 * (r + 3)) * 2 ^ (r / 2 + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 800 hlog2_le) (Nat.le_of_lt hsqrt_lt)
      _ ≤ 2 ^ (r - (r / 2 + 1)) * 2 ^ (r / 2 + 1) := Nat.mul_le_mul_right _ hstep
      _ = 2 ^ r := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ ≤ L := hr_pow_le
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 800)).mpr (by omega)

private theorem log_poly_eighth_le_nat (r : ℕ) (hr : 32 ≤ r) :
    (r + 3) ^ 8 * 2 ^ 8 ≤ 2 ^ (3 * r) := by
  have hlin : ∀ k : ℕ, k + 35 ≤ 2 ^ (k / 4 + 6) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases lt_or_ge k 4 with hk | hk
      · interval_cases k <;> decide
      · have ih4 := ih (k - 4) (by omega)
        have hdiv : k / 4 + 6 = ((k - 4) / 4 + 6) + 1 := by omega
        rw [hdiv, pow_succ]
        omega
  set k := r - 32
  have hrk : r = k + 32 := by omega
  have h1 : r + 3 ≤ 2 ^ (k / 4 + 6) := by rw [hrk]; exact hlin k
  have hpow : (r + 3) ^ 8 * 2 ^ 8 ≤ (2 ^ (k / 4 + 6)) ^ 8 * 2 ^ 8 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 8)
  have hexp : 8 * (k / 4 + 6) + 8 ≤ 3 * r := by omega
  calc (r + 3) ^ 8 * 2 ^ 8
      ≤ (2 ^ (k / 4 + 6)) ^ 8 * 2 ^ 8 := hpow
    _ = 2 ^ (8 * (k / 4 + 6) + 8) := by rw [← pow_mul, mul_comm (k / 4 + 6) 8, ← pow_add]
    _ ≤ 2 ^ (3 * r) := Nat.pow_le_pow_right (by decide) hexp

theorem tt_log_mul_tq_sqrt_div_le {x : ℝ} (hx : X₀_stab ≤ x) :
    let L : ℕ := Nat.log 2 ⌊x⌋₊
    ((tt_log L : ℝ) * (tq_sqrt L : ℝ)) / (L : ℝ) ≤ 2 * (Real.log x) ^ (-c_stab) := by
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
  have hB_ge : 2 ^ 32 ≤ B := hf.2.1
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
    rw [Nat.sqrt_lt']
    have he : r + 1 ≤ 2 * (r / 2 + 1) := by omega
    calc L < 2 ^ (r + 1) := hL_lt
      _ ≤ 2 ^ (2 * (r / 2 + 1)) := Nat.pow_le_pow_right (by decide) he
      _ = (2 ^ (r / 2 + 1)) ^ 2 := by rw [Nat.pow_mul']
  have hnat8 : (tt_log L * tq_sqrt L) ^ 8 ≤ L ^ 7 := by
    have hmul_le : tt_log L * tq_sqrt L ≤ (r + 3) * 2 ^ (r / 2 + 1) :=
      Nat.mul_le_mul hlog2_le (Nat.le_of_lt hsqrt_lt)
    have hr8 := log_poly_eighth_le_nat r hr_ge
    calc (tt_log L * tq_sqrt L) ^ 8
        ≤ ((r + 3) * 2 ^ (r / 2 + 1)) ^ 8 := Nat.pow_le_pow_left hmul_le 8
      _ = (r + 3) ^ 8 * (2 ^ (r / 2 + 1)) ^ 8 := by rw [mul_pow]
      _ = (r + 3) ^ 8 * 2 ^ (8 * (r / 2 + 1)) := by rw [← pow_mul, mul_comm (r / 2 + 1) 8]
      _ ≤ (r + 3) ^ 8 * 2 ^ (4 * r + 8) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = ((r + 3) ^ 8 * 2 ^ 8) * 2 ^ (4 * r) := by rw [pow_add]; ring
      _ ≤ 2 ^ (3 * r) * 2 ^ (4 * r) := Nat.mul_le_mul_right _ hr8
      _ = (2 ^ r) ^ 7 := by rw [← pow_add, ← pow_mul]; congr 1; omega
      _ ≤ L ^ 7 := Nat.pow_le_pow_left hr_pow_le 7
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hpow8_r : (((tt_log L : ℝ) * (tq_sqrt L : ℝ)) ^ 8 : ℝ) ≤ (L : ℝ) ^ 7 := by
    exact_mod_cast hnat8
  have hprod_le : (tt_log L : ℝ) * (tq_sqrt L : ℝ) ≤ (L : ℝ) ^ (7 / 8 : ℝ) := by
    have h1 : (((tt_log L : ℝ) * (tq_sqrt L : ℝ)) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) ≤
        ((L : ℝ) ^ (7 : ℕ)) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hpow8_r (by norm_num)
    rw [← Real.rpow_natCast ((tt_log L : ℝ) * _), ← Real.rpow_natCast (L : ℝ),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hL_pos.le] at h1
    norm_num at h1
    exact h1
  have hdiv_le : ((tt_log L : ℝ) * (tq_sqrt L : ℝ)) / (L : ℝ) ≤ (L : ℝ) ^ (-c_stab) := by
    calc ((tt_log L : ℝ) * (tq_sqrt L : ℝ)) / (L : ℝ)
        ≤ (L : ℝ) ^ (7 / 8 : ℝ) / (L : ℝ) := div_le_div_of_nonneg_right hprod_le hL_pos.le
      _ = (L : ℝ) ^ (7 / 8 : ℝ) * (L : ℝ) ^ (-1 : ℝ) := by rw [div_eq_mul_inv, Real.rpow_neg_one]
      _ = (L : ℝ) ^ (-c_stab) := by
          rw [← Real.rpow_add hL_pos]; norm_num [c_stab]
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
  have hrpow_log : (L : ℝ) ^ (-c_stab) ≤ 2 * (Real.log x) ^ (-c_stab) := by
    have hmono : (2 * (L : ℝ)) ^ (-c_stab) ≤ (Real.log x) ^ (-c_stab) :=
      Real.rpow_le_rpow_of_nonpos hlogx_pos hlogx_le (by norm_num [c_stab])
    have hsplit : (2 * (L : ℝ)) ^ (-c_stab) = (2 : ℝ) ^ (-c_stab) * (L : ℝ) ^ (-c_stab) :=
      Real.mul_rpow (by norm_num) hL_pos.le
    rw [hsplit] at hmono
    have h2neg : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-c_stab) := by
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (-c_stab) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [c_stab])
    have hmul : (1 / 2 : ℝ) * (L : ℝ) ^ (-c_stab) ≤ (Real.log x) ^ (-c_stab) :=
      le_trans (mul_le_mul_of_nonneg_right h2neg (Real.rpow_nonneg hL_pos.le _)) hmono
    linarith
  exact le_trans hdiv_le hrpow_log

theorem inv_L_le_log_pow_neg {x : ℝ} (hx : X₀_stab ≤ x) :
    let L : ℕ := Nat.log 2 ⌊x⌋₊
    (L : ℝ)⁻¹ ≤ 2 * (Real.log x) ^ (-c_stab) := by
  intro L
  have h1 := tt_log_mul_tq_sqrt_div_le hx
  dsimp at h1
  have hL_ge : 2 ^ 32 ≤ L := by
    have hf := two_pow_32_shell_facts hx (le_rfl : x ^ α_stab ≤ x ^ α_stab)
      (by
        have h1x : 1 ≤ x := by
          have : (4 : ℝ) ≤ X₀_stab := by
            dsimp [X₀_stab]
            calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
              _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          linarith
        exact Real.rpow_le_rpow_of_exponent_le h1x (by norm_num [α_stab]))
    exact hf.1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hnum : (1 : ℝ) ≤ (tt_log L : ℝ) * (tq_sqrt L : ℝ) := by
    have htt : 1 ≤ tt_log L := by dsimp [tt_log]; omega
    have hsq : 1 ≤ tq_sqrt L := by
      dsimp [tq_sqrt]
      have : 1 ≤ L := by omega
      exact Nat.sqrt_pos.mpr this
    exact_mod_cast Nat.mul_le_mul htt hsq
  have hinv : (L : ℝ)⁻¹ ≤ ((tt_log L : ℝ) * (tq_sqrt L : ℝ)) / (L : ℝ) := by
    rw [← one_div]; exact div_le_div_of_nonneg_right hnum hL_pos.le
  exact le_trans hinv h1

theorem exp_dev_tDelta_S_le {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    2 * Real.exp (-(min ((tDelta_S L : ℝ) ^ 2 / (32 * (tM_max L : ℝ))) ((tDelta_S L : ℝ) / 8))) ≤
      2 * (1 / 2 : ℝ) ^ (96 * tt_log L) := by
  have h34 := tt_log_ge_34 hL
  have hsq := half_L_le_sq_tq_sqrt hL
  have hM_pos : 0 < tM_max L := by dsimp [tM_max]; omega
  have hM_r_pos : (0 : ℝ) < (tM_max L : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_le : 33 * tM_max L ≤ 10 * L := by
    dsimp [tM_max]; have := Nat.mul_div_le L 33; omega
  have hbranch1 : (96 * (tt_log L : ℝ)) ≤ (tDelta_S L : ℝ) ^ 2 / (32 * (tM_max L : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (96 * (tt_log L : ℝ)) * (32 * (tM_max L : ℝ)) =
        3072 * (tt_log L : ℝ) * (tM_max L : ℝ) := by ring
    have hM_r : 33 * (tM_max L : ℝ) ≤ 10 * (L : ℝ) := by exact_mod_cast hM_le
    have hsq_r : (L : ℝ) ≤ 2 * (tq_sqrt L : ℝ) ^ 2 := by exact_mod_cast hsq
    have h34_r : (34 : ℝ) ≤ (tt_log L : ℝ) := by exact_mod_cast h34
    have hds_eq : (tDelta_S L : ℝ) ^ 2 = 64 * (tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ) ^ 2 := by
      dsimp [tDelta_S]; push_cast; ring
    rw [hds_eq, h1]
    nlinarith [sq_nonneg (tq_sqrt L : ℝ), sq_nonneg (tt_log L : ℝ)]
  have hbranch2 : (96 * (tt_log L : ℝ)) ≤ (tDelta_S L : ℝ) / 8 := by
    dsimp [tDelta_S]
    have hsq_ge : 2 ^ 16 ≤ tq_sqrt L := by
      dsimp [tq_sqrt]; exact Nat.le_sqrt.mpr (by omega)
    have hsq_r : (65536 : ℝ) ≤ (tq_sqrt L : ℝ) := by exact_mod_cast hsq_ge
    push_cast
    nlinarith [show (0 : ℝ) ≤ (tt_log L : ℝ) by positivity]
  have hmin : (96 * tt_log L : ℕ) ≤
      min ((tDelta_S L : ℝ) ^ 2 / (32 * (tM_max L : ℝ))) ((tDelta_S L : ℝ) / 8) := by
    push_cast; exact le_min hbranch1 hbranch2
  have hexp : Real.exp (-(min ((tDelta_S L : ℝ) ^ 2 / (32 * (tM_max L : ℝ))) ((tDelta_S L : ℝ) / 8))) ≤
      Real.exp (-((96 * tt_log L : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr (neg_le_neg hmin)
  exact mul_le_mul_of_nonneg_left (le_trans hexp (exp_neg_nat_le_half_pow (96 * tt_log L))) (by norm_num)

end
end CollatzSynthesis

/- APAF Bioinformatics | FirstPassageShellBadTail.lean | Approved | 2026-12-07 -/
