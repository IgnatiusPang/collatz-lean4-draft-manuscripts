/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCFirstPassageChernoffAndParamsBase

/-!
# Odd-`c` First-Passage Shell Bad-Tuple Tail & Parameter Bounds (`1A-ii` Phase 2 / `#251`)

Ports the parameter inequalities of `FirstPassageStabParams.lean` and the entirety of
`FirstPassageShellBadTail.lean` for arbitrary odd `c ≥ 1`, using the `c`-scaled threshold
`X₀_stab_c c = 2 ^ (2 ^ 33 + 5000 * (Nat.log 2 c + 1))` so `c * 3 ^ tM_max L ≤ B / 2` holds
uniformly with no upper bound on `c`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCFirstPassageShellBadTailCore

open scoped BigOperators
open Filter
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCLogAveragingPassOptBase
open PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore
open PostTaoBridge.OddCFirstPassageChernoffAndParamsBase

noncomputable section

/-! ## 1. Parameter & Asymptotic Inequalities -/

private theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have hexp := Real.exp_le_exp.mpr
    (show Real.log 2 ≤ 1 by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
  rwa [Real.exp_log (by norm_num)] at hexp

theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h; linarith

theorem exp_neg_nat_le_half_pow (k : ℕ) : Real.exp (-(k : ℝ)) ≤ (1 / 2 : ℝ) ^ k := by
  have hinv : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) two_le_exp_one
  calc Real.exp (-(k : ℝ)) = (Real.exp (-1 : ℝ)) ^ k := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hinv k

theorem half_pow_tt_log_le (L : ℕ) : (1 / 2 : ℝ) ^ tt_log L ≤ 1 / (2 * ((L : ℝ) + 2)) := by
  have hlt : L + 2 < 2 ^ (Nat.log 2 (L + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) (L + 2)
  have hpow : 2 * (L + 2) ≤ 2 ^ tt_log L := by
    dsimp [tt_log]; rw [show Nat.log 2 (L + 2) + 2 = (Nat.log 2 (L + 2) + 1) + 1 by omega, pow_succ']
    omega
  rw [one_div, inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hpow)

theorem rpow_poly_decay_two_step (r : ℕ) (hr : 32 ≤ r) :
    800 * (r + 3) ≤ 2 ^ (r - (r / 2 + 1)) := by
  have hbase : ∀ k : ℕ,
      800 * (k + 32 + 3) ≤ 2 ^ ((k + 32) - ((k + 32) / 2 + 1)) ∧
        800 * (k + 33 + 3) ≤ 2 ^ ((k + 33) - ((k + 33) / 2 + 1)) := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · constructor <;> decide
      · constructor <;> decide
      · have h0 := (ih k (by omega)).1; have h1 := (ih k (by omega)).2
        rw [show (k + 2 + 32) - ((k + 2 + 32) / 2 + 1) = ((k + 32) - ((k + 32) / 2 + 1)) + 1 by omega,
          show (k + 2 + 33) - ((k + 2 + 33) / 2 + 1) = ((k + 33) - ((k + 33) / 2 + 1)) + 1 by omega,
          pow_succ', pow_succ']
        constructor <;> omega
  have hk := (hbase (r - 32)).1
  rwa [Nat.sub_add_cancel hr] at hk

private theorem log_params_of_ge {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    let r := Nat.log 2 L
    32 ≤ r ∧ 2 ^ r ≤ L ∧ tt_log L ≤ r + 3 ∧ tq_sqrt L < 2 ^ (r / 2 + 1) := by
  intro r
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
  have hsqrt : tq_sqrt L < 2 ^ (r / 2 + 1) := by
    dsimp [tq_sqrt]; refine Nat.sqrt_lt'.mpr ?_
    calc L < 2 ^ (r + 1) := hL_lt
      _ ≤ 2 ^ (2 * (r / 2 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ (r / 2 + 1)) ^ 2 := by rw [Nat.pow_mul']
  exact ⟨hr_ge, hr_pow, hlog2, hsqrt⟩

theorem tDelta_S_le_div_50 {L : ℕ} (hL : 2 ^ 32 ≤ L) : tDelta_S L ≤ L / 50 := by
  obtain ⟨hr_ge, hr_pow, hlog2, hsqrt⟩ := log_params_of_ge hL
  have hstep := rpow_poly_decay_two_step (Nat.log 2 L) hr_ge
  have h50 : 50 * tDelta_S L ≤ L := by
    dsimp [tDelta_S]
    calc 50 * (8 * tt_log L * tq_sqrt L) = (400 * tt_log L) * tq_sqrt L := by ring
      _ ≤ (400 * (Nat.log 2 L + 3)) * 2 ^ (Nat.log 2 L / 2 + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 400 hlog2) (Nat.le_of_lt hsqrt)
      _ ≤ (800 * (Nat.log 2 L + 3)) * 2 ^ (Nat.log 2 L / 2 + 1) :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 ^ (Nat.log 2 L - (Nat.log 2 L / 2 + 1)) * 2 ^ (Nat.log 2 L / 2 + 1) :=
          Nat.mul_le_mul_right _ hstep
      _ = 2 ^ Nat.log 2 L := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ ≤ L := hr_pow
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 50)).mpr (by omega)

theorem tt_log_ge_34 {L : ℕ} (hL : 2 ^ 32 ≤ L) : 34 ≤ tt_log L := by
  dsimp [tt_log]
  have h2 := Nat.log_mono_right (b := 2) (show 2 ^ 32 ≤ L + 2 by omega)
  have h32 : Nat.log 2 (2 ^ 32) = 32 := Nat.log_pow (by decide) 32
  omega

theorem half_L_le_sq_tq_sqrt {L : ℕ} (hL : 2 ^ 32 ≤ L) : L ≤ 2 * (tq_sqrt L) ^ 2 := by
  dsimp [tq_sqrt]
  have h1 : 2 ≤ Nat.sqrt L := Nat.le_sqrt.mpr (by omega)
  have hlt : L < (Nat.sqrt L + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt L
  nlinarith

theorem tDelta_1_le_div_800 {L : ℕ} (hL : 2 ^ 32 ≤ L) : tDelta_1 L ≤ L / 800 := by
  obtain ⟨hr_ge, hr_pow, hlog2, hsqrt⟩ := log_params_of_ge hL
  have hstep := rpow_poly_decay_two_step (Nat.log 2 L) hr_ge
  have h800 : 800 * tDelta_1 L ≤ L := by
    dsimp [tDelta_1]
    calc 800 * (tt_log L * tq_sqrt L) = (800 * tt_log L) * tq_sqrt L := by ring
      _ ≤ (800 * (Nat.log 2 L + 3)) * 2 ^ (Nat.log 2 L / 2 + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 800 hlog2) (Nat.le_of_lt hsqrt)
      _ ≤ 2 ^ (Nat.log 2 L - (Nat.log 2 L / 2 + 1)) * 2 ^ (Nat.log 2 L / 2 + 1) :=
          Nat.mul_le_mul_right _ hstep
      _ = 2 ^ Nat.log 2 L := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ ≤ L := hr_pow
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 800)).mpr (by omega)

private theorem log_poly_eighth_le_nat (r : ℕ) (hr : 32 ≤ r) :
    (r + 3) ^ 8 * 2 ^ 8 ≤ 2 ^ (3 * r) := by
  have hlin : ∀ k : ℕ, k + 35 ≤ 2 ^ (k / 4 + 6) := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases lt_or_ge k 4 with hk | hk
      · interval_cases k <;> decide
      · have ih4 := ih (k - 4) (by omega)
        rw [show k / 4 + 6 = ((k - 4) / 4 + 6) + 1 by omega, pow_succ]; omega
  set k := r - 32
  have h1 : r + 3 ≤ 2 ^ (k / 4 + 6) := by rw [show r = k + 32 by omega]; exact hlin k
  calc (r + 3) ^ 8 * 2 ^ 8 ≤ (2 ^ (k / 4 + 6)) ^ 8 * 2 ^ 8 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 8)
    _ = 2 ^ (8 * (k / 4 + 6) + 8) := by rw [← pow_mul, mul_comm (k / 4 + 6) 8, ← pow_add]
    _ ≤ 2 ^ (3 * r) := Nat.pow_le_pow_right (by decide) (by omega)

theorem exp_dev_tDelta_S_le {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    2 * Real.exp (-(min ((tDelta_S L : ℝ) ^ 2 / (32 * (tM_max L : ℝ))) ((tDelta_S L : ℝ) / 8))) ≤
      2 * (1 / 2 : ℝ) ^ (96 * tt_log L) := by
  have h34 := tt_log_ge_34 hL; have hsq := half_L_le_sq_tq_sqrt hL
  have hM_pos : 0 < tM_max L := by dsimp [tM_max]; omega
  have hM_le : 33 * tM_max L ≤ 10 * L := by dsimp [tM_max]; have := Nat.mul_div_le L 33; omega
  have hb1 : (96 * (tt_log L : ℝ)) ≤ (tDelta_S L : ℝ) ^ 2 / (32 * (tM_max L : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hM_r : 33 * (tM_max L : ℝ) ≤ 10 * (L : ℝ) := by exact_mod_cast hM_le
    have hsq_r : (L : ℝ) ≤ 2 * (tq_sqrt L : ℝ) ^ 2 := by exact_mod_cast hsq
    have h34_r : (34 : ℝ) ≤ (tt_log L : ℝ) := by exact_mod_cast h34
    have hds : (tDelta_S L : ℝ) ^ 2 = 64 * (tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ) ^ 2 := by
      dsimp [tDelta_S]; push_cast; ring
    rw [hds]; nlinarith [sq_nonneg (tq_sqrt L : ℝ), sq_nonneg (tt_log L : ℝ)]
  have hb2 : (96 * (tt_log L : ℝ)) ≤ (tDelta_S L : ℝ) / 8 := by
    dsimp [tDelta_S]
    have hsq_r : (65536 : ℝ) ≤ (tq_sqrt L : ℝ) := by
      exact_mod_cast (show 2 ^ 16 ≤ tq_sqrt L by dsimp [tq_sqrt]; exact Nat.le_sqrt.mpr (by omega))
    push_cast; nlinarith [show (0 : ℝ) ≤ (tt_log L : ℝ) by positivity]
  have hmin : ((96 * tt_log L : ℕ) : ℝ) ≤
      min ((tDelta_S L : ℝ) ^ 2 / (32 * (tM_max L : ℝ))) ((tDelta_S L : ℝ) / 8) := by
    push_cast; exact le_min hb1 hb2
  exact mul_le_mul_of_nonneg_left
    ((Real.exp_le_exp.mpr (neg_le_neg hmin)).trans (exp_neg_nat_le_half_pow _)) (by norm_num)

/-! ## 2. Odd-`c` Bad-Tuple Shell Weight Bound -/

theorem oddShell_bad_tuple_weight_le_odd_c {c a b m M_max : ℕ} (hc_odd : c % 2 = 1)
    (ha : 1 ≤ a) (hab : a ≤ b) (hm : m ≤ M_max) (Bad : List ℕ → Prop) [DecidablePred Bad] :
    ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ Bad (syrHalvingTupleC c m n)), (n : ℝ)⁻¹ ≤
      ((m : ℝ) * (27 / 32 : ℝ) ^ M_max + geomRealTupleExpect m (fun l => if Bad l then 1 else 0)) *
          ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ))) +
        (1 + (m : ℝ) * (27 / 32 : ℝ) ^ M_max) * ((2 : ℝ) ^ (3 * M_max + 1) / (a : ℝ)) := by
  classical
  let K := 3 * M_max
  let S_hi := (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ K + 1 ≤ (syrHalvingTupleC c m n).sum)
  let S_lo := (Finset.Ico a b).filter
    (fun n => n % 2 = 1 ∧ (syrHalvingTupleC c m n).sum ≤ K ∧ Bad (syrHalvingTupleC c m n))
  have hsub_part : (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ Bad (syrHalvingTupleC c m n)) ⊆
      S_hi ∪ S_lo := fun n hn => by
    rcases Finset.mem_filter.mp hn with ⟨h1, h2, h3⟩; rw [Finset.mem_union]
    by_cases hgt : K + 1 ≤ (syrHalvingTupleC c m n).sum
    · exact Or.inl (Finset.mem_filter.mpr ⟨h1, h2, hgt⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨h1, h2, by omega, h3⟩)
  have hsplit : ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ Bad (syrHalvingTupleC c m n)),
        (n : ℝ)⁻¹ ≤ ∑ n ∈ S_hi, (n : ℝ)⁻¹ + ∑ n ∈ S_lo, (n : ℝ)⁻¹ := by
    have h1 : ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ Bad (syrHalvingTupleC c m n)), (n : ℝ)⁻¹ ≤
        ∑ n ∈ S_hi ∪ S_lo, (n : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_part fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
    have h2 := Finset.sum_union_inter (f := fun x : ℕ => (x : ℝ)⁻¹) (s₁ := S_hi) (s₂ := S_lo)
    have h3 : 0 ≤ ∑ x ∈ S_hi ∩ S_lo, (x : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hhi_bd := oddShell_sumSyracuseVal_gt_le_odd_c hc_odd ha hab hm
  let L_bad : Finset (List ℕ) := S_lo.image (syrHalvingTupleC c m)
  let fib (l : List ℕ) := (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ syrHalvingTupleC c m n = l)
  have hS_lo_sub : S_lo ⊆ L_bad.biUnion fib := fun n hn => by
    rcases Finset.mem_filter.mp hn with ⟨h1, h2, _, _⟩
    exact Finset.mem_biUnion.mpr ⟨syrHalvingTupleC c m n, Finset.mem_image_of_mem _ hn,
      Finset.mem_filter.mpr ⟨h1, h2, rfl⟩⟩
  have hL_props : ∀ l ∈ L_bad, l.length = m ∧ (∀ x ∈ l, 1 ≤ x) ∧ l.sum ≤ K ∧ Bad l := fun l hl => by
    rcases Finset.mem_image.mp hl with ⟨n, hn, rfl⟩
    rcases Finset.mem_filter.mp hn with ⟨hico, hodd, hs, hb⟩
    exact ⟨syrHalvingTupleC_length c m n,
      syrHalvingTupleC_pos hc_odd (le_trans ha (Finset.mem_Ico.mp hico).1) hodd, hs, hb⟩
  have hfib_le : ∀ l ∈ L_bad, ∑ n ∈ fib l, (n : ℝ)⁻¹ ≤
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l.sum) * Real.log ((b : ℝ) / (a : ℝ)) + 2 / (a : ℝ) :=
    fun l hl => by
      obtain ⟨hlen, hpos, _, _⟩ := hL_props l hl
      simpa [fib, hlen] using oddShell_cylinder_weight_le_odd_c hc_odd ha hab l hpos
  have hsum_geom := finset_sum_geomRealWeight_le_expect m K Bad L_bad hL_props
  have hcard_le := lists_sum_le_card_le_two_pow K L_bad fun l hl =>
    let h := hL_props l hl; ⟨h.2.1, h.2.2.1⟩
  have hlog_nn : 0 ≤ Real.log ((b : ℝ) / (a : ℝ)) :=
    Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr ha)).mpr (by exact_mod_cast hab))
  have hlo_bd : ∑ n ∈ S_lo, (n : ℝ)⁻¹ ≤
      geomRealTupleExpect m (fun l => if Bad l then 1 else 0) *
          ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ))) +
        (2 : ℝ) ^ (3 * M_max + 1) / (a : ℝ) := by
    calc ∑ n ∈ S_lo, (n : ℝ)⁻¹ ≤ ∑ n ∈ L_bad.biUnion fib, (n : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_lo_sub (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ ∑ l ∈ L_bad, ∑ n ∈ fib l, (n : ℝ)⁻¹ :=
          sum_biUnion_le_of_nonneg L_bad fib _ (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ ∑ l ∈ L_bad, ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l.sum) * Real.log ((b : ℝ) / (a : ℝ)) + 2 / (a : ℝ)) :=
          Finset.sum_le_sum hfib_le
      _ = (∑ l ∈ L_bad, (1 / 2 : ℝ) ^ l.sum) * ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ))) +
            (L_bad.card : ℝ) * (2 / (a : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ geomRealTupleExpect m (fun l => if Bad l then 1 else 0) *
            ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ))) + (2 : ℝ) ^ K * (2 / (a : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_right hsum_geom (by positivity))
            (mul_le_mul_of_nonneg_right hcard_le (by positivity))
      _ = _ := by rw [show (2 : ℝ) ^ (3 * M_max + 1) = (2 : ℝ) ^ K * 2 by dsimp [K]; rw [pow_succ]]; ring
  linarith

/-! ## 3. Shell Facts, `c`-Scaled Threshold, & `iterSyracuseC_le_B_of_sum_ge` -/

theorem two_pow_32_shell_facts {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    let B := ⌊x⌋₊
    let L := Nat.log 2 B
    2 ^ 32 ≤ L ∧ 2 ^ 32 ≤ B ∧ 2 ≤ Y ∧ ⌈Y⌉₊ + 4 ≤ ⌈Y ^ α_stab⌉₊ ∧
      (B : ℝ) ≤ (⌈Y⌉₊ : ℝ) ∧ ((⌈Y ^ α_stab⌉₊ : ℝ) ≤ 2 * Y ^ α_stab) ∧
      Y ^ α_stab ≤ (2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ)) := by
  intro B L
  have hx_ge : (2 : ℝ) ^ ((2 : ℝ) ^ 33) ≤ x := hx
  have h4_le_X0 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hx_pos : 0 < x := by linarith
  have hB_ge : 2 ^ 32 ≤ B := Nat.le_floor (by
    calc ((2 ^ 32 : ℕ) : ℝ) = (2 : ℝ) ^ (32 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ x := hx_ge)
  have hx_lt_pow : x < (2 : ℝ) ^ (L + 1) := by
    have hB1 : x < (B : ℝ) + 1 := Nat.lt_floor_add_one x
    have hBp : (B : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide) B
    linarith
  have hL_ge : 2 ^ 32 ≤ L := by
    have he : (2 : ℝ) ^ 33 < ((L + 1 : ℕ) : ℝ) :=
      (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp
        (by rw [Real.rpow_natCast]; exact lt_of_le_of_lt hx_ge hx_lt_pow)
    have hn : 2 ^ 33 < L + 1 := by
      have : ((2 ^ 33 : ℕ) : ℝ) < ((L + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]; exact he
      exact_mod_cast this
    omega
  have hY_ge_x : x ≤ Y := le_trans (by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ α_stab := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab])) hY_lo
  have hY_pos : 0 < Y := by linarith
  have hYa_ge : 16 * Y ≤ Y ^ α_stab := by
    have h1 : (2 : ℝ) ^ (200 : ℝ) ≤ Y :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (le_trans hx_ge hY_ge_x)
    have h02 : (2 : ℝ) ^ 4 ≤ Y ^ (α_stab - 1) := by
      calc (2 : ℝ) ^ 4 = ((2 : ℝ) ^ (200 : ℝ)) ^ (1 / 50 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num), show (200 : ℝ) * (1 / 50 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
        _ ≤ Y ^ (α_stab - 1) := by
            rw [show α_stab - 1 = (1 / 50 : ℝ) by norm_num [α_stab]]
            exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    calc 16 * Y = (2 : ℝ) ^ 4 * Y := by norm_num
      _ ≤ Y ^ (α_stab - 1) * Y ^ (1 : ℝ) := by rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right h02 hY_pos.le
      _ = Y ^ α_stab := by rw [← Real.rpow_add hY_pos]; norm_num
  have hgap : ⌈Y⌉₊ + 4 ≤ ⌈Y ^ α_stab⌉₊ := by
    have h3 : ((⌈Y⌉₊ + 4 : ℕ) : ℝ) < (⌈Y ^ α_stab⌉₊ : ℝ) := by
      push_cast; linarith [Nat.ceil_lt_add_one hY_pos.le, Nat.le_ceil (Y ^ α_stab)]
    exact_mod_cast h3.le
  have hYa_pow : Y ^ α_stab ≤ (2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ)) := by
    calc Y ^ α_stab ≤ (x ^ (α_stab ^ 2)) ^ α_stab := Real.rpow_le_rpow hY_pos.le hY_hi (by norm_num [α_stab])
      _ = x ^ (α_stab ^ 2 * α_stab) := by rw [← Real.rpow_mul hx_pos.le]
      _ ≤ x ^ (1062 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab])
      _ ≤ ((2 : ℝ) ^ (L + 1)) ^ (1062 / 1000 : ℝ) := Real.rpow_le_rpow hx_pos.le hx_lt_pow.le (by norm_num)
      _ = (2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; rfl
  exact ⟨hL_ge, hB_ge, by linarith, hgap,
    le_trans (Nat.floor_le hx_pos.le) (le_trans hY_ge_x (Nat.le_ceil Y)),
    by linarith [Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hY_pos α_stab).le], hYa_pow⟩

/-- Exact `c`-scaling consequences of `X₀_stab_c c ≤ x`:
`5000 * (Nat.log 2 c + 1) ≤ L`, `c < 2 ^ (Nat.log 2 c + 1)`, and `c ≤ B`. -/
theorem c_shell_log_facts {c : ℕ} {x : ℝ} (hx : X₀_stab_c c ≤ x) :
    let B := ⌊x⌋₊
    let L := Nat.log 2 B
    5000 * (Nat.log 2 c + 1) ≤ L ∧ 2 ^ 32 ≤ L ∧ c < 2 ^ (Nat.log 2 c + 1) ∧ c ≤ B := by
  intro B L
  have hx0 : X₀_stab ≤ x := le_trans (X₀_stab_le_X₀_stab_c c) hx
  have hB1 : x < (B : ℝ) + 1 := Nat.lt_floor_add_one x
  have hBp : (B : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide) B
  have hx_lt : x < (2 : ℝ) ^ ((L + 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; linarith
  have he : (2 : ℝ) ^ 33 + 5000 * ((Nat.log 2 c + 1 : ℕ) : ℝ) < ((L + 1 : ℕ) : ℝ) :=
    (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp (lt_of_le_of_lt hx hx_lt)
  have hn : 2 ^ 33 + 5000 * (Nat.log 2 c + 1) < L + 1 := by
    have : ((2 ^ 33 + 5000 * (Nat.log 2 c + 1) : ℕ) : ℝ) < ((L + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat]; exact he
    exact_mod_cast this
  have hc_lt : c < 2 ^ (Nat.log 2 c + 1) := Nat.lt_pow_succ_log_self (by decide) c
  have hB_pos : B ≠ 0 := by
    intro h0; have : L = 0 := by dsimp [L]; rw [h0, Nat.log_zero_right]
    omega
  have hc_le_B : c ≤ B := le_trans hc_lt.le (le_trans (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.pow_log_le_self 2 hB_pos))
  exact ⟨by omega, by omega, hc_lt, hc_le_B⟩

theorem iterSyracuseC_le_B_of_sum_ge {c : ℕ} {x Y : ℝ} {n : ℕ}
    (hx : X₀_stab_c c ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2))
    (hn : n ∈ oddShell Y α_stab)
    (hsum : 2 * tM_max (Nat.log 2 ⌊x⌋₊) - tDelta_S (Nat.log 2 ⌊x⌋₊) ≤
      (syrHalvingTupleC c (tM_max (Nat.log 2 ⌊x⌋₊)) n).sum) :
    (syrOddStepC c)^[tM_max (Nat.log 2 ⌊x⌋₊)] n ≤ ⌊x⌋₊ := by
  set B := ⌊x⌋₊; set L := Nat.log 2 B; set M := tM_max L; set Δ := tDelta_S L
  have hx0 : X₀_stab ≤ x := le_trans (X₀_stab_le_X₀_stab_c c) hx
  have hf := two_pow_32_shell_facts hx0 hY_lo hY_hi
  obtain ⟨hc_L, hL_ge, hc_lt, _⟩ := c_shell_log_facts hx
  have hY_ge2 : 2 ≤ Y := hf.2.2.1
  have hY_pos : 0 < Y := by linarith
  have hn_pos : 1 ≤ n := oddShell_pos hY_ge2 hn
  have hL_ge : 2 ^ 32 ≤ L := by omega
  have h2L_le_B : (2 : ℝ) ^ L ≤ (B : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by
      intro h0
      have hL0 : L = 0 := by dsimp [L]; rw [h0, Nat.log_zero_right]
      omega)
  have h2L1_le : (2 : ℝ) ^ (L - 1) ≤ (B : ℝ) / 2 := by
    have h2 : (2 : ℝ) ^ (L - 1) = (2 : ℝ) ^ L / 2 := by
      conv_rhs => rw [show L = (L - 1) + 1 by omega, pow_succ]
      ring
    linarith
  have hc3M_le : (c : ℝ) * (3 : ℝ) ^ M ≤ (B : ℝ) / 2 := by
    have h3M : (3 : ℝ) ^ M ≤ (2 : ℝ) ^ (16 * (L / 33)) := by
      rw [show (3 : ℝ) ^ M = ((3 : ℝ) ^ 10) ^ (L / 33) by dsimp [M, tM_max]; rw [pow_mul],
        show (2 : ℝ) ^ (16 * (L / 33)) = ((2 : ℝ) ^ 16) ^ (L / 33) by rw [pow_mul]]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    have hc_r : (c : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 c + 1) := by exact_mod_cast hc_lt.le
    calc (c : ℝ) * (3 : ℝ) ^ M ≤ (2 : ℝ) ^ (Nat.log 2 c + 1) * (2 : ℝ) ^ (16 * (L / 33)) :=
          mul_le_mul hc_r h3M (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((Nat.log 2 c + 1) + 16 * (L / 33)) := (pow_add 2 _ _).symm
      _ ≤ (2 : ℝ) ^ (L - 1) := pow_le_pow_right₀ (by norm_num) (by
          change 5000 * (Nat.log 2 c + 1) ≤ L at hc_L; omega)
      _ ≤ (B : ℝ) / 2 := h2L1_le
  have hn_lt : (n : ℝ) ≤ 2 * Y ^ α_stab := by
    have : (n : ℝ) ≤ (⌈Y ^ α_stab⌉₊ : ℝ) := by
      exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2.le
    linarith [hf.2.2.2.2.2.1]
  set S := (syrHalvingTupleC c M n).sum
  have haff_r : (2 : ℝ) ^ S * ((syrOddStepC c)^[M] n : ℝ) ≤
      (3 : ℝ) ^ M * (n : ℝ) + (c : ℝ) * (3 : ℝ) ^ M * (2 : ℝ) ^ S := by
    exact_mod_cast iterSyracuseC_le_affine c M n hn_pos
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hΔ_le : Δ ≤ L / 50 := tDelta_S_le_div_50 hL_ge
  have h34_pow : (3 / 4 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ (4 * (L / 33)) := by
    rw [show (3 / 4 : ℝ) ^ M = ((3 / 4 : ℝ) ^ 10) ^ (L / 33) by dsimp [M, tM_max]; rw [pow_mul], pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hterm1 : (3 : ℝ) ^ M * (n : ℝ) / (2 : ℝ) ^ S ≤ (B : ℝ) / 2 := by
    have hfrac : (3 : ℝ) ^ M / (2 : ℝ) ^ S ≤ (3 / 4 : ℝ) ^ M * (2 : ℝ) ^ Δ := by
      rw [div_le_iff₀ h2S_pos]
      calc (3 : ℝ) ^ M = (3 / 4 : ℝ) ^ M * (2 : ℝ) ^ (2 * M) := by
            rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, ← mul_pow]; norm_num
        _ ≤ (3 / 4 : ℝ) ^ M * ((2 : ℝ) ^ S * (2 : ℝ) ^ Δ) :=
            mul_le_mul_of_nonneg_left (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
        _ = (3 / 4 : ℝ) ^ M * (2 : ℝ) ^ Δ * (2 : ℝ) ^ S := by ring
    have hexp_cmp : (Δ : ℝ) + (L + 1 : ℝ) * (1062 / 1000 : ℝ) + 1 - ((4 * (L / 33) : ℕ) : ℝ) ≤
        ((L - 1 : ℕ) : ℝ) := by
      have h50_r : 50 * (Δ : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast le_trans (Nat.mul_le_mul_left 50 hΔ_le) (Nat.mul_div_le L 50)
      have h33_r : (L : ℝ) ≤ 33 * ((L / 33 : ℕ) : ℝ) + 32 := by
        exact_mod_cast (by have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); omega : L ≤ 33 * (L / 33) + 32)
      have hL_r : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
      rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one, show ((4 * (L / 33) : ℕ) : ℝ) = 4 * ((L / 33 : ℕ) : ℝ) by push_cast; rfl]
      linarith
    have hrpow_bd : (1 / 2 : ℝ) ^ (4 * (L / 33)) * (2 : ℝ) ^ Δ * (2 * Y ^ α_stab) ≤ (2 : ℝ) ^ (L - 1) := by
      calc (1 / 2 : ℝ) ^ (4 * (L / 33)) * (2 : ℝ) ^ Δ * (2 * Y ^ α_stab)
          ≤ (2 : ℝ) ^ (-((4 * (L / 33) : ℕ) : ℝ)) * (2 : ℝ) ^ (Δ : ℝ) *
              ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ))) := by
            rw [show (1 / 2 : ℝ) ^ (4 * (L / 33)) = (2 : ℝ) ^ (-((4 * (L / 33) : ℕ) : ℝ)) by
              rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)], Real.rpow_natCast, Real.rpow_one]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf.2.2.2.2.2.2 (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ ((Δ : ℝ) + (L + 1 : ℝ) * (1062 / 1000 : ℝ) + 1 - ((4 * (L / 33) : ℕ) : ℝ)) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
        _ ≤ (2 : ℝ) ^ ((L - 1 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_cmp
        _ = (2 : ℝ) ^ (L - 1) := Real.rpow_natCast _ _
    have h2L_ge : 2 ^ 32 ≤ L := hf.1
    calc (3 : ℝ) ^ M * (n : ℝ) / (2 : ℝ) ^ S = ((3 : ℝ) ^ M / (2 : ℝ) ^ S) * (n : ℝ) := by ring
      _ ≤ ((3 / 4 : ℝ) ^ M * (2 : ℝ) ^ Δ) * (2 * Y ^ α_stab) := mul_le_mul hfrac hn_lt (Nat.cast_nonneg _) (by positivity)
      _ ≤ ((1 / 2 : ℝ) ^ (4 * (L / 33)) * (2 : ℝ) ^ Δ) * (2 * Y ^ α_stab) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h34_pow (by positivity)) (by positivity)
      _ ≤ (B : ℝ) / 2 := le_trans hrpow_bd h2L1_le
  have hdiv : ((syrOddStepC c)^[M] n : ℝ) ≤ (3 : ℝ) ^ M * (n : ℝ) / (2 : ℝ) ^ S + (c : ℝ) * (3 : ℝ) ^ M :=
    le_of_mul_le_mul_right (by rw [add_mul, div_mul_cancel₀ _ h2S_pos.ne']; linarith [haff_r]) h2S_pos
  exact_mod_cast (by linarith [hterm1, hc3M_le] : ((syrOddStepC c)^[M] n : ℝ) ≤ (B : ℝ))

theorem tt_log_mul_tq_sqrt_div_le {x : ℝ} (hx : X₀_stab ≤ x) :
    let L := Nat.log 2 ⌊x⌋₊
    ((tt_log L : ℝ) * (tq_sqrt L : ℝ)) / (L : ℝ) ≤ 2 * (Real.log x) ^ (-c_stab) := by
  intro L
  set B := ⌊x⌋₊
  have h4 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hL_ge := (two_pow_32_shell_facts hx (le_rfl : x ^ α_stab ≤ x ^ α_stab)
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab]))).1
  obtain ⟨hr_ge, hr_pow, hlog2, hsqrt⟩ := log_params_of_ge hL_ge
  set r := Nat.log 2 L
  have hnat8 : (tt_log L * tq_sqrt L) ^ 8 ≤ L ^ 7 := by
    calc (tt_log L * tq_sqrt L) ^ 8 ≤ ((r + 3) * 2 ^ (r / 2 + 1)) ^ 8 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul hlog2 (Nat.le_of_lt hsqrt)) 8
      _ = (r + 3) ^ 8 * 2 ^ (8 * (r / 2 + 1)) := by rw [mul_pow, ← pow_mul, mul_comm (r / 2 + 1) 8]
      _ ≤ (r + 3) ^ 8 * 2 ^ (4 * r + 8) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = ((r + 3) ^ 8 * 2 ^ 8) * 2 ^ (4 * r) := by rw [pow_add]; ring
      _ ≤ 2 ^ (3 * r) * 2 ^ (4 * r) := Nat.mul_le_mul_right _ (log_poly_eighth_le_nat r hr_ge)
      _ = (2 ^ r) ^ 7 := by rw [← pow_add, ← pow_mul]; congr 1; omega
      _ ≤ L ^ 7 := Nat.pow_le_pow_left hr_pow 7
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hprod_le : (tt_log L : ℝ) * (tq_sqrt L : ℝ) ≤ (L : ℝ) ^ (7 / 8 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hnat8 : ((tt_log L : ℝ) * (tq_sqrt L : ℝ)) ^ (8 : ℕ) ≤ (L : ℝ) ^ (7 : ℕ))
      (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.rpow_natCast ((tt_log L : ℝ) * _), ← Real.rpow_natCast (L : ℝ),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hL_pos.le] at h1
    norm_num at h1; exact h1
  have hdiv_le : ((tt_log L : ℝ) * (tq_sqrt L : ℝ)) / (L : ℝ) ≤ (L : ℝ) ^ (-c_stab) := by
    calc ((tt_log L : ℝ) * (tq_sqrt L : ℝ)) / (L : ℝ)
        ≤ (L : ℝ) ^ (7 / 8 : ℝ) / (L : ℝ) := div_le_div_of_nonneg_right hprod_le hL_pos.le
      _ = (L : ℝ) ^ (7 / 8 : ℝ) * (L : ℝ) ^ (-1 : ℝ) := by rw [div_eq_mul_inv, Real.rpow_neg_one]
      _ = (L : ℝ) ^ (-c_stab) := by rw [← Real.rpow_add hL_pos]; norm_num [c_stab]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_le : Real.log x ≤ 2 * (L : ℝ) := by
    have hx_lt : x < (2 : ℝ) ^ (L + 1) := by
      have hB1 : x < (B : ℝ) + 1 := Nat.lt_floor_add_one x
      have hBp : (B : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide) B
      linarith
    have hl1 := Real.log_le_log (by linarith : 0 < x) hx_lt.le
    rw [Real.log_pow] at hl1
    calc Real.log x ≤ ((L + 1 : ℕ) : ℝ) * Real.log 2 := hl1
      _ ≤ (2 * (L : ℝ)) * 1 := mul_le_mul (by exact_mod_cast (by omega : L + 1 ≤ 2 * L))
          (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
          (Real.log_pos (by norm_num)).le (by positivity)
      _ = 2 * (L : ℝ) := mul_one _
  have hmono := Real.rpow_le_rpow_of_nonpos hlogx_pos hlogx_le (show (-c_stab : ℝ) ≤ 0 by norm_num [c_stab])
  rw [Real.mul_rpow (by norm_num) hL_pos.le] at hmono
  have h2neg : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-c_stab) := by
    calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (-c_stab) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [c_stab])
  have hmul : (1 / 2 : ℝ) * (L : ℝ) ^ (-c_stab) ≤ (Real.log x) ^ (-c_stab) :=
    le_trans (mul_le_mul_of_nonneg_right h2neg (Real.rpow_nonneg hL_pos.le _)) hmono
  linarith

theorem inv_L_le_log_pow_neg {x : ℝ} (hx : X₀_stab ≤ x) :
    let L := Nat.log 2 ⌊x⌋₊
    (L : ℝ)⁻¹ ≤ 2 * (Real.log x) ^ (-c_stab) := by
  intro L
  have h4 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h1x : 1 ≤ x := by linarith
  have hL_ge := (two_pow_32_shell_facts hx (le_rfl : x ^ α_stab ≤ x ^ α_stab)
    (Real.rpow_le_rpow_of_exponent_le h1x (by norm_num [α_stab]))).1
  have hnum : (1 : ℝ) ≤ (tt_log L : ℝ) * (tq_sqrt L : ℝ) := by
    exact_mod_cast Nat.mul_le_mul (show 1 ≤ tt_log L by dsimp [tt_log]; omega)
      (Nat.sqrt_pos.mpr (by omega : 1 ≤ L))
  have h1 := tt_log_mul_tq_sqrt_div_le hx; dsimp only at h1
  exact le_trans (by rw [← one_div]; exact div_le_div_of_nonneg_right hnum (by exact_mod_cast (by omega : 0 < L).le)) h1

end
end PostTaoBridge.OddCFirstPassageShellBadTailCore

/- APAF Bioinformatics | OddCFirstPassageShellBadTailCore.lean | Approved | 2026-12-26 -/
