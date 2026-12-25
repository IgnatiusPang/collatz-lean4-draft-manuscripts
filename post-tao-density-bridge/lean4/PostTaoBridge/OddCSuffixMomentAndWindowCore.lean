/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCMultiLegCoalescenceCore

/-!
# Odd-`c` Suffix-Height `√` Moment Tail & Good-Slice Drop Window (`#234`)

Ports `SuffixMomentAndPointwiseFiber.lean` to odd `c ≥ 1` on top of
`OddCMultiLegCoalescenceCore` (`#233`), strictly decoupled from `OddCModularTwistedTransferCore`:
1. `oddDyadicShell_suffix_height_sqrt_moment_tail_odd_c` (`14 / 2 ^ H`): transferred in a few lines
   by exact cylinder-event invariance (`oddDyadicShell_syrHalvingTupleC_pred_card_eq`).
2. `oddDyadicShell_sum_outside_window_tail_odd_c` (`2 / 2 ^ (B0 / 128)`): transferred identically
   via `oddDyadicShell_syrHalvingTupleC_pred_not_card_eq`.
3. `goodSuffixSlice_drop_and_odd_window_odd_c`: retains all five exact `3x + 1` conclusions with
   zero constant degradation under `220 ≤ m_odd`, `2 * H ≤ m_odd / 22`, and `c ≤ 2 ^ (m_odd / 2)`.
-/

namespace PostTaoBridge.OddCSuffixMomentAndWindowCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SyracusePreExhaustionCoalescence
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.SuffixMomentAndPointwiseFiber
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCMultiLegCoalescenceCore

/-! ## 1. Transferred Suffix `√` Moment & Sum-Window Tails (Zero Constant Loss) -/

/-- Exact odd-`c` transfer of `oddDyadicShell_suffix_height_sqrt_moment_tail` (`14 / 2 ^ H`). -/
theorem oddDyadicShell_suffix_height_sqrt_moment_tail_odd_c
    {c : ℕ} (hc_odd : c % 2 = 1) (K t M H : ℕ) (hK : 1 ≤ K) (hM : M ≤ K - 1) :
    (((oddDyadicShell (K + 1)).filter (fun x =>
        (syrHalvingTupleC c t x).sum ≤ M ∧
        2 ^ ((syrHalvingTupleC c t x).sum + 2 * H) ≤
          syracuseTupleC (syrHalvingTupleC c t x))).card : ℝ) ≤
      ((oddDyadicShell (K + 1)).card : ℝ) * (14 / (2 : ℝ) ^ H) := by
  let P : List ℕ → Prop := fun ks => ks.sum ≤ M ∧ 2 ^ (ks.sum + 2 * H) ≤ syracuseTupleC ks
  have hcard_eq :
      ((oddDyadicShell (K + 1)).filter (fun x => P (syrHalvingTupleC c t x))).card =
      ((oddDyadicShell (K + 1)).filter (fun x => P (syrHalvingTuple t x))).card := by
    convert oddDyadicShell_syrHalvingTupleC_pred_card_eq (j := t) hc_odd hK P
      (fun _ _ _ hP => hP.1.trans hM)
  change (((oddDyadicShell (K + 1)).filter (fun x => P (syrHalvingTupleC c t x))).card : ℝ) ≤ _
  rw [hcard_eq]
  exact oddDyadicShell_suffix_height_sqrt_moment_tail K t M H hK hM

/-- Exact odd-`c` transfer of `oddDyadicShell_sum_outside_window_tail` (`2 / 2 ^ (B0 / 128)`). -/
theorem oddDyadicShell_sum_outside_window_tail_odd_c
    {c : ℕ} (hc_odd : c % 2 = 1) (K t : ℕ) (hK : 1 ≤ K)
    (hhorizon : 2 * t + (t / 16 + 1) ≤ K - 1) :
    let B0 := t / 16 + 1
    (((oddDyadicShell (K + 1)).filter
        (fun x => ¬ (2 * t - B0 ≤ (syrHalvingTupleC c t x).sum ∧
          (syrHalvingTupleC c t x).sum ≤ 2 * t + B0))).card : ℝ) ≤
      ((oddDyadicShell (K + 1)).card : ℝ) * (2 / (2 : ℝ) ^ (B0 / 128)) := by
  intro B0
  let P : List ℕ → Prop := fun ks => 2 * t - B0 ≤ ks.sum ∧ ks.sum ≤ 2 * t + B0
  have hcard_eq :
      ((oddDyadicShell (K + 1)).filter (fun x => ¬ P (syrHalvingTupleC c t x))).card =
      ((oddDyadicShell (K + 1)).filter (fun x => ¬ P (syrHalvingTuple t x))).card := by
    convert oddDyadicShell_syrHalvingTupleC_pred_not_card_eq (j := t) hc_odd hK P
      (fun _ _ _ hP => hP.2.trans hhorizon)
  change (((oddDyadicShell (K + 1)).filter (fun x => ¬ P (syrHalvingTupleC c t x))).card : ℝ) ≤ _
  rw [hcard_eq]
  exact oddDyadicShell_sum_outside_window_tail K t hK hhorizon

/-! ## 2. Odd-`c` Good-Suffix Drop & `3`-Shell Window (`c ≤ 2 ^ (m_odd / 2)`) -/

/-- Retains all five exact conclusions of `goodSuffixSlice_drop_and_odd_window` for every odd
`c ≤ 2 ^ (m_odd / 2)`, absorbing `c` inside the `16 * (m_odd / 22)` bits of headroom in
`3 ^ t * 2 ^ m_odd`. -/
theorem goodSuffixSlice_drop_and_odd_window_odd_c
    {c : ℕ} (hc_odd : c % 2 = 1) (m_odd H : ℕ)
    (hm : 220 ≤ m_odd) (hH : 2 * H ≤ m_odd / 22) (hc_le : c ≤ 2 ^ (m_odd / 2)) :
    let q := m_odd / 22
    let t := 10 * q
    let B0 := t / 16 + 1
    2 * t + B0 ≤ m_odd - 2 ∧
    19 * q ≤ 2 * t - B0 ∧
    (∀ S ∈ Finset.Icc (2 * t - B0) (2 * t + B0), ∀ x ∈ oddDyadicShell (m_odd + 1),
      syrHalvingTupleC c t x ∈ goodSuffixSlice t S H →
      let y := Nat.iterate (syrOddStepC c) t x
      let k_tgt := Nat.log 2 ((3 ^ t * 2 ^ m_odd) / 2 ^ S)
      y % 2 = 1 ∧
      (y : ℝ) < (2 : ℝ) ^ ((9 / 10 : ℝ) * (m_odd : ℝ)) ∧
      m_odd / 2 ≤ k_tgt ∧
      2 ^ k_tgt * 2 ^ S ≤ 3 ^ t * 2 ^ m_odd ∧
      y ∈ oddDyadicShell (k_tgt + 1) ∪ oddDyadicShell (k_tgt + 2) ∪ oddDyadicShell (k_tgt + 3)) := by
  intro q t B0
  have hB0_le : B0 ≤ q := by dsimp [B0, t, q]; omega
  have h2tB : 2 * t + B0 ≤ m_odd - 2 := by dsimp [t, q] at hB0_le ⊢; omega
  have h19q : 19 * q ≤ 2 * t - B0 := by dsimp [t, q] at hB0_le ⊢; omega
  refine ⟨h2tB, h19q, ?_⟩
  intro S hS x hx hgood y k_tgt
  rw [Finset.mem_Icc] at hS
  rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hx
  rw [goodSuffixSlice, Finset.mem_filter, posTuplesLe_mem_iff] at hgood
  rcases hgood with ⟨_, hsum_eq, hC_lt⟩
  have hx_pos : 1 ≤ x := le_trans (Nat.one_le_pow _ _ (by decide)) hx.1.1
  have hy_odd : y % 2 = 1 := iterate_syrOddStepC_odd c t x hx_pos hx.2
  have haff := syracuse_tuple_affine_eq_c c t x hx_pos
  rw [hsum_eq] at haff
  have h3_10_hi : (3 ^ 10 : ℕ) < 2 ^ 16 := by decide
  have h3_10_lo : (2 ^ 15 : ℕ) < 3 ^ 10 := by decide
  have h3t_hi : 3 ^ t ≤ 2 ^ (16 * q) := by
    dsimp [t]
    calc 3 ^ (10 * q) = (3 ^ 10) ^ q := by rw [pow_mul]
      _ ≤ (2 ^ 16) ^ q := Nat.pow_le_pow_left h3_10_hi.le q
      _ = 2 ^ (16 * q) := by rw [← pow_mul]
  have h3t_lo : 2 ^ (15 * q) ≤ 3 ^ t := by
    dsimp [t]
    calc 2 ^ (15 * q) = (2 ^ 15) ^ q := by rw [pow_mul]
      _ ≤ (3 ^ 10) ^ q := Nat.pow_le_pow_left h3_10_lo.le q
      _ = 3 ^ (10 * q) := by rw [← pow_mul]
  have hS_le_m2 : S ≤ m_odd - 2 := le_trans hS.2 h2tB
  -- Absorb c ≤ 2^(m_odd / 2) using the 15*q bits of headroom above S + 2*H
  have h2SHc_le : c * 2 ^ (S + 2 * H) ≤ 3 ^ t * 2 ^ m_odd := by
    have hexp : m_odd / 2 + S + 2 * H ≤ 15 * q + m_odd := by dsimp [q] at hS_le_m2 hH ⊢; omega
    calc c * 2 ^ (S + 2 * H) ≤ 2 ^ (m_odd / 2) * 2 ^ (S + 2 * H) := Nat.mul_le_mul_right _ hc_le
      _ = 2 ^ (m_odd / 2 + S + 2 * H) := by rw [← pow_add, add_assoc]
      _ ≤ 2 ^ (15 * q + m_odd) := Nat.pow_le_pow_right (by decide) hexp
      _ = 2 ^ (15 * q) * 2 ^ m_odd := by rw [pow_add]
      _ ≤ 3 ^ t * 2 ^ m_odd := Nat.mul_le_mul_right _ h3t_lo
  have hCC_lt : syracuseTupleCC c (syrHalvingTupleC c t x) < c * 2 ^ (S + 2 * H) := by
    unfold syracuseTupleCC
    exact Nat.mul_lt_mul_of_pos_left hC_lt (by omega)
  have h2Sy_lt : 2 ^ S * y < 3 * (3 ^ t * 2 ^ m_odd) := by
    have h3x_lt : 3 ^ t * x < 3 ^ t * (2 * 2 ^ m_odd) := by
      have h2m1 : 2 ^ (m_odd + 1) = 2 * 2 ^ m_odd := by rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_left (by rw [← h2m1]; exact hx.1.2) (by positivity)
    calc 2 ^ S * y = 3 ^ t * x + syracuseTupleCC c (syrHalvingTupleC c t x) := haff
      _ < 3 ^ t * (2 * 2 ^ m_odd) + c * 2 ^ (S + 2 * H) := Nat.add_lt_add h3x_lt hCC_lt
      _ ≤ 3 ^ t * (2 * 2 ^ m_odd) + 3 ^ t * 2 ^ m_odd := Nat.add_le_add_left h2SHc_le _
      _ = 3 * (3 ^ t * 2 ^ m_odd) := by ring
  have hy_lt_nat : y < 2 ^ (m_odd - 3 * q + 2) := by
    have h19q_le : 19 * q ≤ S := le_trans h19q hS.1
    have hmul_lt : 2 ^ (19 * q) * y < 2 ^ (19 * q) * 2 ^ (m_odd - 3 * q + 2) := by
      calc 2 ^ (19 * q) * y ≤ 2 ^ S * y := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide) h19q_le)
        _ < 3 * (3 ^ t * 2 ^ m_odd) := h2Sy_lt
        _ < 4 * (2 ^ (16 * q) * 2 ^ m_odd) := by
            have h1 := Nat.mul_le_mul_right (2 ^ m_odd) h3t_hi
            have hpos_m : 0 < 2 ^ (16 * q) * 2 ^ m_odd := by positivity
            omega
        _ = 2 ^ (m_odd + 16 * q + 2) := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, ← pow_add]; congr 1; omega
        _ = 2 ^ (19 * q) * 2 ^ (m_odd - 3 * q + 2) := by
            rw [← pow_add]; congr 1; dsimp [q]; omega
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hy_lt_real : (y : ℝ) < (2 : ℝ) ^ ((9 / 10 : ℝ) * (m_odd : ℝ)) := by
    have h9 : 10 * (m_odd - 3 * q + 2) ≤ 9 * m_odd := by dsimp [q]; omega
    have hleR : ((m_odd - 3 * q + 2 : ℕ) : ℝ) ≤ (9 / 10 : ℝ) * (m_odd : ℝ) := by
      have h9R : (10 : ℝ) * ((m_odd - 3 * q + 2 : ℕ) : ℝ) ≤ 9 * (m_odd : ℝ) := by exact_mod_cast h9
      linarith
    have hpow : (2 : ℝ) ^ (m_odd - 3 * q + 2) ≤ (2 : ℝ) ^ ((9 / 10 : ℝ) * (m_odd : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hleR
    exact lt_of_lt_of_le (by exact_mod_cast hy_lt_nat) hpow
  have hdiv_ge : 2 ^ (m_odd / 2) ≤ (3 ^ t * 2 ^ m_odd) / 2 ^ S := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have h2m2 : m_odd / 2 + S ≤ 15 * q + m_odd := by dsimp [q] at hS_le_m2 ⊢; omega
    calc 2 ^ (m_odd / 2) * 2 ^ S = 2 ^ (m_odd / 2 + S) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (15 * q + m_odd) := Nat.pow_le_pow_right (by decide) h2m2
      _ = 2 ^ (15 * q) * 2 ^ m_odd := by rw [pow_add]
      _ ≤ 3 ^ t * 2 ^ m_odd := Nat.mul_le_mul_right _ h3t_lo
  have hq_pos : 0 < (3 ^ t * 2 ^ m_odd) / 2 ^ S := lt_of_lt_of_le (by positivity) hdiv_ge
  have hktgt_ge : m_odd / 2 ≤ k_tgt := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hq_pos.ne').mpr hdiv_ge
  have hk2S_le : 2 ^ k_tgt * 2 ^ S ≤ 3 ^ t * 2 ^ m_odd :=
    (Nat.le_div_iff_mul_le (by positivity)).mp (Nat.pow_log_le_self 2 hq_pos.ne')
  have hy_mem : y ∈ Finset.Ico (2 ^ k_tgt) (2 ^ (k_tgt + 3)) := by
    have hlt_log1 : (3 ^ t * 2 ^ m_odd) / 2 ^ S < 2 ^ (k_tgt + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    have hlt_num : 3 ^ t * 2 ^ m_odd < 2 ^ S * 2 ^ (k_tgt + 1) := by
      have hdm := Nat.div_add_mod (3 ^ t * 2 ^ m_odd) (2 ^ S)
      have hmod := Nat.mod_lt (3 ^ t * 2 ^ m_odd) (by positivity : 0 < 2 ^ S)
      nlinarith
    have hy_lo : 2 ^ k_tgt ≤ y := by
      have hx_lo' : 2 ^ m_odd ≤ x := by simpa only [Nat.add_sub_cancel] using hx.1.1
      exact Nat.le_of_mul_le_mul_left (by
        calc 2 ^ S * 2 ^ k_tgt = 2 ^ k_tgt * 2 ^ S := by ring
          _ ≤ 3 ^ t * 2 ^ m_odd := hk2S_le
          _ ≤ 3 ^ t * x := Nat.mul_le_mul_left _ hx_lo'
          _ ≤ 3 ^ t * x + syracuseTupleCC c (syrHalvingTupleC c t x) := Nat.le_add_right _ _
          _ = 2 ^ S * y := haff.symm) (by positivity)
    have hy_hi : y < 2 ^ (k_tgt + 3) :=
      Nat.lt_of_mul_lt_mul_left (by
        calc 2 ^ S * y < 3 * (3 ^ t * 2 ^ m_odd) := h2Sy_lt
          _ < 4 * (2 ^ S * 2 ^ (k_tgt + 1)) := by nlinarith
          _ = 2 ^ S * 2 ^ (k_tgt + 3) := by
              rw [show k_tgt + 3 = (k_tgt + 1) + 2 by omega, pow_add]; norm_num; ring)
    exact Finset.mem_Ico.mpr ⟨hy_lo, hy_hi⟩
  have hy_shells : y ∈ oddDyadicShell (k_tgt + 1) ∪ oddDyadicShell (k_tgt + 2) ∪
      oddDyadicShell (k_tgt + 3) := by
    rw [Finset.mem_Ico] at hy_mem
    rw [Finset.mem_union, Finset.mem_union]
    by_cases h1 : y < 2 ^ (k_tgt + 1)
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by simpa using hy_mem.1, h1⟩, hy_odd⟩))
    · by_cases h2 : y < 2 ^ (k_tgt + 2)
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by simpa using Nat.not_lt.mp h1, h2⟩, hy_odd⟩))
      · exact Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by simpa using Nat.not_lt.mp h2, hy_mem.2⟩, hy_odd⟩)
  exact ⟨hy_odd, hy_lt_real, hktgt_ge, hk2S_le, hy_shells⟩

/-! ## 3. Principal Declaration `#234` (`0` Axioms, Honest Scope) -/

/-- **Principal Declaration `#234` (`0` Axioms):**
Bundles the odd-`c` suffix-height `√` Markov tail (`14 / 2 ^ H`), two-sided sum-window Chernoff
tail (`2 / 2 ^ (B0 / 128)`), and `3`-shell drop window (`c ≤ 2 ^ (m_odd / 2)`), plus
`syrOddStepC 5 1 = 1` and `collatz_conjecture_closed = false`. -/
theorem odd_c_suffix_moment_and_good_slice_drop_window_core :
    (∀ (c K t M H : ℕ), c % 2 = 1 → 1 ≤ K → M ≤ K - 1 →
      (((oddDyadicShell (K + 1)).filter (fun x =>
          (syrHalvingTupleC c t x).sum ≤ M ∧
          2 ^ ((syrHalvingTupleC c t x).sum + 2 * H) ≤
            syracuseTupleC (syrHalvingTupleC c t x))).card : ℝ) ≤
        ((oddDyadicShell (K + 1)).card : ℝ) * (14 / (2 : ℝ) ^ H)) ∧
    (∀ (c K t : ℕ), c % 2 = 1 → 1 ≤ K → 2 * t + (t / 16 + 1) ≤ K - 1 →
      let B0 := t / 16 + 1
      (((oddDyadicShell (K + 1)).filter
          (fun x => ¬ (2 * t - B0 ≤ (syrHalvingTupleC c t x).sum ∧
            (syrHalvingTupleC c t x).sum ≤ 2 * t + B0))).card : ℝ) ≤
        ((oddDyadicShell (K + 1)).card : ℝ) * (2 / (2 : ℝ) ^ (B0 / 128))) ∧
    (∀ (c m_odd H : ℕ), c % 2 = 1 → 220 ≤ m_odd → 2 * H ≤ m_odd / 22 → c ≤ 2 ^ (m_odd / 2) →
      let q := m_odd / 22
      let t := 10 * q
      let B0 := t / 16 + 1
      ∀ S ∈ Finset.Icc (2 * t - B0) (2 * t + B0), ∀ x ∈ oddDyadicShell (m_odd + 1),
        syrHalvingTupleC c t x ∈ goodSuffixSlice t S H →
        let y := Nat.iterate (syrOddStepC c) t x
        let k_tgt := Nat.log 2 ((3 ^ t * 2 ^ m_odd) / 2 ^ S)
        y % 2 = 1 ∧
        (y : ℝ) < (2 : ℝ) ^ ((9 / 10 : ℝ) * (m_odd : ℝ)) ∧
        m_odd / 2 ≤ k_tgt ∧
        2 ^ k_tgt * 2 ^ S ≤ 3 ^ t * 2 ^ m_odd ∧
        y ∈ oddDyadicShell (k_tgt + 1) ∪ oddDyadicShell (k_tgt + 2) ∪ oddDyadicShell (k_tgt + 3)) ∧
    syrOddStepC 5 1 = 1 ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ _ _ _ _ hc hK hM => oddDyadicShell_suffix_height_sqrt_moment_tail_odd_c hc _ _ _ _ hK hM,
   fun _ _ _ hc hK hh => oddDyadicShell_sum_outside_window_tail_odd_c hc _ _ hK hh,
   fun _ m_odd H hc hm hH hcle =>
     (goodSuffixSlice_drop_and_odd_window_odd_c hc m_odd H hm hH hcle).2.2,
   syrOddStepC_five_one,
   ⟨false, rfl⟩⟩

end PostTaoBridge.OddCSuffixMomentAndWindowCore

-- APAF Bioinformatics | OddCSuffixMomentAndWindowCore.lean | Approved | 2026-12-24
