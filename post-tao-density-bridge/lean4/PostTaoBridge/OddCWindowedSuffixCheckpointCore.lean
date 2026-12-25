/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.WindowedSuffixCheckpoint
import PostTaoBridge.OddCSuffixMomentAndWindowCore

/-!
# Odd-`c` Windowed Suffix Checkpoints & Joint Across-`S` Fibre Collapse (`#235`)

Ports `WindowedSuffixCheckpoint.lean` to odd `c ≥ 1` (`3 ∤ c` for the sharp `c`-free joint fibre
cap) on top of `OddCMultiLegCoalescenceCore` (`#233`) and `OddCSuffixMomentAndWindowCore` (`#234`),
strictly decoupled from `OddCModularTwistedTransferCore`:
1. `oddDyadicShell_suffix_drop_tail_odd_c` (`1 / 2 ^ (w / 64)`): exact transfer via
   `oddDyadicShell_syrHalvingTupleC_pred_card_eq`.
2. `checkpoint_window_telescoping_and_tail_bound_odd_c`
   (`(2 * m + 40) * 2 ^ m * 2 ^ (-m / 2 ^ 15)`): exact transfer via
   `oddDyadicShell_syrHalvingTupleC_pred_not_card_eq` and `syrHalvingTupleC_take`.
3. `sixteen_mul_le_two_pow_of_log_le` and
   `syracuse_joint_across_sum_pointwise_fiber_bound_odd_c`: retains the exact `3`-value lock
   `S ∈ Finset.Icc (S₀ + 1) (S₀ + 3)` and exact `c`-free cap `115 * 2 ^ (m - k)` under
   `1 ≤ k`, `16 * c ≤ 2 ^ (k - 1)` (implied by `Nat.log 2 c + 6 ≤ k`), `k < m`, `1 ≤ s`, `3 ∤ c`.
-/

namespace PostTaoBridge.OddCWindowedSuffixCheckpointCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.WindowedSuffixCheckpoint
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCMultiLegCoalescenceCore

/-! ## 1. Transferred Windowed Suffix Drop & Combined Checkpoint-Window Tails -/

/-- Exact odd-`c` transfer of `oddDyadicShell_suffix_drop_tail` (`1 / 2 ^ (w / 64)`). -/
theorem oddDyadicShell_suffix_drop_tail_odd_c
    {c : ℕ} (hc_odd : c % 2 = 1) (m t₀ w : ℕ) (hm : 4096 ≤ m)
    (ht_le : t₀ + 8 * w ≤ m - 1) (hw : 2 ≤ w) :
    let W := 8 * w
    let S := oddDyadicShell (m + 1)
    let E_drop := S.filter (fun u =>
      (syrHalvingTupleC c (t₀ + W) u).sum ≤ m - 1 ∧
      ((syrHalvingTupleC c (t₀ + W) u).drop t₀).sum + 4 < 15 * w)
    (E_drop.card : ℝ) ≤ (S.card : ℝ) / (2 : ℝ) ^ (w / 64) := by
  intro W S E_drop
  let P : List ℕ → Prop := fun ks => ks.sum ≤ m - 1 ∧ (ks.drop t₀).sum + 4 < 15 * w
  have hcard_eq :
      (S.filter (fun u => P (syrHalvingTupleC c (t₀ + W) u))).card =
      (S.filter (fun u => P (syrHalvingTuple (t₀ + W) u))).card := by
    convert oddDyadicShell_syrHalvingTupleC_pred_card_eq (j := t₀ + W) hc_odd (by omega) P
      (fun _ _ _ hP => hP.1)
  change ((S.filter (fun u => P (syrHalvingTupleC c (t₀ + W) u))).card : ℝ) ≤ _
  rw [hcard_eq]
  exact oddDyadicShell_suffix_drop_tail m t₀ w hm ht_le hw

/-- Exact odd-`c` transfer of `checkpoint_window_telescoping_and_tail_bound`
(`(2 * m + 40) * 2 ^ m * 2 ^ (-m / 2 ^ 15)` for all odd `c ≥ 1` and `4096 ≤ m`). -/
theorem checkpoint_window_telescoping_and_tail_bound_odd_c
    {c : ℕ} (hc_odd : c % 2 = 1) (m : ℕ) (hm : 4096 ≤ m) :
    let q := m / 22
    let t := 10 * q
    let w := m / 512
    let W := 8 * w
    let S := oddDyadicShell (m + 1)
    ((S.filter (fun u => ¬ (
      (∀ s ∈ Finset.Icc (t - W) t,
        2 * s - (s / 16 + 1) ≤ (syrHalvingTupleC c s u).sum ∧
        (syrHalvingTupleC c s u).sum ≤ 2 * s + (s / 16 + 1)) ∧
      (∃ s ∈ Finset.Icc (t - W) t,
        syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum)))).card : ℝ) ≤
      ((2 * m + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) := by
  intro q t w W S
  let t₀ := t - W
  let P : List ℕ → Prop := fun ks =>
    (∀ s ∈ Finset.Icc t₀ t,
      2 * s - (s / 16 + 1) ≤ (ks.take s).sum ∧ (ks.take s).sum ≤ 2 * s + (s / 16 + 1)) ∧
    (∃ s ∈ Finset.Icc t₀ t,
      syracuseTupleC (ks.take s) < 16 * 2 ^ (ks.take s).sum)
  have hsupp : ∀ ks : List ℕ, ks.length = t → (∀ a ∈ ks, 1 ≤ a) → P ks → ks.sum ≤ m - 1 := by
    intro ks hlen _ hP
    have ht_in : t ∈ Finset.Icc t₀ t := Finset.mem_Icc.mpr ⟨by dsimp [t₀, W, t, w, q]; omega, le_rfl⟩
    have hhi := (hP.1 t ht_in).2
    rw [List.take_of_length_le (by rw [hlen])] at hhi
    have hbd : 2 * t + (t / 16 + 1) ≤ m - 1 := by dsimp [t, q]; omega
    exact le_trans hhi hbd
  have heq_c : S.filter (fun u => ¬ (
      (∀ s ∈ Finset.Icc t₀ t,
        2 * s - (s / 16 + 1) ≤ (syrHalvingTupleC c s u).sum ∧
        (syrHalvingTupleC c s u).sum ≤ 2 * s + (s / 16 + 1)) ∧
      (∃ s ∈ Finset.Icc t₀ t,
        syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum))) =
      S.filter (fun u => ¬ P (syrHalvingTupleC c t u)) := by
    ext u
    simp only [Finset.mem_filter, P]
    refine and_congr_right fun _ => not_congr ?_
    refine and_congr (forall₂_congr fun s hs => ?_) (exists_congr fun s => and_congr_right fun hs => ?_)
    · rw [syrHalvingTupleC_take c t s u (Finset.mem_Icc.mp hs).2]
    · rw [syrHalvingTupleC_take c t s u (Finset.mem_Icc.mp hs).2]
  have heq_1 : S.filter (fun u => ¬ P (syrHalvingTuple t u)) =
      S.filter (fun u => ¬ (
        (∀ s ∈ Finset.Icc t₀ t,
          2 * s - (s / 16 + 1) ≤ (syrHalvingTuple s u).sum ∧
          (syrHalvingTuple s u).sum ≤ 2 * s + (s / 16 + 1)) ∧
        (∃ s ∈ Finset.Icc t₀ t,
          syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum))) := by
    ext u
    simp only [Finset.mem_filter, P]
    refine and_congr_right fun _ => not_congr ?_
    refine and_congr (forall₂_congr fun s hs => ?_) (exists_congr fun s => and_congr_right fun hs => ?_)
    · rw [syrHalvingTuple_take t s u (Finset.mem_Icc.mp hs).2]
    · rw [syrHalvingTuple_take t s u (Finset.mem_Icc.mp hs).2]
  have hcard_eq :
      (S.filter (fun u => ¬ P (syrHalvingTupleC c t u))).card =
      (S.filter (fun u => ¬ P (syrHalvingTuple t u))).card := by
    convert oddDyadicShell_syrHalvingTupleC_pred_not_card_eq (j := t) hc_odd (by omega) P hsupp
  rw [heq_c, hcard_eq, heq_1]
  exact checkpoint_window_telescoping_and_tail_bound m hm

/-! ## 2. Sharp `c`-Free Joint Across-`S` Pointwise Fibre Collapse (`16 * c ≤ 2 ^ (k - 1)`) -/

/-- Convenience threshold: `Nat.log 2 c + 6 ≤ k` implies `16 * c ≤ 2 ^ (k - 1)` for every `c ≥ 1`. -/
lemma sixteen_mul_le_two_pow_of_log_le {c k : ℕ} (_hc : 1 ≤ c) (hk : Nat.log 2 c + 6 ≤ k) :
    16 * c ≤ 2 ^ (k - 1) := by
  have hc_lt : c < 2 ^ (Nat.log 2 c + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) c
  calc 16 * c ≤ 2 ^ 4 * 2 ^ (Nat.log 2 c + 1) := by
        rw [show (16 : ℕ) = 2 ^ 4 by decide]; exact Nat.mul_le_mul_left _ hc_lt.le
    _ = 2 ^ (Nat.log 2 c + 5) := by rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)

/-- **Odd-`c` Joint Across-`S` Pointwise Fibre Collapse (`3 ∤ c`, `16 * c ≤ 2 ^ (k - 1)`):**
Retains the exact `3`-value lock `S ∈ Finset.Icc (S₀ + 1) (S₀ + 3)` and the exact `c`-free cap
`115 * 2 ^ (m - k)` using `syracuse_pointwise_fiber_bound_odd_c_sharp`. -/
theorem syracuse_joint_across_sum_pointwise_fiber_bound_odd_c
    {c : ℕ} (_hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (m s k y : ℕ) (hk : 1 ≤ k) (hc_k : 16 * c ≤ 2 ^ (k - 1))
    (hkm : k < m) (_hs : 1 ≤ s) (hy : y ∈ oddDyadicShell (k + 1)) :
    let S₀ := Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ (k + 1))
    (∀ u ∈ oddDyadicShell (m + 1),
      Nat.iterate (syrOddStepC c) s u = y →
      syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum →
      (syrHalvingTupleC c s u).sum ∈ Finset.Icc (S₀ + 1) (S₀ + 3)) ∧
    (((oddDyadicShell (m + 1)).filter (fun u =>
        Nat.iterate (syrOddStepC c) s u = y ∧
        syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum)).card ≤
      115 * 2 ^ (m - k)) := by
  intro S₀
  have hc_pos : 1 ≤ c := by omega
  rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel] at hy
  have hQ_pos : 0 < (3 ^ s * 2 ^ m) / 2 ^ (k + 1) := by
    have hle : 2 ^ (k + 1) ≤ 3 ^ s * 2 ^ m :=
      (Nat.pow_le_pow_right (by decide) (by omega : k + 1 ≤ m)).trans
        (by simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ m) (Nat.one_le_pow s 3 (by decide)))
    exact Nat.div_pos hle (by positivity)
  have hS0_lo : 2 ^ (S₀ + k + 1) ≤ 3 ^ s * 2 ^ m := by
    have hmul := (Nat.le_div_iff_mul_le (by positivity)).mp (Nat.pow_log_le_self 2 hQ_pos.ne')
    calc 2 ^ (S₀ + k + 1) = 2 ^ S₀ * 2 ^ (k + 1) := by
          rw [show S₀ + k + 1 = S₀ + (k + 1) by omega, pow_add]
      _ ≤ 3 ^ s * 2 ^ m := hmul
  have hS0_hi : 3 ^ s * 2 ^ m < 2 ^ (S₀ + k + 2) := by
    have hpow := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((3 ^ s * 2 ^ m) / 2 ^ (k + 1))
    change (3 ^ s * 2 ^ m) / 2 ^ (k + 1) < 2 ^ (S₀ + 1) at hpow
    have hdm := Nat.div_add_mod (3 ^ s * 2 ^ m) (2 ^ (k + 1))
    have hmod := Nat.mod_lt (3 ^ s * 2 ^ m) (by positivity : 0 < 2 ^ (k + 1))
    calc 3 ^ s * 2 ^ m = 2 ^ (k + 1) * ((3 ^ s * 2 ^ m) / 2 ^ (k + 1)) +
          (3 ^ s * 2 ^ m) % 2 ^ (k + 1) := hdm.symm
      _ < 2 ^ (k + 1) * 2 ^ (S₀ + 1) := by nlinarith
      _ = 2 ^ (S₀ + k + 2) := by rw [← pow_add]; congr 1; omega
  have hlock : ∀ u ∈ oddDyadicShell (m + 1),
      Nat.iterate (syrOddStepC c) s u = y →
      syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum →
      (syrHalvingTupleC c s u).sum ∈ Finset.Icc (S₀ + 1) (S₀ + 3) := by
    intro u hu hy_eq hC_lt
    rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel] at hu
    have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) hu.1.1
    have haff := syracuse_tuple_affine_eq_c c s u hu_pos
    rw [hy_eq] at haff
    set S_u := (syrHalvingTupleC c s u).sum
    have h2S_lo : 2 ^ (S₀ + k + 1) < 2 ^ (S_u + k + 1) := by
      have hCC_pos : 0 < syracuseTupleCC c (syrHalvingTupleC c s u) := by
        unfold syracuseTupleCC
        refine Nat.mul_pos hc_pos ?_
        cases hks : syrHalvingTupleC c s u with
        | nil => have hlen := syrHalvingTupleC_length c s u; rw [hks, List.length_nil] at hlen; omega
        | cons _ _ => rw [syracuseTupleC]; positivity
      calc 2 ^ (S₀ + k + 1) ≤ 3 ^ s * 2 ^ m := hS0_lo
        _ ≤ 3 ^ s * u := Nat.mul_le_mul_left _ hu.1.1
        _ < 3 ^ s * u + syracuseTupleCC c (syrHalvingTupleC c s u) := Nat.lt_add_of_pos_right hCC_pos
        _ = 2 ^ S_u * y := haff.symm
        _ < 2 ^ S_u * 2 ^ (k + 1) := Nat.mul_lt_mul_of_pos_left hy.1.2 (by positivity)
        _ = 2 ^ (S_u + k + 1) := by rw [← pow_add, add_assoc]
    have hSu_ge : S₀ + 1 ≤ S_u := by
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2S_lo; omega
    have h2k_eq : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
      nth_rw 1 [show k = (k - 1) + 1 by omega]; rw [pow_succ]; ring
    have hCC_lt : syracuseTupleCC c (syrHalvingTupleC c s u) < 16 * c * 2 ^ S_u := by
      unfold syracuseTupleCC
      have h := Nat.mul_lt_mul_of_pos_left hC_lt (by omega : 0 < c)
      linarith
    have h2S_hi : 2 ^ (S_u + k - 1) < 2 ^ (S₀ + k + 3) := by
      have hlhs : 2 ^ S_u * 2 ^ (k - 1) + 16 * c * 2 ^ S_u ≤ 2 ^ S_u * y := by
        calc 2 ^ S_u * 2 ^ (k - 1) + 16 * c * 2 ^ S_u
            ≤ 2 ^ S_u * 2 ^ (k - 1) + 2 ^ (k - 1) * 2 ^ S_u :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ hc_k) _
          _ = 2 ^ S_u * 2 ^ k := by rw [h2k_eq]; ring
          _ ≤ 2 ^ S_u * y := Nat.mul_le_mul_left _ hy.1.1
      have h3m_lt : 3 ^ s * u + syracuseTupleCC c (syrHalvingTupleC c s u) <
          3 ^ s * 2 ^ (m + 1) + 16 * c * 2 ^ S_u :=
        Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left hu.1.2 (by positivity)) hCC_lt
      have h3m_eq : 3 ^ s * 2 ^ (m + 1) = 2 * (3 ^ s * 2 ^ m) := by rw [pow_succ']; ring
      have hpow_l : 2 ^ S_u * 2 ^ (k - 1) = 2 ^ (S_u + k - 1) := by rw [← pow_add]; congr 1; omega
      have hpow_r : 2 * 2 ^ (S₀ + k + 2) = 2 ^ (S₀ + k + 3) := by rw [← pow_succ']
      omega
    have hSu_le : S_u ≤ S₀ + 3 := by
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2S_hi; omega
    exact Finset.mem_Icc.mpr ⟨hSu_ge, hSu_le⟩
  refine ⟨hlock, ?_⟩
  let F_tot := (oddDyadicShell (m + 1)).filter (fun u =>
    Nat.iterate (syrOddStepC c) s u = y ∧
    syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum)
  let F_S : ℕ → Finset ℕ := fun S_val =>
    (oddDyadicShell (m + 1)).filter (fun u =>
      (syrHalvingTupleC c s u).sum = S_val ∧
      syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ S_val)
  have hpart_tot : F_tot ⊆ (Finset.Icc (S₀ + 1) (S₀ + 3)).biUnion
      (fun S_val => (F_S S_val).filter (fun u => Nat.iterate (syrOddStepC c) s u = y)) := by
    intro u hu; rw [Finset.mem_filter] at hu; rw [Finset.mem_biUnion]
    exact ⟨(syrHalvingTupleC c s u).sum, hlock u hu.1 hu.2.1 hu.2.2,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hu.1, rfl, hu.2.2⟩, hu.2.1⟩⟩
  have hfib_S : ∀ S_val ∈ Finset.Icc (S₀ + 1) (S₀ + 3),
      ((F_S S_val).filter (fun u => Nat.iterate (syrOddStepC c) s u = y)).card ≤
        (16 * 2 ^ S_val) / 3 ^ s + 1 := by
    intro S_val _
    let M_cap := (16 * 2 ^ S_val) / 3 ^ s + 1
    have hpos_slice : ∀ u ∈ F_S S_val, 1 ≤ u := by
      intro u hu
      rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu
      exact le_trans (Nat.one_le_pow _ _ (by decide)) hu.1.1.1
    have hlt_slice : ∀ u ∈ F_S S_val, syracuseTupleC (syrHalvingTupleC c s u) < M_cap * 3 ^ s := by
      intro u hu
      have h1 := (Finset.mem_filter.mp hu).2.2
      have hdm : (16 * 2 ^ S_val) / 3 ^ s * 3 ^ s + (16 * 2 ^ S_val) % 3 ^ s = 16 * 2 ^ S_val :=
        Nat.div_add_mod' _ _
      have hmod := Nat.mod_lt (16 * 2 ^ S_val) (by positivity : 0 < 3 ^ s)
      exact lt_trans h1 (by dsimp only [M_cap]; rw [Nat.add_mul, one_mul]; omega)
    exact (syracuse_pointwise_fiber_bound_odd_c_sharp hc3 (F_S S_val) {y} s S_val M_cap
      (Nat.succ_le_succ (Nat.zero_le _)) hpos_slice (fun u hu => (Finset.mem_filter.mp hu).2.1)
      hlt_slice).1 y
  have hpow_S : ∀ j : ℕ, j ≤ 3 → (16 * 2 ^ (S₀ + j)) / 3 ^ s ≤ 2 ^ (j + 3) * 2 ^ (m - k) := by
    intro j _
    rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
    have h16_eq : 16 * 2 ^ (S₀ + j) = 2 ^ (j + 3) * 2 ^ (S₀ + 1) := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, ← pow_add]; congr 1; omega
    have hmul_le := Nat.mul_le_mul_left (2 ^ (j + 3)) hS0_lo
    have hlhs : 2 ^ (j + 3) * 2 ^ (S₀ + k + 1) = (16 * 2 ^ (S₀ + j)) * 2 ^ k := by
      rw [h16_eq, mul_assoc]; congr 1; rw [← pow_add]; congr 1; omega
    have hrhs : 2 ^ (j + 3) * (3 ^ s * 2 ^ m) = (2 ^ (j + 3) * 2 ^ (m - k) * 3 ^ s) * 2 ^ k := by
      have hmk : 2 ^ (m - k) * 2 ^ k = 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hkm.le]
      calc 2 ^ (j + 3) * (3 ^ s * 2 ^ m) = 2 ^ (j + 3) * (3 ^ s * (2 ^ (m - k) * 2 ^ k)) := by rw [hmk]
        _ = (2 ^ (j + 3) * 2 ^ (m - k) * 3 ^ s) * 2 ^ k := by ring
    rw [hlhs, hrhs] at hmul_le
    rw [Nat.mul_comm (3 ^ s)]
    exact (Nat.le_of_mul_le_mul_right hmul_le (by positivity : 0 < 2 ^ k)).trans (Nat.le_add_right _ _)
  have hS1 := hfib_S (S₀ + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hS2 := hfib_S (S₀ + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hS3 := hfib_S (S₀ + 3) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hp1 : (16 * 2 ^ (S₀ + 1)) / 3 ^ s ≤ 16 * 2 ^ (m - k) := by simpa using hpow_S 1 (by decide)
  have hp2 : (16 * 2 ^ (S₀ + 2)) / 3 ^ s ≤ 32 * 2 ^ (m - k) := by simpa using hpow_S 2 (by decide)
  have hp3 : (16 * 2 ^ (S₀ + 3)) / 3 ^ s ≤ 64 * 2 ^ (m - k) := by simpa using hpow_S 3 (by decide)
  have hIcc3 : Finset.Icc (S₀ + 1) (S₀ + 3) = {S₀ + 1, S₀ + 2, S₀ + 3} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have hbi_le : F_tot.card ≤
      ((F_S (S₀ + 1)).filter (fun u => Nat.iterate (syrOddStepC c) s u = y)).card +
      ((F_S (S₀ + 2)).filter (fun u => Nat.iterate (syrOddStepC c) s u = y)).card +
      ((F_S (S₀ + 3)).filter (fun u => Nat.iterate (syrOddStepC c) s u = y)).card := by
    have h1 := (Finset.card_le_card hpart_tot).trans Finset.card_biUnion_le
    rw [hIcc3, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton] at h1
    omega
  have hpow2_mk : 1 ≤ 2 ^ (m - k) := Nat.one_le_pow _ _ (by decide)
  change F_tot.card ≤ 115 * 2 ^ (m - k)
  omega

/-! ## 3. Principal Declaration `#235` (`0` Axioms, Honest Scope) -/

/-- **Principal Declaration `#235` (`0` Axioms):**
Bundles the odd-`c` windowed suffix-drop tail (`1 / 2 ^ (w / 64)`), combined checkpoint-window
failure tail (`(2 * m + 40) * 2 ^ m * 2 ^ (-m / 2 ^ 15)`), `c`-free joint across-`S` `3`-value
lock and `115 * 2 ^ (m - k)` pointwise fibre cap (`3 ∤ c`, `16 * c ≤ 2 ^ (k - 1)`), non-vacuity
at `c = 5` and `c = 17`, and `collatz_conjecture_closed = false`. -/
theorem odd_c_windowed_suffix_checkpoint_and_joint_fiber_core :
    (∀ (c m t₀ w : ℕ), c % 2 = 1 → 4096 ≤ m → t₀ + 8 * w ≤ m - 1 → 2 ≤ w →
      let W := 8 * w
      let S := oddDyadicShell (m + 1)
      ((S.filter (fun u =>
        (syrHalvingTupleC c (t₀ + W) u).sum ≤ m - 1 ∧
        ((syrHalvingTupleC c (t₀ + W) u).drop t₀).sum + 4 < 15 * w)).card : ℝ) ≤
        (S.card : ℝ) / (2 : ℝ) ^ (w / 64)) ∧
    (∀ (c m : ℕ), c % 2 = 1 → 4096 ≤ m →
      let q := m / 22
      let t := 10 * q
      let w := m / 512
      let W := 8 * w
      let S := oddDyadicShell (m + 1)
      ((S.filter (fun u => ¬ (
        (∀ s ∈ Finset.Icc (t - W) t,
          2 * s - (s / 16 + 1) ≤ (syrHalvingTupleC c s u).sum ∧
          (syrHalvingTupleC c s u).sum ≤ 2 * s + (s / 16 + 1)) ∧
        (∃ s ∈ Finset.Icc (t - W) t,
          syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum)))).card : ℝ) ≤
        ((2 * m + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ))) ∧
    (∀ (c m s k y : ℕ), c % 2 = 1 → c % 3 ≠ 0 → 1 ≤ k → 16 * c ≤ 2 ^ (k - 1) →
      k < m → 1 ≤ s → y ∈ oddDyadicShell (k + 1) →
      let S₀ := Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ (k + 1))
      (∀ u ∈ oddDyadicShell (m + 1),
        Nat.iterate (syrOddStepC c) s u = y →
        syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum →
        (syrHalvingTupleC c s u).sum ∈ Finset.Icc (S₀ + 1) (S₀ + 3)) ∧
      ((oddDyadicShell (m + 1)).filter (fun u =>
          Nat.iterate (syrOddStepC c) s u = y ∧
          syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum)).card ≤
        115 * 2 ^ (m - k)) ∧
    (syrOddStepC 5 1 = 1 ∧ 16 * 17 ≤ 2 ^ 9) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ m t₀ w hc hm ht hw => oddDyadicShell_suffix_drop_tail_odd_c hc m t₀ w hm ht hw,
   fun _ m hc hm => checkpoint_window_telescoping_and_tail_bound_odd_c hc m hm,
   fun _ m s k y hc hc3 hk hck hkm hs hy =>
     syracuse_joint_across_sum_pointwise_fiber_bound_odd_c hc hc3 m s k y hk hck hkm hs hy,
   ⟨syrOddStepC_five_one, by decide⟩,
   ⟨false, rfl⟩⟩

end PostTaoBridge.OddCWindowedSuffixCheckpointCore

-- APAF Bioinformatics | OddCWindowedSuffixCheckpointCore.lean | Approved | 2026-12-24
