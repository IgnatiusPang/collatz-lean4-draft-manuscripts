/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Sum
import PostTaoBridge.OddCSection7PairCombinatorsBase

/-!
# Odd-`c` Section 7 Exact 1D Negative-Binomial PMF & Central-Binomial Bound

Establishes the exact negative-binomial PMF formula for `geomPairTupleExpect` and an elementary
Stirling-free central-binomial upper bound:

1. `weighted_hockey_stick`: `∑_{d=2}^{L-k} (d - 1) * C(L - d - 1, k - 1) = C(L - 1, k + 1)`.
2. `geomPairTupleExpect_sum_eq_choose`: exact PMF `((L₀ - 1).choose (2 * j - 1)) * 2^(-L₀)`.
3. `central_choose_sq_le` & `choose_mul_half_pow_le`: `((2 * m).choose m)^2 * (3 * m + 1) ≤ 16 ^ m`.
4. `geomPairTupleExpect_sum_eq_sup_le`: uniform sup bound `≤ 1 / √(j + 1)` for all `j, L₀ : ℕ`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCSection7NegBinPMFBase

open scoped BigOperators
open PostTaoBridge.OddCSection7PairExpectationBase
open PostTaoBridge.OddCSection7PairCombinatorsBase

noncomputable section
open Classical

theorem geomPairExpect_ind_eq_sum_range (L : ℕ) (f : ℕ → ℝ) (hf : ∀ d, L < d → f d = 0) :
    geomPairExpect f = ∑ d ∈ Finset.range (L + 1), pascalW d * f d := by
  have hshift : ∀ M : ℕ,
      ∑ d ∈ Finset.range (M + 2), pascalW d * f d =
        ∑ s ∈ Finset.range M, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * f (s + 2) := by
    intro M
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pascalW, show ¬ (2 : ℕ) ≤ 0 by decide, show ¬ (2 : ℕ) ≤ 1 by decide,
      ↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [show s + 1 + 1 = s + 2 by omega]
  unfold geomPairExpect
  have hts : (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * f (s + 2)) =
      ∑ s ∈ Finset.range L, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * f (s + 2) :=
    tsum_eq_sum fun s hs => by
      have : L ≤ s := Nat.le_of_not_lt fun h => hs (Finset.mem_range.mpr h)
      rw [hf (s + 2) (by omega), mul_zero]
  rw [hts, ← hshift L, Finset.sum_range_succ, hf (L + 1) (by omega), mul_zero, add_zero]

theorem weighted_hockey_stick (k : ℕ) (hk : 1 ≤ k) :
    ∀ L : ℕ, k + 2 ≤ L →
      ∑ d ∈ Finset.Icc 2 (L - k), (d - 1) * (L - d - 1).choose (k - 1) =
        (L - 1).choose (k + 1) := by
  have hhs : ∀ m n : ℕ, ∑ i ∈ Finset.range (n + 1), i.choose m = (n + 1).choose (m + 1) := by
    intro m n
    induction n with
    | zero =>
      cases m with
      | zero => simp
      | succ m =>
        simp [Nat.choose_eq_zero_of_lt (by omega : 0 < m + 1),
          Nat.choose_eq_zero_of_lt (by omega : 1 < m + 2)]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, add_comm]
      exact (Nat.choose_succ_succ (n + 1) m).symm
  intro L hL
  induction L, hL using Nat.le_induction with
  | base =>
    rw [show k + 2 - k = 2 by omega, Finset.Icc_self, Finset.sum_singleton,
      show k + 2 - 2 - 1 = k - 1 by omega, show k + 2 - 1 = k + 1 by omega]
    simp
  | succ L hL ih =>
    have hreindex :
        ∑ d ∈ Finset.Icc 2 (L + 1 - k), (d - 1) * (L + 1 - d - 1).choose (k - 1) =
          ∑ e ∈ Finset.Icc 1 (L - k), e * (L - e - 1).choose (k - 1) := by
      refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
      · intro d hd; have := Finset.mem_Icc.mp hd; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb h; have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
      · intro e he; have := Finset.mem_Icc.mp he
        exact ⟨e + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro d hd; have := Finset.mem_Icc.mp hd
        have heq : L + 1 - d - 1 = L - (d - 1) - 1 := by omega
        rw [heq]
    have hsplit :
        ∑ e ∈ Finset.Icc 1 (L - k), e * (L - e - 1).choose (k - 1) =
          (∑ e ∈ Finset.Icc 2 (L - k), (e - 1) * (L - e - 1).choose (k - 1)) +
            ∑ e ∈ Finset.Icc 1 (L - k), (L - e - 1).choose (k - 1) := by
      have ha :
          ∑ e ∈ Finset.Icc 1 (L - k), e * (L - e - 1).choose (k - 1) =
            (∑ e ∈ Finset.Icc 1 (L - k), (e - 1) * (L - e - 1).choose (k - 1)) +
              ∑ e ∈ Finset.Icc 1 (L - k), (L - e - 1).choose (k - 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e he => ?_
        have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
        calc e * (L - e - 1).choose (k - 1)
            = ((e - 1) + 1) * (L - e - 1).choose (k - 1) := by rw [Nat.sub_add_cancel he1]
          _ = (e - 1) * (L - e - 1).choose (k - 1) + (L - e - 1).choose (k - 1) := by ring
      have hb :
          ∑ e ∈ Finset.Icc 1 (L - k), (e - 1) * (L - e - 1).choose (k - 1) =
            ∑ e ∈ Finset.Icc 2 (L - k), (e - 1) * (L - e - 1).choose (k - 1) := by
        have hI : Finset.Icc 1 (L - k) = insert 1 (Finset.Icc 2 (L - k)) := by
          ext x; simp [Finset.mem_Icc]; omega
        rw [hI, Finset.sum_insert (by simp)]; simp
      rw [ha, hb]
    have hsum2 :
        ∑ e ∈ Finset.Icc 1 (L - k), (L - e - 1).choose (k - 1) = (L - 1).choose k := by
      have hsub_eq :
          ∑ e ∈ Finset.Icc 1 (L - k), (L - e - 1).choose (k - 1) =
            ∑ i ∈ Finset.Icc (k - 1) (L - 2), i.choose (k - 1) := by
        refine Finset.sum_bij (fun e _ => L - e - 1) ?_ ?_ ?_ ?_
        · intro e he; have := Finset.mem_Icc.mp he; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a ha b hb h; have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
        · intro i hi; have := Finset.mem_Icc.mp hi
          exact ⟨L - 1 - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      have hre : ∑ i ∈ Finset.Icc (k - 1) (L - 2), i.choose (k - 1) =
          ∑ i ∈ Finset.range (L - 1), i.choose (k - 1) := by
        refine Finset.sum_subset (fun i hi => by
          have := Finset.mem_Icc.mp hi; exact Finset.mem_range.mpr (by omega)) fun i hi hni => ?_
        have hlt : i < k - 1 := by
          have hr := Finset.mem_range.mp hi
          by_contra hge
          exact hni (Finset.mem_Icc.mpr ⟨Nat.not_lt.mp hge, by omega⟩)
        exact Nat.choose_eq_zero_of_lt hlt
      rw [hsub_eq, hre, show L - 1 = (L - 2) + 1 by omega, hhs (k - 1) (L - 2),
        show k - 1 + 1 = k by omega]
    rw [hreindex, hsplit, ih, hsum2,
      show (L + 1) - 1 = (L - 1) + 1 by omega,
      Nat.choose_succ_succ (L - 1) k, add_comm]

theorem geomPairTupleExpect_sum_eq_choose (j L₀ : ℕ) (hj : 1 ≤ j) :
    geomPairTupleExpect j (fun l => if l.sum = L₀ then (1 : ℝ) else 0) =
      if 2 * j ≤ L₀ then ((L₀ - 1).choose (2 * j - 1) : ℝ) * (1 / 2 : ℝ) ^ L₀ else 0 := by
  induction j generalizing L₀ with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      simp only [Nat.zero_add, geomPairTupleExpect, List.sum_cons, List.sum_nil, add_zero,
        Nat.mul_one, show (2 : ℕ) - 1 = 1 by decide, Nat.choose_one_right]
      have h := geomPairExpect_ind_eq_sum_range L₀ (fun d => if d = L₀ then (1 : ℝ) else 0)
        (fun d hd => by simp [show d ≠ L₀ by omega])
      rw [h, Finset.sum_eq_single L₀]
      · simp [pascalW]
      · intro d _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    | succ j' =>
      set m := j' + 1
      have hm1 : 1 ≤ m := by omega
      have hcon :
          geomPairExpect (fun d => geomPairTupleExpect m
            (fun l => if (d :: l).sum = L₀ then (1 : ℝ) else 0)) =
          geomPairExpect (fun d =>
            if d ≤ L₀ ∧ 2 * m ≤ L₀ - d then
              ((L₀ - d - 1).choose (2 * m - 1) : ℝ) * (1 / 2 : ℝ) ^ (L₀ - d)
            else 0) := by
        unfold geomPairExpect; congr 1; funext s; congr 1; dsimp only
        by_cases hd : s + 2 ≤ L₀
        · have hrew : (fun l : List ℕ => if ((s + 2) :: l).sum = L₀ then (1 : ℝ) else 0) =
              fun l => if l.sum = L₀ - (s + 2) then (1 : ℝ) else 0 := by
            funext l; by_cases h : l.sum = L₀ - (s + 2)
            · simp only [List.sum_cons, h, show s + 2 + (L₀ - (s + 2)) = L₀ by omega, ↓reduceIte]
            · simp only [List.sum_cons, show s + 2 + l.sum ≠ L₀ by omega, h, ↓reduceIte]
          rw [hrew, ih (L₀ - (s + 2)) hm1]; simp [hd]
        · have hzero : geomPairTupleExpect m (fun l => if ((s + 2) :: l).sum = L₀ then (1 : ℝ) else 0) = 0 :=
            (geomPairTupleExpect_congr_len m _ (fun _ => 0) fun l _ _ => by
              simp [List.sum_cons, show s + 2 + l.sum ≠ L₀ by omega]).trans (geomPairTupleExpect_const m 0)
          rw [hzero]; simp [hd]
      rw [show geomPairTupleExpect (m + 1) (fun l => if l.sum = L₀ then (1 : ℝ) else 0) =
            geomPairExpect (fun d => geomPairTupleExpect m
              (fun l => if (d :: l).sum = L₀ then (1 : ℝ) else 0)) from rfl,
        hcon, geomPairExpect_ind_eq_sum_range L₀ _ (fun d hd => by simp [show ¬ d ≤ L₀ by omega])]
      by_cases hL : 2 * (m + 1) ≤ L₀
      · rw [ite_eq_left hL]
        have hsub_eq :
            ∑ d ∈ Finset.range (L₀ + 1), pascalW d *
                (if d ≤ L₀ ∧ 2 * m ≤ L₀ - d then
                  ((L₀ - d - 1).choose (2 * m - 1) : ℝ) * (1 / 2 : ℝ) ^ (L₀ - d) else 0) =
            ∑ d ∈ Finset.Icc 2 (L₀ - 2 * m),
                (((d - 1) * (L₀ - d - 1).choose (2 * m - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ L₀ := by
          have h1 :
              ∑ d ∈ Finset.Icc 2 (L₀ - 2 * m), pascalW d *
                  (if d ≤ L₀ ∧ 2 * m ≤ L₀ - d then
                    ((L₀ - d - 1).choose (2 * m - 1) : ℝ) * (1 / 2 : ℝ) ^ (L₀ - d) else 0) =
              ∑ d ∈ Finset.range (L₀ + 1), pascalW d *
                  (if d ≤ L₀ ∧ 2 * m ≤ L₀ - d then
                    ((L₀ - d - 1).choose (2 * m - 1) : ℝ) * (1 / 2 : ℝ) ^ (L₀ - d) else 0) := by
            refine Finset.sum_subset (fun d hd => by
              have := Finset.mem_Icc.mp hd; exact Finset.mem_range.mpr (by omega)) fun d hd hnd => ?_
            have hd_le : d ≤ L₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
            by_cases hd2 : 2 ≤ d
            · have hnot : ¬ 2 * m ≤ L₀ - d := fun h => hnd (Finset.mem_Icc.mpr ⟨hd2, by omega⟩)
              simp [hnot]
            · simp [pascalW, hd2]
          rw [← h1]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdm := Finset.mem_Icc.mp hd
          simp only [pascalW, hdm.1, show d ≤ L₀ by omega, show 2 * m ≤ L₀ - d by omega,
            and_self, ↓reduceIte]
          have hpow : (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (L₀ - d) = (1 / 2 : ℝ) ^ L₀ := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          rw [Nat.cast_mul, mul_assoc, ← mul_assoc ((1 / 2 : ℝ) ^ d), mul_comm ((1 / 2 : ℝ) ^ d),
            mul_assoc, hpow, ← mul_assoc]
        rw [hsub_eq, ← Finset.sum_mul, ← Nat.cast_sum,
          weighted_hockey_stick (2 * m) (by omega) L₀ (by omega),
          show 2 * m + 1 = 2 * (m + 1) - 1 by omega]
      · rw [ite_eq_right hL]
        refine Finset.sum_eq_zero fun d _ => ?_
        by_cases hd2 : 2 ≤ d
        · have hnot : ¬ (d ≤ L₀ ∧ 2 * m ≤ L₀ - d) := fun h => hL (by omega)
          simp [hnot]
        · simp [pascalW, hd2]

theorem central_choose_sq_le (m : ℕ) :
    ((2 * m).choose m) ^ 2 * (3 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (2 * m + 2).choose (m + 1) * (m + 1) = (2 * m + 2) * (2 * m + 1).choose m := by
      have hs := Nat.add_one_mul_choose_eq (2 * m + 1) m
      linarith
    have h2 : (2 * m + 1).choose m * (m + 1) = (2 * m + 1) * (2 * m).choose m := by
      have hsym2 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m :=
        Nat.choose_symm_of_eq_add (by omega)
      have hs2 := Nat.add_one_mul_choose_eq (2 * m) m
      rw [hsym2] at hs2; linarith
    have hstep_eq : (m + 1) * (2 * (m + 1)).choose (m + 1) =
        2 * (2 * m + 1) * (2 * m).choose m := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega]
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m)
      calc (m + 1) * ((m + 1) * (2 * m + 2).choose (m + 1))
          = (m + 1) * ((2 * m + 2).choose (m + 1) * (m + 1)) := by ring
        _ = (m + 1) * ((2 * m + 2) * (2 * m + 1).choose m) := by rw [h1]
        _ = (2 * m + 2) * ((2 * m + 1).choose m * (m + 1)) := by ring
        _ = (2 * m + 2) * ((2 * m + 1) * (2 * m).choose m) := by rw [h2]
        _ = (m + 1) * (2 * (2 * m + 1) * (2 * m).choose m) := by ring
    have hpoly : (2 * m + 1) ^ 2 * (3 * m + 4) ≤ 4 * (m + 1) ^ 2 * (3 * m + 1) := by nlinarith
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (m + 1) ^ 2 by positivity)
    calc (m + 1) ^ 2 * (((2 * (m + 1)).choose (m + 1)) ^ 2 * (3 * (m + 1) + 1))
        = ((m + 1) * (2 * (m + 1)).choose (m + 1)) ^ 2 * (3 * m + 4) := by ring
      _ = 4 * ((2 * m + 1) ^ 2 * (3 * m + 4)) * ((2 * m).choose m) ^ 2 := by rw [hstep_eq]; ring
      _ ≤ 4 * (4 * (m + 1) ^ 2 * (3 * m + 1)) * ((2 * m).choose m) ^ 2 := by gcongr
      _ = (m + 1) ^ 2 * (16 * (((2 * m).choose m) ^ 2 * (3 * m + 1))) := by ring
      _ ≤ (m + 1) ^ 2 * (16 * 16 ^ m) := by gcongr
      _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by rw [pow_succ' 16 m]

theorem choose_mul_half_pow_le (n k : ℕ) :
    (n.choose k : ℝ) * (1 / 2 : ℝ) ^ n ≤ 2 / Real.sqrt (n + 1 : ℝ) := by
  have hmid_r : (n.choose k : ℝ) ≤ (n.choose (n / 2) : ℝ) := by
    exact_mod_cast Nat.choose_le_middle k n
  have hsq_pos : 0 < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ hsq_pos]
  have h16_fn : ∀ m : ℕ, (16 : ℝ) ^ m * ((1 / 2 : ℝ) ^ (2 * m)) ^ 2 = 1 := fun m => by
    calc (16 : ℝ) ^ m * ((1 / 2 : ℝ) ^ (2 * m)) ^ 2
        = (16 : ℝ) ^ m * (((1 / 2 : ℝ) ^ 2) ^ 2) ^ m := by
          rw [pow_mul, ← pow_mul, mul_comm m 2, pow_mul]
      _ = ((16 : ℝ) * ((1 / 2 : ℝ) ^ 2) ^ 2) ^ m := by rw [← mul_pow]
      _ = 1 := by norm_num
  have hbound : ((n.choose (n / 2) : ℝ) * (1 / 2 : ℝ) ^ n) ^ 2 * (n + 1 : ℝ) ≤ 4 := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by ring, show 2 * m / 2 = m by omega]
      have hc : (((2 * m).choose m : ℝ)) ^ 2 * (3 * (m : ℝ) + 1) ≤ (16 : ℝ) ^ m := by
        exact_mod_cast central_choose_sq_le m
      have hle_m : (2 * (m : ℝ) + 1) ≤ 3 * (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      calc (((2 * m).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m)) ^ 2 * ((2 * m : ℕ) + 1 : ℝ)
          = (((2 * m).choose m : ℝ)) ^ 2 * ((2 * (m : ℝ) + 1) * ((1 / 2 : ℝ) ^ (2 * m)) ^ 2) := by
            push_cast; ring
        _ ≤ (((2 * m).choose m : ℝ)) ^ 2 * ((3 * (m : ℝ) + 1) * ((1 / 2 : ℝ) ^ (2 * m)) ^ 2) := by
            gcongr
        _ = ((((2 * m).choose m : ℝ)) ^ 2 * (3 * (m : ℝ) + 1)) * ((1 / 2 : ℝ) ^ (2 * m)) ^ 2 := by
            ring
        _ ≤ (16 : ℝ) ^ m * ((1 / 2 : ℝ) ^ (2 * m)) ^ 2 := by gcongr
        _ = 1 := h16_fn m
        _ ≤ 4 := by norm_num
    · rw [show (2 * m + 1) / 2 = m by omega]
      have hstep_r : ((2 * m + 1).choose m : ℝ) ≤ 2 * ((2 * m).choose m : ℝ) := by
        have hs := Nat.add_one_mul_choose_eq (2 * m) m
        have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m :=
          Nat.choose_symm_of_eq_add (by omega)
        rw [hsym] at hs
        have hnat : (2 * m + 1).choose m ≤ 2 * (2 * m).choose m := by nlinarith
        exact_mod_cast hnat
      have hc : (((2 * m).choose m : ℝ)) ^ 2 * (3 * (m : ℝ) + 1) ≤ (16 : ℝ) ^ m := by
        exact_mod_cast central_choose_sq_le m
      have hle_m : (2 * (m : ℝ) + 2) ≤ 4 * (3 * (m : ℝ) + 1) := by
        linarith [Nat.cast_nonneg (α := ℝ) m]
      calc (((2 * m + 1).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m + 1)) ^ 2 * ((2 * m + 1 : ℕ) + 1 : ℝ)
          ≤ (2 * ((2 * m).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m + 1)) ^ 2 * (2 * (m : ℝ) + 2) := by
            push_cast
            have hnn1 : 0 ≤ ((2 * m + 1).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m + 1) := by positivity
            have hle1 : ((2 * m + 1).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m + 1) ≤
                2 * ((2 * m).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m + 1) := by gcongr
            exact mul_le_mul (pow_le_pow_left₀ hnn1 hle1 2) (by linarith) (by positivity) (by positivity)
        _ = (((2 * m).choose m : ℝ)) ^ 2 * ((2 * (m : ℝ) + 2) * ((1 / 2 : ℝ) ^ (2 * m)) ^ 2) := by
            rw [pow_succ]; ring
        _ ≤ (((2 * m).choose m : ℝ)) ^ 2 * ((4 * (3 * (m : ℝ) + 1)) * ((1 / 2 : ℝ) ^ (2 * m)) ^ 2) := by
            gcongr
        _ = 4 * ((((2 * m).choose m : ℝ)) ^ 2 * (3 * (m : ℝ) + 1)) * ((1 / 2 : ℝ) ^ (2 * m)) ^ 2 := by
            ring
        _ ≤ 4 * (16 : ℝ) ^ m * ((1 / 2 : ℝ) ^ (2 * m)) ^ 2 := by gcongr
        _ = 4 * ((16 : ℝ) ^ m * ((1 / 2 : ℝ) ^ (2 * m)) ^ 2) := by ring
        _ = 4 := by rw [h16_fn m, mul_one]
  have hsq_le : ((n.choose (n / 2) : ℝ) * (1 / 2 : ℝ) ^ n * Real.sqrt (n + 1 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
  have hle_mid : (n.choose (n / 2) : ℝ) * (1 / 2 : ℝ) ^ n * Real.sqrt (n + 1 : ℝ) ≤ 2 := by
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (n.choose (n / 2)))
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)) (Real.sqrt_nonneg (n + 1 : ℝ))]
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hmid_r (by positivity)) (Real.sqrt_nonneg _)) hle_mid

theorem geomPairTupleExpect_sum_eq_sup_le (j L₀ : ℕ) :
    geomPairTupleExpect j (fun l => if l.sum = L₀ then (1 : ℝ) else 0) ≤
      1 / Real.sqrt (j + 1 : ℝ) := by
  cases j with
  | zero =>
    simp only [geomPairTupleExpect, List.sum_nil, Nat.cast_zero, zero_add, Real.sqrt_one, div_one]
    by_cases h : (0 : ℕ) = L₀ <;> simp [h]
  | succ j' =>
    set j := j' + 1
    rw [geomPairTupleExpect_sum_eq_choose j L₀ (by omega)]
    by_cases hL : 2 * j ≤ L₀
    · rw [ite_eq_left hL]
      have hpow : (1 / 2 : ℝ) ^ L₀ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (L₀ - 1) := by
        conv_lhs => rw [show L₀ = (L₀ - 1) + 1 by omega, pow_succ']
      rw [hpow, show ((L₀ - 1).choose (2 * j - 1) : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (L₀ - 1)) =
          (1 / 2 : ℝ) * (((L₀ - 1).choose (2 * j - 1) : ℝ) * (1 / 2 : ℝ) ^ (L₀ - 1)) by ring]
      have hc := choose_mul_half_pow_le (L₀ - 1) (2 * j - 1)
      have hsqrt_le : Real.sqrt (j + 1 : ℝ) ≤ Real.sqrt ((L₀ - 1 : ℕ) + 1 : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : j + 1 ≤ L₀ - 1 + 1))
      calc (1 / 2 : ℝ) * (((L₀ - 1).choose (2 * j - 1) : ℝ) * (1 / 2 : ℝ) ^ (L₀ - 1))
          ≤ (1 / 2 : ℝ) * (2 / Real.sqrt ((L₀ - 1 : ℕ) + 1 : ℝ)) := by gcongr
        _ = 1 / Real.sqrt ((L₀ - 1 : ℕ) + 1 : ℝ) := by ring
        _ ≤ 1 / Real.sqrt (j + 1 : ℝ) := by gcongr
    · rw [ite_eq_right hL]; positivity

end
end PostTaoBridge.OddCSection7NegBinPMFBase

/- APAF Bioinformatics | OddCSection7NegBinPMFBase.lean | Approved | 2026-12-26 -/
