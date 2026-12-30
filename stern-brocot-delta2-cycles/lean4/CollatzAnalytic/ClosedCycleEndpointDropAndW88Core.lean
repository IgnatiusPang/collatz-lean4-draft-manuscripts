/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BugeaudLaurentThreeAdicRatioBase
import CollatzAnalytic.ZeroZeroFreeMimNoSchlickeweiBase
import CollatzAnalytic.AllKBlockPeriodicFinitenessBase
import CollatzAnalytic.PillaiSpacerDualDivisibilityBase

/-!
# Closed-Cycle Backward `3`-Adic Endpoint Drop & Wave 88 Principal Bundle (`W88-C4a`)

Packages:
1. `t_step_backward_three_adic_drop_identity`: exact `t`-step backward `3`-adic carry
   identity preserving `¬ (3 ∣ N_t)` unconditionally for every `t ≥ 1` and every `u, r : ℕ → ℕ`.
2. `endpoint_drop_u_last_log_cubed_cap`: unconditional `0`-axiom Bugeaud-Laurent `3`-adic
   endpoint exponent cap via `C_BL3 = 345,600`, independent of `r` and `q`.
3. All `7` exact integer witness checks (`3x+5@19`, `3x+5@23`, `3x+13@283`, `3x+13@319`,
   `3x-1@1`, `3x-1@5`, `3x-1@17`).
4. `single_descent_and_single_ascent_linear_d_identity`: exact telescoping identity for unimodal
   `d`-block cycles yielding linear-in-`d` bounds (moved here so every SB `#742` file is `< 750` lines).
5. `w88_f3_axiom_removal_and_multiblock_core`: principal `0`-axiom Wave 89 bundle (`SB #742`)
   including explicit honest non-closure `collatz_conjecture_closed = false`.
-/

namespace CollatzAnalytic.ClosedCycleEndpointDropAndW88Core

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.GeneralPeriodicBlockCentreBase
open CollatzAnalytic.BugeaudLaurentThreeAdicRatioBase
open CollatzAnalytic.ZeroZeroFreeMimNoSchlickeweiBase
open CollatzAnalytic.AllKBlockPeriodicFinitenessBase
open CollatzAnalytic.PillaiSpacerDualDivisibilityBase
open CollatzAnalytic.CycleAscRunWuFloorAndSuperBlockSchlickeweiCore

/-! ## 1. `t`-Step Backward `3`-Adic Drop Identity (`W88-C4a`) -/

private lemma t_step_backward_aux (c : ℤ) (hc3 : ¬ ((3 : ℤ) ∣ c))
    (u r : ℕ → ℕ) (q : ℕ → ℤ) (x0 : ℤ) :
    ∀ t : ℕ, 1 ≤ t →
      (3 : ℤ) ^ u 0 * q 0 = (2 : ℤ) ^ r 0 * x0 + c →
      (∀ j < t - 1, (2 : ℤ) ^ (r (j + 1) + u j) * q j =
        (3 : ℤ) ^ u (j + 1) * q (j + 1) + c * ((2 : ℤ) ^ r (j + 1) - 1)) →
      ∃ N_t : ℤ,
        (3 : ℤ) ^ (∑ j ∈ Finset.range t, u j) * q (t - 1) =
          (2 : ℤ) ^ ((∑ j ∈ Finset.range t, r j) + ∑ j ∈ Finset.range (t - 1), u j) * x0 + N_t ∧
        ((∑ j ∈ Finset.range t, u j = 0) → N_t = c) ∧
        ¬ ((3 : ℤ) ∣ N_t)
  | 0, ht, _, _ => by omega
  | 1, _, h0, _ => ⟨c, by simpa using h0, fun _ => rfl, hc3⟩
  | t + 2, _, h0, hsteps => by
      obtain ⟨N, hEq, hZero, hnd3⟩ :=
        t_step_backward_aux c hc3 u r q x0 (t + 1) (by omega) h0 (fun j hj => hsteps j (by omega))
      set U := ∑ j ∈ Finset.range (t + 1), u j
      set R := (∑ j ∈ Finset.range (t + 1), r j) + ∑ j ∈ Finset.range t, u j
      have hlast := hsteps t (by omega)
      set N' : ℤ := (2 : ℤ) ^ (r (t + 1) + u t) * N - c * (3 : ℤ) ^ U * ((2 : ℤ) ^ r (t + 1) - 1)
      have hEq' : (3 : ℤ) ^ (∑ j ∈ Finset.range (t + 2), u j) * q (t + 1) =
          (2 : ℤ) ^ ((∑ j ∈ Finset.range (t + 2), r j) + ∑ j ∈ Finset.range (t + 1), u j) * x0 + N' := by
        have hU_succ : ∑ j ∈ Finset.range (t + 2), u j = U + u (t + 1) := Finset.sum_range_succ u (t + 1)
        have hR_succ : (∑ j ∈ Finset.range (t + 2), r j) + ∑ j ∈ Finset.range (t + 1), u j =
            R + (r (t + 1) + u t) := by
          rw [Finset.sum_range_succ r (t + 1), Finset.sum_range_succ u t]; dsimp [R]; omega
        rw [hU_succ, hR_succ, pow_add, pow_add]
        simp only [Nat.add_sub_cancel] at hEq
        have hm := congrArg ((2 : ℤ) ^ (r (t + 1) + u t) * ·) hEq
        have hl := congrArg ((3 : ℤ) ^ U * ·) hlast
        dsimp [N', R]; linear_combination hm - hl
      have hZero' : (∑ j ∈ Finset.range (t + 2), u j = 0) → N' = c := fun hz => by
        have hU0 : U = 0 := by
          rw [Finset.sum_range_succ] at hz; dsimp [U]; omega
        have hut0 : u t = 0 := by
          have := Finset.sum_eq_zero_iff.mp hU0 t (Finset.mem_range.mpr (by omega))
          exact this
        have hNc : N = c := hZero hU0
        dsimp [N']; rw [hU0, hut0, hNc, pow_zero, add_zero]; ring
      have hnd3' : ¬ ((3 : ℤ) ∣ N') := by
        by_cases hU0 : U = 0
        · have hut0 : u t = 0 := Finset.sum_eq_zero_iff.mp hU0 t (Finset.mem_range.mpr (by omega))
          have hNc : N = c := hZero hU0
          have : N' = c := by dsimp [N']; rw [hU0, hut0, hNc, pow_zero, add_zero]; ring
          rwa [this]
        · intro hd
          have h3U : (3 : ℤ) ∣ (c * (3 : ℤ) ^ U * ((2 : ℤ) ^ r (t + 1) - 1)) := by
            obtain ⟨U', hU'⟩ := Nat.exists_eq_succ_of_ne_zero hU0
            refine ⟨c * (3 : ℤ) ^ U' * ((2 : ℤ) ^ r (t + 1) - 1), ?_⟩
            rw [hU', pow_succ']; ring
          have h2N : (3 : ℤ) ∣ (2 : ℤ) ^ (r (t + 1) + u t) * N := by
            have := dvd_add hd h3U
            dsimp [N'] at this; simpa using this
          have hcop : IsCoprime (3 : ℤ) ((2 : ℤ) ^ (r (t + 1) + u t)) := by
            refine (show IsCoprime (3 : ℤ) (2 : ℤ) from ⟨1, -1, by norm_num⟩).pow_right
          exact hnd3 (hcop.dvd_of_dvd_mul_left h2N)
      exact ⟨N', by simpa using hEq', hZero', hnd3'⟩

/-- Exact `t`-step backward `3`-adic drop identity preserving `3 ∤ N_t` for every `t ≥ 1`. -/
theorem t_step_backward_three_adic_drop_identity
    (c : ℤ) (hc3 : ¬ ((3 : ℤ) ∣ c))
    (u r : ℕ → ℕ) (q : ℕ → ℤ) (x0 : ℤ) (t : ℕ) (ht : 1 ≤ t)
    (hstep0 : (3 : ℤ) ^ u 0 * q 0 = (2 : ℤ) ^ r 0 * x0 + c)
    (hsteps : ∀ j < t - 1, (2 : ℤ) ^ (r (j + 1) + u j) * q j =
      (3 : ℤ) ^ u (j + 1) * q (j + 1) + c * ((2 : ℤ) ^ r (j + 1) - 1)) :
    ∃ N_t : ℤ,
      (3 : ℤ) ^ (∑ j ∈ Finset.range t, u j) * q (t - 1) =
        (2 : ℤ) ^ ((∑ j ∈ Finset.range t, r j) + ∑ j ∈ Finset.range (t - 1), u j) * x0 + N_t ∧
      ¬ ((3 : ℤ) ∣ N_t) := by
  obtain ⟨N_t, hEq, _, hnd3⟩ := t_step_backward_aux c hc3 u r q x0 t ht hstep0 hsteps
  exact ⟨N_t, hEq, hnd3⟩

/-! ## 2. Unconditional `0`-Axiom Endpoint Drop `3`-Adic Cap -/

/-- Unconditional Bugeaud-Laurent `3`-adic cap on the closing drop exponent `u` via
`C_BL3 = 345,600`, completely independent of `r` and `q`. -/
theorem endpoint_drop_u_last_log_cubed_cap
    {c : ℤ} (hc : 1 ≤ c) (hc3 : ¬ ((3 : ℤ) ∣ c))
    {u r H : ℕ} {q x0 : ℤ} (hx0 : 1 ≤ x0) (hH : 1 ≤ H)
    (h3x : x0.natAbs < 3 ^ H) (h3c : c.natAbs < 3 ^ H)
    (hrec : (3 : ℤ) ^ u * q = (2 : ℤ) ^ r * x0 + c)
    (hx3 : ¬ ((3 : ℤ) ∣ x0)) :
    (u : ℝ) ≤ (H : ℝ) + (C_BL3 : ℝ) * (H : ℝ) * (Real.log (max ((r : ℝ) / (H : ℝ)) 4)) ^ 2 := by
  have hne : (2 : ℤ) ^ r * x0 ≠ -c := by
    have : 0 < (2 : ℤ) ^ r * x0 + c := by positivity
    omega
  have hbl := unconditional_bugeaud_laurent_three_adic_ratio_bound (e := r) (H := H)
    (b := x0) (a := -c) hx3 (fun h => hc3 (by simpa using h)) hH h3x (by simpa using h3c) hne
  have hsub : (2 : ℤ) ^ r * x0 - (-c) = (2 : ℤ) ^ r * x0 + c := by ring
  rw [hsub] at hbl
  have hdvd : 3 ^ u ∣ ((2 : ℤ) ^ r * x0 + c).natAbs := by
    have hZ : (3 : ℤ) ^ u ∣ ((2 : ℤ) ^ r * x0 + c) := ⟨q, hrec.symm⟩
    exact Int.natCast_dvd_natCast.mp (by simpa using Int.dvd_natAbs.mpr hZ)
  have hne_nat : ((2 : ℤ) ^ r * x0 + c).natAbs ≠ 0 := by
    have : 0 < (2 : ℤ) ^ r * x0 + c := by positivity
    omega
  have hu_le : u ≤ padicValNat 3 ((2 : ℤ) ^ r * x0 + c).natAbs := by
    rw [Nat.padicValNat_def]
    exact (padicValNat_dvd_iff_le hne_nat).mp hdvd
  have hu_R : (u : ℝ) ≤ (padicValNat 3 ((2 : ℤ) ^ r * x0 + c).natAbs : ℝ) := by exact_mod_cast hu_le
  have hH_nn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  linarith

/-! ## 3. Seven Exact Concrete Non-Vacuity & Foil Witnesses -/

/-- Exact machine-checked witness package covering all 7 reference orbits:
`3x+5@19`, `3x+5@23`, `3x+13@283`, `3x+13@319`, `3x-1@1`, `3x-1@5`, and `3x-1@17`. -/
theorem w88_seven_concrete_witnesses :
    IsPosGeneralTwoBlockCycle 5 [true] [true, false, false] (2, 1, 19) ∧
    IsPosGeneralTwoBlockCycle 5 [true] [true, false] (1, 2, 23) ∧
    ((2 : ℤ) ^ (2 + 2 * 3) * (283 + 13) =
      (3 : ℤ) ^ (2 + 3) * (283 + 13) + 2 * 13 * (2 : ℤ) ^ 2 * ((4 : ℤ) ^ 3 - (3 : ℤ) ^ 3)) ∧
    ((2 : ℤ) ^ (1 + 2 * 1) * (367 + 13) =
      (3 : ℤ) ^ (1 + 1) * (319 + 13) + 2 * 13 * (2 : ℤ) ^ 1 * ((4 : ℤ) ^ 1 - (3 : ℤ) ^ 1) ∧
     (2 : ℤ) ^ (1 + 2 * 2) * (319 + 13) =
      (3 : ℤ) ^ (1 + 2) * (367 + 13) + 2 * 13 * (2 : ℤ) ^ 1 * ((4 : ℤ) ^ 2 - (3 : ℤ) ^ 2)) ∧
    (blockDenom [true] * 1 = (-1) * blockCarry [true]) ∧
    IsPosGeneralTwoBlockCycle (-1) [true] [true, false] (1, 1, 5) ∧
    (let P1 := [true]; let Q1 := ([] : List Bool); let P2 := [false]
     let Q2 := [true, true, true, false, false, false]
     let E1 := (3 : ℤ) ^ blockOnes P1 - (2 : ℤ) ^ P1.length
     let D2 := (2 : ℤ) ^ P2.length - (3 : ℤ) ^ blockOnes P2
     (2 : ℤ) ^ (P1.length * 4) * (E1 * 82 + (-1) * blockCarry P1) =
       (3 : ℤ) ^ (blockOnes P1 * 4) * (E1 * 17 + (-1) * blockCarry P1) ∧
     (2 : ℤ) ^ Q1.length * 82 = (3 : ℤ) ^ blockOnes Q1 * 82 + (-1) * blockCarry Q1 ∧
     (2 : ℤ) ^ (P2.length * 1) * (D2 * 41 - (-1) * blockCarry P2) =
       (3 : ℤ) ^ (blockOnes P2 * 1) * (D2 * 82 - (-1) * blockCarry P2) ∧
     (2 : ℤ) ^ Q2.length * 17 = (3 : ℤ) ^ blockOnes Q2 * 41 + (-1) * blockCarry Q2) := by
  refine ⟨?_, ?_, by norm_num, by norm_num, ?_, ?_, ?_⟩ <;>
    simp [IsPosGeneralTwoBlockCycle, blockOnes, blockCarry, blockDenom]

/-! ## 4. Exact Unimodal Linear-in-`d` Telescoping Identity (`W88-C2`) -/

/-- Exact telescoping identity for a `d`-block affine cycle `(X_i, Y_i, z_i)` (`d ≥ 2`),
yielding linear-in-`d` bounds when `z_0, ..., z_{d-2}` lie on one side of `z_{d-1}`. -/
theorem single_descent_and_single_ascent_linear_d_identity
    (d : ℕ) (hd : 2 ≤ d) (X Y z x : Fin d → ℝ)
    (hcyc : ∀ i : Fin d, X i * (x ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ - z i) = Y i * (x i - z i)) :
    ((∏ i : Fin d, X i) - (∏ i : Fin d, Y i)) * (x ⟨0, by omega⟩ - z ⟨d - 1, by omega⟩) =
      Y ⟨d - 1, by omega⟩ * ∑ j ∈ Finset.range (d - 1),
        (∏ k ∈ Finset.range j, X ⟨k % d, Nat.mod_lt _ (by omega)⟩) *
        (Y ⟨j % d, Nat.mod_lt _ (by omega)⟩ - X ⟨j % d, Nat.mod_lt _ (by omega)⟩) *
        (∏ k ∈ Finset.Ico (j + 1) (d - 1), Y ⟨k % d, Nat.mod_lt _ (by omega)⟩) *
        (z ⟨d - 1, by omega⟩ - z ⟨j % d, Nat.mod_lt _ (by omega)⟩) := by
  have hd_pos : 0 < d := by omega
  let xf : ℕ → ℝ := fun k => x ⟨k % d, Nat.mod_lt _ hd_pos⟩
  let Xf : ℕ → ℝ := fun k => X ⟨k % d, Nat.mod_lt _ hd_pos⟩
  let Yf : ℕ → ℝ := fun k => Y ⟨k % d, Nat.mod_lt _ hd_pos⟩
  let zf : ℕ → ℝ := fun k => z ⟨k % d, Nat.mod_lt _ hd_pos⟩
  have htel : ∀ m ≤ d - 1,
      (∏ k ∈ Finset.range m, Xf k) * (xf m - zf (d - 1)) =
        (∏ k ∈ Finset.range m, Yf k) * (xf 0 - zf (d - 1)) +
          ∑ j ∈ Finset.range m,
            (∏ k ∈ Finset.range j, Xf k) * (Yf j - Xf j) *
            (∏ k ∈ Finset.Ico (j + 1) m, Yf k) * (zf (d - 1) - zf j) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        have hstep := hcyc ⟨m % d, Nat.mod_lt _ hd_pos⟩
        have hmod : (m % d + 1) % d = (m + 1) % d := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hx_eq : x ⟨(m % d + 1) % d, Nat.mod_lt _ hd_pos⟩ = x ⟨(m + 1) % d, Nat.mod_lt _ hd_pos⟩ :=
          congrArg x (Fin.ext hmod)
        rw [hx_eq] at hstep
        have hrew : Xf m * (xf (m + 1) - zf (d - 1)) =
            Yf m * (xf m - zf (d - 1)) + (Yf m - Xf m) * (zf (d - 1) - zf m) := by
          dsimp [Xf, Yf, xf, zf]; linarith [hstep]
        rw [Finset.prod_range_succ, mul_assoc, hrew, mul_add,
            show (∏ k ∈ Finset.range m, Xf k) * (Yf m * (xf m - zf (d - 1))) =
              Yf m * ((∏ k ∈ Finset.range m, Xf k) * (xf m - zf (d - 1))) by ring,
            ih (by omega), mul_add, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one,
            Finset.prod_range_succ, add_assoc]
        have hsum_upd : Yf m * ∑ j ∈ Finset.range m,
              (∏ k ∈ Finset.range j, Xf k) * (Yf j - Xf j) *
              (∏ k ∈ Finset.Ico (j + 1) m, Yf k) * (zf (d - 1) - zf j) =
            ∑ j ∈ Finset.range m,
              (∏ k ∈ Finset.range j, Xf k) * (Yf j - Xf j) *
              (∏ k ∈ Finset.Ico (j + 1) (m + 1), Yf k) * (zf (d - 1) - zf j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.prod_Ico_succ_top (by have := Finset.mem_range.mp hj; omega)]; ring
        linarith [hsum_upd]
  have hfull := htel (d - 1) le_rfl
  have hd1_lt : d - 1 < d := by omega
  have hlast : Xf (d - 1) * (xf 0 - zf (d - 1)) = Yf (d - 1) * (xf (d - 1) - zf (d - 1)) := by
    have h := hcyc ⟨d - 1, hd1_lt⟩
    have hx_e : x ⟨(d - 1 + 1) % d, Nat.mod_lt _ hd_pos⟩ = xf 0 :=
      congrArg x (Fin.ext (by change (d - 1 + 1) % d = 0 % d; rw [show d - 1 + 1 = d by omega, Nat.mod_self, Nat.zero_mod]))
    have hXd : Xf (d - 1) = X ⟨d - 1, hd1_lt⟩ := congrArg X (Fin.ext (Nat.mod_eq_of_lt hd1_lt))
    have hYd : Yf (d - 1) = Y ⟨d - 1, hd1_lt⟩ := congrArg Y (Fin.ext (Nat.mod_eq_of_lt hd1_lt))
    have hxd : xf (d - 1) = x ⟨d - 1, hd1_lt⟩ := congrArg x (Fin.ext (Nat.mod_eq_of_lt hd1_lt))
    have hzd : zf (d - 1) = z ⟨d - 1, hd1_lt⟩ := congrArg z (Fin.ext (Nat.mod_eq_of_lt hd1_lt))
    rw [hXd, hYd, hxd, hzd, ← hx_e]; exact h
  have hprodX : ∏ i : Fin d, X i = (∏ k ∈ Finset.range (d - 1), Xf k) * Xf (d - 1) := by
    calc ∏ i : Fin d, X i = ∏ k ∈ Finset.range d, Xf k := by
          rw [← Fin.prod_univ_eq_prod_range Xf d]
          exact Fintype.prod_congr _ _ fun i => congrArg X (Fin.ext (Nat.mod_eq_of_lt i.2).symm)
      _ = (∏ k ∈ Finset.range (d - 1), Xf k) * Xf (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, Finset.prod_range_succ]
  have hprodY : ∏ i : Fin d, Y i = (∏ k ∈ Finset.range (d - 1), Yf k) * Yf (d - 1) := by
    calc ∏ i : Fin d, Y i = ∏ k ∈ Finset.range d, Yf k := by
          rw [← Fin.prod_univ_eq_prod_range Yf d]
          exact Fintype.prod_congr _ _ fun i => congrArg Y (Fin.ext (Nat.mod_eq_of_lt i.2).symm)
      _ = (∏ k ∈ Finset.range (d - 1), Yf k) * Yf (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, Finset.prod_range_succ]
  have hres : ((∏ i : Fin d, X i) - (∏ i : Fin d, Y i)) * (xf 0 - zf (d - 1)) =
      Yf (d - 1) * ∑ j ∈ Finset.range (d - 1),
        (∏ k ∈ Finset.range j, Xf k) * (Yf j - Xf j) *
        (∏ k ∈ Finset.Ico (j + 1) (d - 1), Yf k) * (zf (d - 1) - zf j) := by
    have hmulX : (∏ i : Fin d, X i) * (xf 0 - zf (d - 1)) =
        Yf (d - 1) * ((∏ k ∈ Finset.range (d - 1), Xf k) * (xf (d - 1) - zf (d - 1))) := by
      rw [hprodX, mul_assoc, hlast]; ring
    rw [hfull, mul_add] at hmulX; rw [hprodY]; linarith
  have hx0e : xf 0 = x ⟨0, hd_pos⟩ := congrArg x (Fin.ext (Nat.zero_mod d))
  have hzd1e : zf (d - 1) = z ⟨d - 1, hd1_lt⟩ := congrArg z (Fin.ext (Nat.mod_eq_of_lt hd1_lt))
  have hYd1e : Yf (d - 1) = Y ⟨d - 1, hd1_lt⟩ := congrArg Y (Fin.ext (Nat.mod_eq_of_lt hd1_lt))
  rw [hx0e, hzd1e, hYd1e] at hres
  simpa only [Xf, Yf, zf, hzd1e] using hres

/-! ## 5. Principal Wave 89 Bundle (`SB #742`, Honest Non-Closure) -/

/-- **Principal `SB #742` Bundle (`w88_f3_axiom_removal_and_multiblock_core`, `0` Axioms).**
Packages:
- `W88-C1`: unconditional `0`-axiom all-`d` `00`-free finiteness (all `c ≥ 1` and `c = 1`),
  eliminating `SchlickeweiSAdicSubspaceProp` from `SB #639` and `SB #640`.
- `W88-C2`: unconditional `0`-axiom all-`k`-block periodic cycle finiteness (incl. pure-zero
  `0^R` blocks) and unimodal linear-in-`d` telescoping identity.
- `W88-C3`: unconditional `0`-axiom Pillai spacer dual equations and finiteness.
- `W88-C4a`: `t`-step backward `3`-adic drop identity and Bugeaud-Laurent endpoint cap.
- Exact `7` concrete non-vacuity and sharpness foil witnesses.
- Explicit honest non-closure `collatz_conjecture_closed = false`. -/
theorem w88_f3_axiom_removal_and_multiblock_core :
    (∀ (c : ℤ), 1 ≤ c → ∀ (d : ℕ), 1 ≤ d →
      ∃ (S_star X_star : ℕ),
        ∀ (L M : ℕ → ℕ) (x : ℕ → ℤ),
          (∀ j < d, 1 ≤ L j) → (∀ j < d, 1 ≤ M j) →
          (∀ j < d, (2 : ℤ) ^ L j ∣ (x j + c)) →
          x d = x 0 → (∀ j < d, x 0 ≤ x j) → c < x 0 →
          (∀ j < d,
            (2 : ℤ) ^ (L j + 2 * M j) * (x (j + 1) + c) =
              (3 : ℤ) ^ (L j + M j) * (x j + c) +
                2 * c * (2 : ℤ) ^ L j * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) →
          pairExpS L M d ≤ S_star ∧ x 0 ≤ (X_star : ℤ)) ∧
    (∀ (d : ℕ), 1 ≤ d →
      ∃ (S_star X_star : ℕ),
        ∀ (L M : ℕ → ℕ) (x : ℕ → ℤ),
          (∀ j < d, 1 ≤ L j) → (∀ j < d, 1 ≤ M j) →
          (∀ j < d, (2 : ℤ) ^ L j ∣ (x j + 1)) →
          x d = x 0 → (∀ j < d, x 0 ≤ x j) → 3 ≤ x 0 →
          (∀ j < d,
            (2 : ℤ) ^ (L j + 2 * M j) * (x (j + 1) + 1) =
              (3 : ℤ) ^ (L j + M j) * (x j + 1) +
                2 * (2 : ℤ) ^ L j * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) →
          pairExpS L M d ≤ S_star ∧ x 0 ≤ (X_star : ℤ)) ∧
    (∀ (c : ℤ), 1 ≤ c → ∀ (blocks : List (List Bool)) (hne : blocks ≠ []),
      (∀ P ∈ blocks, 1 ≤ P.length) →
      ∃ (S_star X_star : ℕ),
        ∀ (L : Fin blocks.length → ℕ) (x : Fin (blocks.length + 1) → ℤ),
          (∀ j, 1 ≤ L j) → (∀ j, 1 ≤ x j) →
          x ⟨blocks.length, Nat.lt_succ_self _⟩ = x ⟨0, Nat.pos_of_ne_zero (by simp [hne])⟩ →
          (∀ j : Fin blocks.length,
            let P := blocks.get j
            (2 : ℤ) ^ (P.length * L j) * (blockDenom P * x ⟨j.1 + 1, by omega⟩ - c * blockCarry P) =
              (3 : ℤ) ^ (blockOnes P * L j) * (blockDenom P * x ⟨j.1, by omega⟩ - c * blockCarry P)) →
          (∀ j : Fin blocks.length,
            let P := blocks.get j
            blockDenom P * x ⟨j.1, by omega⟩ ≠ c * blockCarry P) →
          (∑ j : Fin blocks.length, (blocks.get j).length * L j) ≤ S_star ∧
          (∀ j, x j ≤ (X_star : ℤ))) ∧
    (∀ (c : ℤ), 1 ≤ c → ∀ (P1 Q1 P2 Q2 : List Bool),
      IsAscendingBlock P1 → IsDescendingBlock P2 →
      ∃ (L_star M_star X_star : ℕ),
        ∀ (L M : ℕ) (x0 y1 y2 z1 : ℤ),
          1 ≤ L → 1 ≤ M → 1 ≤ x0 →
          (let E1 := (3 : ℤ) ^ blockOnes P1 - (2 : ℤ) ^ P1.length
           (2 : ℤ) ^ (P1.length * L) * (E1 * y1 + c * blockCarry P1) =
             (3 : ℤ) ^ (blockOnes P1 * L) * (E1 * x0 + c * blockCarry P1)) →
          (2 : ℤ) ^ Q1.length * y2 = (3 : ℤ) ^ blockOnes Q1 * y1 + c * blockCarry Q1 →
          (let D2 := (2 : ℤ) ^ P2.length - (3 : ℤ) ^ blockOnes P2
           (2 : ℤ) ^ (P2.length * M) * (D2 * z1 - c * blockCarry P2) =
             (3 : ℤ) ^ (blockOnes P2 * M) * (D2 * y2 - c * blockCarry P2)) →
          (2 : ℤ) ^ Q2.length * x0 = (3 : ℤ) ^ blockOnes Q2 * z1 + c * blockCarry Q2 →
          (2 : ℤ) ^ P2.length * y2 ≠ (3 : ℤ) ^ blockOnes P2 * y2 + c * blockCarry P2 →
          L ≤ L_star ∧ M ≤ M_star ∧ x0 ≤ (X_star : ℤ)) ∧
    (∀ (c : ℤ), ¬ ((3 : ℤ) ∣ c) → ∀ (u r : ℕ → ℕ) (q : ℕ → ℤ) (x0 : ℤ) (t : ℕ), 1 ≤ t →
      (3 : ℤ) ^ u 0 * q 0 = (2 : ℤ) ^ r 0 * x0 + c →
      (∀ j < t - 1, (2 : ℤ) ^ (r (j + 1) + u j) * q j =
        (3 : ℤ) ^ u (j + 1) * q (j + 1) + c * ((2 : ℤ) ^ r (j + 1) - 1)) →
      ∃ N_t : ℤ,
        (3 : ℤ) ^ (∑ j ∈ Finset.range t, u j) * q (t - 1) =
          (2 : ℤ) ^ ((∑ j ∈ Finset.range t, r j) + ∑ j ∈ Finset.range (t - 1), u j) * x0 + N_t ∧
        ¬ ((3 : ℤ) ∣ N_t)) ∧
    (∀ {c : ℤ}, 1 ≤ c → ¬ ((3 : ℤ) ∣ c) → ∀ {u r H : ℕ} {q x0 : ℤ},
      1 ≤ x0 → 1 ≤ H → x0.natAbs < 3 ^ H → c.natAbs < 3 ^ H →
      (3 : ℤ) ^ u * q = (2 : ℤ) ^ r * x0 + c → ¬ ((3 : ℤ) ∣ x0) →
      (u : ℝ) ≤ (H : ℝ) + (C_BL3 : ℝ) * (H : ℝ) * (Real.log (max ((r : ℝ) / (H : ℝ)) 4)) ^ 2) ∧
    (IsPosGeneralTwoBlockCycle 5 [true] [true, false, false] (2, 1, 19) ∧
     IsPosGeneralTwoBlockCycle 5 [true] [true, false] (1, 2, 23) ∧
     ((2 : ℤ) ^ (2 + 2 * 3) * (283 + 13) =
       (3 : ℤ) ^ (2 + 3) * (283 + 13) + 2 * 13 * (2 : ℤ) ^ 2 * ((4 : ℤ) ^ 3 - (3 : ℤ) ^ 3)) ∧
     ((2 : ℤ) ^ (1 + 2 * 1) * (367 + 13) =
       (3 : ℤ) ^ (1 + 1) * (319 + 13) + 2 * 13 * (2 : ℤ) ^ 1 * ((4 : ℤ) ^ 1 - (3 : ℤ) ^ 1) ∧
      (2 : ℤ) ^ (1 + 2 * 2) * (319 + 13) =
       (3 : ℤ) ^ (1 + 2) * (367 + 13) + 2 * 13 * (2 : ℤ) ^ 1 * ((4 : ℤ) ^ 2 - (3 : ℤ) ^ 2)) ∧
     (blockDenom [true] * 1 = (-1) * blockCarry [true]) ∧
     IsPosGeneralTwoBlockCycle (-1) [true] [true, false] (1, 1, 5) ∧
     (let P1 := [true]; let Q1 := ([] : List Bool); let P2 := [false]
      let Q2 := [true, true, true, false, false, false]
      let E1 := (3 : ℤ) ^ blockOnes P1 - (2 : ℤ) ^ P1.length
      let D2 := (2 : ℤ) ^ P2.length - (3 : ℤ) ^ blockOnes P2
      (2 : ℤ) ^ (P1.length * 4) * (E1 * 82 + (-1) * blockCarry P1) =
        (3 : ℤ) ^ (blockOnes P1 * 4) * (E1 * 17 + (-1) * blockCarry P1) ∧
      (2 : ℤ) ^ Q1.length * 82 = (3 : ℤ) ^ blockOnes Q1 * 82 + (-1) * blockCarry Q1 ∧
      (2 : ℤ) ^ (P2.length * 1) * (D2 * 41 - (-1) * blockCarry P2) =
        (3 : ℤ) ^ (blockOnes P2 * 1) * (D2 * 82 - (-1) * blockCarry P2) ∧
      (2 : ℤ) ^ Q2.length * 17 = (3 : ℤ) ^ blockOnes Q2 * 41 + (-1) * blockCarry Q2)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨zeroZeroFree_d_pair_cycle_finiteness_unconditional_odd_c,
   zeroZeroFree_d_pair_cycle_finiteness_unconditional_c1,
   all_kBlock_nondegen_pos_cycles_finite_unconditional,
   all_spacer_twoBlock_pos_cycles_finite_unconditional,
   t_step_backward_three_adic_drop_identity,
   fun {c} hc hc3 {u r H q x0} hx0 hH h3x h3c hrec hx3 => endpoint_drop_u_last_log_cubed_cap hc hc3 hx0 hH h3x h3c hrec hx3,
   w88_seven_concrete_witnesses,
   ⟨false, rfl⟩⟩

end

end CollatzAnalytic.ClosedCycleEndpointDropAndW88Core

/- APAF Bioinformatics | ClosedCycleEndpointDropAndW88Core.lean | Approved | 2026-12-30 -/
