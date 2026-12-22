/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BitAdderPolytopeFormalModelBase

/-!
# Bit-Adder Polytope Soundness & Certified Empty Binary Hull at `(4, 7)` (`#617` Base 2)

Proves:
1. `integer_strict_ballot_orbit_mem_polytope`: every odd strict-ballot `3x + 1` orbit in
   `[1, 2 ^ B)` satisfies all full-adder, mux, ballot, `v_2(x_t + 1)`, `0`-run, and `mod 3`
   constraints of `CollatzMod3PolytopePoint B L`.
2. `no_odd_integer_survivor_B4_L7`: zero odd integers in `[1, 16)` survive `7` strict-ballot
   steps (direct case split, zero `native_decide`).
3. `binary_polytope_point_yields_orbit` and `no_binary_polytope_point_B4_L7`: every binary
   point decodes to an exact `3x + 1` orbit, certifying an empty integer hull at `(4, 7)`.

Honest scope: soundness and finite base gap for Side-B theorem `#617`; does **not** close
the Collatz conjecture.
-/

namespace CollatzAnalytic.BitAdderPolytopeSoundnessBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.BitAdderPolytopeFormalModelBase

/-- Carry sequence for adding `x + (x / 2) + 1`. -/
private def addCarry (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => ((x / 2 ^ i % 2) + (x / 2 ^ (i + 1) % 2) + addCarry x i) / 2

private lemma addCarry_le_one (x i : ℕ) : addCarry x i ≤ 1 := by
  induction i with
  | zero => norm_num [addCarry]
  | succ r ih =>
      simp only [addCarry]
      have h1 : x / 2 ^ r % 2 ≤ 1 := by omega
      have h2 : x / 2 ^ (r + 1) % 2 ≤ 1 := by omega
      omega

private lemma ripple_sum_eq (x r : ℕ) :
    (x % 2 ^ r) + ((x / 2) % 2 ^ r) + 1 =
      (∑ j ∈ Finset.range r, (((x / 2 ^ j % 2) + (x / 2 ^ (j + 1) % 2) + addCarry x j) % 2) * 2 ^ j) +
        2 ^ r * addCarry x r := by
  induction r with
  | zero => simp [addCarry, Nat.mod_one]
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have h1 := sum_testBit_eq_mod x (m + 1)
      have h2 := sum_testBit_eq_mod (x / 2) (m + 1)
      rw [Finset.sum_range_succ, sum_testBit_eq_mod x m] at h1
      rw [Finset.sum_range_succ, sum_testBit_eq_mod (x / 2) m] at h2
      have hb : (x / 2) / 2 ^ m % 2 = x / 2 ^ (m + 1) % 2 := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
      rw [hb] at h2
      have hst : (x / 2 ^ m % 2) + (x / 2 ^ (m + 1) % 2) + addCarry x m =
          ((x / 2 ^ m % 2) + (x / 2 ^ (m + 1) % 2) + addCarry x m) % 2 + 2 * addCarry x (m + 1) := by
        simp only [addCarry]; omega
      rw [← h1, ← h2]
      have hlin : (x % 2 ^ m + (x / 2 ^ m % 2) * 2 ^ m) +
            ((x / 2) % 2 ^ m + (x / 2 ^ (m + 1) % 2) * 2 ^ m) + 1 =
          ((x % 2 ^ m) + ((x / 2) % 2 ^ m) + 1) +
            ((x / 2 ^ m % 2) + (x / 2 ^ (m + 1) % 2)) * 2 ^ m := by ring
      rw [hlin, ih]
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
      rw [← hpow] at *
      have hst' : ((x / 2 ^ m % 2) + (x / 2 ^ (m + 1) % 2) + addCarry x m) * 2 ^ m =
          ((x / 2 ^ m % 2) + (x / 2 ^ (m + 1) % 2) + addCarry x m) % 2 * 2 ^ m +
            2 * 2 ^ m * addCarry x (m + 1) := by
        calc _ = (((x / 2 ^ m % 2) + (x / 2 ^ (m + 1) % 2) + addCarry x m) % 2 + 2 * addCarry x (m + 1)) * 2 ^ m := by rw [← hst]
          _ = _ := by ring
      calc (∑ j ∈ Finset.range m, ((x / 2 ^ j % 2) + (x / 2 ^ (j + 1) % 2) + addCarry x j) % 2 * 2 ^ j) +
              2 ^ m * addCarry x m + ((x / 2 ^ m % 2) + (x / 2 ^ (m + 1) % 2)) * 2 ^ m
          = (∑ j ∈ Finset.range m, ((x / 2 ^ j % 2) + (x / 2 ^ (j + 1) % 2) + addCarry x j) % 2 * 2 ^ j) +
              ((x / 2 ^ m % 2) + (x / 2 ^ (m + 1) % 2) + addCarry x m) * 2 ^ m := by ring
        _ = (∑ j ∈ Finset.range m, ((x / 2 ^ j % 2) + (x / 2 ^ (j + 1) % 2) + addCarry x j) % 2 * 2 ^ j) +
              ((x / 2 ^ m % 2) + (x / 2 ^ (m + 1) % 2) + addCarry x m) % 2 * 2 ^ m +
              2 ^ (m + 1) * addCarry x (m + 1) := by rw [hst', hpow]; ring

private lemma ripple_bit_eq_odd {x : ℕ} (hodd : x % 2 = 1) (i : ℕ) :
    ((x / 2 ^ i % 2) + (x / 2 ^ (i + 1) % 2) + addCarry x i) % 2 =
      ((3 * x + 1) / 2) / 2 ^ i % 2 := by
  have hmod_eq : ∀ m, (∑ j ∈ Finset.range m, (((x / 2 ^ j % 2) + (x / 2 ^ (j + 1) % 2) + addCarry x j) % 2) * 2 ^ j) =
      ((3 * x + 1) / 2) % 2 ^ m := fun m => by
    have h1 := (Nat.mod_add_div x (2 ^ m)).symm
    have h2 := (Nat.mod_add_div (x / 2) (2 ^ m)).symm
    have h3 : (3 * x + 1) / 2 = x + x / 2 + 1 := by omega
    have hme : ((x % 2 ^ m) + ((x / 2) % 2 ^ m) + 1) % 2 ^ m = ((3 * x + 1) / 2) % 2 ^ m := by
      have hlin : (3 * x + 1) / 2 = (x % 2 ^ m + (x / 2) % 2 ^ m + 1) + 2 ^ m * (x / 2 ^ m + (x / 2) / 2 ^ m) := by
        rw [h3]; nlinarith
      rw [hlin, Nat.add_mul_mod_self_left]
    have hlt := sum_bits_lt_two_pow m
      (fun j => ((x / 2 ^ j % 2) + (x / 2 ^ (j + 1) % 2) + addCarry x j) % 2) (fun _ _ => by omega)
    rw [ripple_sum_eq x m, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt] at hme
    exact hme
  have h1 := hmod_eq (i + 1)
  have h0 := hmod_eq i
  rw [Finset.sum_range_succ, h0, ← sum_testBit_eq_mod ((3 * x + 1) / 2) (i + 1),
    Finset.sum_range_succ, sum_testBit_eq_mod ((3 * x + 1) / 2) i] at h1
  have hm : ((x / 2 ^ i % 2) + (x / 2 ^ (i + 1) % 2) + addCarry x i) % 2 * 2 ^ i =
      ((3 * x + 1) / 2) / 2 ^ i % 2 * 2 ^ i := by omega
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) hm

private lemma all_ones_of_sum_eq {m : ℕ} (f : ℕ → ℕ) (hf : ∀ j < m, f j ≤ 1)
    (hs : ∑ j ∈ Finset.range m, f j * 2 ^ j = 2 ^ m - 1) : ∀ j < m, f j = 1 := by
  induction m with
  | zero => intro _ hj; omega
  | succ r ih =>
      intro j hj
      rw [Finset.sum_range_succ, pow_succ] at hs
      have hpr := sum_bits_lt_two_pow r f (fun s hs' => hf s (by omega))
      have hfr : f r = 1 := by
        have hle := hf r (by omega)
        have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
        by_contra hne
        have h0 : f r = 0 := by omega
        rw [h0, zero_mul, add_zero] at hs
        omega
      by_cases hjr : j = r
      · subst hjr; exact hfr
      · exact ih (fun s hs' => hf s (by omega)) (by rw [hfr] at hs; omega) j (by omega)

/-- Soundness: every valid odd strict-ballot `3x + 1` orbit in `[1, 2 ^ B)` defines a binary
point of `CollatzMod3PolytopePoint B L`. -/
theorem integer_strict_ballot_orbit_mem_polytope {B L x₀ : ℕ}
    (hB : 4 ≤ B) (hodd : Odd x₀) (hlt : x₀ < 2 ^ B)
    (hbal : ∀ t < L, 2 ^ (t + 1) < 3 ^ oddCount x₀ (t + 1)) :
    ∃ P : CollatzMod3PolytopePoint B L,
      (∀ t i, P.x t i = 0 ∨ P.x t i = 1) ∧
      (∀ t < L, P.x t 0 = ((collatzOrbit x₀ t % 2 : ℕ) : ℝ)) := by
  let xF : ℕ → ℕ → ℝ := fun t i => ((collatzOrbit x₀ t / 2 ^ i % 2 : ℕ) : ℝ)
  let sF : ℕ → ℕ → ℝ := fun t i =>
    (((collatzOrbit x₀ t / 2 ^ i % 2) + (collatzOrbit x₀ t / 2 ^ (i + 1) % 2) + addCarry (collatzOrbit x₀ t) i) % 2 : ℕ)
  let kF : ℕ → ℕ → ℝ := fun t i => ((addCarry (collatzOrbit x₀ t) i : ℕ) : ℝ)
  let r3F : ℕ → Fin 3 → ℝ := fun t j => if collatzOrbit x₀ t % 3 = j.val then 1 else 0
  let qNat : ℕ → ℕ := fun t =>
    let W := bitWidth B t
    let sAlt : ℤ := ∑ i ∈ Finset.range W, (if Even i then (1 : ℤ) else -1) * ((collatzOrbit x₀ t / 2 ^ i % 2 : ℕ) : ℤ)
    (((sAlt - ((collatzOrbit x₀ t % 3 : ℕ) : ℤ)) / 3) - q3Min W).toNat
  let q3F : ℕ → ℕ → ℝ := fun t p => ((qNat t / 2 ^ p % 2 : ℕ) : ℝ)
  have horb_lt : ∀ t, collatzOrbit x₀ t < 2 ^ bitWidth B t := fun t =>
    lt_of_le_of_lt (collatzOrbit_le_maxStepVal hlt t) (maxStepVal_lt_two_pow_bitWidth (by omega) t)
  have hodd_sum : ∀ n, ∑ j ∈ Finset.range n, xF j 0 = (oddCount x₀ n : ℝ) := fun n => by
    induction n with
    | zero => simp [oddCount]
    | succ r ih => rw [Finset.sum_range_succ, ih, oddCount]; push_cast; simp [xF]
  have hqNat_eq : ∀ t, 3 * ((qNat t : ℤ) + q3Min (bitWidth B t)) =
      (∑ i ∈ Finset.range (bitWidth B t), (if Even i then (1 : ℤ) else -1) * ((collatzOrbit x₀ t / 2 ^ i % 2 : ℕ) : ℤ)) -
        ((collatzOrbit x₀ t % 3 : ℕ) : ℤ) := fun t => by
    set W := bitWidth B t
    set xt := collatzOrbit x₀ t
    have hme := altBitSum_nat_modEq_three xt W
    rw [Nat.mod_eq_of_lt (horb_lt t)] at hme
    have hdiv3 : (3 : ℤ) ∣ (∑ i ∈ Finset.range W, (if Even i then (1 : ℤ) else -1) * ((xt / 2 ^ i % 2 : ℕ) : ℤ)) - (xt % 3 : ℕ) := by
      rw [Int.ModEq] at hme; omega
    have hlo : -(W : ℤ) ≤ ∑ i ∈ Finset.range W, (if Even i then (1 : ℤ) else -1) * ((xt / 2 ^ i % 2 : ℕ) : ℤ) :=
      calc -(W : ℤ) = ∑ _i ∈ Finset.range W, (-1 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => by
            have hb : xt / 2 ^ i % 2 ≤ 1 := by omega
            by_cases he : Even i <;> simp only [he, ↓reduceIte] <;> omega
    have hW1 : 1 ≤ W := by have := bitWidth_ge_four hB t; omega
    have hr : (xt % 3 : ℕ) ≤ 2 := by omega
    have hnn : 0 ≤ ((∑ i ∈ Finset.range W, (if Even i then (1 : ℤ) else -1) * ((xt / 2 ^ i % 2 : ℕ) : ℤ)) - (xt % 3 : ℕ)) / 3 - q3Min W := by
      simp only [q3Min]; omega
    have hto : (qNat t : ℤ) = ((∑ i ∈ Finset.range W, (if Even i then (1 : ℤ) else -1) * ((xt / 2 ^ i % 2 : ℕ) : ℤ)) - (xt % 3 : ℕ)) / 3 - q3Min W :=
      Int.toNat_of_nonneg hnn
    rcases hdiv3 with ⟨c, hc⟩; omega
  have hqNat_lt : ∀ t, qNat t < 2 ^ q3Bits (bitWidth B t) := fun t => by
    set W := bitWidth B t
    set xt := collatzOrbit x₀ t
    have hhi : ∑ i ∈ Finset.range W, (if Even i then (1 : ℤ) else -1) * ((xt / 2 ^ i % 2 : ℕ) : ℤ) ≤ (W : ℤ) :=
      calc _ ≤ ∑ _i ∈ Finset.range W, (1 : ℤ) := Finset.sum_le_sum fun i _ => by
            have hb : xt / 2 ^ i % 2 ≤ 1 := by omega
            by_cases he : Even i <;> simp only [he, ↓reduceIte] <;> omega
        _ = (W : ℤ) := by simp
    have h3eq := hqNat_eq t
    have hspan : (2 * W + 2 : ℤ) < (2 ^ q3Bits W : ℤ) := by exact_mod_cast q3_span_covers W
    have hq_le : (qNat t : ℤ) ≤ 2 * (W : ℤ) := by
      have hr_nn : (0 : ℤ) ≤ ((xt % 3 : ℕ) : ℤ) := by positivity
      dsimp only [q3Min] at h3eq
      linarith
    have hlt_Z : (qNat t : ℤ) < ((2 ^ q3Bits W : ℕ) : ℤ) := by
      have hspan' : (2 * W + 2 : ℤ) < ((2 ^ q3Bits W : ℕ) : ℤ) := by exact_mod_cast q3_span_covers W
      linarith
    exact_mod_cast hlt_Z
  refine ⟨{
    x := xF, s := sF, k := kF, r3 := r3F, q3 := q3F
    x_box := fun t i => ⟨by positivity, by
      dsimp only [xF]; exact_mod_cast (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2)))⟩
    x_zero_hi := fun t i hi => by
      simp [xF, Nat.div_eq_of_lt (lt_of_lt_of_le (horb_lt t) (Nat.pow_le_pow_right (by decide) hi))]
    x0_odd := by
      rcases hodd with ⟨m, rfl⟩
      simp [xF, collatzOrbit, show (2 * m + 1) % 2 = 1 by omega]
    cin_one := fun _ _ => by simp [kF, addCarry]
    adder_hull := fun t _ i _ => by
      simpa [xF, sF, kF, addCarry] using fullAdderHull_of_binary
        (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2)))
        (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2)))
        (addCarry_le_one _ _)
    mux_hull := fun t _ i _ => by
      set xt := collatzOrbit x₀ t
      have hbit_ev : xt / 2 / 2 ^ i % 2 = xt / 2 ^ (i + 1) % 2 := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
      have h2 : 0 ≤ xF t (i + 1) ∧ xF t (i + 1) ≤ 1 :=
        ⟨by positivity, by dsimp only [xF]; exact_mod_cast (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2)))⟩
      by_cases hxt : xt % 2 = 1
      · have hstep : collatzOrbit x₀ (t + 1) = (3 * xt + 1) / 2 := by
          simp [collatzOrbit, collatzShortcut, xt, hxt]
        have hxn : xF (t + 1) i = sF t i := by
          dsimp only [xF, sF]; rw [hstep, ripple_bit_eq_odd hxt i]
        have hwx : xF t 0 = 1 := by dsimp only [xF]; simp [xt, hxt]
        have hs_bd : 0 ≤ sF t i ∧ sF t i ≤ 1 :=
          ⟨by positivity, by dsimp only [sF]; exact_mod_cast (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2)))⟩
        rw [hxn, hwx]; simp only [MuxHull]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · have hxt0 : xt % 2 = 0 := by omega
        have hstep : collatzOrbit x₀ (t + 1) = xt / 2 := by
          simp [collatzOrbit, collatzShortcut, xt, hxt]
        have hxn : xF (t + 1) i = xF t (i + 1) := by
          dsimp only [xF]; rw [hstep, hbit_ev]
        have hwx : xF t 0 = 0 := by dsimp only [xF]; simp [xt, hxt0]
        have hs_bd : 0 ≤ sF t i ∧ sF t i ≤ 1 :=
          ⟨by positivity, by dsimp only [sF]; exact_mod_cast (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2)))⟩
        rw [hxn, hwx]; simp only [MuxHull]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    ballot_ge := fun t ht => by rw [hodd_sum (t + 1)]; exact_mod_cast ballotMinM_le_of_lt (hbal t ht)
    v2_one_run := fun t _ => by
      by_contra hgt; push Not at hgt
      have hall : ∀ j < bitWidth B t + 1, collatzOrbit x₀ (t + j) % 2 = 1 := fun j hj => by
        by_contra hne
        have h0 : xF (t + j) 0 = 0 := by simp [xF, show collatzOrbit x₀ (t + j) % 2 = 0 by omega]
        have hsub : ∑ r ∈ (Finset.range (bitWidth B t + 1)).erase j, xF (t + r) 0 ≤ (bitWidth B t : ℝ) :=
          calc _ ≤ ∑ _r ∈ (Finset.range (bitWidth B t + 1)).erase j, (1 : ℝ) :=
                Finset.sum_le_sum fun r _ => by dsimp only [xF]; exact_mod_cast (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2)))
            _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_range.mpr hj)]
        have hadd := Finset.add_sum_erase (Finset.range (bitWidth B t + 1)) (fun r => xF (t + r) 0) (Finset.mem_range.mpr hj)
        rw [h0, zero_add] at hadd; linarith
      have hd := consecutive_odd_dvd_succ (x := collatzOrbit x₀ t) (k := bitWidth B t + 1)
        (fun j hj => by rw [orbit_shift]; exact hall j hj)
      have hle_xt := Nat.le_of_dvd (by omega) hd
      have hlt_xt := horb_lt t
      rw [pow_succ'] at hle_xt; omega
    v2_prefix_bit := fun t km i _ _ _ hi => by
      by_contra hgt; push Not at hgt
      have hxi0 : collatzOrbit x₀ t / 2 ^ i % 2 = 0 := by
        by_contra hne
        have h1 : xF t i = 1 := by simp [xF, show collatzOrbit x₀ t / 2 ^ i % 2 = 1 by omega]
        have hsum_le : ∑ j ∈ Finset.range km, xF (t + j) 0 ≤ (km : ℝ) :=
          calc _ ≤ ∑ _j ∈ Finset.range km, (1 : ℝ) :=
                Finset.sum_le_sum fun j _ => by dsimp only [xF]; exact_mod_cast (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2)))
            _ = _ := by simp
        linarith
      have hall : ∀ j < km, collatzOrbit x₀ (t + j) % 2 = 1 := fun j hj => by
        by_contra hne
        have h0 : xF (t + j) 0 = 0 := by simp [xF, show collatzOrbit x₀ (t + j) % 2 = 0 by omega]
        have hsub : ∑ r ∈ (Finset.range km).erase j, xF (t + r) 0 ≤ (km - 1 : ℝ) := by
          calc _ ≤ ∑ _r ∈ (Finset.range km).erase j, (1 : ℝ) :=
                Finset.sum_le_sum fun r _ => by dsimp only [xF]; exact_mod_cast (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2)))
            _ = ((km - 1 : ℕ) : ℝ) := by simp [Finset.card_erase_of_mem (Finset.mem_range.mpr hj)]
            _ = (km : ℝ) - 1 := Nat.cast_sub (by omega)
        have hadd := Finset.add_sum_erase (Finset.range km) (fun r => xF (t + r) 0) (Finset.mem_range.mpr hj)
        have hx_nn : 0 ≤ xF t i := by positivity
        rw [h0, zero_add] at hadd; linarith
      have hd := consecutive_odd_dvd_succ (x := collatzOrbit x₀ t) (k := km)
        (fun j hj => by rw [orbit_shift]; exact hall j hj)
      have hlow : collatzOrbit x₀ t % 2 ^ km = 2 ^ km - 1 := by
        have hmod0 : (collatzOrbit x₀ t + 1) % 2 ^ km = 0 := Nat.mod_eq_zero_of_dvd hd
        have hp : 1 ≤ 2 ^ km := Nat.one_le_pow _ _ (by decide)
        have hlt_m : collatzOrbit x₀ t % 2 ^ km < 2 ^ km := Nat.mod_lt _ (by omega)
        have hadd_m : (collatzOrbit x₀ t % 2 ^ km + 1) % 2 ^ km = 0 := by
          simpa [Nat.add_mod] using hmod0
        by_contra hne
        have hlt' : collatzOrbit x₀ t % 2 ^ km + 1 < 2 ^ km := by omega
        rw [Nat.mod_eq_of_lt hlt'] at hadd_m
        omega
      have hsplit := sum_testBit_eq_mod (collatzOrbit x₀ t) km
      rw [hlow] at hsplit
      have hbit1 := all_ones_of_sum_eq (fun j => collatzOrbit x₀ t / 2 ^ j % 2) (fun _ _ => by omega) hsplit i hi
      omega
    zero_run_pos := fun t _ => by
      by_contra hlt1; push Not at hlt1
      have hall : ∀ j < bitWidth B t, collatzOrbit x₀ (t + j) % 2 = 0 := fun j hj => by
        by_contra hne
        have h1 : xF (t + j) 0 = 1 := by simp [xF, show collatzOrbit x₀ (t + j) % 2 = 1 by omega]
        have hge := Finset.single_le_sum (f := fun r => xF (t + r) 0)
          (fun _ _ => by positivity) (Finset.mem_range.mpr hj)
        linarith
      have hd := consecutive_even_dvd (x := collatzOrbit x₀ t) (k := bitWidth B t)
        (fun j hj => by rw [orbit_shift]; exact hall j hj)
      have hle_xt := Nat.le_of_dvd (collatzOrbit_pos (by rcases hodd with ⟨m, rfl⟩; omega) t) hd
      exact not_lt_of_ge hle_xt (horb_lt t)
    r3_box_sum := fun t _ => by
      have hm : collatzOrbit x₀ t % 3 < 3 := Nat.mod_lt _ (by decide)
      refine ⟨by dsimp only [r3F]; interval_cases (collatzOrbit x₀ t % 3) <;> norm_num,
        fun _ => by dsimp only [r3F]; split_ifs <;> norm_num⟩
    r3_mux := fun t _ => by
      set xt := collatzOrbit x₀ t
      have hm : xt % 3 < 3 := Nat.mod_lt _ (by decide)
      refine ⟨by dsimp only [r3F]; interval_cases (xt % 3) <;> norm_num,
        fun _ => by dsimp only [r3F]; split_ifs <;> norm_num, ?_, ?_, ?_⟩
      all_goals
        by_cases hxt : xt % 2 = 1
        · have hst : collatzOrbit x₀ (t + 1) % 3 = 2 := by
            have hstep : collatzOrbit x₀ (t + 1) = (3 * xt + 1) / 2 := by
              simp [collatzOrbit, collatzShortcut, hxt, xt]
            have h23 : 2 * ((3 * xt + 1) / 2) = 3 * xt + 1 := by omega
            rw [hstep]; omega
          have h0 : xF t 0 = 1 := by dsimp only [xF]; simp [xt, hxt]
          dsimp only [r3F, MuxHull]; rw [hst, h0]
          interval_cases (xt % 3) <;> norm_num
        · have hxt0 : xt % 2 = 0 := by omega
          have hst : collatzOrbit x₀ (t + 1) % 3 = (2 * (xt % 3)) % 3 := by
            have hstep : collatzOrbit x₀ (t + 1) = xt / 2 := by
              simp [collatzOrbit, collatzShortcut, hxt, xt]
            have h23 : 2 * (xt / 2) = xt := by omega
            rw [hstep]; omega
          have h0 : xF t 0 = 0 := by dsimp only [xF]; simp [xt, hxt0]
          dsimp only [r3F, MuxHull]; rw [hst, h0]
          interval_cases (xt % 3) <;> norm_num
    q3_box := fun t _ p _ => ⟨by positivity, by dsimp only [q3F]; exact_mod_cast (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2)))⟩
    q3_eq := fun t _ => by
      have hqsum : ∑ p ∈ Finset.range (q3Bits (bitWidth B t)), ((2 ^ p : ℕ) : ℝ) * q3F t p = (qNat t : ℝ) := by
        have hs := sum_testBit_eq_mod (qNat t) (q3Bits (bitWidth B t))
        rw [Nat.mod_eq_of_lt (hqNat_lt t)] at hs
        calc _ = ∑ p ∈ Finset.range (q3Bits (bitWidth B t)), (((qNat t / 2 ^ p % 2) * 2 ^ p : ℕ) : ℝ) :=
              Finset.sum_congr rfl fun _ _ => by simp only [q3F]; push_cast; ring
          _ = ((∑ p ∈ Finset.range (q3Bits (bitWidth B t)), (qNat t / 2 ^ p % 2) * 2 ^ p : ℕ) : ℝ) := by
              push_cast; rfl
          _ = (qNat t : ℝ) := by rw [hs]
      have hr3_val : r3F t 1 + 2 * r3F t 2 = ((collatzOrbit x₀ t % 3 : ℕ) : ℝ) := by
        have hm : collatzOrbit x₀ t % 3 < 3 := Nat.mod_lt _ (by decide)
        dsimp only [r3F]; interval_cases (collatzOrbit x₀ t % 3) <;> norm_num
      rw [hqsum, hr3_val]
      have hcast : (3 : ℝ) * ((qNat t : ℝ) + (q3Min (bitWidth B t) : ℝ)) =
          altBitSum (bitWidth B t) (xF t) - ((collatzOrbit x₀ t % 3 : ℕ) : ℝ) := by
        have h := congrArg (fun z : ℤ => (z : ℝ)) (hqNat_eq t)
        have hpush : (((∑ i ∈ Finset.range (bitWidth B t), (if Even i then (1 : ℤ) else -1) *
            ((collatzOrbit x₀ t / 2 ^ i % 2 : ℕ) : ℤ)) : ℤ) : ℝ) = altBitSum (bitWidth B t) (xF t) := by
          dsimp only [altBitSum, xF]; rw [Int.cast_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases he : Even i
          · simp only [he, ↓reduceIte, one_mul, Int.cast_natCast]
          · simp only [he, ↓reduceIte, neg_one_mul, Int.cast_neg, Int.cast_natCast]
        rw [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_sub, Int.cast_natCast, hpush] at h
        simpa using h
      linarith
  }, fun t i => by
    have hbit : collatzOrbit x₀ t / 2 ^ i % 2 = 0 ∨ collatzOrbit x₀ t / 2 ^ i % 2 = 1 := by omega
    rcases hbit with h0 | h1
    · left; simp [xF, h0]
    · right; simp [xF, h1],
    fun _ _ => by simp [xF]⟩

/-- Certified finite base case: no odd integer in `[1, 16)` survives 7 strict-ballot steps. -/
theorem no_odd_integer_survivor_B4_L7 :
    ∀ x₀ : ℕ, Odd x₀ → x₀ < 2 ^ 4 → ∃ t < 7, 3 ^ oddCount x₀ (t + 1) ≤ 2 ^ (t + 1) := by
  rintro x₀ ⟨m, rfl⟩ hlt
  have hm : m < 8 := by norm_num at hlt; omega
  interval_cases m
  · exact ⟨1, by omega, by norm_num [oddCount, collatzOrbit, collatzShortcut]⟩
  · exact ⟨3, by omega, by norm_num [oddCount, collatzOrbit, collatzShortcut]⟩
  · exact ⟨1, by omega, by norm_num [oddCount, collatzOrbit, collatzShortcut]⟩
  · exact ⟨6, by omega, by norm_num [oddCount, collatzOrbit, collatzShortcut]⟩
  · exact ⟨1, by omega, by norm_num [oddCount, collatzOrbit, collatzShortcut]⟩
  · exact ⟨5, by omega, by norm_num [oddCount, collatzOrbit, collatzShortcut]⟩
  · exact ⟨1, by omega, by norm_num [oddCount, collatzOrbit, collatzShortcut]⟩
  · exact ⟨6, by omega, by norm_num [oddCount, collatzOrbit, collatzShortcut]⟩

/-- Any binary point of `CollatzMod3PolytopePoint B L` decodes to an exact odd strict-ballot
`3x + 1` orbit in `[1, 2 ^ B)`. -/
theorem binary_polytope_point_yields_orbit {B L : ℕ} (hB : 4 ≤ B)
    (P : CollatzMod3PolytopePoint B L) (hbin : ∀ t i, P.x t i = 0 ∨ P.x t i = 1) :
    ∃ x₀ : ℕ, Odd x₀ ∧ x₀ < 2 ^ B ∧
      (∀ t < L, 2 ^ (t + 1) < 3 ^ oddCount x₀ (t + 1)) := by
  let bnat : ℕ → ℕ → ℕ := fun t i => if P.x t i = 1 then 1 else 0
  let val : ℕ → ℕ := fun t => ∑ i ∈ Finset.range (bitWidth B t), bnat t i * 2 ^ i
  have hb_cast : ∀ t i, (bnat t i : ℝ) = P.x t i := fun t i => by
    rcases hbin t i with h0 | h1
    · simp [bnat, h0]
    · simp [bnat, h1]
  have hb_le : ∀ t i, bnat t i ≤ 1 := fun t i => by dsimp only [bnat]; split_ifs <;> omega
  have hval_lt : ∀ t, val t < 2 ^ bitWidth B t := fun t =>
    sum_bits_lt_two_pow _ _ (fun i _ => hb_le t i)
  have hbit_eq : ∀ t i, val t / 2 ^ i % 2 = bnat t i := fun t i => by
    by_cases hi : i < bitWidth B t
    · have hmod : ∀ m ≤ bitWidth B t, val t % 2 ^ m = ∑ j ∈ Finset.range m, bnat t j * 2 ^ j := fun m hm => by
        dsimp only [val]
        have hsplit : ∑ j ∈ Finset.range (bitWidth B t), bnat t j * 2 ^ j =
            (∑ j ∈ Finset.range m, bnat t j * 2 ^ j) +
            2 ^ m * (∑ j ∈ Finset.range (bitWidth B t - m), bnat t (m + j) * 2 ^ j) := by
          conv_lhs => rw [show bitWidth B t = m + (bitWidth B t - m) by omega]
          rw [Finset.sum_range_add, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
        rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (sum_bits_lt_two_pow m _ (fun j _ => hb_le t j))]
      have h1 := sum_testBit_eq_mod (val t) (i + 1)
      have h0 := sum_testBit_eq_mod (val t) i
      rw [hmod (i + 1) hi, Finset.sum_range_succ] at h1
      rw [hmod i (by omega)] at h0
      rw [Finset.sum_range_succ, h0] at h1
      have hm : (val t / 2 ^ i % 2) * 2 ^ i = bnat t i * 2 ^ i := by omega
      exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) hm
    · have h0 : val t / 2 ^ i = 0 := Nat.div_eq_of_lt
        (lt_of_lt_of_le (hval_lt t) (Nat.pow_le_pow_right (by decide) (by omega)))
      have hx0 : P.x t i = 0 := P.x_zero_hi t i (by omega)
      simp [bnat, hx0, h0]
  have hrec : ∀ s ≤ L, collatzOrbit (val 0) s = val s := fun s hs => by
    induction s with
    | zero => rfl
    | succ r ihr =>
        have hr : r < L := by omega
        rw [collatzOrbit, ihr (by omega)]
        set Wn := bitWidth B (r + 1)
        have hdiv_r : val r / 2 = ∑ i ∈ Finset.range Wn, bnat r (i + 1) * 2 ^ i := by
          have hWle : bitWidth B r ≤ Wn + 1 := by have := (bitWidth_step_bounds hB r).1; omega
          have htot := sum_testBit_eq_mod (val r) (Wn + 1)
          rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (hval_lt r) (Nat.pow_le_pow_right (by decide) hWle))] at htot
          have h1 : val r = bnat r 0 + 2 * ∑ i ∈ Finset.range Wn, bnat r (i + 1) * 2 ^ i := by
            rw [← htot, Finset.sum_range_succ']; simp only [pow_zero, mul_one]
            have h2 : ∑ i ∈ Finset.range Wn, val r / 2 ^ (i + 1) % 2 * 2 ^ (i + 1) =
                2 * ∑ i ∈ Finset.range Wn, bnat r (i + 1) * 2 ^ i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hbit_eq, pow_succ']; ring
            rw [h2, show val r / 1 % 2 = bnat r 0 by simpa using hbit_eq r 0]; ring
          have := hb_le r 0; omega
        have hw_bit : val r % 2 = bnat r 0 := by simpa using hbit_eq r 0
        rcases hbin r 0 with hw0 | hw1
        · have hev : val r % 2 = 0 := by rw [hw_bit]; simp [bnat, hw0]
          have hbi : ∀ i < Wn, bnat (r + 1) i = bnat r (i + 1) := fun i hi => by
            have hm := P.mux_hull r hr i hi; rw [hw0] at hm
            have hxe : P.x (r + 1) i = P.x r (i + 1) := by linarith [hm.1, hm.2.1]
            have hc := hb_cast (r + 1) i; rw [hxe, ← hb_cast r (i + 1)] at hc; exact_mod_cast hc
          simp only [collatzShortcut, show val r % 2 ≠ 1 by omega, ↓reduceIte]
          rw [hdiv_r]; exact (Finset.sum_congr rfl fun i hi => by rw [hbi i (Finset.mem_range.mp hi)]).symm
        · have hodd_r : val r % 2 = 1 := by rw [hw_bit]; simp [bnat, hw1]
          have hxs : ∀ i < Wn, P.x (r + 1) i = P.s r i := fun i hi => by
            have hm := P.mux_hull r hr i hi; rw [hw1] at hm; linarith [hm.2.2.1, hm.2.2.2]
          have hk_bin : ∀ j ≤ Wn, P.k r j = 0 ∨ P.k r j = 1 := fun j hj => by
            induction j with
            | zero => right; exact P.cin_one r hr
            | succ u ihu =>
                rcases P.adder_hull r hr u (by omega) with ⟨_, hk_bd, hfa, hc1, hc2, hc3, hc4, hc5, hc6⟩
                have hsu := hbin (r + 1) u; rw [hxs u (by omega)] at hsu
                rcases hbin r u with ha0 | ha1 <;> rcases hbin r (u + 1) with hb0 | hb1 <;>
                  rcases ihu (by omega) with hk0 | hk1 <;> rcases hsu with hs0 | hs1
                all_goals
                  first
                  | (left; linarith)
                  | (right; linarith)
          have hsum_eq : ∑ i ∈ Finset.range Wn, (P.x r i + P.x r (i + 1)) * (2 : ℝ) ^ i + 1 =
              ∑ i ∈ Finset.range Wn, P.s r i * (2 : ℝ) ^ i + (2 : ℝ) ^ Wn * P.k r Wn := by
            have hind : ∀ m ≤ Wn, ∑ i ∈ Finset.range m, (P.x r i + P.x r (i + 1)) * (2 : ℝ) ^ i + 1 =
                ∑ i ∈ Finset.range m, P.s r i * (2 : ℝ) ^ i + (2 : ℝ) ^ m * P.k r m := fun m hm => by
              induction m with
              | zero => simp [P.cin_one r hr]
              | succ u ihu =>
                  have hfa := (P.adder_hull r hr u (by omega)).2.2.1
                  rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
                  have hstep : (P.x r u + P.x r (u + 1) + P.k r u) * (2 : ℝ) ^ u =
                      (P.s r u + 2 * P.k r (u + 1)) * (2 : ℝ) ^ u := by rw [hfa]
                  linarith [ihu (by omega), hstep]
            exact hind Wn le_rfl
          have hval_r_R : (val r : ℝ) = ∑ i ∈ Finset.range Wn, P.x r i * (2 : ℝ) ^ i := by
            have hWle : bitWidth B r ≤ Wn := (bitWidth_step_bounds hB r).1
            have h1 : val r = ∑ i ∈ Finset.range Wn, bnat r i * 2 ^ i := by
              dsimp only [val]
              rw [show Wn = bitWidth B r + (Wn - bitWidth B r) by omega, Finset.sum_range_add]
              have hz : ∑ i ∈ Finset.range (Wn - bitWidth B r), bnat r (bitWidth B r + i) * 2 ^ (bitWidth B r + i) = 0 :=
                Finset.sum_eq_zero fun i _ => by simp [bnat, P.x_zero_hi r (bitWidth B r + i) (by omega)]
              rw [hz, add_zero]
            rw [h1]; push_cast; refine Finset.sum_congr rfl fun i _ => by rw [hb_cast]
          have hdiv_r_R : ((val r / 2 : ℕ) : ℝ) = ∑ i ∈ Finset.range Wn, P.x r (i + 1) * (2 : ℝ) ^ i := by
            rw [hdiv_r]; push_cast; refine Finset.sum_congr rfl fun i _ => by rw [hb_cast]
          have hvn_R : (val (r + 1) : ℝ) = ∑ i ∈ Finset.range Wn, P.s r i * (2 : ℝ) ^ i := by
            dsimp only [val]; push_cast
            refine Finset.sum_congr rfl fun i hi => by rw [hb_cast, hxs i (Finset.mem_range.mp hi)]
          have hsum_split : ∑ i ∈ Finset.range Wn, (P.x r i + P.x r (i + 1)) * (2 : ℝ) ^ i =
              (val r : ℝ) + ((val r / 2 : ℕ) : ℝ) := by
            rw [hval_r_R, hdiv_r_R, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun _ _ => by ring
          rw [hsum_split, ← hvn_R] at hsum_eq
          have h3 : (collatzShortcut (val r) : ℝ) = (val r : ℝ) + ((val r / 2 : ℕ) : ℝ) + 1 := by
            simp only [collatzShortcut, hodd_r, ↓reduceIte]
            exact_mod_cast (by omega : (3 * val r + 1) / 2 = val r + val r / 2 + 1)
          have hkin0 : P.k r Wn = 0 := by
            rcases hk_bin Wn le_rfl with hz | ho
            · exact hz
            · exfalso
              have hvr : val r ≤ maxStepVal B r := by
                rw [← ihr (by omega)]
                exact collatzOrbit_le_maxStepVal (by rw [← bitWidth_zero hB]; exact hval_lt 0) r
              have hsc_lt : (collatzShortcut (val r) : ℝ) < (2 : ℝ) ^ Wn := by
                have : collatzShortcut (val r) ≤ maxStepVal B (r + 1) := by
                  simp only [collatzShortcut, hodd_r, ↓reduceIte, maxStepVal]; omega
                exact_mod_cast lt_of_le_of_lt this (maxStepVal_lt_two_pow_bitWidth (by omega) (r + 1))
              have hvn_nn : (0 : ℝ) ≤ (val (r + 1) : ℝ) := by positivity
              rw [ho, mul_one] at hsum_eq
              linarith
          rw [hkin0, mul_zero, add_zero] at hsum_eq
          exact_mod_cast (by linarith : (collatzShortcut (val r) : ℝ) = (val (r + 1) : ℝ))
  refine ⟨val 0, Nat.odd_iff.mpr (by simpa [bnat, P.x0_odd] using hbit_eq 0 0),
    by rw [← bitWidth_zero hB]; exact hval_lt 0, fun t ht => ?_⟩
  have hodd_eq : ∀ n ≤ L, (oddCount (val 0) n : ℝ) = ∑ j ∈ Finset.range n, P.x j 0 := fun n hn => by
    induction n with
    | zero => simp [oddCount]
    | succ r ihr =>
        rw [oddCount, Finset.sum_range_succ, ← ihr (by omega), hrec r (by omega)]
        have hb0 : val r % 2 = bnat r 0 := by simpa using hbit_eq r 0
        rw [hb0]; push_cast; rw [hb_cast]
  have hge : ballotMinM (t + 1) ≤ oddCount (val 0) (t + 1) := by
    have hr : (ballotMinM (t + 1) : ℝ) ≤ (oddCount (val 0) (t + 1) : ℝ) := by
      rw [hodd_eq (t + 1) (by omega)]; exact P.ballot_ge t ht
    exact_mod_cast hr
  exact lt_of_lt_of_le (two_pow_lt_three_pow_ballotMinM (t + 1)) (Nat.pow_le_pow_right (by decide) hge)

/-- Certified empty integer hull at `(B, L) = (4, 7)`: zero binary points exist. -/
theorem no_binary_polytope_point_B4_L7 :
    ¬ ∃ P : CollatzMod3PolytopePoint 4 7, ∀ t i, P.x t i = 0 ∨ P.x t i = 1 := by
  rintro ⟨P, hbin⟩
  obtain ⟨x₀, hodd, hlt, hbal⟩ := binary_polytope_point_yields_orbit (by decide) P hbin
  obtain ⟨t, ht, hfail⟩ := no_odd_integer_survivor_B4_L7 x₀ hodd hlt
  exact not_lt_of_ge hfail (hbal t ht)

end

end CollatzAnalytic.BitAdderPolytopeSoundnessBase

/- APAF Bioinformatics | BitAdderPolytopeSoundnessBase.lean | Approved | 2026-12-22 -/
