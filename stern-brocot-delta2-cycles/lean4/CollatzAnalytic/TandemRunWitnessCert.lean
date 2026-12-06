/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.TandemRunAsymptoticBound

namespace CollatzAnalytic.MultiBlockTandemRunFiniteness

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.DiophantineCycleBounds
open CollatzAnalytic.ParameterizedDiophantineTower
open CollatzAnalytic.SubshiftFreeSubwordVise
open CollatzAnalytic.RenormalizedBroxCascade
open CollatzAnalytic.UniformSpreadCycleExclusion
open CollatzAnalytic.LorenzBraidKnotRigidity
open CollatzAnalytic.AffineSternBrocotCocycle
open CollatzAnalytic.CycleWordFoundations

/-! ## 3. Three-Block Non-Stern–Brocot Witness (`S = 5300`, `1800` Circuits) -/

private def b1_5300 : List Bool := [true, true, false, true, false]
private def b2_5300 : List Bool := [true, true, true, false, true, false, false]
private def b3_5300 : List Bool := [true, false, true, true, false, false]

def w5300 : List Bool :=
  repeatBlock b1_5300 400 ++ repeatBlock b2_5300 300 ++ repeatBlock b3_5300 200

private def repeatCircuits5300 : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | c, n + 1 => c ++ repeatCircuits5300 c n

private lemma repeatCircuits5300_length (c : List (ℕ × ℕ)) (n : ℕ) :
    (repeatCircuits5300 c n).length = n * c.length := by
  induction n with
  | zero => simp [repeatCircuits5300]
  | succ n ih => simp [repeatCircuits5300, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

private lemma circuitWord_level0_append (c₁ c₂ : List (ℕ × ℕ)) :
    circuitWord [false] [true] (c₁ ++ c₂) =
      circuitWord [false] [true] c₁ ++ circuitWord [false] [true] c₂ := by
  induction c₁ with
  | nil => simp [circuitWord]
  | cons p rest ih =>
    rcases p with ⟨b, a⟩
    simp only [List.cons_append, circuitWord, ih, List.append_assoc]

private lemma circuitWord_level0_repeat (c : List (ℕ × ℕ)) (n : ℕ) :
    circuitWord [false] [true] (repeatCircuits5300 c n) =
      repeatBlock (circuitWord [false] [true] c) n := by
  induction n with
  | zero => simp [repeatCircuits5300, circuitWord, repeatBlock]
  | succ n ih =>
    simp only [repeatCircuits5300, repeatBlock]
    rw [circuitWord_level0_append, ih]

private def circuits5300 : List (ℕ × ℕ) :=
  repeatCircuits5300 [(2, 1), (1, 1)] 400 ++
  repeatCircuits5300 [(3, 1), (1, 2)] 300 ++
  repeatCircuits5300 [(1, 1), (2, 2)] 200

private lemma w5300_eq_circuitWord : w5300 = circuitWord [false] [true] circuits5300 := by
  have hb1 : b1_5300 = circuitWord [false] [true] [(2, 1), (1, 1)] := by decide
  have hb2 : b2_5300 = circuitWord [false] [true] [(3, 1), (1, 2)] := by decide
  have hb3 : b3_5300 = circuitWord [false] [true] [(1, 1), (2, 2)] := by decide
  unfold w5300 circuits5300
  rw [circuitWord_level0_append, circuitWord_level0_append,
    circuitWord_level0_repeat, circuitWord_level0_repeat, circuitWord_level0_repeat,
    ← hb1, ← hb2, ← hb3]

private lemma w5300_specs :
    w5300.length = 5300 ∧ shortcutOnes w5300 = 3000 ∧ circuits5300.length = 1800 ∧
      3 ^ 3000 < 2 ^ 5300 := by
  have hlen : w5300.length = 5300 := by
    unfold w5300
    rw [List.length_append, List.length_append, repeatBlock_length, repeatBlock_length,
      repeatBlock_length]
    decide
  have hones : shortcutOnes w5300 = 3000 := by
    have hrep_ones : ∀ B n, shortcutOnes (repeatBlock B n) = n * shortcutOnes B := by
      intro B n
      induction n with
      | zero => simp [repeatBlock, shortcutOnes]
      | succ n ih => simp [repeatBlock, shortcutOnes_append, ih, Nat.succ_mul, Nat.add_comm]
    unfold w5300
    rw [shortcutOnes_append, shortcutOnes_append, hrep_ones, hrep_ones, hrep_ones]
    decide
  have hclen : circuits5300.length = 1800 := by
    unfold circuits5300
    rw [List.length_append, List.length_append, repeatCircuits5300_length,
      repeatCircuits5300_length, repeatCircuits5300_length]
    decide
  have hpow30 : 3 ^ 30 < 2 ^ 53 := by decide
  have hpow3000 : 3 ^ 3000 < 2 ^ 5300 := by
    have h := Nat.pow_lt_pow_left hpow30 (by decide : 100 ≠ 0)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h
    exact h
  exact ⟨hlen, hones, hclen, hpow3000⟩

private lemma repeatBlock_sub_strict_dec (B : List Bool) (hB_sub : 3 ^ shortcutOnes B < 2 ^ B.length)
    (n : ℕ) (hn : 1 ≤ n) (x : ℕ → ℕ)
    (hstep : ∀ k < (repeatBlock B n).length,
      IsCollatzStep (wordAt (repeatBlock B n) k) (x k) (x (k + 1)))
    (hpos_Δ : (shortcutWordDrift B : ℤ) <
      ((2 : ℤ) ^ B.length - (3 : ℤ) ^ shortcutOnes B) * (x 0 : ℤ)) :
    x (n * B.length) < x 0 := by
  have hshift := repeatBlock_lagarias_shift_eq B n x hstep
  set DB : ℤ := (2 : ℤ) ^ B.length - (3 : ℤ) ^ shortcutOnes B
  have hDB_pos : 0 < DB := by
    have h32 : (3 : ℤ) ^ shortcutOnes B < (2 : ℤ) ^ B.length := by exact_mod_cast hB_sub
    linarith
  have h3_lt_2 : (3 : ℤ) ^ (n * shortcutOnes B) < (2 : ℤ) ^ (n * B.length) := by
    rw [mul_comm n (shortcutOnes B), mul_comm n B.length, pow_mul, pow_mul]
    exact_mod_cast Nat.pow_lt_pow_left hB_sub (by omega : n ≠ 0)
  have hΔ_pos : 0 < DB * (x 0 : ℤ) - (shortcutWordDrift B : ℤ) := by linarith
  have hmul : (3 : ℤ) ^ (n * shortcutOnes B) * (DB * (x 0 : ℤ) - (shortcutWordDrift B : ℤ)) <
      (2 : ℤ) ^ (n * B.length) * (DB * (x 0 : ℤ) - (shortcutWordDrift B : ℤ)) :=
    mul_lt_mul_of_pos_right h3_lt_2 hΔ_pos
  have h2n_pos : (0 : ℤ) < (2 : ℤ) ^ (n * B.length) := by positivity
  have hΔn_lt : DB * (x (n * B.length) : ℤ) - (shortcutWordDrift B : ℤ) <
      DB * (x 0 : ℤ) - (shortcutWordDrift B : ℤ) := by
    nlinarith
  have hx_lt : (x (n * B.length) : ℤ) < (x 0 : ℤ) :=
    lt_of_mul_lt_mul_left (by linarith) hDB_pos.le
  exact_mod_cast hx_lt

private lemma nat_le_4_cases_local {n : ℕ} (h1 : 1 ≤ n) (h5 : n < 5) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by
  omega

private lemma w5300_no_cycle (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k)
    (hx_per : ∀ k, x (k + 5300) = x k)
    (hstep : ∀ k, IsCollatzStep (wordAt w5300 (k % 5300)) (x k) (x (k + 1))) : False := by
  have hlen1 : (repeatBlock b1_5300 400).length = 2000 := by
    rw [repeatBlock_length]; decide
  have hlen2 : (repeatBlock b2_5300 300).length = 2100 := by
    rw [repeatBlock_length]; decide
  have hlen3 : (repeatBlock b3_5300 200).length = 1200 := by
    rw [repeatBlock_length]; decide
  have hs1 : ∀ k < (repeatBlock b1_5300 400).length,
      IsCollatzStep (wordAt (repeatBlock b1_5300 400) k) (x k) (x (k + 1)) := by
    intro k hk
    have hk5300 : k < 5300 := by omega
    have hs := hstep k
    rw [Nat.mod_eq_of_lt hk5300] at hs
    have hwat : wordAt w5300 k = wordAt (repeatBlock b1_5300 400) k := by
      unfold w5300; rw [List.append_assoc, wordAt_append_lt hk]
    rwa [hwat] at hs
  have hs2 : ∀ k < (repeatBlock b2_5300 300).length,
      IsCollatzStep (wordAt (repeatBlock b2_5300 300) k) (x (2000 + k)) (x (2000 + k + 1)) := by
    intro k hk
    have hk5300 : 2000 + k < 5300 := by omega
    have hs := hstep (2000 + k)
    rw [Nat.mod_eq_of_lt hk5300] at hs
    have hwat : wordAt w5300 (2000 + k) = wordAt (repeatBlock b2_5300 300) k := by
      unfold w5300
      rw [wordAt_append_lt (by rw [List.length_append, hlen1, hlen2]; omega)]
      rw [wordAt_append_ge (by omega : (repeatBlock b1_5300 400).length ≤ 2000 + k),
        hlen1, Nat.add_sub_cancel_left]
    rwa [hwat] at hs
  have hs3 : ∀ k < (repeatBlock b3_5300 200).length,
      IsCollatzStep (wordAt (repeatBlock b3_5300 200) k) (x (4100 + k)) (x (4100 + k + 1)) := by
    intro k hk
    have hk5300 : 4100 + k < 5300 := by omega
    have hs := hstep (4100 + k)
    rw [Nat.mod_eq_of_lt hk5300] at hs
    have hwat : wordAt w5300 (4100 + k) = wordAt (repeatBlock b3_5300 200) k := by
      unfold w5300
      have hlen12 : (repeatBlock b1_5300 400 ++ repeatBlock b2_5300 300).length = 4100 := by
        rw [List.length_append, hlen1, hlen2]
      rw [wordAt_append_ge (by omega : (repeatBlock b1_5300 400 ++ repeatBlock b2_5300 300).length ≤ 4100 + k),
        hlen12, Nat.add_sub_cancel_left]
    rwa [hwat] at hs
  have hshift1 := repeatBlock_lagarias_shift_eq b1_5300 400 x hs1
  have hdiv1 : (2 : ℤ) ^ 2000 ∣ (5 * (x 0 : ℤ) - 23) := by
    have hspec1 : b1_5300.length = 5 ∧ shortcutOnes b1_5300 = 3 ∧ shortcutWordDrift b1_5300 = 23 := by
      decide
    have hmul : (2 : ℤ) ^ 2000 ∣ (3 : ℤ) ^ 1200 * (5 * (x 0 : ℤ) - 23) := by
      have h' : (2 : ℤ) ^ (400 * 5) * (5 * (x (400 * 5) : ℤ) - 23) =
          (3 : ℤ) ^ (400 * 3) * (5 * (x 0 : ℤ) - 23) := by
        simpa [hspec1.1, hspec1.2.1, hspec1.2.2] using hshift1
      rw [show (400 * 5 : ℕ) = 2000 by decide, show (400 * 3 : ℕ) = 1200 by decide] at h'
      rw [← h']
      exact dvd_mul_right _ _
    exact (isCoprime_two_pow_three_pow_local 2000 1200).dvd_of_dvd_mul_left hmul
  have hx0_ge5 : 5 ≤ x 0 := by
    by_contra hlt5
    have h32 : (2 : ℤ) ^ 5 ∣ (5 * (x 0 : ℤ) - 23) :=
      dvd_trans (pow_dvd_pow 2 (by decide : 5 ≤ 2000)) hdiv1
    have hx_pos0 : 1 ≤ x 0 := hx_pos 0
    rcases nat_le_4_cases_local hx_pos0 (Nat.lt_of_not_ge hlt5) with h | h | h | h <;>
      rw [h] at h32 <;> norm_num at h32
  have hx2000_lt : x 2000 < x 0 := by
    have hdec := repeatBlock_sub_strict_dec b1_5300 (by decide) 400 (by decide) x hs1 (by
      have hspec1 : b1_5300.length = 5 ∧ shortcutOnes b1_5300 = 3 ∧ shortcutWordDrift b1_5300 = 23 := by
        decide
      rw [hspec1.1, hspec1.2.1, hspec1.2.2]
      rw [show ((2 : ℤ) ^ 5 - (3 : ℤ) ^ 3) = 5 by decide]
      have hx0_z : (5 : ℤ) ≤ (x 0 : ℤ) := by exact_mod_cast hx0_ge5
      exact lt_of_lt_of_le (by decide : (23 : ℤ) < 5 * 5)
        (mul_le_mul_of_nonneg_left hx0_z (by decide)))
    simpa [show b1_5300.length = 5 by decide] using hdec
  have hshift2 := repeatBlock_lagarias_shift_eq b2_5300 300 (fun k => x (2000 + k)) (fun k hk => by
    rw [show 2000 + (k + 1) = 2000 + k + 1 by ring]; exact hs2 k hk)
  have hdiv2 : (2 : ℤ) ^ 2100 ∣ (47 * (x 2000 : ℤ) - 73) := by
    have hspec2 : b2_5300.length = 7 ∧ shortcutOnes b2_5300 = 4 ∧ shortcutWordDrift b2_5300 = 73 := by
      decide
    have hmul : (2 : ℤ) ^ 2100 ∣ (3 : ℤ) ^ 1200 * (47 * (x 2000 : ℤ) - 73) := by
      have h' : (2 : ℤ) ^ (300 * 7) * (47 * (x (2000 + 300 * 7) : ℤ) - 73) =
          (3 : ℤ) ^ (300 * 4) * (47 * (x 2000 : ℤ) - 73) := by
        simpa [hspec2.1, hspec2.2.1, hspec2.2.2] using hshift2
      rw [show (300 * 7 : ℕ) = 2100 by decide, show (300 * 4 : ℕ) = 1200 by decide] at h'
      rw [← h']
      exact dvd_mul_right _ _
    exact (isCoprime_two_pow_three_pow_local 2100 1200).dvd_of_dvd_mul_left hmul
  have hx2000_ge2 : 2 ≤ x 2000 := by
    by_contra hlt2
    have h2 : (2 : ℤ) ^ 7 ∣ (47 * (x 2000 : ℤ) - 73) :=
      dvd_trans (pow_dvd_pow 2 (by decide : 7 ≤ 2100)) hdiv2
    have hx_pos2 : 1 ≤ x 2000 := hx_pos 2000
    have heq1 : x 2000 = 1 :=
      Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt2)) hx_pos2
    rw [heq1] at h2
    norm_num at h2
  have hx4100_lt : x 4100 < x 2000 := by
    have hdec := repeatBlock_sub_strict_dec b2_5300 (by decide) 300 (by decide)
      (fun k => x (2000 + k))
      (fun k hk => by rw [show 2000 + (k + 1) = 2000 + k + 1 by ring]; exact hs2 k hk)
      (by
        have hspec2 : b2_5300.length = 7 ∧ shortcutOnes b2_5300 = 4 ∧ shortcutWordDrift b2_5300 = 73 := by
          decide
        rw [hspec2.1, hspec2.2.1, hspec2.2.2]
        rw [show ((2 : ℤ) ^ 7 - (3 : ℤ) ^ 4) = 47 by decide]
        have hx2_z : (2 : ℤ) ≤ (x 2000 : ℤ) := by exact_mod_cast hx2000_ge2
        exact lt_of_lt_of_le (by decide : (73 : ℤ) < 47 * 2)
          (mul_le_mul_of_nonneg_left hx2_z (by decide)))
    simpa [show b2_5300.length = 7 by decide] using hdec
  have hx5300_lt : x 5300 < x 4100 := by
    have hdec := repeatBlock_sub_strict_dec b3_5300 (by decide) 200 (by decide)
      (fun k => x (4100 + k))
      (fun k hk => by rw [show 4100 + (k + 1) = 4100 + k + 1 by ring]; exact hs3 k hk)
      (by
        have hspec3 : b3_5300.length = 6 ∧ shortcutOnes b3_5300 = 3 ∧ shortcutWordDrift b3_5300 = 29 := by
          decide
        rw [hspec3.1, hspec3.2.1, hspec3.2.2]
        rw [show ((2 : ℤ) ^ 6 - (3 : ℤ) ^ 3) = 37 by decide]
        have hx4_z : (1 : ℤ) ≤ (x 4100 : ℤ) := by exact_mod_cast hx_pos 4100
        exact lt_of_lt_of_le (by decide : (29 : ℤ) < 37 * 1)
          (mul_le_mul_of_nonneg_left hx4_z (by decide)))
    simpa [show b3_5300.length = 6 by decide] using hdec
  have hper0 : x 5300 = x 0 := by simpa using hx_per 0
  exact absurd hper0 (ne_of_lt (lt_trans hx5300_lt (lt_trans hx4100_lt hx2000_lt)))

/-- **Three-Block Non-Stern–Brocot Tandem Exclusion Witness (`S = 5300`, `1800` Circuits):**
Certifies on `w5300 = B_1^{400} ++ B_2^{300} ++ B_3^{200}` (`B_1 = [1,1,0,1,0]`,
`B_2 = [1,1,1,0,1,0,0]`, `B_3 = [1,0,1,1,0,0]`):
1. `w5300.length = 5300`, `shortcutOnes w5300 = 3000`, `3^3000 < 2^5300`, `1800` Level-0 circuits,
   and `3` distinct block slopes `(3 : ℚ) / 5`, `(4 : ℚ) / 7`, `(1 : ℚ) / 2`.
2. Three-block tandem-run upper bound from `u₀ = log₂(5 * 10^55 * 5300^15)` satisfies
   `bound < 2023 < 5300`, and no `5300`-periodic positive `IsCollatzStep` trajectory realises `w5300`.
3. Meanwhile the Level-0 `brox2000` RHS `2 * 1800 * (log 3 / log 2)^1799 * log(5 * 10^55 * 5300^15 + 1)`
   strictly exceeds `10^360`. -/
private lemma three_block_tandem_bound_lt_2023 :
    let γ : ℝ := Real.log 3 / Real.log 2
    let u₀ : ℝ := Real.log ((5 * 10 ^ 55 * 5300 ^ 15 : ℕ) : ℝ) / Real.log 2
    let u₁ : ℝ := γ * (u₀ + 2 * 5)
    let u₂ : ℝ := γ * (u₁ + 2 * 7)
    (u₀ + 2 * 5) + (u₁ + 2 * 7) + (u₂ + 2 * 6) < 2023 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h10_11 : 10 ^ 11 < 2 ^ 37 := by decide
  have h10_55 : 10 ^ 55 < 2 ^ 185 := by
    have h := Nat.pow_lt_pow_left h10_11 (by decide : 5 ≠ 0)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h
    exact h
  have h5300_5 : 5300 ^ 5 < 2 ^ 62 := by decide
  have h5300_15 : 5300 ^ 15 < 2 ^ 186 := by
    have h := Nat.pow_lt_pow_left h5300_5 (by decide : 3 ≠ 0)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h
    exact h
  have h5_10 : 5 * 10 ^ 55 < 2 ^ 188 := by
    calc 5 * 10 ^ 55 < 5 * 2 ^ 185 := Nat.mul_lt_mul_of_pos_left h10_55 (by decide)
      _ < 2 ^ 3 * 2 ^ 185 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = 2 ^ 188 := by rw [← Nat.pow_add]
  have hcap_lt : 5 * 10 ^ 55 * 5300 ^ 15 < (2 ^ 34) ^ 11 := by
    have h1 : 5 * 10 ^ 55 * 5300 ^ 15 < 2 ^ 188 * 2 ^ 186 := Nat.mul_lt_mul'' h5_10 h5300_15
    have h2 : 2 ^ 188 * 2 ^ 186 = (2 ^ 34) ^ 11 := by
      rw [← Nat.pow_add, ← Nat.pow_mul]
    exact lt_of_lt_of_eq h1 h2
  have hu0_lt : Real.log ((5 * 10 ^ 55 * 5300 ^ 15 : ℕ) : ℝ) / Real.log 2 < 374 := by
    have hR : ((5 * 10 ^ 55 * 5300 ^ 15 : ℕ) : ℝ) < ((2 : ℝ) ^ 34) ^ 11 := by
      have h := (Nat.cast_lt (α := ℝ)).mpr hcap_lt
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
    have hl := Real.log_lt_log (Nat.cast_pos.mpr (by positivity)) hR
    rw [Real.log_pow, Real.log_pow] at hl
    rw [div_lt_iff₀ hlog2_pos]
    have h374 : ((11 : ℕ) : ℝ) * (((34 : ℕ) : ℝ) * Real.log 2) = 374 * Real.log 2 := by
      norm_num; ring
    exact lt_of_lt_of_eq hl h374
  have hγ_lt : Real.log 3 / Real.log 2 < (27 : ℝ) / 17 := by
    have hR : (3 : ℝ) ^ 17 < (2 : ℝ) ^ 27 := by norm_num
    have hl := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at hl
    norm_num at hl
    rw [div_lt_iff₀ hlog2_pos]
    linarith only [hl]
  have hu0_nn : 0 ≤ Real.log ((5 * 10 ^ 55 * 5300 ^ 15 : ℕ) : ℝ) / Real.log 2 := by
    refine div_nonneg (Real.log_nonneg ?_) hlog2_pos.le
    exact Nat.one_le_cast.mpr (Nat.succ_le_of_lt (by positivity))
  set γ : ℝ := Real.log 3 / Real.log 2
  set u₀ : ℝ := Real.log ((5 * 10 ^ 55 * 5300 ^ 15 : ℕ) : ℝ) / Real.log 2
  have hγ_pos : 0 < γ := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hu1_lt : γ * (u₀ + 2 * 5) < (27 / 17 : ℝ) * (374 + 10) :=
    mul_lt_mul hγ_lt (by linarith only [hu0_lt]) (by linarith only [hu0_nn]) (by norm_num)
  have hu2_lt : γ * (γ * (u₀ + 2 * 5) + 2 * 7) <
      (27 / 17 : ℝ) * ((27 / 17 : ℝ) * (374 + 10) + 14) :=
    mul_lt_mul hγ_lt (by linarith only [hu1_lt]) (by positivity) (by norm_num)
  have hterm1 : u₀ + 2 * 5 < 384 := by linarith only [hu0_lt]
  have hterm2 : γ * (u₀ + 2 * 5) + 2 * 7 < (27 / 17 : ℝ) * 384 + 14 := by linarith only [hu1_lt]
  have hterm3 : γ * (γ * (u₀ + 2 * 5) + 2 * 7) + 2 * 6 <
      (27 / 17 : ℝ) * ((27 / 17 : ℝ) * 384 + 14) + 12 := by linarith only [hu2_lt]
  have hnum : (384 : ℝ) + ((27 / 17 : ℝ) * 384 + 14) +
      ((27 / 17 : ℝ) * ((27 / 17 : ℝ) * 384 + 14) + 12) < 2023 := by norm_num
  calc (u₀ + 2 * 5) + (γ * (u₀ + 2 * 5) + 2 * 7) +
        (γ * (γ * (u₀ + 2 * 5) + 2 * 7) + 2 * 6)
      < 384 + ((27 / 17 : ℝ) * 384 + 14) +
          ((27 / 17 : ℝ) * ((27 / 17 : ℝ) * 384 + 14) + 12) :=
        add_lt_add (add_lt_add hterm1 hterm2) hterm3
    _ < 2023 := hnum

private lemma three_block_brox_rhs_gt_10_360 :
    let γ : ℝ := Real.log 3 / Real.log 2
    (((10 : ℝ) ^ 6) ^ 6) ^ 10 <
      2 * (1800 : ℝ) * ((((γ ^ 11) ^ 11) ^ 14) * ((γ ^ 10) ^ 10 * γ ^ 5)) *
        Real.log ((5 * 10 ^ 55 * 5300 ^ 15 + 1 : ℕ) : ℝ) := by
  intro γ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ_gt : (19 : ℝ) / 12 < γ := by
    have hR : (2 : ℝ) ^ 19 < (3 : ℝ) ^ 12 := by norm_num
    have hl := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at hl
    norm_num at hl
    dsimp only [γ]
    rw [lt_div_iff₀ hlog2_pos]
    linarith only [hl]
  have hlog_cap : (240 : ℝ) < Real.log ((5 * 10 ^ 55 * 5300 ^ 15 + 1 : ℕ) : ℝ) := by
    have h16 : 2 ^ 16 < 10 ^ 5 := by decide
    have h176 : 2 ^ 176 < 10 ^ 55 := by
      have h := Nat.pow_lt_pow_left h16 (by decide : 11 ≠ 0)
      rw [← Nat.pow_mul, ← Nat.pow_mul] at h; exact h
    have h178 : 2 ^ 178 < 5 * 10 ^ 55 := by
      rw [show (178 : ℕ) = 2 + 176 by decide, pow_add]
      have h1 : 4 * 2 ^ 176 < 4 * 10 ^ 55 := Nat.mul_lt_mul_of_pos_left h176 (by decide)
      omega
    have h37 : 2 ^ 37 < 5300 ^ 3 := by decide
    have h185 : 2 ^ 185 < 5300 ^ 15 := by
      have h := Nat.pow_lt_pow_left h37 (by decide : 5 ≠ 0)
      rw [← Nat.pow_mul, ← Nat.pow_mul] at h; exact h
    have h2_360 : (2 ^ 36) ^ 10 < 5 * 10 ^ 55 * 5300 ^ 15 + 1 := by
      have h363 := Nat.mul_lt_mul'' h178 h185
      rw [← Nat.pow_add] at h363
      have h360 : (2 ^ 36) ^ 10 ≤ 2 ^ 363 := by
        rw [← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by decide)
      omega
    have hR : ((2 : ℝ) ^ 36) ^ 10 < ((5 * 10 ^ 55 * 5300 ^ 15 + 1 : ℕ) : ℝ) := by
      have h := (Nat.cast_lt (α := ℝ)).mpr h2_360
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
    have hl := Real.log_lt_log (pow_pos (pow_pos (by norm_num) 36) 10) hR
    rw [Real.log_pow, Real.log_pow] at hl
    have hlog2_gt := Real.log_two_gt_d9
    have h240 : (240 : ℝ) < ((10 : ℕ) : ℝ) * (((36 : ℕ) : ℝ) * Real.log 2) := by
      have h1 : (240 : ℝ) < 360 * (0.6931471803 : ℝ) := by norm_num
      have h2 : 360 * (0.6931471803 : ℝ) < 360 * Real.log 2 :=
        mul_lt_mul_of_pos_left hlog2_gt (by norm_num)
      have h3 : 360 * Real.log 2 = ((10 : ℕ) : ℝ) * (((36 : ℕ) : ℝ) * Real.log 2) := by
        norm_num; ring
      exact lt_of_lt_of_eq (lt_trans h1 h2) h3
    exact lt_trans h240 hl
  have hγ_pos : 0 < γ := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hcap_pos : 0 < Real.log ((5 * 10 ^ 55 * 5300 ^ 15 + 1 : ℕ) : ℝ) :=
    lt_trans (by norm_num) hlog_cap
  have h10_pos : (0 : ℝ) < (((10 : ℝ) ^ 6) ^ 6) ^ 10 := by positivity
  have hγ_split_pos : 0 < (((γ ^ 11) ^ 11) ^ 14) * ((γ ^ 10) ^ 10 * γ ^ 5) := by positivity
  have hRHS_pos : 0 < 2 * (1800 : ℝ) * ((((γ ^ 11) ^ 11) ^ 14) * ((γ ^ 10) ^ 10 * γ ^ 5)) *
      Real.log ((5 * 10 ^ 55 * 5300 ^ 15 + 1 : ℕ) : ℝ) := by positivity
  refine (Real.log_lt_log_iff h10_pos hRHS_pos).mp ?_
  have hlog_lhs : Real.log ((((10 : ℝ) ^ 6) ^ 6) ^ 10) = (360 : ℝ) * Real.log 10 := by
    rw [Real.log_pow, Real.log_pow, Real.log_pow]; norm_num; ring
  have hlog_rhs : Real.log (2 * (1800 : ℝ) * ((((γ ^ 11) ^ 11) ^ 14) * ((γ ^ 10) ^ 10 * γ ^ 5)) *
        Real.log ((5 * 10 ^ 55 * 5300 ^ 15 + 1 : ℕ) : ℝ)) =
      Real.log (3600 : ℝ) + (1799 : ℝ) * Real.log γ +
        Real.log (Real.log ((5 * 10 ^ 55 * 5300 ^ 15 + 1 : ℕ) : ℝ)) := by
    rw [Real.log_mul (by positivity) hcap_pos.ne',
      Real.log_mul (by norm_num) hγ_split_pos.ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow,
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num; ring
  rw [hlog_lhs, hlog_rhs]
  have hlog10_lt : (360 : ℝ) * Real.log 10 < 832 := by
    have h10_3 : (10 : ℝ) ^ 3 < (2 : ℝ) ^ 10 := by norm_num
    have hl := Real.log_lt_log (by positivity) h10_3
    rw [Real.log_pow, Real.log_pow] at hl
    have hlog2_lt := Real.log_two_lt_d9
    norm_num at hl
    have h1 : (360 : ℝ) * Real.log 10 < 1200 * Real.log 2 := by linarith only [hl]
    have h2 : (1200 : ℝ) * Real.log 2 < 1200 * (0.6931471808 : ℝ) :=
      mul_lt_mul_of_pos_left hlog2_lt (by norm_num)
    have h3 : (1200 : ℝ) * (0.6931471808 : ℝ) < 832 := by norm_num
    linarith only [h1, h2, h3]
  have hlog_γ_lb : (21 : ℝ) / 46 < Real.log γ := by
    have hexp : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have hpow : (2.7182818286 : ℝ) ^ 21 < ((19 : ℝ) / 12) ^ 46 := by norm_num
    have hexp21 : Real.exp 21 < ((19 : ℝ) / 12) ^ 46 := by
      have heq : Real.exp 21 = (Real.exp 1) ^ 21 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [heq]
      exact lt_trans (pow_lt_pow_left₀ hexp (Real.exp_pos 1).le (by decide : 21 ≠ 0)) hpow
    have hl := Real.log_lt_log (Real.exp_pos 21) hexp21
    rw [Real.log_exp, Real.log_pow] at hl
    have hlog_lt : (21 : ℝ) / 46 < Real.log ((19 : ℝ) / 12) := by
      norm_num at hl; linarith only [hl]
    exact lt_trans hlog_lt (Real.log_lt_log (by norm_num) hγ_gt)
  have hlog_3600_lb : (8 : ℝ) < Real.log (3600 : ℝ) := by
    have hexp : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have hpow : (2.7182818286 : ℝ) ^ 8 < (3600 : ℝ) := by norm_num
    have hexp8 : Real.exp 8 < (3600 : ℝ) := by
      have heq : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      rw [heq]
      exact lt_trans (pow_lt_pow_left₀ hexp (Real.exp_pos 1).le (by decide : 8 ≠ 0)) hpow
    have hl := Real.log_lt_log (Real.exp_pos 8) hexp8
    rwa [Real.log_exp] at hl
  have hlog_240_lb : (5 : ℝ) < Real.log (Real.log ((5 * 10 ^ 55 * 5300 ^ 15 + 1 : ℕ) : ℝ)) := by
    have hexp : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have h5 : (2.7182818286 : ℝ) ^ 5 < (240 : ℝ) := by norm_num
    have hexp5 : Real.exp 5 < (240 : ℝ) := by
      have heq : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [heq]
      exact lt_trans (pow_lt_pow_left₀ hexp (Real.exp_pos 1).le (by decide : 5 ≠ 0)) h5
    have hl := Real.log_lt_log (Real.exp_pos 5) hexp5
    rw [Real.log_exp] at hl
    exact lt_trans hl (Real.log_lt_log (by norm_num) hlog_cap)
  have hmul_γ : (1799 : ℝ) * ((21 : ℝ) / 46) < (1799 : ℝ) * Real.log γ :=
    mul_lt_mul_of_pos_left hlog_γ_lb (by norm_num)
  have hmul_num : (821 : ℝ) < (1799 : ℝ) * Real.log γ :=
    lt_trans (by norm_num) hmul_γ
  linarith only [hlog10_lt, hlog_3600_lb, hlog_240_lb, hmul_num]

private lemma three_block_witness_body (w : List Bool) (hw : w = w5300) :
    let γ : ℝ := Real.log 3 / Real.log 2
    let u₀ : ℝ := Real.log ((5 * 10 ^ 55 * 5300 ^ 15 : ℕ) : ℝ) / Real.log 2
    let u₁ : ℝ := γ * (u₀ + 2 * 5)
    let u₂ : ℝ := γ * (u₁ + 2 * 7)
    let tandemBound : ℝ := (u₀ + 2 * 5) + (u₁ + 2 * 7) + (u₂ + 2 * 6)
    w.length = 5300 ∧
    shortcutOnes w = 3000 ∧
    3 ^ 3000 < 2 ^ 5300 ∧
    (∃ circuits : List (ℕ × ℕ), circuits.length = 1800 ∧
      (∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2) ∧ w = circuitWord [false] [true] circuits) ∧
    ((3 : ℚ) / 5 ≠ 4 / 7 ∧ (4 : ℚ) / 7 ≠ 3 / 6 ∧ (3 : ℚ) / 5 ≠ 3 / 6) ∧
    tandemBound < 2023 ∧ (2023 : ℝ) < 5300 ∧
    (∀ x : ℕ → ℕ, (∀ k, 1 ≤ x k) → (∀ k, x (k + 5300) = x k) →
      (∀ k, IsCollatzStep (wordAt w (k % 5300)) (x k) (x (k + 1))) → False) ∧
    (10 : ℝ) ^ 360 <
      2 * (1800 : ℝ) * γ ^ 1799 * Real.log ((5 * 10 ^ 55 * 5300 ^ 15 + 1 : ℕ) : ℝ) := by
  subst hw
  have hsp := w5300_specs
  refine ⟨hsp.1, hsp.2.1, hsp.2.2.2, ?_, by norm_num, three_block_tandem_bound_lt_2023,
    by norm_num, w5300_no_cycle, ?_⟩
  · refine ⟨circuits5300, hsp.2.2.1, ?_, w5300_eq_circuitWord⟩
    intro c hc
    unfold circuits5300 at hc
    have hmem_rep : ∀ (l : List (ℕ × ℕ)) (n : ℕ), (∀ x ∈ l, 1 ≤ x.1 ∧ 1 ≤ x.2) →
        ∀ x ∈ repeatCircuits5300 l n, 1 ≤ x.1 ∧ 1 ≤ x.2 := by
      intro l n hl x hx
      induction n with
      | zero => simp [repeatCircuits5300] at hx
      | succ n ih =>
        simp only [repeatCircuits5300, List.mem_append] at hx
        rcases hx with hx1 | hx2
        · exact hl x hx1
        · exact ih hx2
    rcases List.mem_append.mp hc with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact hmem_rep _ 400 (by simp) c h1
      · exact hmem_rep _ 300 (by simp) c h2
    · exact hmem_rep _ 200 (by simp) c h3
  · have h10_split : (10 : ℝ) ^ 360 = (((10 : ℝ) ^ 6) ^ 6) ^ 10 := by
      calc (10 : ℝ) ^ 360 = (10 : ℝ) ^ (6 * 6 * 10) :=
            congrArg (fun n : ℕ => (10 : ℝ) ^ n) (by decide)
        _ = (((10 : ℝ) ^ 6) ^ 6) ^ 10 := by rw [pow_mul, pow_mul]
    have hγ_split : (Real.log 3 / Real.log 2) ^ 1799 =
        ((((Real.log 3 / Real.log 2) ^ 11) ^ 11) ^ 14) *
          (((Real.log 3 / Real.log 2) ^ 10) ^ 10 * (Real.log 3 / Real.log 2) ^ 5) := by
      calc (Real.log 3 / Real.log 2) ^ 1799 =
            (Real.log 3 / Real.log 2) ^ (11 * 11 * 14 + (10 * 10 + 5)) :=
            congrArg (fun n : ℕ => (Real.log 3 / Real.log 2) ^ n) (by decide)
        _ = ((((Real.log 3 / Real.log 2) ^ 11) ^ 11) ^ 14) *
              (((Real.log 3 / Real.log 2) ^ 10) ^ 10 * (Real.log 3 / Real.log 2) ^ 5) := by
            rw [pow_add, pow_add, pow_mul, pow_mul, pow_mul]
    rw [h10_split, hγ_split]
    exact three_block_brox_rhs_gt_10_360

theorem three_block_non_stern_brocot_tandem_exclusion_witness :
    let w := repeatBlock [true, true, false, true, false] 400 ++
      repeatBlock [true, true, true, false, true, false, false] 300 ++
      repeatBlock [true, false, true, true, false, false] 200
    let γ : ℝ := Real.log 3 / Real.log 2
    let u₀ : ℝ := Real.log ((5 * 10 ^ 55 * 5300 ^ 15 : ℕ) : ℝ) / Real.log 2
    let u₁ : ℝ := γ * (u₀ + 2 * 5)
    let u₂ : ℝ := γ * (u₁ + 2 * 7)
    let tandemBound : ℝ := (u₀ + 2 * 5) + (u₁ + 2 * 7) + (u₂ + 2 * 6)
    w.length = 5300 ∧
    shortcutOnes w = 3000 ∧
    3 ^ 3000 < 2 ^ 5300 ∧
    (∃ circuits : List (ℕ × ℕ), circuits.length = 1800 ∧
      (∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2) ∧ w = circuitWord [false] [true] circuits) ∧
    ((3 : ℚ) / 5 ≠ 4 / 7 ∧ (4 : ℚ) / 7 ≠ 3 / 6 ∧ (3 : ℚ) / 5 ≠ 3 / 6) ∧
    tandemBound < 2023 ∧ (2023 : ℝ) < 5300 ∧
    (∀ x : ℕ → ℕ, (∀ k, 1 ≤ x k) → (∀ k, x (k + 5300) = x k) →
      (∀ k, IsCollatzStep (wordAt w (k % 5300)) (x k) (x (k + 1))) → False) ∧
    (10 : ℝ) ^ 360 <
      2 * (1800 : ℝ) * γ ^ 1799 * Real.log ((5 * 10 ^ 55 * 5300 ^ 15 + 1 : ℕ) : ℝ) := by
  refine three_block_witness_body _ ?_
  have hb1 : [true, true, false, true, false] = b1_5300 := rfl
  have hb2 : [true, true, true, false, true, false, false] = b2_5300 := rfl
  have hb3 : [true, false, true, true, false, false] = b3_5300 := rfl
  rw [hb1, hb2, hb3]
  rfl


end CollatzAnalytic.MultiBlockTandemRunFiniteness
