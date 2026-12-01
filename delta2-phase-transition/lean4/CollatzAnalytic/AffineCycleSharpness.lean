/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AffineSternBrocotCocycle
import CollatzAnalytic.SynchronousBlockSubshiftClosure
import CollatzAnalytic.NoChristoffelCycles
import CollatzAnalytic.DiophantineCycleBounds

/-!
# Sharpness Theorems on Real Periodic Affine Orbits (`3x + 5`, `5x + 1`, `3x - 1`)

Establishes by exact machine-checked trajectories (`zero sorry`, `zero native_decide`) that every
structural hypothesis in our Collatz cycle-exclusion theorems is sharp:

1. **`3x + 5` Synchronous `{11010, 10110}^N` Dichotomy (`three_x_plus_five_synchronous_sharpness`):**
   On `{B₀ = 11010, B₁ = 10110}^N` (two cyclic rotations of `mechList 5 3`), **both** constant
   selectors (`0^N` at `23` and `1^N` at `29`) generate genuine positive `5N`-periodic
   `IsGenAffineStep 2 3 5` orbits (`{23, 37, 58, 29, 46}`), while **every one** of the
   `2^N - 2` non-constant selectors `s` fails `(2^(5N) - 3^(3N)) ∣ 5 * C(W(s))` and admits no
   `5N`-periodic `IsGenAffineStep 2 3 5` trajectory.
2. **`5x + 1` Small-Slope Non-Trivial Cycles (`five_x_plus_one_real_cycles`):**
   Switching `(2, 3)` to `(2, 5)` (`c = 1`) admits both a `1`-circuit cycle at `13` (`1110000`,
   `S = 7, A = 3`) and a `2`-circuit `Δ = 2` cycle at `17` (`1100100`, `S = 7, A = 3`), proving
   that Steiner's `1`-circuit theorem and `Δ = 2` obstruction both depend essentially on `(2, 3)`.
3. **`3x - 1` Narrow-Spread `Δ = 1` Cycle (`three_x_minus_one_spread_two_cycle`):**
   Flipping `c = +1` to `c = -1` admits the `Δ = 1` cycle `{5, 7, 10}` (`110 = R₁(mechList 3 2)`)
   with `x_max / x_min = 2 < 3`, proving both `Δ = 1` closure and `x_max > 3 x_min` require `c = +1`.
-/

namespace CollatzAnalytic.AffineCycleSharpness

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.DiophantineCycleBounds
open CollatzAnalytic.AffineSternBrocotCocycle
open CollatzAnalytic.LowSelfShiftSwapExclusion

/-- Second `5`-bit balanced block `B₁ := [true, false, true, true, false]` (`10110`, drift `29`). -/
def block5Alt : List Bool := [true, false, true, true, false]

private theorem wordAt_append_eq {u v : List Bool} {k : ℕ} :
    wordAt (u ++ v) k = if k < u.length then wordAt u k else wordAt v (k - u.length) := by
  by_cases h : k < u.length
  · simp [h, wordAt_append_lt h]
  · have hge : u.length ≤ k := by omega
    simp [h, wordAt_append_ge hge]

private theorem genBlocksWord_replicate_false_length (B₀ B₁ : List Bool) (N : ℕ) :
    (genBlocksWord B₀ B₁ (List.replicate N false)).length = B₀.length * N := by
  induction N with
  | zero => simp [genBlocksWord]
  | succ N ih => simp [List.replicate_succ, genBlocksWord, ih]; ring

private theorem genBlocksWord_replicate_true_length (B₀ B₁ : List Bool) (N : ℕ) :
    (genBlocksWord B₀ B₁ (List.replicate N true)).length = B₁.length * N := by
  induction N with
  | zero => simp [genBlocksWord]
  | succ N ih => simp [List.replicate_succ, genBlocksWord, ih]; ring

private theorem wordAt_genBlocksWord_replicate_false (B₀ B₁ : List Bool) (hB : 1 ≤ B₀.length) :
    ∀ N k : ℕ, k < B₀.length * N →
      wordAt (genBlocksWord B₀ B₁ (List.replicate N false)) k = wordAt B₀ (k % B₀.length) := by
  intro N
  induction N with
  | zero => intro k hk; simp at hk
  | succ N ih =>
    intro k hk
    have hrep : genBlocksWord B₀ B₁ (List.replicate (N + 1) false) =
        B₀ ++ genBlocksWord B₀ B₁ (List.replicate N false) := rfl
    rw [hrep, wordAt_append_eq]
    by_cases hlt : k < B₀.length
    · rw [if_pos hlt, Nat.mod_eq_of_lt hlt]
    · rw [if_neg hlt]
      have hsub_lt : k - B₀.length < B₀.length * N := by
        rw [Nat.mul_succ] at hk; omega
      rw [ih (k - B₀.length) hsub_lt]
      have hmod : (k - B₀.length) % B₀.length = k % B₀.length := by
        have hk_ge : B₀.length ≤ k := by omega
        calc (k - B₀.length) % B₀.length
            = (k - B₀.length + B₀.length) % B₀.length := by
                rw [Nat.add_mod_right]
          _ = k % B₀.length := by rw [Nat.sub_add_cancel hk_ge]
      rw [hmod]

private theorem wordAt_genBlocksWord_replicate_true (B₀ B₁ : List Bool) (hB : 1 ≤ B₁.length) :
    ∀ N k : ℕ, k < B₁.length * N →
      wordAt (genBlocksWord B₀ B₁ (List.replicate N true)) k = wordAt B₁ (k % B₁.length) := by
  intro N
  induction N with
  | zero => intro k hk; simp at hk
  | succ N ih =>
    intro k hk
    have hrep : genBlocksWord B₀ B₁ (List.replicate (N + 1) true) =
        B₁ ++ genBlocksWord B₀ B₁ (List.replicate N true) := rfl
    rw [hrep, wordAt_append_eq]
    by_cases hlt : k < B₁.length
    · rw [if_pos hlt, Nat.mod_eq_of_lt hlt]
    · rw [if_neg hlt]
      have hsub_lt : k - B₁.length < B₁.length * N := by
        rw [Nat.mul_succ] at hk; omega
      rw [ih (k - B₁.length) hsub_lt]
      have hmod : (k - B₁.length) % B₁.length = k % B₁.length := by
        have hk_ge : B₁.length ≤ k := by omega
        calc (k - B₁.length) % B₁.length
            = (k - B₁.length + B₁.length) % B₁.length := by rw [Nat.add_mod_right]
          _ = k % B₁.length := by rw [Nat.sub_add_cancel hk_ge]
      rw [hmod]

private def orbit5Base (k : ℕ) : ℤ :=
  match k % 5 with
  | 0 => 23
  | 1 => 37
  | 2 => 58
  | 3 => 29
  | _ => 46

private def orbit5Alt (k : ℕ) : ℤ :=
  match k % 5 with
  | 0 => 29
  | 1 => 46
  | 2 => 23
  | 3 => 37
  | _ => 58

private theorem orbit5Base_step (k : ℕ) :
    IsGenAffineStep 2 3 5 (wordAt block5Base (k % 5)) (orbit5Base k) (orbit5Base (k + 1)) := by
  have h5 : k % 5 < 5 := Nat.mod_lt k (by decide)
  have hadd : (k + 1) % 5 = (k % 5 + 1) % 5 := by omega
  rcases (by omega : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4) with
    h | h | h | h | h <;>
  · simp [orbit5Base, block5Base, wordAt, IsGenAffineStep, hadd, h] <;> decide

private theorem orbit5Alt_step (k : ℕ) :
    IsGenAffineStep 2 3 5 (wordAt block5Alt (k % 5)) (orbit5Alt k) (orbit5Alt (k + 1)) := by
  have h5 : k % 5 < 5 := Nat.mod_lt k (by decide)
  have hadd : (k + 1) % 5 = (k % 5 + 1) % 5 := by omega
  rcases (by omega : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4) with
    h | h | h | h | h <;>
  · simp [orbit5Alt, block5Alt, wordAt, IsGenAffineStep, hadd, h] <;> decide

/-- **Sharpness Theorem 1 (`3x + 5` Synchronous `{11010, 10110}^N` Dichotomy):**
1. Both blocks `block5Base = 11010` and `block5Alt = 10110` are balanced (`Δ = 1`) cyclic rotations
   of `mechList 5 3`.
2. For every `N ≥ 1`, **both** constant selectors (`0^N` at `23` and `1^N` at `29`) generate genuine
   positive `5N`-periodic `IsGenAffineStep 2 3 5` cycles spanning `{23, 37, 58, 29, 46}`.
3. For **every** non-constant selector `s : List Bool` (`true ∈ s ∧ false ∈ s`),
   `(2^|w| - 3^|w|₁) ∤ 5 * C(w)` on `w = genBlocksWord block5Base block5Alt s`, so none of the
   `2^N - 2` non-constant selectors admits any `|w|`-periodic `IsGenAffineStep 2 3 5` trajectory. -/
-- [Manuscript: Section 6, Corollary 6.7 (cor:gen-sharpness)]
theorem three_x_plus_five_synchronous_sharpness :
    (rotateWordLeft 3 (mechList 5 3) = block5Base ∧
     rotateWordLeft 1 (mechList 5 3) = block5Alt) ∧
    (∀ N ≥ 1,
      let w₀ := genBlocksWord block5Base block5Alt (List.replicate N false)
      (∀ k, 23 ≤ orbit5Base k ∧ orbit5Base k ≤ 58) ∧
      (∀ k, orbit5Base (k + w₀.length) = orbit5Base k) ∧
      (∀ k, IsGenAffineStep 2 3 5 (wordAt w₀ (k % w₀.length)) (orbit5Base k) (orbit5Base (k + 1)))) ∧
    (∀ N ≥ 1,
      let w₁ := genBlocksWord block5Base block5Alt (List.replicate N true)
      (∀ k, 23 ≤ orbit5Alt k ∧ orbit5Alt k ≤ 58) ∧
      (∀ k, orbit5Alt (k + w₁.length) = orbit5Alt k) ∧
      (∀ k, IsGenAffineStep 2 3 5 (wordAt w₁ (k % w₁.length)) (orbit5Alt k) (orbit5Alt (k + 1)))) ∧
    (∀ s : List Bool, true ∈ s → false ∈ s →
      let w := genBlocksWord block5Base block5Alt s
      ¬ (((2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w) ∣
          5 * genHornerDrift (2 : ℤ) (3 : ℤ) w) ∧
      ∀ x : ℕ → ℤ,
        (∀ k, x (k + w.length) = x k) →
        (∀ k, IsGenAffineStep 2 3 5 (wordAt w (k % w.length)) (x k) (x (k + 1))) →
        False) := by
  refine ⟨⟨by decide, by decide⟩, ?_, ?_, ?_⟩
  · intro N hN w₀
    have hw₀_len : w₀.length = 5 * N :=
      genBlocksWord_replicate_false_length block5Base block5Alt N
    refine ⟨?_, ?_, ?_⟩
    · intro k
      have h5 : k % 5 < 5 := Nat.mod_lt k (by decide)
      rcases (by omega : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4) with
        h | h | h | h | h <;> simp [orbit5Base, h]
    · intro k
      simp only [orbit5Base, hw₀_len, show (k + 5 * N) % 5 = k % 5 by omega]
    · intro k
      have hk_lt : k % w₀.length < 5 * N := by rw [← hw₀_len]; exact Nat.mod_lt k (by omega)
      have hmod5 : (k % w₀.length) % 5 = k % 5 := by
        rw [hw₀_len]
        exact Nat.mod_mod_of_dvd k ⟨N, rfl⟩
      have hwat := wordAt_genBlocksWord_replicate_false block5Base block5Alt (by decide) N
        (k % w₀.length) hk_lt
      change wordAt w₀ (k % w₀.length) = wordAt block5Base ((k % w₀.length) % 5) at hwat
      rw [hwat, hmod5]
      exact orbit5Base_step k
  · intro N hN w₁
    have hw₁_len : w₁.length = 5 * N :=
      genBlocksWord_replicate_true_length block5Base block5Alt N
    refine ⟨?_, ?_, ?_⟩
    · intro k
      have h5 : k % 5 < 5 := Nat.mod_lt k (by decide)
      rcases (by omega : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4) with
        h | h | h | h | h <;> simp [orbit5Alt, h]
    · intro k
      simp only [orbit5Alt, hw₁_len, show (k + 5 * N) % 5 = k % 5 by omega]
    · intro k
      have hk_lt : k % w₁.length < 5 * N := by rw [← hw₁_len]; exact Nat.mod_lt k (by omega)
      have hmod5 : (k % w₁.length) % 5 = k % 5 := by
        rw [hw₁_len]
        exact Nat.mod_mod_of_dvd k ⟨N, rfl⟩
      have hwat := wordAt_genBlocksWord_replicate_true block5Base block5Alt (by decide) N
        (k % w₁.length) hk_lt
      change wordAt w₁ (k % w₁.length) = wordAt block5Alt ((k % w₁.length) % 5) at hwat
      rw [hwat, hmod5]
      exact orbit5Alt_step k
  · intro s ht hf w
    have hnd : ¬ (((2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w) ∣
        5 * genHornerDrift (2 : ℤ) (3 : ℤ) w) := by
      have hw_len : w.length = 5 * s.length :=
        genBlocksWord_length 5 block5Base block5Alt (by decide) (by decide) s
      have hw_ones : shortcutOnes w = 3 * s.length :=
        genBlocksWord_shortcutOnes 3 block5Base block5Alt (by decide) (by decide) s
      have hdrift := shortcutWordDrift_genBlocksWord_eq 5 3 block5Base block5Alt
        (by decide) (by decide) (by decide) (by decide) s
      have hb₀ : (shortcutWordDrift block5Base : ℤ) = 23 := by decide
      have hb₁ : (shortcutWordDrift block5Alt : ℤ) = 29 := by decide
      rw [hb₀, hb₁, ← genHornerDrift_two_three] at hdrift
      change genHornerDrift (2 : ℤ) (3 : ℤ) w =
        23 * (geomPQ 5 3 s.length : ℤ) + (29 - 23) * (selPoly 5 3 s : ℤ) at hdrift
      have h3lt2 : 3 ^ 3 < 2 ^ 5 := by decide
      have hd53 := dPQ_mul_geomPQ 5 3 s.length h3lt2.le
      have hd_eq : (2 : ℤ) ^ (5 * s.length) - (3 : ℤ) ^ (3 * s.length) =
          5 * (geomPQ 5 3 s.length : ℤ) := by
        have h1 : (2 ^ 5 - 3 ^ 3) * geomPQ 5 3 s.length = 2 ^ (5 * s.length) - 3 ^ (3 * s.length) :=
          hd53
        have h2 : 3 ^ (3 * s.length) ≤ 2 ^ (5 * s.length) := by
          rw [Nat.pow_mul, Nat.pow_mul]
          exact Nat.pow_le_pow_left h3lt2.le s.length
        have h1Z : ((2 ^ 5 - 3 ^ 3 : ℕ) : ℤ) * (geomPQ 5 3 s.length : ℤ) =
            (2 : ℤ) ^ (5 * s.length) - (3 : ℤ) ^ (3 * s.length) := by
          have hsub : ((2 ^ (5 * s.length) - 3 ^ (3 * s.length) : ℕ) : ℤ) =
              (2 : ℤ) ^ (5 * s.length) - (3 : ℤ) ^ (3 * s.length) := by
            rw [Nat.cast_sub h2]; push_cast; rfl
          rw [← hsub]
          exact_mod_cast h1
        rw [show (2 ^ 5 - 3 ^ 3 : ℕ) = 5 by decide] at h1Z
        exact h1Z.symm
      rw [hw_len, hw_ones, hd_eq, hdrift]
      intro ⟨q, hq⟩
      have h5g : 5 * ((geomPQ 5 3 s.length : ℤ) * q) =
          5 * (23 * (geomPQ 5 3 s.length : ℤ) + 6 * (selPoly 5 3 s : ℤ)) := by
        linarith
      have hcancel5 : (geomPQ 5 3 s.length : ℤ) * q =
          23 * (geomPQ 5 3 s.length : ℤ) + 6 * (selPoly 5 3 s : ℤ) := by
        linarith
      have hdvd6 : (geomPQ 5 3 s.length : ℤ) ∣ 6 * (selPoly 5 3 s : ℤ) := by
        refine ⟨q - 23, ?_⟩
        linarith
      have hs_pos : 0 < s.length := List.length_pos_iff.mpr (by intro hn; subst hn; simp at ht)
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos.ne'
      have hcop6 : Nat.Coprime (geomPQ 5 3 s.length) 6 := by
        rw [hn]
        simpa using geomPQ_coprime_two_three_pow 5 3 n 1 1 (by decide) (by decide)
      have hcopZ : IsCoprime (geomPQ 5 3 s.length : ℤ) (6 : ℤ) := by
        simpa using hcop6.isCoprime
      have hdvd_sel : (geomPQ 5 3 s.length : ℤ) ∣ (selPoly 5 3 s : ℤ) :=
        hcopZ.dvd_of_dvd_mul_left hdvd6
      have hdvd_N : geomPQ 5 3 s.length ∣ selPoly 5 3 s := Int.natCast_dvd_natCast.mp hdvd_sel
      have hsel_pos : 0 < selPoly 5 3 s := selPoly_pos_of_true_mem 5 3 s ht
      have hsel_lt : selPoly 5 3 s < geomPQ 5 3 s.length := selPoly_lt_geomPQ_of_false_mem 5 3 s hf
      have hge := Nat.le_of_dvd hsel_pos hdvd_N
      omega
    refine ⟨hnd, ?_⟩
    intro x hx_per hstep
    have hcyc := periodic_genAffineStep_cycle_eq w x hx_per hstep 0
    simp only [rotateWordLeft] at hcyc
    exact hnd ⟨x 0, hcyc.symm⟩

private def orbit5xPlus1_13 (k : ℕ) : ℤ :=
  match k % 7 with
  | 0 => 13
  | 1 => 33
  | 2 => 83
  | 3 => 208
  | 4 => 104
  | 5 => 52
  | _ => 26

private def orbit5xPlus1_17 (k : ℕ) : ℤ :=
  match k % 7 with
  | 0 => 17
  | 1 => 43
  | 2 => 108
  | 3 => 54
  | 4 => 27
  | 5 => 68
  | _ => 34

private theorem orbit5xPlus1_13_step (k : ℕ) :
    IsGenAffineStep 2 5 1
      (wordAt [true, true, true, false, false, false, false] (k % 7))
      (orbit5xPlus1_13 k) (orbit5xPlus1_13 (k + 1)) := by
  have h7 : k % 7 < 7 := Nat.mod_lt k (by decide)
  have hadd : (k + 1) % 7 = (k % 7 + 1) % 7 := by omega
  rcases (by omega : k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2 ∨ k % 7 = 3 ∨
      k % 7 = 4 ∨ k % 7 = 5 ∨ k % 7 = 6) with
    h | h | h | h | h | h | h <;>
  · simp [orbit5xPlus1_13, wordAt, IsGenAffineStep, hadd, h]

private theorem orbit5xPlus1_17_step (k : ℕ) :
    IsGenAffineStep 2 5 1
      (wordAt [true, true, false, false, true, false, false] (k % 7))
      (orbit5xPlus1_17 k) (orbit5xPlus1_17 (k + 1)) := by
  have h7 : k % 7 < 7 := Nat.mod_lt k (by decide)
  have hadd : (k + 1) % 7 = (k % 7 + 1) % 7 := by omega
  rcases (by omega : k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2 ∨ k % 7 = 3 ∨
      k % 7 = 4 ∨ k % 7 = 5 ∨ k % 7 = 6) with
    h | h | h | h | h | h | h <;>
  · simp [orbit5xPlus1_17, wordAt, IsGenAffineStep, hadd, h]

/-- **Sharpness Theorem 2 (`5x + 1` Small-Slope Non-Trivial Cycles at `S = 7, A = 3`):**
For `(a, b, c) = (2, 5, 1)` (`5x + 1`):
1. `w₁₃ = 1110000` is a `1`-circuit word admitting the genuine `7`-periodic orbit `{13, 33, 83, 208, 104, 52, 26}`.
2. `w₁₇ = 1100100` is a `2`-circuit (`Δ = 2`) word admitting the genuine `7`-periodic orbit `{17, 43, 108, 54, 27, 68, 34}`. -/
-- [Manuscript: Section 6, Corollary 6.7 (cor:gen-sharpness)]
theorem five_x_plus_one_real_cycles :
    let w13 : List Bool := [true, true, true, false, false, false, false]
    let w17 : List Bool := [true, true, false, false, true, false, false]
    (w13.length = 7 ∧ shortcutOnes w13 = 3 ∧
      (∀ k, 13 ≤ orbit5xPlus1_13 k ∧ orbit5xPlus1_13 k ≤ 208) ∧
      (∀ k, orbit5xPlus1_13 (k + w13.length) = orbit5xPlus1_13 k) ∧
      (∀ k, IsGenAffineStep 2 5 1 (wordAt w13 (k % w13.length))
        (orbit5xPlus1_13 k) (orbit5xPlus1_13 (k + 1)))) ∧
    (w17.length = 7 ∧ shortcutOnes w17 = 3 ∧
      shortcutOnes (w17.take 2) = 2 ∧ shortcutOnes ((rotateWordLeft 2 w17).take 2) = 0 ∧
      (∀ k, 17 ≤ orbit5xPlus1_17 k ∧ orbit5xPlus1_17 k ≤ 108) ∧
      (∀ k, orbit5xPlus1_17 (k + w17.length) = orbit5xPlus1_17 k) ∧
      (∀ k, IsGenAffineStep 2 5 1 (wordAt w17 (k % w17.length))
        (orbit5xPlus1_17 k) (orbit5xPlus1_17 (k + 1)))) := by
  refine ⟨⟨by decide, by decide, ?_, ?_, ?_⟩, ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩⟩
  · intro k
    have h7 : k % 7 < 7 := Nat.mod_lt k (by decide)
    rcases (by omega : k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2 ∨ k % 7 = 3 ∨
        k % 7 = 4 ∨ k % 7 = 5 ∨ k % 7 = 6) with
      h | h | h | h | h | h | h <;> simp [orbit5xPlus1_13, h]
  · intro k
    simp only [orbit5xPlus1_13, List.length_cons, List.length_nil,
      show (k + 7) % 7 = k % 7 by omega]
  · intro k
    simpa [List.length_cons, List.length_nil] using orbit5xPlus1_13_step k
  · intro k
    have h7 : k % 7 < 7 := Nat.mod_lt k (by decide)
    rcases (by omega : k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2 ∨ k % 7 = 3 ∨
        k % 7 = 4 ∨ k % 7 = 5 ∨ k % 7 = 6) with
      h | h | h | h | h | h | h <;> simp [orbit5xPlus1_17, h]
  · intro k
    simp only [orbit5xPlus1_17, List.length_cons, List.length_nil,
      show (k + 7) % 7 = k % 7 by omega]
  · intro k
    simpa [List.length_cons, List.length_nil] using orbit5xPlus1_17_step k

private def orbit3xMinus1 (k : ℕ) : ℤ :=
  match k % 3 with
  | 0 => 5
  | 1 => 7
  | _ => 10

private theorem orbit3xMinus1_step (k : ℕ) :
    IsGenAffineStep 2 3 (-1) (wordAt [true, true, false] (k % 3))
      (orbit3xMinus1 k) (orbit3xMinus1 (k + 1)) := by
  have h3 : k % 3 < 3 := Nat.mod_lt k (by decide)
  have hadd : (k + 1) % 3 = (k % 3 + 1) % 3 := by omega
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h <;>
  · simp [orbit3xMinus1, wordAt, IsGenAffineStep, hadd, h]

/-- **Sharpness Theorem 3 (`3x - 1` Narrow-Spread `Δ = 1` Cycle `{5, 7, 10}`):**
Under `IsGenAffineStep 2 3 (-1)`, the balanced word `w = [true, true, false] = rotateWordLeft 1 (mechList 3 2)`
admits the genuine `3`-periodic orbit `{5, 7, 10}` obeying `5 ≤ x k ≤ 10 = 2 * 5 < 3 * 5`. -/
-- [Manuscript: Section 6, Corollary 6.7 (cor:gen-sharpness)]
theorem three_x_minus_one_spread_two_cycle :
    let w : List Bool := [true, true, false]
    rotateWordLeft 1 (mechList 3 2) = w ∧
    (∀ k, 5 ≤ orbit3xMinus1 k ∧ orbit3xMinus1 k ≤ 10) ∧
    (∀ k, orbit3xMinus1 (k + w.length) = orbit3xMinus1 k) ∧
    (∀ k, IsGenAffineStep 2 3 (-1) (wordAt w (k % w.length))
      (orbit3xMinus1 k) (orbit3xMinus1 (k + 1))) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro k
    have h3 : k % 3 < 3 := Nat.mod_lt k (by decide)
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h <;>
      simp [orbit3xMinus1, h]
  · intro k
    simp only [orbit3xMinus1, List.length_cons, List.length_nil,
      show (k + 3) % 3 = k % 3 by omega]
  · intro k
    simpa [List.length_cons, List.length_nil] using orbit3xMinus1_step k

/-!
## 4. Complete Balanced (`Δ = 1`) Cycle Classification for All Odd `(2, b, 1)` Maps
-/

private def oddAltSum (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => oddAltSum b k + b ^ (2 * k + 1) * (b - 1)

private theorem oddAltSum_mul (b : ℕ) (hb : 1 ≤ b) :
    ∀ k : ℕ, (b + 1) * oddAltSum b k = b ^ (2 * k + 1) + 1 := by
  intro k
  induction k with
  | zero => simp [oddAltSum]
  | succ k ih =>
    simp only [oddAltSum, mul_add]
    rw [ih]
    zify [hb]
    rw [show 2 * k + 2 * 1 + 1 = (2 * k + 1) + 2 by ring, pow_add]
    ring

private theorem oddAltSum_odd {b : ℕ} (hb_odd : Odd b) :
    ∀ k : ℕ, Odd (oddAltSum b k) := by
  intro k
  induction k with
  | zero => exact ⟨0, by simp [oddAltSum]⟩
  | succ k ih =>
    simp only [oddAltSum]
    rcases ih with ⟨m, hm⟩
    rcases hb_odd with ⟨t, rfl⟩
    refine ⟨m + (2 * t + 1) ^ (2 * k + 1) * t, ?_⟩
    rw [hm]
    have hsub : 2 * t + 1 - 1 = 2 * t := by omega
    rw [hsub]
    ring

private theorem oddAltSum_ge_seven {b k : ℕ} (hb3 : 3 ≤ b) (hk : 1 ≤ k) :
    7 ≤ oddAltSum b k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hge1 : ∀ n, 1 ≤ oddAltSum b n := by
    intro n
    induction n with
    | zero => simp [oddAltSum]
    | succ n _ => simp only [oddAltSum]; omega
  have h1 : 1 ≤ oddAltSum b m := hge1 m
  have hpow : 3 ≤ b ^ (2 * m + 1) := by
    calc 3 ≤ b := hb3
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ (2 * m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hbm1 : 2 ≤ b - 1 := by omega
  have hprod : 3 * 2 ≤ b ^ (2 * m + 1) * (b - 1) := Nat.mul_le_mul hpow hbm1
  simp only [oddAltSum]
  omega

/-- **Elementary Solution of `2^S = b^A + 1` (Odd `b ≥ 3`, Zero Catalan/Mihăilescu):**
For every odd integer `b ≥ 3` and positive exponent `A ≥ 1`, `2^S = b^A + 1` holds if and only
if `A = 1` and `b = 2^S - 1` (a Mersenne slope). -/
-- [Manuscript: Section 6, Theorem 6.8 (thm:balanced-2b-class)]
theorem two_pow_sub_odd_pow_eq_one_iff
    {b S A : ℕ} (hb_odd : Odd b) (hb3 : 3 ≤ b) (hA : 1 ≤ A) :
    2 ^ S = b ^ A + 1 ↔ A = 1 ∧ b = 2 ^ S - 1 := by
  constructor
  · intro hEq
    by_cases hA1 : A = 1
    · refine ⟨hA1, ?_⟩
      rw [hA1, pow_one] at hEq
      omega
    · exfalso
      have hA2 : 2 ≤ A := by omega
      rcases Nat.even_or_odd A with hA_even | hA_odd
      · obtain ⟨k, hk⟩ := hA_even
        have hk_pos : 1 ≤ k := by omega
        have hb2_mod4 : b ^ 2 % 4 = 1 := by
          rcases hb_odd with ⟨t, rfl⟩
          have hsq : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
          omega
        have hpow_mod4 : ∀ n : ℕ, b ^ (2 * n) % 4 = 1 := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add, Nat.mul_mod, ihn, hb2_mod4]
        have hA_eq : b ^ A = b ^ (2 * k) := by rw [hk, two_mul]
        have h_lhs_mod4 : (b ^ A + 1) % 4 = 2 := by
          rw [hA_eq, Nat.add_mod, hpow_mod4 k]
        have hbA_ge9 : 9 ≤ b ^ A := by
          calc 9 = 3 ^ 2 := by decide
            _ ≤ b ^ 2 := Nat.pow_le_pow_left hb3 2
            _ ≤ b ^ A := Nat.pow_le_pow_right (by omega) hA2
        have hS2 : 2 ≤ S := by
          by_contra hS_lt
          have hS_le1 : S ≤ 1 := by omega
          have h2S_le2 : 2 ^ S ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hS_le1
          omega
        obtain ⟨S', rfl⟩ := Nat.exists_eq_add_of_le hS2
        have h2S_mod4 : 2 ^ (2 + S') % 4 = 0 := by
          rw [pow_add]
          omega
        rw [← hEq, h2S_mod4] at h_lhs_mod4
        omega
      · obtain ⟨k, rfl⟩ := hA_odd
        have hk1 : 1 ≤ k := by omega
        have hmul := oddAltSum_mul b (by omega) k
        have hdvd : oddAltSum b k ∣ 2 ^ S :=
          ⟨b + 1, by rw [mul_comm, hmul, ← hEq]⟩
        have hodd_sum : Odd (oddAltSum b k) := oddAltSum_odd hb_odd k
        have hcop2 : Nat.Coprime (oddAltSum b k) 2 :=
          Nat.coprime_two_right.mpr hodd_sum
        have hcop : Nat.Coprime (oddAltSum b k) (2 ^ S) := hcop2.pow_right S
        have hg1 : Nat.gcd (oddAltSum b k) (2 ^ S) = oddAltSum b k :=
          Nat.gcd_eq_left hdvd
        have hg2 : Nat.gcd (oddAltSum b k) (2 ^ S) = 1 := hcop.gcd_eq_one
        have h7 := oddAltSum_ge_seven hb3 hk1
        omega
  · rintro ⟨rfl, rfl⟩
    rw [pow_one]
    have h4 : 4 ≤ 2 ^ S := by omega
    omega

/-- Generalized `(2, b, 1)` Christoffel numerator
`C_b(w^(c)) = ∑_{j=0}^{A-1} b^(A - 1 - j) * 2^(mechPos A S c j)`. -/
def genChristoffelC (b A S c : ℕ) : ℕ :=
  ∑ j ∈ Finset.range A, b ^ (A - 1 - j) * 2 ^ (mechPos A S c j)

/-- **Generalized Single-Monomial Adjacent-Shift Identity (`c = 1` vs `c = 0`):**
For coprime `(A, S)` with `A ≥ 1`, there exists `jStar < A` such that
`genChristoffelC b A S 0 + b ^ (A - 1 - jStar) * 2 ^ (mechPos A S 0 jStar) = genChristoffelC b A S 1`. -/
theorem genChristoffelC_zero_add_monomial_eq_one {b A S : ℕ}
    (hA : 1 ≤ A) (h_cop : Nat.Coprime A S) :
    ∃ jStar < A,
      genChristoffelC b A S 0 + b ^ (A - 1 - jStar) * 2 ^ (mechPos A S 0 jStar) =
        genChristoffelC b A S 1 := by
  obtain ⟨jStar, hjStar_mem, hjStar_mod, hjStar_uniq⟩ := exists_unique_carry_index hA h_cop
  refine ⟨jStar, Finset.mem_range.mp hjStar_mem, ?_⟩
  unfold genChristoffelC
  rw [← Finset.add_sum_erase _ _ hjStar_mem]
  symm
  rw [← Finset.add_sum_erase _ _ hjStar_mem]
  have h_rest_eq :
      (∑ j ∈ (Finset.range A).erase jStar, b ^ (A - 1 - j) * 2 ^ mechPos A S 1 j) =
      (∑ j ∈ (Finset.range A).erase jStar, b ^ (A - 1 - j) * 2 ^ mechPos A S 0 j) := by
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hj_ne, hj_range⟩ := Finset.mem_erase.mp hj
    have h_not_max : (j * S) % A ≠ A - 1 := fun h => hj_ne (hjStar_uniq j hj_range h)
    have h_pos_eq : mechPos A S 1 j = mechPos A S 0 j := by
      unfold mechPos
      simp only [succ_div_eq_ite hA, h_not_max, ↓reduceIte, add_zero]
    rw [h_pos_eq]
  have h_star_pos : mechPos A S 1 jStar = mechPos A S 0 jStar + 1 := by
    unfold mechPos
    simp only [succ_div_eq_ite hA, hjStar_mod, ↓reduceIte, add_zero]
  rw [h_rest_eq, h_star_pos, pow_succ]
  ring

/-- **Generalized Block Telescoping Identity for `(2, b, 1)` along `isMechOne A S c`:**
`2^S * x S = b^A * x 0 + genChristoffelC b A S c`. -/
theorem gen_block_eq_genChristoffelC
    {b A S c : ℕ} (hA : 1 ≤ A) (hAS : A ≤ S) (hc : c < S)
    (x : ℕ → ℕ)
    (h_step : ∀ k < S,
      IsGenAffineStep 2 b 1 (decide (isMechOne A S c k)) (x k : ℤ) (x (k + 1) : ℤ)) :
    2 ^ S * x S = b ^ A * x 0 + genChristoffelC b A S c := by
  have h_mono := mechPos_strictMono hA hAS c
  let onesSet (t : ℕ) : Finset ℕ := (Finset.range t).filter (fun k => isMechOne A S c k)
  have h_pref : ∀ t ≤ S,
      2 ^ t * x t = b ^ (onesSet t).card * x 0 +
        ∑ j ∈ Finset.range (onesSet t).card,
          b ^ ((onesSet t).card - 1 - j) * 2 ^ (mechPos A S c j) := by
    intro t ht
    induction t with
    | zero => simp [onesSet]
    | succ t ih =>
      have ht_lt : t < S := Nat.lt_of_succ_le ht
      have ih_t := ih (le_of_lt ht_lt)
      have h_st := h_step t ht_lt
      have h_set_succ : onesSet (t + 1) =
          if isMechOne A S c t then insert t (onesSet t) else onesSet t := by
        simp only [onesSet, Finset.range_add_one, Finset.filter_insert]
      by_cases h_one : isMechOne A S c t
      · simp only [IsGenAffineStep, decide_eq_true h_one, ↓reduceIte] at h_st
        have h_stN : 2 * x (t + 1) = b * x t + 1 := by exact_mod_cast h_st
        have h_card_succ : (onesSet (t + 1)).card = (onesSet t).card + 1 := by
          simp only [h_set_succ, h_one, ↓reduceIte]
          rw [Finset.card_insert_of_notMem]
          simp [onesSet]
        rw [h_card_succ]
        rcases h_one with ⟨j0, hj0_lt, hj0_eq⟩
        have hj0_card : (onesSet t).card = j0 := by
          have h_img : onesSet t = (Finset.range j0).image (mechPos A S c) := by
            ext k
            simp only [onesSet, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
            unfold isMechOne
            constructor
            · rintro ⟨hk_lt, j', _, rfl⟩
              refine ⟨j', ?_, rfl⟩
              by_contra h_ge
              have h_pos_le := h_mono.monotone (by omega : j0 ≤ j')
              omega
            · rintro ⟨j', hj'_lt, rfl⟩
              exact ⟨hj0_eq ▸ h_mono hj'_lt, j', lt_trans hj'_lt hj0_lt, rfl⟩
          rw [h_img, Finset.card_image_of_injective _ h_mono.injective, Finset.card_range]
        have h_mech_card : mechPos A S c (onesSet t).card = t := hj0_card ▸ hj0_eq
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, h_mech_card]
        have h_sum_scale :
            b * (∑ j ∈ Finset.range (onesSet t).card,
                  b ^ ((onesSet t).card - 1 - j) * 2 ^ mechPos A S c j) =
            ∑ j ∈ Finset.range (onesSet t).card,
              b ^ ((onesSet t).card - j) * 2 ^ mechPos A S c j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl (fun j hj => by
            have hj_lt := Finset.mem_range.mp hj
            rw [show (onesSet t).card - j = ((onesSet t).card - 1 - j) + 1 by omega, pow_succ]
            ring)
        have h_lhs_step : 2 ^ (t + 1) * x (t + 1) = b * (2 ^ t * x t) + 2 ^ t := by
          calc 2 ^ (t + 1) * x (t + 1)
              = 2 ^ t * (2 * x (t + 1)) := by rw [pow_succ]; ring
            _ = 2 ^ t * (b * x t + 1) := by rw [h_stN]
            _ = b * (2 ^ t * x t) + 2 ^ t := by ring
        rw [h_lhs_step, ih_t, ← h_sum_scale, pow_succ]
        ring
      · simp only [IsGenAffineStep, decide_eq_false h_one, Bool.false_eq_true, ↓reduceIte] at h_st
        have h_stN : 2 * x (t + 1) = x t := by exact_mod_cast h_st
        have h_card_succ : (onesSet (t + 1)).card = (onesSet t).card := by
          simp [h_set_succ, h_one]
        rw [h_card_succ]
        calc 2 ^ (t + 1) * x (t + 1)
            = 2 ^ t * (2 * x (t + 1)) := by rw [pow_succ]; ring
          _ = 2 ^ t * x t := by rw [h_stN]
          _ = _ := ih_t
  have hS_inst := h_pref S le_rfl
  have h_card_S : (onesSet S).card = A := by
    have h_img : onesSet S = (Finset.range A).image (mechPos A S c) := by
      ext k
      simp only [onesSet, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      unfold isMechOne
      constructor
      · rintro ⟨_, j, hj, rfl⟩
        exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨mechPos_lt_S hA hc hj, j, hj, rfl⟩
    rw [h_img, Finset.card_image_of_injective _ h_mono.injective, Finset.card_range]
  rw [h_card_S] at hS_inst
  exact hS_inst

private lemma coprime_two_pow_sub_odd_pow_smooth {b S A e f : ℕ}
    (hb_odd : Odd b) (hS : 1 ≤ S) (hA : 1 ≤ A) (hlt : b ^ A < 2 ^ S) :
    Nat.Coprime (2 ^ S - b ^ A) (b ^ e * 2 ^ f) := by
  have hodd_bA : Odd (b ^ A) := hb_odd.pow
  have heven_2S : Even (2 ^ S) := by
    obtain ⟨S', rfl⟩ := Nat.exists_eq_add_of_le hS
    rw [add_comm, pow_succ]
    exact ⟨2 ^ S', by ring⟩
  have hodd_diff : Odd (2 ^ S - b ^ A) := by
    rcases hodd_bA with ⟨m, hm⟩
    rcases heven_2S with ⟨n, hn⟩
    refine ⟨n - m - 1, ?_⟩
    omega
  have hcop_2 : Nat.Coprime (2 ^ S - b ^ A) 2 := Nat.coprime_two_right.mpr hodd_diff
  have hcop_b : Nat.Coprime (2 ^ S - b ^ A) b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd (2 ^ S - b ^ A) b
    have hd_diff : d ∣ 2 ^ S - b ^ A := Nat.gcd_dvd_left _ _
    have hd_b : d ∣ b := Nat.gcd_dvd_right _ _
    have hd_bA : d ∣ b ^ A := by
      obtain ⟨A', rfl⟩ := Nat.exists_eq_add_of_le hA
      rw [add_comm, pow_succ']
      exact dvd_mul_of_dvd_left hd_b _
    have hd_2S : d ∣ 2 ^ S := by
      have hadd := dvd_add hd_diff hd_bA
      rwa [Nat.sub_add_cancel hlt.le] at hadd
    have hcop_2S_b : Nat.Coprime (2 ^ S) b :=
      (Nat.coprime_two_left.mpr hb_odd).pow_left S
    have hd_1 : d ∣ 1 := by
      rw [← hcop_2S_b.gcd_eq_one]
      exact Nat.dvd_gcd hd_2S hd_b
    exact Nat.dvd_one.mp hd_1
  exact (hcop_b.pow_right e).mul_right (hcop_2.pow_right f)

/-- **Complete If-and-Only-If Balanced (`Δ = 1`) Cycle Classification for All Odd `(2, b, 1)` Maps:**
For every odd integer `b ≥ 3` and coprime `1 ≤ A < S`, the generalized `(2, b, 1)` map admits a
positive `S`-periodic trajectory along `isMechOne A S 0` **if and only if** `A = 1` and
`b = 2^S - 1` (the Mersenne slope family, realized by `{1, 2^(S-1), 2^(S-2), ..., 2}`). -/
-- [Manuscript: Section 6, Theorem 6.8 (thm:balanced-2b-class)]
theorem balanced_two_b_cycle_classification
    (b A S : ℕ) (hb_odd : Odd b) (hb3 : 3 ≤ b)
    (hA : 1 ≤ A) (hAS : A < S) (h_cop : Nat.Coprime A S) :
    (∃ x : ℕ → ℕ, (∀ k, 1 ≤ x k) ∧ (∀ k, x (k + S) = x k) ∧
      (∀ k, IsGenAffineStep 2 b 1 (decide (isMechOne A S 0 (k % S))) (x k : ℤ) (x (k + 1) : ℤ)))
    ↔ (A = 1 ∧ b = 2 ^ S - 1) := by
  constructor
  · rintro ⟨x, hx_pos, h_per, h_step⟩
    have hS1 : 1 ≤ S := by omega
    have h_eq0 := gen_block_eq_genChristoffelC hA hAS.le (by omega : 0 < S) x
      (fun k hk => by simpa [Nat.mod_eq_of_lt hk] using h_step k)
    rw [show x S = x 0 by simpa using h_per 0] at h_eq0
    have hC0_pos : 1 ≤ genChristoffelC b A S 0 := by
      unfold genChristoffelC
      have h0_pos : 1 ≤ b ^ (A - 1 - 0) * 2 ^ mechPos A S 0 0 := by
        have hb1 : 1 ≤ b := by omega
        exact Nat.mul_pos (pow_pos hb1 _) (pow_pos (by decide) _)
      exact le_trans h0_pos
        (Finset.single_le_sum (f := fun j => b ^ (A - 1 - j) * 2 ^ mechPos A S 0 j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hA))
    have h_pow_lt : b ^ A < 2 ^ S := by
      have hx0 := hx_pos 0
      exact (Nat.mul_lt_mul_right (by omega : 0 < x 0)).mp (by omega)
    obtain ⟨r, _, h_shift_iff⟩ := exists_cyclic_shift_one_zero hA hAS h_cop
    let y : ℕ → ℕ := fun k => x (k + r)
    have hy_step : ∀ k < S,
        IsGenAffineStep 2 b 1 (decide (isMechOne A S 1 k)) (y k : ℤ) (y (k + 1) : ℤ) := by
      intro k hk
      rw [decide_eq_decide.mpr (h_shift_iff k hk)]
      simpa [y, Nat.add_right_comm k 1 r] using h_step (k + r)
    have h_eq1 := gen_block_eq_genChristoffelC hA hAS.le (by omega : 1 < S) y hy_step
    have hy_per : y S = y 0 := by
      simpa [y, Nat.add_comm S r] using h_per r
    rw [hy_per] at h_eq1
    obtain ⟨jStar, _, hC_diff⟩ := genChristoffelC_zero_add_monomial_eq_one (b := b) hA h_cop
    set D : ℕ := 2 ^ S - b ^ A
    have hD_pos : 1 ≤ D := by omega
    have h0_mul : D * x 0 = genChristoffelC b A S 0 := by
      dsimp [D]
      rw [Nat.sub_mul]
      omega
    have h1_mul : D * y 0 = genChristoffelC b A S 1 := by
      dsimp [D]
      rw [Nat.sub_mul]
      omega
    have hmono_pos : 1 ≤ b ^ (A - 1 - jStar) * 2 ^ mechPos A S 0 jStar :=
      Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by decide) _)
    have h_yx : D * x 0 < D * y 0 := by omega
    have hx_lt_y : x 0 < y 0 := (Nat.mul_lt_mul_left hD_pos).mp h_yx
    have hdvd_mono : D ∣ b ^ (A - 1 - jStar) * 2 ^ mechPos A S 0 jStar := by
      refine ⟨y 0 - x 0, ?_⟩
      rw [Nat.mul_sub_left_distrib, h1_mul, h0_mul, ← hC_diff]
      omega
    have hcop_D : Nat.Coprime D (b ^ (A - 1 - jStar) * 2 ^ mechPos A S 0 jStar) :=
      coprime_two_pow_sub_odd_pow_smooth hb_odd hS1 hA h_pow_lt
    have hD_eq1 : D = 1 := by
      have hg1 : Nat.gcd D (b ^ (A - 1 - jStar) * 2 ^ mechPos A S 0 jStar) = D :=
        Nat.gcd_eq_left hdvd_mono
      have hg2 : Nat.gcd D (b ^ (A - 1 - jStar) * 2 ^ mechPos A S 0 jStar) = 1 :=
        hcop_D.gcd_eq_one
      omega
    have hEq2S : 2 ^ S = b ^ A + 1 := by
      dsimp [D] at hD_eq1
      omega
    exact (two_pow_sub_odd_pow_eq_one_iff hb_odd hb3 hA).mp hEq2S
  · rintro ⟨rfl, rfl⟩
    have h4 : 4 ≤ 2 ^ S := by omega
    have hS2 : 2 ≤ S := by
      by_contra hlt
      have hS1 : S ≤ 1 := by omega
      have h2S : 2 ^ S ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hS1
      omega
    let x : ℕ → ℕ := fun k => if k % S = 0 then 1 else 2 ^ (S - k % S)
    refine ⟨x, ?_, ?_, ?_⟩
    · intro k
      dsimp [x]
      split_ifs
      · exact le_rfl
      · exact Nat.one_le_pow _ 2 (by decide)
    · intro k
      simp only [x, Nat.add_mod_right]
    · intro k
      have hkS : k % S < S := Nat.mod_lt k (by omega)
      have hmech_iff : ∀ m : ℕ, isMechOne 1 S 0 m ↔ m = 0 := by
        intro m
        unfold isMechOne mechPos
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hj0 : j = 0 := by omega
          subst hj0; simp
        · rintro rfl
          exact ⟨0, by decide, by simp⟩
      by_cases hk0 : k % S = 0
      · have htrue : isMechOne 1 S 0 (k % S) := (hmech_iff (k % S)).mpr hk0
        simp only [IsGenAffineStep, decide_eq_true htrue, ↓reduceIte]
        have hk1_mod : (k + 1) % S = 1 := by
          have hadd : (k + 1) % S = (k % S + 1 % S) % S := Nat.add_mod k 1 S
          rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega : 1 < S),
            Nat.mod_eq_of_lt (by omega : 1 < S)] at hadd
          exact hadd
        have hxk : x k = 1 := by simp [x, hk0]
        have hxk1 : x (k + 1) = 2 ^ (S - 1) := by
          simp only [x, hk1_mod, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        rw [hxk, hxk1]
        have h2pow : 2 * 2 ^ (S - 1) = 2 ^ S := by
          calc 2 * 2 ^ (S - 1) = 2 ^ (S - 1) * 2 := by ring
            _ = 2 ^ ((S - 1) + 1) := (pow_succ 2 (S - 1)).symm
            _ = 2 ^ S := by rw [Nat.sub_add_cancel (by omega)]
        have hsubZ : ((2 ^ S - 1 : ℕ) : ℤ) = (2 ^ S : ℤ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_pow S 2 (by decide))]
          push_cast; rfl
        rw [← Nat.cast_mul, h2pow, hsubZ]
        push_cast
        ring
      · have hfalse : ¬ isMechOne 1 S 0 (k % S) := by
          rw [hmech_iff]; exact hk0
        simp only [IsGenAffineStep, decide_eq_false hfalse, Bool.false_eq_true, ↓reduceIte]
        have hxk : x k = 2 ^ (S - k % S) := by simp [x, hk0]
        by_cases hk_last : k % S + 1 = S
        · have hk1_mod : (k + 1) % S = 0 := by
            have hadd : (k + 1) % S = (k % S + 1 % S) % S := Nat.add_mod k 1 S
            rw [Nat.mod_eq_of_lt (by omega : 1 < S), hk_last, Nat.mod_self] at hadd
            exact hadd
          have hxk1 : x (k + 1) = 1 := by simp [x, hk1_mod]
          have hSk : S - k % S = 1 := by omega
          rw [hxk, hxk1, hSk, pow_one]
          norm_num
        · have hk1_lt : k % S + 1 < S := by omega
          have hk1_mod : (k + 1) % S = k % S + 1 := by
            have hadd : (k + 1) % S = (k % S + 1 % S) % S := Nat.add_mod k 1 S
            rw [Nat.mod_eq_of_lt (by omega : 1 < S), Nat.mod_eq_of_lt hk1_lt] at hadd
            exact hadd
          have hxk1 : x (k + 1) = 2 ^ (S - (k % S + 1)) := by
            simp only [x, hk1_mod, show k % S + 1 ≠ 0 by omega, ↓reduceIte]
          rw [hxk, hxk1]
          have h2pow : 2 * 2 ^ (S - (k % S + 1)) = 2 ^ (S - k % S) := by
            calc 2 * 2 ^ (S - (k % S + 1)) = 2 ^ (S - (k % S + 1)) * 2 := by ring
              _ = 2 ^ ((S - (k % S + 1)) + 1) := (pow_succ 2 _).symm
              _ = 2 ^ (S - k % S) := by rw [show (S - (k % S + 1)) + 1 = S - k % S by omega]
          exact_mod_cast h2pow

/-- **Non-Mersenne Balanced Cycle Exclusion:**
Every non-Mersenne odd multiplier `b ≥ 3` (`∀ S, b ≠ 2^S - 1`, such as `b = 5, 9, 11, 13, ...`)
admits zero primitive balanced (`Δ = 1`) positive integer cycles. In particular, `5x + 1`
admits zero balanced cycles, contrasting with its genuine `Δ = 2` cycle at `17` (`1100100`). -/
-- [Manuscript: Section 6, Corollary 6.9 (cor:non-mersenne-balanced)]
theorem no_balanced_cycle_of_non_mersenne_odd
    (b : ℕ) (hb_odd : Odd b) (hb3 : 3 ≤ b) (h_non_mersenne : ∀ S : ℕ, b ≠ 2 ^ S - 1)
    (A S : ℕ) (hA : 1 ≤ A) (hAS : A < S) (h_cop : Nat.Coprime A S)
    (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k) (h_per : ∀ k, x (k + S) = x k)
    (h_step : ∀ k, IsGenAffineStep 2 b 1 (decide (isMechOne A S 0 (k % S))) (x k : ℤ) (x (k + 1) : ℤ)) :
    False := by
  have hiff := balanced_two_b_cycle_classification b A S hb_odd hb3 hA hAS h_cop
  obtain ⟨_, hb_eq⟩ := hiff.mp ⟨x, hx_pos, h_per, h_step⟩
  exact h_non_mersenne S hb_eq

/-- Explicit `b = 5` instantiation: `5x + 1` is non-Mersenne and admits zero primitive balanced
(`Δ = 1`) positive cycles. -/
theorem five_x_plus_one_no_balanced_cycle
    (A S : ℕ) (hA : 1 ≤ A) (hAS : A < S) (h_cop : Nat.Coprime A S)
    (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k) (h_per : ∀ k, x (k + S) = x k)
    (h_step : ∀ k, IsGenAffineStep 2 5 1 (decide (isMechOne A S 0 (k % S))) (x k : ℤ) (x (k + 1) : ℤ)) :
    False := by
  apply no_balanced_cycle_of_non_mersenne_odd 5 ⟨2, by ring⟩ (by decide) ?_ A S hA hAS h_cop x hx_pos h_per h_step
  intro S' hS'
  rcases le_or_gt S' 2 with hle2 | hge3
  · interval_cases S' <;> omega
  · have h8 : 8 ≤ 2 ^ S' := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ S' := Nat.pow_le_pow_right (by decide) hge3
    omega

private theorem genHornerDrift_rotateWordLeft1_false (b : ℕ) (xs : List Bool) :
    genHornerDrift (2 : ℤ) (b : ℤ) (false :: xs) =
      2 * genHornerDrift (2 : ℤ) (b : ℤ) (rotateWordLeft1 (false :: xs)) := by
  simp only [rotateWordLeft1, genHornerDrift_append, genHornerDrift, shortcutOnes,
    Bool.false_eq_true, ↓reduceIte]
  ring

private theorem genHornerDrift_rotateWordLeft1_true (b : ℕ) (xs : List Bool) :
    2 * genHornerDrift (2 : ℤ) (b : ℤ) (rotateWordLeft1 (true :: xs)) -
      (b : ℤ) * genHornerDrift (2 : ℤ) (b : ℤ) (true :: xs) =
      (2 : ℤ) ^ (true :: xs).length - (b : ℤ) ^ shortcutOnes (true :: xs) := by
  simp only [rotateWordLeft1, genHornerDrift_append, genHornerDrift, shortcutOnes,
    List.length_cons, ↓reduceIte, Nat.add_comm 1 (shortcutOnes xs)]
  rw [pow_succ (2 : ℤ) xs.length, pow_succ (b : ℤ) (shortcutOnes xs)]
  ring

private theorem isCoprime_two_b_of_dvd_den {b S A : ℕ} (hb_odd : Odd b) (hS : 1 ≤ S) (hA : 1 ≤ A)
    {d : ℤ} (hd : d ∣ ((2 : ℤ) ^ S - (b : ℤ) ^ A)) :
    IsCoprime (2 : ℤ) d ∧ IsCoprime (b : ℤ) d := by
  have hcop2b_N : Nat.Coprime 2 b := Nat.coprime_two_left.mpr hb_odd
  have hcop2b : IsCoprime (2 : ℤ) (b : ℤ) := by simpa using hcop2b_N.isCoprime
  have h2_D : IsCoprime (2 : ℤ) ((2 : ℤ) ^ S - (b : ℤ) ^ A) := by
    have hpow : IsCoprime (2 : ℤ) ((b : ℤ) ^ A) := hcop2b.pow_right
    rcases hpow with ⟨u, v, huv⟩
    obtain ⟨S', hS'⟩ := Nat.exists_eq_add_of_le hS
    have h2S : (2 : ℤ) ^ S = 2 * (2 : ℤ) ^ S' := by rw [hS', add_comm, pow_succ']
    refine ⟨u + v * (2 : ℤ) ^ S', -v, ?_⟩
    calc (u + v * (2 : ℤ) ^ S') * 2 + (-v) * ((2 : ℤ) ^ S - (b : ℤ) ^ A)
        = u * 2 + v * (b : ℤ) ^ A + v * ((2 : ℤ) ^ S' * 2 - (2 : ℤ) ^ S) := by ring
      _ = 1 + v * ((2 : ℤ) ^ S' * 2 - (2 * (2 : ℤ) ^ S')) := by rw [huv, h2S]
      _ = 1 := by ring
  have hb_D : IsCoprime (b : ℤ) ((2 : ℤ) ^ S - (b : ℤ) ^ A) := by
    have hpow : IsCoprime (b : ℤ) ((2 : ℤ) ^ S) := hcop2b.symm.pow_right
    rcases hpow with ⟨u, v, huv⟩
    obtain ⟨A', hA'⟩ := Nat.exists_eq_add_of_le hA
    have hbA : (b : ℤ) ^ A = (b : ℤ) * (b : ℤ) ^ A' := by rw [hA', add_comm, pow_succ']
    refine ⟨u + v * (b : ℤ) ^ A', v, ?_⟩
    calc (u + v * (b : ℤ) ^ A') * b + v * ((2 : ℤ) ^ S - (b : ℤ) ^ A)
        = u * b + v * (2 : ℤ) ^ S + v * ((b : ℤ) ^ A' * b - (b : ℤ) ^ A) := by ring
      _ = 1 + v * ((b : ℤ) ^ A' * b - ((b : ℤ) * (b : ℤ) ^ A')) := by rw [huv, hbA]
      _ = 1 := by ring
  rcases hd with ⟨q, hq⟩
  rw [hq] at h2_D hb_D
  constructor
  · rcases h2_D with ⟨u, v, huv⟩
    exact ⟨u, v * q, by linarith⟩
  · rcases hb_D with ⟨u, v, huv⟩
    exact ⟨u, v * q, by linarith⟩

private theorem dvd_genHornerDrift_rotateWordLeft_iff {b : ℕ} (hb_odd : Odd b) (r : ℕ)
    (w : List Bool) (hw_len : 1 ≤ w.length) (hw_ones : 1 ≤ shortcutOnes w)
    {d : ℤ} (hd : d ∣ ((2 : ℤ) ^ w.length - (b : ℤ) ^ shortcutOnes w)) :
    d ∣ genHornerDrift (2 : ℤ) (b : ℤ) (rotateWordLeft r w) ↔
      d ∣ genHornerDrift (2 : ℤ) (b : ℤ) w := by
  have h1 : ∀ u : List Bool, 1 ≤ u.length → 1 ≤ shortcutOnes u →
      d ∣ ((2 : ℤ) ^ u.length - (b : ℤ) ^ shortcutOnes u) →
      (d ∣ genHornerDrift (2 : ℤ) (b : ℤ) (rotateWordLeft1 u) ↔
        d ∣ genHornerDrift (2 : ℤ) (b : ℤ) u) := by
    intro u hu_len hu_ones hd_u
    obtain ⟨hcop2, hcopb⟩ := isCoprime_two_b_of_dvd_den hb_odd hu_len hu_ones hd_u
    cases u with
    | nil => simp at hu_len
    | cons bit xs =>
      cases bit
      · rw [genHornerDrift_rotateWordLeft1_false]
        constructor
        · intro hd_rot
          exact dvd_mul_of_dvd_right hd_rot 2
        · intro hd_mul
          exact hcop2.symm.dvd_of_dvd_mul_left hd_mul
      · have hrel := genHornerDrift_rotateWordLeft1_true b xs
        constructor
        · intro hd_rot
          have hmul : d ∣ (b : ℤ) * genHornerDrift (2 : ℤ) (b : ℤ) (true :: xs) := by
            have hd2 := dvd_mul_of_dvd_right hd_rot (2 : ℤ)
            have hsub := dvd_sub hd2 hd_u
            rwa [show 2 * genHornerDrift (2 : ℤ) (b : ℤ) (rotateWordLeft1 (true :: xs)) -
              ((2 : ℤ) ^ (true :: xs).length - (b : ℤ) ^ shortcutOnes (true :: xs)) =
              (b : ℤ) * genHornerDrift (2 : ℤ) (b : ℤ) (true :: xs) by linarith] at hsub
          exact hcopb.symm.dvd_of_dvd_mul_left hmul
        · intro hd_orig
          have hmul : d ∣ (2 : ℤ) * genHornerDrift (2 : ℤ) (b : ℤ) (rotateWordLeft1 (true :: xs)) := by
            have hdb := dvd_mul_of_dvd_right hd_orig (b : ℤ)
            have hadd := dvd_add hdb hd_u
            rwa [show (b : ℤ) * genHornerDrift (2 : ℤ) (b : ℤ) (true :: xs) +
              ((2 : ℤ) ^ (true :: xs).length - (b : ℤ) ^ shortcutOnes (true :: xs)) =
              2 * genHornerDrift (2 : ℤ) (b : ℤ) (rotateWordLeft1 (true :: xs)) by linarith] at hadd
          exact hcop2.symm.dvd_of_dvd_mul_left hmul
  induction r generalizing w with
  | zero => simp [rotateWordLeft]
  | succ r ih =>
    simp only [rotateWordLeft]
    have hlen1 : (rotateWordLeft1 w).length = w.length := rotateWordLeft1_length w
    have hones1 : shortcutOnes (rotateWordLeft1 w) = shortcutOnes w := shortcutOnes_rotateWordLeft1 w
    have ih1 := ih (rotateWordLeft1 w) (by rw [hlen1]; exact hw_len)
      (by rw [hones1]; exact hw_ones) (by rw [hlen1, hones1]; exact hd)
    exact ih1.trans (h1 w hw_len hw_ones hd)

private def mechWordList (A S c : ℕ) : List Bool :=
  (List.range S).map fun k => decide (isMechOne A S c k)

private theorem mechList_eq_mechWordList {A S : ℕ} (hA : 1 ≤ A) (hAS : A < S) :
    mechList S A = mechWordList A S (S - 1) := by
  apply List.ext_getElem
  · simp [mechList, mechWordList]
  · intro k hk1 hk2
    have hk : k < S := by simpa [mechList] using hk1
    simp only [mechList, mechWordList, List.getElem_map, List.getElem_range]
    rw [decide_eq_decide]
    rw [isMechOne_iff_mod hA hAS.le (by omega) hk]
    simp only [Nat.sub_self, add_zero]
    have hdm : ((k * A) / S) * S + (k * A) % S = k * A := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod (k * A) S
    have hrem : (k * A) % S < S := Nat.mod_lt (k * A) (by omega)
    constructor
    · intro hne
      by_contra hlt
      have h_le : (k * A) % S + A < S := by omega
      have hdiv : ((k + 1) * A) / S = (k * A) / S := by
        apply Nat.div_eq_of_lt_le
        · rw [Nat.add_mul, Nat.one_mul]; omega
        · rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]; omega
      exact hne hdiv
    · intro hge
      have hdiv : ((k + 1) * A) / S = (k * A) / S + 1 := by
        apply Nat.div_eq_of_lt_le
        · rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]; omega
        · rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      omega

private theorem wordAt_eq_getElem {w : List Bool} {k : ℕ} (hk : k < w.length) :
    wordAt w k = w[k] := by
  induction w generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [List.length_cons] at hk
      simp only [wordAt, List.getElem_cons_succ]
      exact ih (by omega)

private theorem rotateWordLeft_mechWordList_mod {A S c r : ℕ} (hS : 1 ≤ S)
    (w' : List Bool) (hw'_len : w'.length = S)
    (h_iff : ∀ k (hk : k < S), w'[k]'(by rw [hw'_len]; exact hk) = decide (isMechOne A S c ((k + r) % S))) :
    rotateWordLeft r (mechWordList A S c) = w' := by
  have hlen_m : (mechWordList A S c).length = S := by simp [mechWordList]
  apply List.ext_getElem
  · rw [rotateWordLeft_length, hlen_m, hw'_len]
  · intro k hk1 hk2
    have hk : k < S := by rw [hw'_len] at hk2; exact hk2
    have hk_rot : k < (mechWordList A S c).length := by rw [hlen_m]; exact hk
    rw [← wordAt_eq_getElem hk1, wordAt_rotateWordLeft r hk_rot, hlen_m]
    have hmod_lt : (k + r) % S < (mechWordList A S c).length := by
      rw [hlen_m]; exact Nat.mod_lt _ (by omega)
    rw [wordAt_eq_getElem hmod_lt]
    simp only [mechWordList, List.getElem_map, List.getElem_range]
    exact (h_iff k hk).symm

private theorem exists_rotations_mechList_to_zero_one {A S : ℕ}
    (hA : 1 ≤ A) (hAS : A < S) (h_cop : Nat.Coprime A S) :
    (∃ r₀ : ℕ, rotateWordLeft r₀ (mechList S A) = mechWordList A S 0) ∧
    (∃ r₁ : ℕ, rotateWordLeft r₁ (mechWordList A S 0) = mechWordList A S 1) := by
  have hS1 : 1 ≤ S := by omega
  constructor
  · obtain ⟨r₀, _, hr₀_mod, _⟩ := exists_unique_carry_index hS1 h_cop.symm
    refine ⟨r₀, ?_⟩
    rw [mechList_eq_mechWordList hA hAS]
    apply rotateWordLeft_mechWordList_mod hS1 (mechWordList A S 0) (by simp [mechWordList])
    intro k hk
    simp only [mechWordList, List.getElem_map, List.getElem_range]
    rw [decide_eq_decide]
    rw [isMechOne_iff_mod hA hAS.le (by omega) hk,
      isMechOne_iff_mod hA hAS.le (by omega) (Nat.mod_lt _ (by omega))]
    simp only [Nat.sub_zero, Nat.sub_self, add_zero]
    have h_cong : (((k + r₀) % S) * A) % S = (k * A + (S - 1)) % S := by
      have h1 : ((k + r₀) % S * A) ≡ (k + r₀) * A [MOD S] :=
        (Nat.mod_modEq (k + r₀) S).mul_right A
      have h2 : (k + r₀) * A = k * A + r₀ * A := by ring
      have h3 : k * A + r₀ * A ≡ k * A + (r₀ * A) % S [MOD S] :=
        Nat.ModEq.add_left (k * A) (Nat.mod_modEq (r₀ * A) S).symm
      rw [h1, h2, h3, hr₀_mod]
    rw [h_cong]
  · obtain ⟨r₁, _, hr₁⟩ := exists_cyclic_shift_one_zero hA hAS h_cop
    refine ⟨r₁, ?_⟩
    apply rotateWordLeft_mechWordList_mod hS1 (mechWordList A S 1) (by simp [mechWordList])
    intro k hk
    simp only [mechWordList, List.getElem_map, List.getElem_range]
    rw [decide_eq_decide]
    exact hr₁ k hk

private theorem mechWordList_zero_one_adjacent_swap {A S : ℕ}
    (hA : 1 ≤ A) (hAS : A < S) (h_cop : Nat.Coprime A S) :
    ∃ u v : List Bool,
      mechWordList A S 0 = u ++ [true, false] ++ v ∧
      mechWordList A S 1 = u ++ [false, true] ++ v := by
  obtain ⟨jStar, hjStar_mem, hjStar_mod, hjStar_uniq⟩ := exists_unique_carry_index hA h_cop
  have hjStar_lt : jStar < A := Finset.mem_range.mp hjStar_mem
  let p := mechPos A S 0 jStar
  have hp1_eq : p + 1 = mechPos A S 1 jStar := by
    dsimp [p]
    unfold mechPos
    simp only [succ_div_eq_ite hA, hjStar_mod, ↓reduceIte, add_zero]
  have hp1_lt : p + 1 < S := by
    rw [hp1_eq]
    exact mechPos_lt_S hA (by omega : 1 < S) hjStar_lt
  have hp_lt : p < S := by omega
  have h_mono0 := mechPos_strictMono hA hAS.le 0
  have h_mono1 := mechPos_strictMono hA hAS.le 1
  have h0_p : isMechOne A S 0 p := ⟨jStar, hjStar_lt, rfl⟩
  have h1_p1 : isMechOne A S 1 (p + 1) := ⟨jStar, hjStar_lt, hp1_eq.symm⟩
  have h0_p1_false : ¬ isMechOne A S 0 (p + 1) := by
    rintro ⟨j', hj'_lt, hj'_eq⟩
    have hj'_ne : j' ≠ jStar := by
      intro heq; subst heq; change p = p + 1 at hj'_eq; omega
    have hlt_or_gt : j' < jStar ∨ jStar + 1 ≤ j' := by omega
    rcases hlt_or_gt with hj_lt | hj_ge
    · have := h_mono0 hj_lt; change mechPos A S 0 j' < p at this; omega
    · have hge1 : mechPos A S 0 (jStar + 1) ≤ mechPos A S 0 j' := h_mono0.monotone hj_ge
      have hp2 : p + 2 ≤ mechPos A S 0 (jStar + 1) := by
        dsimp [p]; unfold mechPos
        have hp_dm : p * A + (A - 1) = jStar * S := by
          have := Nat.div_add_mod (jStar * S) A
          rw [Nat.mul_comm A _] at this
          change p * A + (jStar * S) % A = jStar * S at this
          rw [hjStar_mod] at this
          exact this
        have hnum : (p + 2) * A ≤ (jStar + 1) * S := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
          omega
        have hdiv := Nat.div_le_div_right (c := A) hnum
        rwa [Nat.mul_div_left (p + 2) (by omega)] at hdiv
      omega
  have h1_p_false : ¬ isMechOne A S 1 p := by
    rintro ⟨j', hj'_lt, hj'_eq⟩
    have hj'_ne : j' ≠ jStar := by
      intro heq; subst heq; omega
    have hj'_not_max : (j' * S) % A ≠ A - 1 := fun h =>
      hj'_ne (hjStar_uniq j' (Finset.mem_range.mpr hj'_lt) h)
    have hpos_eq : mechPos A S 1 j' = mechPos A S 0 j' := by
      unfold mechPos
      simp only [succ_div_eq_ite hA, hj'_not_max, ↓reduceIte, add_zero]
    rw [hpos_eq] at hj'_eq
    have hinj := h_mono0.injective (hj'_eq.trans rfl)
    exact hj'_ne hinj
  have h_other : ∀ k : ℕ, k ≠ p → k ≠ p + 1 → (isMechOne A S 1 k ↔ isMechOne A S 0 k) := by
    intro k hkp hkp1
    constructor
    · rintro ⟨j, hj_lt, rfl⟩
      have hj_ne : j ≠ jStar := by
        intro heq; subst heq; exact hkp1 hp1_eq.symm
      have hj_not_max : (j * S) % A ≠ A - 1 := fun h =>
        hj_ne (hjStar_uniq j (Finset.mem_range.mpr hj_lt) h)
      have hpos_eq : mechPos A S 1 j = mechPos A S 0 j := by
        unfold mechPos
        simp only [succ_div_eq_ite hA, hj_not_max, ↓reduceIte, add_zero]
      exact ⟨j, hj_lt, hpos_eq.symm⟩
    · rintro ⟨j, hj_lt, rfl⟩
      have hj_ne : j ≠ jStar := by
        intro heq; subst heq; exact hkp rfl
      have hj_not_max : (j * S) % A ≠ A - 1 := fun h =>
        hj_ne (hjStar_uniq j (Finset.mem_range.mpr hj_lt) h)
      have hpos_eq : mechPos A S 1 j = mechPos A S 0 j := by
        unfold mechPos
        simp only [succ_div_eq_ite hA, hj_not_max, ↓reduceIte, add_zero]
      exact ⟨j, hj_lt, hpos_eq⟩
  let u := (mechWordList A S 0).take p
  let v := (mechWordList A S 0).drop (p + 2)
  have hu_len : u.length = p := by
    dsimp [u]; rw [List.length_take, show (mechWordList A S 0).length = S by simp [mechWordList]]
    omega
  have hv_len : v.length = S - (p + 2) := by
    dsimp [v]; rw [List.length_drop, show (mechWordList A S 0).length = S by simp [mechWordList]]
  refine ⟨u, v, ?_, ?_⟩
  · apply List.ext_getElem
    · simp only [mechWordList, List.length_map, List.length_range, List.length_append,
        List.length_cons, List.length_nil, hu_len, hv_len]
      omega
    · intro k hk1 hk2
      have hk : k < S := by simpa [mechWordList] using hk1
      simp only [List.append_assoc]
      by_cases hk_lt : k < p
      · have hk_u : k < u.length := by rw [hu_len]; exact hk_lt
        rw [List.getElem_append_left hk_u]
        simp [u]
      · have hge_u : u.length ≤ k := by rw [hu_len]; omega
        rw [List.getElem_append_right hge_u]
        by_cases hkp : k = p
        · subst hkp
          have h0_sub : p - u.length = 0 := by rw [hu_len]; omega
          simp [h0_sub, mechWordList, h0_p]
        · by_cases hkp1 : k = p + 1
          · subst hkp1
            have hksub : p + 1 - u.length = 1 := by rw [hu_len]; omega
            simp [hksub, mechWordList, h0_p1_false]
          · symm
            have hlt_rhs : k - u.length < ([true, false] ++ v).length := by
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega
            change ([true, false] ++ v)[k - u.length]'hlt_rhs = (mechWordList A S 0)[k]'hk1
            rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
            simp only [List.length_cons, List.length_nil]
            dsimp [v]
            rw [List.getElem_drop]
            congr 1
            omega
  · apply List.ext_getElem
    · simp only [mechWordList, List.length_map, List.length_range, List.length_append,
        List.length_cons, List.length_nil, hu_len, hv_len]
      omega
    · intro k hk1 hk2
      have hk : k < S := by simpa [mechWordList] using hk1
      simp only [List.append_assoc]
      by_cases hk_lt : k < p
      · have hk_u : k < u.length := by rw [hu_len]; exact hk_lt
        rw [List.getElem_append_left hk_u]
        dsimp [u]
        rw [List.getElem_take]
        simp only [mechWordList, List.getElem_map, List.getElem_range]
        rw [decide_eq_decide]
        exact h_other k (by omega) (by omega)
      · have hge_u : u.length ≤ k := by rw [hu_len]; omega
        rw [List.getElem_append_right hge_u]
        have hkp_sub : k - u.length = k - p := by rw [hu_len]
        by_cases hkp : k = p
        · subst hkp
          have h0_sub : p - u.length = 0 := by rw [hu_len]; omega
          simp [h0_sub, mechWordList, h1_p_false]
        · by_cases hkp1 : k = p + 1
          · subst hkp1
            have hksub : p + 1 - u.length = 1 := by rw [hu_len]; omega
            simp [hksub, mechWordList, h1_p1]
          · symm
            have hlt_rhs : k - u.length < ([false, true] ++ v).length := by
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega
            change ([false, true] ++ v)[k - u.length]'hlt_rhs = (mechWordList A S 1)[k]'hk1
            rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
            simp only [List.length_cons, List.length_nil]
            dsimp [v]
            rw [List.getElem_drop]
            have hidx : p + 2 + (k - u.length - 2) = k := by omega
            simp only [mechWordList, List.getElem_map, List.getElem_range, hidx]
            rw [decide_eq_decide]
            exact (h_other k hkp hkp1).symm

private theorem shortcutOnes_mechWordList {A S c : ℕ} (hA : 1 ≤ A) (hAS : A ≤ S) (hc : c < S) :
    shortcutOnes (mechWordList A S c) = A := by
  have hcount : ∀ l : List Bool, shortcutOnes l = l.count true := by
    intro l
    induction l with
    | nil => simp [shortcutOnes]
    | cons x xs ih =>
      cases x
      · simp [shortcutOnes, ih]
      · simp [shortcutOnes, ih]; omega
  have hcount_map : ∀ l : List ℕ,
      (l.map fun k => decide (isMechOne A S c k)).count true =
        (l.filter fun k => decide (isMechOne A S c k)).length := by
    intro l
    induction l with
    | nil => simp
    | cons y ys ih =>
      by_cases hy : isMechOne A S c y
      · simp [hy, ih]
      · simp [hy, ih]
  rw [hcount, mechWordList, hcount_map]
  have h_mono := mechPos_strictMono hA hAS c
  have hcard : ((List.range S).filter (fun k => decide (isMechOne A S c k))).length = A := by
    have hnodup : ((List.range S).filter (fun k => decide (isMechOne A S c k))).Nodup :=
      List.Nodup.filter _ List.nodup_range
    rw [← List.toFinset_card_of_nodup hnodup]
    have hset : ((List.range S).filter (fun k => decide (isMechOne A S c k))).toFinset =
        (Finset.range A).image (mechPos A S c) := by
      ext k
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
        Finset.mem_image, Finset.mem_range]
      unfold isMechOne
      constructor
      · rintro ⟨_, j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨mechPos_lt_S hA hc hj, j, hj, rfl⟩
    rw [hset, Finset.card_image_of_injective _ h_mono.injective, Finset.card_range]
  exact hcard

/-- **Universal Balanced `(2, b, 1)` Coprimality (`gcd(2^S - b^A, C_{2,b}(w)) = 1`):**
For **every** odd multiplier `b`, **every** primitive mechanical word `w_mech(A, S)`
(`1 ≤ A < S`, `Nat.Coprime A S`), and **every** cyclic rotation `w = rotateWordLeft r (mechList S A)`,
the denominator `2^S - b^A` and generalized Horner drift `C_{2,b}(w)` are coprime in `ℤ`
(showing that the unique rational periodic point `C_{2,b}(w) / (2^S - b^A)` is always in
lowest terms, connecting directly to Lagarias's reduced rational cycle formulation). -/
-- [Manuscript: Section 6, Theorem 6.7(1) (thm:balanced-2b-class)]
theorem balanced_two_b_drift_coprime
    (b A S : ℕ) (hb_odd : Odd b)
    (hA : 1 ≤ A) (hAS : A < S) (h_cop : Nat.Coprime A S) (r : ℕ) :
    let w := rotateWordLeft r (mechList S A)
    Int.gcd ((2 : ℤ) ^ S - (b : ℤ) ^ A) (genHornerDrift (2 : ℤ) (b : ℤ) w) = 1 ∧
    IsCoprime ((2 : ℤ) ^ S - (b : ℤ) ^ A) (genHornerDrift (2 : ℤ) (b : ℤ) w) := by
  intro w
  set D : ℤ := (2 : ℤ) ^ S - (b : ℤ) ^ A
  set g : ℕ := Int.gcd D (genHornerDrift (2 : ℤ) (b : ℤ) w)
  have hg_D : (g : ℤ) ∣ D := Int.gcd_dvd_left _ _
  have hg_w : (g : ℤ) ∣ genHornerDrift (2 : ℤ) (b : ℤ) w := Int.gcd_dvd_right _ _
  have hm_len : (mechList S A).length = S := by simp [mechList]
  have hm_ones : shortcutOnes (mechList S A) = A := by
    rw [mechList_eq_mechWordList hA hAS]
    exact shortcutOnes_mechWordList hA hAS.le (by omega)
  have hD_m : (g : ℤ) ∣ ((2 : ℤ) ^ (mechList S A).length - (b : ℤ) ^ shortcutOnes (mechList S A)) := by
    rw [hm_len, hm_ones]
    exact hg_D
  have hg_m : (g : ℤ) ∣ genHornerDrift (2 : ℤ) (b : ℤ) (mechList S A) := by
    exact (dvd_genHornerDrift_rotateWordLeft_iff hb_odd r (mechList S A)
      (by rw [hm_len]; omega) (by rw [hm_ones]; exact hA) hD_m).mp hg_w
  obtain ⟨⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩⟩ := exists_rotations_mechList_to_zero_one hA hAS h_cop
  have hg_0 : (g : ℤ) ∣ genHornerDrift (2 : ℤ) (b : ℤ) (mechWordList A S 0) := by
    rw [← hr₀]
    exact (dvd_genHornerDrift_rotateWordLeft_iff hb_odd r₀ (mechList S A)
      (by rw [hm_len]; omega) (by rw [hm_ones]; exact hA) hD_m).mpr hg_m
  have hm0_len : (mechWordList A S 0).length = S := by simp [mechWordList]
  have hm0_ones : shortcutOnes (mechWordList A S 0) = A :=
    shortcutOnes_mechWordList hA hAS.le (by omega)
  have hD_m0 : (g : ℤ) ∣ ((2 : ℤ) ^ (mechWordList A S 0).length -
      (b : ℤ) ^ shortcutOnes (mechWordList A S 0)) := by
    rw [hm0_len, hm0_ones]
    exact hg_D
  have hg_1 : (g : ℤ) ∣ genHornerDrift (2 : ℤ) (b : ℤ) (mechWordList A S 1) := by
    rw [← hr₁]
    exact (dvd_genHornerDrift_rotateWordLeft_iff hb_odd r₁ (mechWordList A S 0)
      (by rw [hm0_len]; omega) (by rw [hm0_ones]; exact hA) hD_m0).mpr hg_0
  obtain ⟨u, v, hu0, hu1⟩ := mechWordList_zero_one_adjacent_swap hA hAS h_cop
  have hdiff : genHornerDrift (2 : ℤ) (b : ℤ) (mechWordList A S 1) -
      genHornerDrift (2 : ℤ) (b : ℤ) (mechWordList A S 0) =
      (2 : ℤ) ^ u.length * (b : ℤ) ^ shortcutOnes v := by
    rw [hu0, hu1]
    simpa using genHornerDrift_adjacent_swap (2 : ℤ) (b : ℤ) u v
  have hg_pow : (g : ℤ) ∣ (2 : ℤ) ^ u.length * (b : ℤ) ^ shortcutOnes v := by
    rw [← hdiff]
    exact dvd_sub hg_1 hg_0
  obtain ⟨hcop2, hcopb⟩ := isCoprime_two_b_of_dvd_den hb_odd (by omega : 1 ≤ S) hA hg_D
  have hcop_pow : IsCoprime ((2 : ℤ) ^ u.length * (b : ℤ) ^ shortcutOnes v) (g : ℤ) :=
    (hcop2.pow_left).mul_left (hcopb.pow_left)
  obtain ⟨q, hq⟩ := hg_pow
  rcases hcop_pow.symm with ⟨u', v', huv'⟩
  have h1 : (g : ℤ) * (u' + v' * q) = 1 := by
    rw [hq] at huv'
    linarith
  have hg_eq1 : g = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  refine ⟨hg_eq1, ?_⟩
  refine ⟨Int.gcdA D (genHornerDrift (2 : ℤ) (b : ℤ) w),
    Int.gcdB D (genHornerDrift (2 : ℤ) (b : ℤ) w), ?_⟩
  have hbez := Int.gcd_eq_gcd_ab D (genHornerDrift (2 : ℤ) (b : ℤ) w)
  change (g : ℤ) = _ at hbez
  calc Int.gcdA D (genHornerDrift (2 : ℤ) (b : ℤ) w) * D +
        Int.gcdB D (genHornerDrift (2 : ℤ) (b : ℤ) w) * genHornerDrift (2 : ℤ) (b : ℤ) w
      = D * Int.gcdA D (genHornerDrift (2 : ℤ) (b : ℤ) w) +
          genHornerDrift (2 : ℤ) (b : ℤ) w * Int.gcdB D (genHornerDrift (2 : ℤ) (b : ℤ) w) := by ring
    _ = (g : ℤ) := hbez.symm
    _ = 1 := by rw [hg_eq1]; norm_num

end CollatzAnalytic.AffineCycleSharpness

#print axioms CollatzAnalytic.AffineCycleSharpness.three_x_plus_five_synchronous_sharpness
#print axioms CollatzAnalytic.AffineCycleSharpness.five_x_plus_one_real_cycles
#print axioms CollatzAnalytic.AffineCycleSharpness.three_x_minus_one_spread_two_cycle
#print axioms CollatzAnalytic.AffineCycleSharpness.two_pow_sub_odd_pow_eq_one_iff
#print axioms CollatzAnalytic.AffineCycleSharpness.balanced_two_b_cycle_classification
#print axioms CollatzAnalytic.AffineCycleSharpness.no_balanced_cycle_of_non_mersenne_odd
#print axioms CollatzAnalytic.AffineCycleSharpness.five_x_plus_one_no_balanced_cycle
#print axioms CollatzAnalytic.AffineCycleSharpness.balanced_two_b_drift_coprime
