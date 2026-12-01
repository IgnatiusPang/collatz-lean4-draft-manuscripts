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

end CollatzAnalytic.AffineCycleSharpness

#print axioms CollatzAnalytic.AffineCycleSharpness.three_x_plus_five_synchronous_sharpness
#print axioms CollatzAnalytic.AffineCycleSharpness.five_x_plus_one_real_cycles
#print axioms CollatzAnalytic.AffineCycleSharpness.three_x_minus_one_spread_two_cycle
