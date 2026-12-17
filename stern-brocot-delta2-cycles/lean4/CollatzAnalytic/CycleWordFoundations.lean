/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoSwapCutRotation
import CollatzAnalytic.SturmianDiscrepancyCycles

/-!
# Shared Cycle Word, Shortcut Orbit & Arithmetic Foundations (`CycleWordFoundations`)

Centralises reusable definitions and helper lemmas previously duplicated across
`CollatzAnalytic` and `CollatzSynthesis`:
1. Shortcut Collatz map (`shortcutStep`, `iterShortcut`, `parityVec`) and periodic orbit lemmas.
2. Block word equations (`list_block_eq`, `seg_pow_min_le_max`, `periodic_shift_eq_mod`,
   `wordAt_append_middle`).
3. Cyclic rotation and `bitAt` / `List` indexing lemmas (`rotateWordLeft_shortcutOnes`,
   `rotateWordLeft_length_append`, `rotateWordLeft_nil`, `rotateWordLeft_self_len`,
   `bitAt_eq_wordAt_mod`, `bitAt_add_len`, `list_getElem!_eq_wordAt`, `list_getElem?_eq_bitAt`).
4. Block repetition (`repeatBlock`, `repeatBlock_length`, `repeatBlock_add`,
   `repeatBlock_shortcutOnes`, `repeatBlock_succ_right`).
5. Modular arithmetic (`three_pow_mod_two`, `two_pow_sub_three_pow_odd`,
   `two_pow_sub_three_pow_int_odd`, `two_pow_lt_two_pow`) and `List.foldl` extrema bounds.
-/

namespace CollatzAnalytic.CycleWordFoundations

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.SturmianDiscrepancyCycles

/-! ## 1. Shortcut Collatz Orbit & Parity Word Basics -/

/-- Compressed shortcut Collatz map `T(n)`. -/
def shortcutStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Iterated shortcut map `T^[t](x)`. -/
def iterShortcut : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x => iterShortcut t (shortcutStep x)

/-- Parity word read along `t` shortcut steps starting from `x`. -/
def parityVec : ℕ → ℕ → List Bool
  | 0, _ => []
  | t + 1, x => (x % 2 == 1) :: parityVec t (shortcutStep x)

theorem iterShortcut_add (a b x : ℕ) :
    iterShortcut (a + b) x = iterShortcut b (iterShortcut a x) := by
  induction a generalizing x with
  | zero => simp [iterShortcut]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (shortcutStep x)

theorem iterShortcut_succ_right (t y : ℕ) :
    iterShortcut (t + 1) y = shortcutStep (iterShortcut t y) := by
  rw [iterShortcut_add]; rfl

theorem parityVec_add (a b x : ℕ) :
    parityVec (a + b) x = parityVec a x ++ parityVec b (iterShortcut a x) := by
  induction a generalizing x with
  | zero => simp [parityVec, iterShortcut]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [parityVec, iterShortcut, List.cons_append]
    rw [ih (shortcutStep x)]

theorem parityVec_length (t x : ℕ) : (parityVec t x).length = t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp [parityVec, ih]

theorem parityVec_add_one (t y : ℕ) :
    parityVec (t + 1) y = parityVec t y ++ [iterShortcut t y % 2 == 1] := by
  rw [parityVec_add]; rfl

theorem parityVec_add_two (t y : ℕ) :
    parityVec (t + 2) y =
      parityVec t y ++ [iterShortcut t y % 2 == 1, iterShortcut (t + 1) y % 2 == 1] := by
  rw [parityVec_add, iterShortcut_succ_right]; rfl

/-- Two starting points whose orbits have the same parities for `t` steps read the same word. -/
theorem parityVec_congr {a b : ℕ} :
    ∀ t : ℕ, (∀ s < t, iterShortcut s a % 2 = iterShortcut s b % 2) →
      parityVec t a = parityVec t b
  | 0, _ => rfl
  | t + 1, h => by
    rw [parityVec_add_one, parityVec_add_one, parityVec_congr t (fun s hs => h s (by omega)),
      h t (by omega)]

theorem iterShortcut_pos {x₀ : ℕ} (hx : 1 ≤ x₀) : ∀ t : ℕ, 1 ≤ iterShortcut t x₀
  | 0 => hx
  | t + 1 => iterShortcut_pos (by unfold shortcutStep; split <;> omega) t

theorem iterShortcut_periodic_add {S x₀ : ℕ} (hcyc : iterShortcut S x₀ = x₀) :
    ∀ k : ℕ, iterShortcut (k + S) x₀ = iterShortcut k x₀ := by
  intro k
  rw [Nat.add_comm, iterShortcut_add, hcyc]

theorem iterShortcut_periodic_mod {S x₀ : ℕ} (hcyc : iterShortcut S x₀ = x₀) :
    ∀ k : ℕ, iterShortcut k x₀ = iterShortcut (k % S) x₀ := by
  intro k
  have hper := iterShortcut_periodic_add hcyc
  have hmul : ∀ q r : ℕ, iterShortcut (r + q * S) x₀ = iterShortcut r x₀ := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  have hdm : k % S + k / S * S = k := by
    rw [mul_comm]; exact Nat.mod_add_div k S
  calc iterShortcut k x₀
      = iterShortcut (k % S + k / S * S) x₀ := by rw [hdm]
    _ = iterShortcut (k % S) x₀ := hmul (k / S) (k % S)

theorem isCollatzStep_shortcutStep (n : ℕ) :
    IsCollatzStep (n % 2 == 1) n (shortcutStep n) := by
  unfold IsCollatzStep shortcutStep
  by_cases he : n % 2 = 0
  · have hf : (n % 2 == 1) = false := by simp [he]
    rw [hf]
    simp only [Bool.false_eq_true, ↓reduceIte, he]
    exact ⟨⟨n / 2, by omega⟩, by omega⟩
  · have ht : (n % 2 == 1) = true := by simp; omega
    rw [ht]
    simp only [↓reduceIte, he]
    exact ⟨⟨n / 2, by omega⟩, by omega⟩

theorem wordAt_parityVec (t x : ℕ) :
    ∀ k < t, wordAt (parityVec t x) k = (iterShortcut k x % 2 == 1) := by
  induction t generalizing x with
  | zero => intro k hk; omega
  | succ t ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      have hk' : k < t := by omega
      simpa [parityVec, wordAt, iterShortcut] using ih (shortcutStep x) k hk'

theorem parityVec_shortcut_diophantine (t x : ℕ) :
    2 ^ t * iterShortcut t x =
      3 ^ shortcutOnes (parityVec t x) * x + shortcutWordDrift (parityVec t x) := by
  have hstep : ∀ k < t,
      IsCollatzStep (wordAt (parityVec t x) k) (iterShortcut k x) (iterShortcut (k + 1) x) := by
    intro k hk
    rw [wordAt_parityVec t x k hk, iterShortcut_succ_right]
    exact isCollatzStep_shortcutStep (iterShortcut k x)
  have hblk := collatz_block_eq_wordC t (wordAt (parityVec t x)) (fun k => iterShortcut k x) hstep
  have hlen : (parityVec t x).length = t := parityVec_length t x
  have h1 := onesTotal_eq_shortcutOnes (parityVec t x)
  have h2 := wordC_eq_shortcutWordDrift (parityVec t x)
  rw [hlen] at h1 h2
  rw [h1, h2] at hblk
  exact hblk

theorem primitive_cycle_orbit_injOn {S x₀ : ℕ}
    (hcyc : iterShortcut S x₀ = x₀)
    (hprim : ∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) :
    Set.InjOn (fun t => iterShortcut t x₀) (Finset.range S : Set ℕ) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have ht1 : t₁ < S := Finset.mem_range.mp ht₁
  have ht2 : t₂ < S := Finset.mem_range.mp ht₂
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exfalso
    have hpush := congrArg (iterShortcut (S - t₁)) heq
    have hl : iterShortcut (S - t₁) (iterShortcut t₁ x₀) = x₀ := by
      rw [← iterShortcut_add, show t₁ + (S - t₁) = S by omega, hcyc]
    have hr : iterShortcut (S - t₁) (iterShortcut t₂ x₀) = iterShortcut (t₂ - t₁) x₀ := by
      rw [← iterShortcut_add, show t₂ + (S - t₁) = (t₂ - t₁) + S by omega,
        iterShortcut_periodic_add hcyc]
    rw [hl, hr] at hpush
    exact hprim (t₂ - t₁) (by omega) (by omega) hpush.symm
  · rfl
  · exfalso
    have hpush := congrArg (iterShortcut (S - t₂)) heq
    have hl : iterShortcut (S - t₂) (iterShortcut t₁ x₀) = iterShortcut (t₁ - t₂) x₀ := by
      rw [← iterShortcut_add, show t₁ + (S - t₂) = (t₁ - t₂) + S by omega,
        iterShortcut_periodic_add hcyc]
    have hr : iterShortcut (S - t₂) (iterShortcut t₂ x₀) = x₀ := by
      rw [← iterShortcut_add, show t₂ + (S - t₂) = S by omega, hcyc]
    rw [hl, hr] at hpush
    exact hprim (t₁ - t₂) (by omega) (by omega) hpush

/-! ## 2. Periodic Shifts & Block Word Equations -/

theorem periodic_shift_eq_mod {S : ℕ} (x : ℕ → ℕ) (hx_per : ∀ k, x (k + S) = x k) (k : ℕ) :
    x k = x (k % S) := by
  have hper_mul : ∀ q r : ℕ, x (r + q * S) = x r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show r + (q + 1) * S = (r + q * S) + S by ring, hx_per, ih]
  conv_lhs => rw [← Nat.mod_add_div k S, Nat.mul_comm S (k / S)]
  exact hper_mul (k / S) (k % S)

theorem list_block_eq (B : List Bool) (x : ℕ → ℕ)
    (hstep : ∀ k < B.length, IsCollatzStep (wordAt B k) (x k) (x (k + 1))) :
    (2 : ℤ) ^ B.length * (x B.length : ℤ) =
      (3 : ℤ) ^ shortcutOnes B * (x 0 : ℤ) + (shortcutWordDrift B : ℤ) := by
  have h := collatz_block_eq_wordC B.length (wordAt B) x hstep
  rw [onesTotal_eq_shortcutOnes B, wordC_eq_shortcutWordDrift B] at h
  exact_mod_cast h

theorem seg_pow_min_le_max {w : List Bool} {y : ℕ → ℕ}
    (hstep : ∀ k < w.length, IsCollatzStep (wordAt w k) (y k) (y (k + 1))) :
    3 ^ shortcutOnes w * y 0 ≤ 2 ^ w.length * y w.length := by
  induction w generalizing y with
  | nil => simp [shortcutOnes]
  | cons hd tl ih =>
    have hstep_tl : ∀ k < tl.length, IsCollatzStep (wordAt tl k) (y (k + 1)) (y (k + 1 + 1)) := by
      intro k hk
      simpa [wordAt] using hstep (k + 1) (by simp only [List.length_cons]; omega)
    have ih_tl := ih hstep_tl
    have h0 := hstep 0 (by simp)
    cases hd
    · simp only [wordAt, IsCollatzStep, Bool.false_eq_true, ↓reduceIte] at h0
      have h0eq : 2 * y 1 = y 0 := h0.2
      simp only [List.length_cons, shortcutOnes, Bool.false_eq_true, ↓reduceIte, zero_add,
        pow_succ]
      calc 3 ^ shortcutOnes tl * y 0
          = 3 ^ shortcutOnes tl * (2 * y 1) := by rw [h0eq]
        _ = 2 * (3 ^ shortcutOnes tl * y 1) := by ring
        _ ≤ 2 * (2 ^ tl.length * y (tl.length + 1)) := Nat.mul_le_mul_left 2 ih_tl
        _ = 2 ^ tl.length * 2 * y (tl.length + 1) := by ring
    · simp only [wordAt, IsCollatzStep, ↓reduceIte] at h0
      have h0eq : 2 * y 1 = 3 * y 0 + 1 := h0.2
      simp only [List.length_cons, shortcutOnes, ↓reduceIte, Nat.add_comm 1 (shortcutOnes tl),
        pow_succ]
      have hmul3 : 3 * y 0 ≤ 2 * y 1 := by omega
      calc (3 ^ shortcutOnes tl * 3) * y 0
          = 3 ^ shortcutOnes tl * (3 * y 0) := by ring
        _ ≤ 3 ^ shortcutOnes tl * (2 * y 1) := Nat.mul_le_mul_left _ hmul3
        _ = 2 * (3 ^ shortcutOnes tl * y 1) := by ring
        _ ≤ 2 * (2 ^ tl.length * y (tl.length + 1)) := Nat.mul_le_mul_left 2 ih_tl
        _ = 2 ^ tl.length * 2 * y (tl.length + 1) := by ring

theorem wordAt_append_middle (pref u suf : List Bool) {k : ℕ} (hk : k < u.length) :
    wordAt (pref ++ u ++ suf) (pref.length + k) = wordAt u k := by
  rw [List.append_assoc, wordAt_append_ge (by omega),
    show pref.length + k - pref.length = k by omega, wordAt_append_lt hk]

/-! ## 3. Cyclic Rotation, `bitAt`, and `List` Indexing -/

theorem rotateWordLeft_nil : ∀ r : ℕ, rotateWordLeft r [] = []
  | 0 => rfl
  | r + 1 => by simp [rotateWordLeft, rotateWordLeft1, rotateWordLeft_nil r]

theorem rotateWordLeft_shortcutOnes (r : ℕ) (w : List Bool) :
    shortcutOnes (rotateWordLeft r w) = shortcutOnes w := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    simp only [rotateWordLeft]
    rw [ih, shortcutOnes_rotateWordLeft1]

theorem rotateWordLeft_length_append (u v : List Bool) :
    rotateWordLeft u.length (u ++ v) = v ++ u := by
  induction u generalizing v with
  | nil => simp [rotateWordLeft]
  | cons x xs ih =>
    simp only [List.length_cons, rotateWordLeft, rotateWordLeft1, List.cons_append,
      List.append_assoc]
    simpa [List.append_assoc] using ih (v ++ [x])

theorem rotateWordLeft_self_len (w : List Bool) :
    rotateWordLeft w.length w = w := by
  simpa using rotateWordLeft_length_append w []

theorem bitAt_eq_wordAt_mod {w : List Bool} (hw : 1 ≤ w.length) (r : ℕ) :
    bitAt w r = wordAt w (r % w.length) := by
  unfold bitAt
  have hlen : 0 < (rotateWordLeft r w).length := by
    rw [rotateWordLeft_length]; omega
  cases hrot : rotateWordLeft r w with
  | nil => rw [hrot] at hlen; simp at hlen
  | cons b bs =>
    have hw0 : wordAt (rotateWordLeft r w) 0 = b := by rw [hrot]; rfl
    have hwa := wordAt_rotateWordLeft r (w := w) (i := 0) (by omega)
    rw [Nat.zero_add] at hwa
    simpa [List.headD, ← hwa] using hw0.symm

theorem bitAt_add_len (w : List Bool) (k : ℕ) :
    bitAt w (k + w.length) = bitAt w k := by
  by_cases hw : w.length = 0
  · have hnil : w = [] := List.eq_nil_of_length_eq_zero hw
    subst hnil
    simp [bitAt]
  · rw [bitAt_eq_wordAt_mod (by omega), bitAt_eq_wordAt_mod (by omega), Nat.add_mod_right]

theorem list_getElem!_eq_wordAt {l : List Bool} {i : ℕ} (hi : i < l.length) :
    l[i]! = wordAt l i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < bs.length := by simp at hi; omega
      simpa [wordAt] using ih hi'

theorem list_getElem?_eq_bitAt :
    ∀ (r : ℕ) (u : List Bool), r < u.length → u[r]? = some (bitAt u r)
  | 0, [], hr => by simp at hr
  | 0, _ :: _, _ => rfl
  | r + 1, [], hr => by simp at hr
  | r + 1, b :: bs, hr => by
    have hlt : r < bs.length := by simp at hr; omega
    have ih := list_getElem?_eq_bitAt r (bs ++ [b]) (by simp; omega)
    rw [List.getElem?_cons_succ, ← List.getElem?_append_left hlt, ih]
    rfl

/-! ## 4. Repeated Blocks (`repeatBlock`) -/

/-- Concatenate `n` copies of a parity block `B : List Bool`. -/
def repeatBlock (B : List Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => B ++ repeatBlock B n

theorem repeatBlock_length (B : List Bool) (n : ℕ) :
    (repeatBlock B n).length = n * B.length := by
  induction n with
  | zero => simp [repeatBlock]
  | succ n ih =>
    simp only [repeatBlock, List.length_append, ih, Nat.succ_mul, Nat.add_comm B.length]

theorem repeatBlock_shortcutOnes (B : List Bool) (n : ℕ) :
    shortcutOnes (repeatBlock B n) = n * shortcutOnes B := by
  induction n with
  | zero => simp [repeatBlock, shortcutOnes]
  | succ n ih =>
    simp only [repeatBlock, shortcutOnes_append, ih, Nat.succ_mul, Nat.add_comm (shortcutOnes B)]

theorem repeatBlock_add (B : List Bool) (a b : ℕ) :
    repeatBlock B (a + b) = repeatBlock B a ++ repeatBlock B b := by
  induction a with
  | zero => simp [repeatBlock]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [repeatBlock, ih, List.append_assoc]

theorem repeatBlock_succ_right (B : List Bool) (n : ℕ) :
    repeatBlock B (n + 1) = repeatBlock B n ++ B := by
  simpa [repeatBlock] using repeatBlock_add B n 1

/-! ## 5. Modular Parity & `List.foldl` Extrema Bounds -/

export CollatzLean (three_pow_mod_two two_pow_ne_three_pow two_pow_ne_three_pow_of_rhs_pos)

theorem three_pow_int_mod_two (k : ℕ) : (3 : ℤ) ^ k % 2 = 1 := by
  exact_mod_cast three_pow_mod_two k

theorem two_pow_int_ne_three_pow {a b : ℕ} (ha : 1 ≤ a) : (2 : ℤ) ^ a ≠ (3 : ℤ) ^ b := by
  intro heq
  exact two_pow_ne_three_pow ha (by exact_mod_cast heq)

theorem two_pow_real_ne_three_pow {P m : ℕ} (hP : 1 ≤ P) : (2 : ℝ) ^ P ≠ (3 : ℝ) ^ m := by
  intro heq
  exact two_pow_ne_three_pow hP (by exact_mod_cast heq)

theorem iterShortcut_mul_period_add {S x r : ℕ} (hcyc : iterShortcut S x = x) :
    ∀ q : ℕ, iterShortcut (q * S + r) x = iterShortcut r x
  | 0 => by simp
  | q + 1 => by
      have hadd : (q + 1) * S + r = S + (q * S + r) := by ring
      rw [hadd, iterShortcut_add, hcyc]
      exact iterShortcut_mul_period_add hcyc q

theorem iterShortcut_mul_period {S x : ℕ} (hcyc : iterShortcut S x = x) (q : ℕ) :
    iterShortcut (q * S) x = x := by
  simpa [iterShortcut] using iterShortcut_mul_period_add (r := 0) hcyc q

theorem two_pow_sub_three_pow_odd {S A : ℕ} (hS : 1 ≤ S) (hlt : 3 ^ A < 2 ^ S) :
    (2 ^ S - 3 ^ A) % 2 = 1 := by
  have h2even : 2 ^ S % 2 = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hS
    simp [pow_succ]
  have h3odd := three_pow_mod_two A
  omega

theorem two_pow_sub_three_pow_int_odd {S A : ℕ} (hS : 1 ≤ S) :
    ((2 : ℤ) ^ S - (3 : ℤ) ^ A) % 2 ≠ 0 := by
  obtain ⟨S', rfl⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by omega⟩
  have h2even : ((2 : ℤ) ^ (S' + 1)) % 2 = 0 := by
    rw [pow_succ']
    omega
  have h3odd : ((3 : ℤ) ^ A) % 2 = 1 := by
    induction A with
    | zero => norm_num
    | succ a ih =>
      rw [pow_succ']
      omega
  omega

theorem two_pow_lt_two_pow {a b : ℕ} (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by omega) h

theorem foldl_max_ge_init (ls : List ℕ) (acc : ℕ) : acc ≤ ls.foldl max acc := by
  induction ls generalizing acc with
  | nil => exact le_refl acc
  | cons y ys ih =>
    rw [List.foldl_cons]
    exact le_trans (le_max_left acc y) (ih (max acc y))

theorem foldl_min_le_init (ls : List ℕ) (acc : ℕ) : ls.foldl min acc ≤ acc := by
  induction ls generalizing acc with
  | nil => exact le_refl acc
  | cons y ys ih =>
    rw [List.foldl_cons]
    exact le_trans (ih (min acc y)) (min_le_left acc y)

theorem foldl_max_ge_of_mem {l : List ℕ} {init x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htail
    · exact le_trans (le_max_right init x) (foldl_max_ge_init as (max init x))
    · exact ih htail

theorem foldl_min_le_of_mem {l : List ℕ} {init x : ℕ} (hx : x ∈ l) :
    l.foldl min init ≤ x := by
  induction l generalizing init with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htail
    · exact le_trans (foldl_min_le_init as (min init x)) (min_le_right init x)
    · exact ih htail

/-- Equal length-`k` `parityVec` prefixes force congruence modulo `2 ^ k`. -/
theorem parityVec_eq_imp_modEq : ∀ (k a b : ℕ), parityVec k a = parityVec k b → a ≡ b [MOD 2 ^ k] := by
  intro k
  induction k with
  | zero => intro a b _; rw [pow_zero]; exact Nat.modEq_one
  | succ k ih =>
    intro a b heq
    have hcons : (a % 2 == 1) :: parityVec k (shortcutStep a) =
        (b % 2 == 1) :: parityVec k (shortcutStep b) := heq
    have hhead : (a % 2 == 1) = (b % 2 == 1) := (List.cons.inj hcons).1
    have htail : parityVec k (shortcutStep a) = parityVec k (shortcutStep b) := (List.cons.inj hcons).2
    have hmod_step : shortcutStep a ≡ shortcutStep b [MOD 2 ^ k] := ih _ _ htail
    have hmod2 : a % 2 = b % 2 := by
      by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> simp_all
    have h2_step : 2 * shortcutStep a ≡ 2 * shortcutStep b [MOD 2 ^ (k + 1)] := by
      rw [Nat.ModEq, pow_succ', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmod_step]
    by_cases ha0 : a % 2 = 0
    · have hb0 : b % 2 = 0 := by omega
      have h1 : 2 * shortcutStep a = a := by unfold shortcutStep; simp only [ha0, ↓reduceIte]; omega
      have h2 : 2 * shortcutStep b = b := by unfold shortcutStep; simp only [hb0, ↓reduceIte]; omega
      simpa [h1, h2] using h2_step
    · have hb0 : b % 2 ≠ 0 := by omega
      have h1 : 2 * shortcutStep a = 3 * a + 1 := by unfold shortcutStep; simp only [ha0, ↓reduceIte]; omega
      have h2 : 2 * shortcutStep b = 3 * b + 1 := by unfold shortcutStep; simp only [hb0, ↓reduceIte]; omega
      rw [h1, h2] at h2_step
      have hcop : Nat.Coprime (2 ^ (k + 1)) 3 := Nat.Coprime.pow_left (k + 1) (by decide)
      rcases Nat.le_total a b with hab | hba
      · have hd1 : 2 ^ (k + 1) ∣ (3 * b + 1) - (3 * a + 1) :=
          (Nat.modEq_iff_dvd' (by omega)).mp h2_step
        have hd3 : 2 ^ (k + 1) ∣ 3 * (b - a) := by convert hd1 using 1; omega
        exact (Nat.modEq_iff_dvd' hab).mpr (hcop.dvd_of_dvd_mul_left hd3)
      · have hd1 : 2 ^ (k + 1) ∣ (3 * a + 1) - (3 * b + 1) :=
          (Nat.modEq_iff_dvd' (by omega)).mp h2_step.symm
        have hd3 : 2 ^ (k + 1) ∣ 3 * (a - b) := by convert hd1 using 1; omega
        exact ((Nat.modEq_iff_dvd' hba).mpr (hcop.dvd_of_dvd_mul_left hd3)).symm

/-- Modulo `3` residue of powers of `2`. -/
theorem pow_two_mod_three_ite (k : ℕ) :
    2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
        simp [hk, Nat.add_mod]

/-- Every `t`-step shortcut iterate satisfies `iterShortcut t n ≤ 2 ^ t * n`. -/
theorem iterShortcut_le_two_pow_mul (t n : ℕ) :
    iterShortcut t n ≤ 2 ^ t * n := by
  induction t with
  | zero => simp [iterShortcut]
  | succ t ih =>
      rw [iterShortcut_succ_right, pow_succ]
      have hstep_le : shortcutStep (iterShortcut t n) ≤ 2 * iterShortcut t n := by
        unfold shortcutStep
        split_ifs <;> omega
      calc
        shortcutStep (iterShortcut t n) ≤ 2 * iterShortcut t n := hstep_le
        _ ≤ 2 * (2 ^ t * n) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ t * 2 * n := by ring

end CollatzAnalytic.CycleWordFoundations
