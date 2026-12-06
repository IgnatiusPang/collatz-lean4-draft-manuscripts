/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SynchronousBlockSubshiftClosure
import CollatzAnalytic.AffineSternBrocotCocycle

/-!
# General `k`-Ary Positive-Entropy Synchronous `{B₀, ..., B_{k-1}}^N` Subshift Closure

Generalizes `SynchronousBlockSubshiftClosure` from binary (`k = 2`) alphabets `{B₀, B₁}^N` to
**arbitrary `k`-ary block alphabets** `B : Fin k → List Bool` sharing uniform block length `P ≥ 1`
and ones-count `Q ≥ 1` (`3^Q < 2^P`) whenever the block drifts decompose as
`shortcutWordDrift (B i) = d₀ + 2^a * 3^b * m i` with span `m i ≤ M ≤ 2^P - 3^Q`:

1. **Multi-Block Algebraic Decomposition (`shortcutWordDrift_kBlocksWord_eq`, `weightedSelPoly_shift_identity`):**
   `C(W_B(s)) = d₀ * G_{P,Q}(N) + 2^a * 3^b * W_m(s)` and
   `2^P * W_m(R₁ s') - 3^Q * W_m(s') = m(i₀) * (2^(P N) - 3^(Q N))`.
2. **Minimum-Head Rotation & Strict Open-Interval Trap (`exists_min_rotation_of_nonconst`,
   `weightedSelPoly_rotate_ne_of_min_head`):**
   Rotating any `m`-non-constant selector `s` so a minimum-weight block sits at position `0`
   guarantees `0 < |W_m(R₁ s') - W_m(s')| < M * G_{P,Q}(N)`.
3. **General `k`-Ary Closure Theorems (`multi_block_synchronous_nonconst_no_integer_cycle`,
   `multi_block_synchronous_all_selectors_no_integer_cycle`):**
   Closes all `k^N` nonempty selectors whenever no base block realizes an integer cycle.
4. **High-Entropy Subshifts (`ternary_five_three_subshift_no_integer_cycle`,
   `high_entropy_seven_four_subshift_no_integer_cycle`):**
   - Ternary `(5, 3)` closure (`3^N` words, `M = 4 ≤ 5`, `h_top = log₂(3)/5`).
   - 13-ary `(7, 4)` closure (`13^N` words, `M = 46 ≤ 47`, `h_top = log₂(13)/7 > 1/2` bit/symbol).
-/

namespace CollatzAnalytic.MultiBlockSynchronousClosure

open CollatzLean
open CollatzAnalytic.LowSelfShiftSwapExclusion
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.AffineSternBrocotCocycle

/-! ## 1. Multi-Block Words, Rotations, and `weightedSelPoly` -/

/-- One-step left cyclic rotation on an arbitrary list `List α`. -/
def rotateListLeft1 {α : Type*} : List α → List α
  | [] => []
  | x :: xs => xs ++ [x]

/-- `r`-step left cyclic rotation on `List α`. -/
def rotateListLeft {α : Type*} : ℕ → List α → List α
  | 0, s => s
  | r + 1, s => rotateListLeft r (rotateListLeft1 s)

/-- Concatenation of `k`-ary block alphabet `B : Fin k → List Bool` along selector `s : List (Fin k)`. -/
def kBlocksWord {k : ℕ} (B : Fin k → List Bool) : List (Fin k) → List Bool
  | [] => []
  | i :: is => B i ++ kBlocksWord B is

/-- Weighted `k`-ary selector polynomial
`∑_{j} m(s[j]) * 2^(P * j) * 3^(Q * (N - 1 - j))`. -/
def weightedSelPoly {k : ℕ} (P Q : ℕ) (m : Fin k → ℕ) : List (Fin k) → ℕ
  | [] => 0
  | i :: is => m i * 3 ^ (Q * is.length) + 2 ^ P * weightedSelPoly P Q m is

theorem kBlocksWord_length {k : ℕ} (P : ℕ) (B : Fin k → List Bool)
    (hB : ∀ i, (B i).length = P) (s : List (Fin k)) :
    (kBlocksWord B s).length = P * s.length := by
  induction s with
  | nil => simp [kBlocksWord]
  | cons i is ih =>
    simp only [kBlocksWord, List.length_append, hB i, ih, List.length_cons]
    ring

theorem kBlocksWord_shortcutOnes {k : ℕ} (Q : ℕ) (B : Fin k → List Bool)
    (hB : ∀ i, shortcutOnes (B i) = Q) (s : List (Fin k)) :
    shortcutOnes (kBlocksWord B s) = Q * s.length := by
  induction s with
  | nil => simp [kBlocksWord, shortcutOnes]
  | cons i is ih =>
    simp only [kBlocksWord, shortcutOnes_append, hB i, ih, List.length_cons]
    ring

theorem kBlocksWord_append {k : ℕ} (B : Fin k → List Bool) (u v : List (Fin k)) :
    kBlocksWord B (u ++ v) = kBlocksWord B u ++ kBlocksWord B v := by
  induction u with
  | nil => rfl
  | cons i is ih => simp only [List.cons_append, kBlocksWord, ih, List.append_assoc]

theorem rotateListLeft1_length {α : Type*} (s : List α) :
    (rotateListLeft1 s).length = s.length := by
  cases s <;> simp [rotateListLeft1]

theorem rotateListLeft_length {α : Type*} (r : ℕ) (s : List α) :
    (rotateListLeft r s).length = s.length := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih => simp [rotateListLeft, ih, rotateListLeft1_length]

theorem rotateListLeft1_mem_iff {α : Type*} (x : α) (s : List α) :
    x ∈ rotateListLeft1 s ↔ x ∈ s := by
  cases s with
  | nil => simp [rotateListLeft1]
  | cons y ys => simp [rotateListLeft1, List.mem_cons]; tauto

private theorem rotateListLeft_mem_iff {α : Type*} (r : ℕ) (x : α) (s : List α) :
    x ∈ rotateListLeft r s ↔ x ∈ s := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih => simp [rotateListLeft, ih, rotateListLeft1_mem_iff]

/-! ## 2. Exact `shortcutWordDrift` Decomposition & Weighted Shift Identity -/

/-- **Exact `k`-Ary Drift Decomposition:**
if every block `B i` has length `P`, weight `Q`, and drift `d₀ + 2^a * 3^b * m i`, then
`shortcutWordDrift (kBlocksWord B s) = d₀ * geomPQ P Q s.length + 2^a * 3^b * weightedSelPoly P Q m s`. -/
theorem shortcutWordDrift_kBlocksWord_eq {k : ℕ} (P Q d₀ a b : ℕ)
    (B : Fin k → List Bool) (m : Fin k → ℕ)
    (h_len : ∀ i, (B i).length = P)
    (h_ones : ∀ i, shortcutOnes (B i) = Q)
    (h_drift : ∀ i, shortcutWordDrift (B i) = d₀ + 2 ^ a * 3 ^ b * m i)
    (s : List (Fin k)) :
    shortcutWordDrift (kBlocksWord B s) =
      d₀ * geomPQ P Q s.length + 2 ^ a * 3 ^ b * weightedSelPoly P Q m s := by
  induction s with
  | nil => simp [kBlocksWord, shortcutWordDrift, geomPQ, weightedSelPoly]
  | cons i is ih =>
    rw [kBlocksWord, shortcutWordDrift_append, kBlocksWord_shortcutOnes Q B h_ones is,
      h_len i, h_drift i, ih]
    simp only [List.length_cons, geomPQ, weightedSelPoly]
    ring

private theorem weightedSelPoly_append_single {k : ℕ} (P Q : ℕ) (m : Fin k → ℕ)
    (tail : List (Fin k)) (i : Fin k) :
    weightedSelPoly P Q m (tail ++ [i]) =
      3 ^ Q * weightedSelPoly P Q m tail + m i * 2 ^ (P * tail.length) := by
  induction tail with
  | nil => simp [weightedSelPoly]
  | cons x xs ih =>
    simp only [List.cons_append, weightedSelPoly, List.length_append, List.length_cons,
      List.length_nil, ih]
    have hpow3 : 3 ^ (Q * (xs.length + 1)) = 3 ^ Q * 3 ^ (Q * xs.length) := by
      rw [Nat.mul_succ, Nat.add_comm (Q * xs.length) Q, pow_add]
    have hpow2 : 2 ^ (P * (xs.length + 1)) = 2 ^ P * 2 ^ (P * xs.length) := by
      rw [Nat.mul_succ, Nat.add_comm (P * xs.length) P, pow_add]
    rw [hpow3, hpow2]
    ring

/-- **Weighted Selector Shift Identity:** rotating `i :: tail` by one block relates
`W_m(R₁(i :: tail)) - W_m(i :: tail)` directly to `m i * geomPQ P Q (tail.length + 1) - W_m(i :: tail)`. -/
theorem weightedSelPoly_shift_identity {k : ℕ} (P Q : ℕ) (m : Fin k → ℕ)
    (i : Fin k) (tail : List (Fin k)) :
    (2 : ℤ) ^ P * ((weightedSelPoly P Q m (rotateListLeft1 (i :: tail)) : ℤ) -
        (weightedSelPoly P Q m (i :: tail) : ℤ)) =
      ((2 : ℤ) ^ P - (3 : ℤ) ^ Q) *
        ((m i : ℤ) * (geomPQ P Q (tail.length + 1) : ℤ) -
          (weightedSelPoly P Q m (i :: tail) : ℤ)) := by
  simp only [rotateListLeft1]
  rw [weightedSelPoly_append_single]
  simp only [weightedSelPoly]
  have hd : ((2 : ℤ) ^ P - (3 : ℤ) ^ Q) * (geomPQ P Q (tail.length + 1) : ℤ) =
      (2 : ℤ) ^ (P * (tail.length + 1)) - (3 : ℤ) ^ (Q * (tail.length + 1)) := by
    induction tail.length with
    | zero => simp [geomPQ]
    | succ n ih =>
      rw [geomPQ, Nat.mul_succ, Nat.mul_succ]
      push_cast
      calc ((2 : ℤ) ^ P - (3 : ℤ) ^ Q) *
            ((3 : ℤ) ^ (Q * (n + 1)) + (2 : ℤ) ^ P * (geomPQ P Q (n + 1) : ℤ))
          = (2 : ℤ) ^ P * (((2 : ℤ) ^ P - (3 : ℤ) ^ Q) * (geomPQ P Q (n + 1) : ℤ)) +
              (3 : ℤ) ^ (Q * (n + 1)) * ((2 : ℤ) ^ P - (3 : ℤ) ^ Q) := by ring
        _ = (2 : ℤ) ^ P * ((2 : ℤ) ^ (P * (n + 1)) - (3 : ℤ) ^ (Q * (n + 1))) +
              (3 : ℤ) ^ (Q * (n + 1)) * ((2 : ℤ) ^ P - (3 : ℤ) ^ Q) := by rw [ih]
        _ = (2 : ℤ) ^ (P * (n + 1) + P) - (3 : ℤ) ^ (Q * (n + 1) + Q) := by
            rw [pow_add, pow_add]; ring
  have h1 : (2 : ℤ) ^ P * ((3 : ℤ) ^ Q * (weightedSelPoly P Q m tail : ℤ) +
        (m i : ℤ) * (2 : ℤ) ^ (P * tail.length)) -
      (3 : ℤ) ^ Q * ((m i : ℤ) * (3 : ℤ) ^ (Q * tail.length) +
        (2 : ℤ) ^ P * (weightedSelPoly P Q m tail : ℤ)) =
      (m i : ℤ) * ((2 : ℤ) ^ (P * (tail.length + 1)) - (3 : ℤ) ^ (Q * (tail.length + 1))) := by
    rw [Nat.mul_succ, Nat.mul_succ, pow_add, pow_add]
    ring
  rw [← hd] at h1
  push_cast
  linarith

theorem weightedSelPoly_le_mul_geom {k : ℕ} (P Q M : ℕ) (m : Fin k → ℕ)
    (s : List (Fin k)) (hle : ∀ x ∈ s, m x ≤ M) :
    weightedSelPoly P Q m s ≤ M * geomPQ P Q s.length := by
  induction s with
  | nil => simp [weightedSelPoly, geomPQ]
  | cons i is ih =>
    have hi : m i ≤ M := hle i List.mem_cons_self
    have his : ∀ x ∈ is, m x ≤ M := fun x hx => hle x (List.mem_cons_of_mem i hx)
    simp only [weightedSelPoly, List.length_cons, geomPQ]
    have ih' := ih his
    have h1 : m i * 3 ^ (Q * is.length) ≤ M * 3 ^ (Q * is.length) :=
      Nat.mul_le_mul_right _ hi
    have h2 : 2 ^ P * weightedSelPoly P Q m is ≤ 2 ^ P * (M * geomPQ P Q is.length) :=
      Nat.mul_le_mul_left _ ih'
    calc m i * 3 ^ (Q * is.length) + 2 ^ P * weightedSelPoly P Q m is
        ≤ M * 3 ^ (Q * is.length) + 2 ^ P * (M * geomPQ P Q is.length) := Nat.add_le_add h1 h2
      _ = M * (3 ^ (Q * is.length) + 2 ^ P * geomPQ P Q is.length) := by ring

theorem weightedSelPoly_lt_mul_geom {k : ℕ} (P Q M : ℕ) (m : Fin k → ℕ)
    (s : List (Fin k)) (hle : ∀ x ∈ s, m x ≤ M) (hlt : ∃ y ∈ s, m y < M) :
    weightedSelPoly P Q m s < M * geomPQ P Q s.length := by
  induction s with
  | nil =>
    rcases hlt with ⟨_, hy, _⟩
    simp at hy
  | cons i is ih =>
    rcases hlt with ⟨y, hy, hym⟩
    have his : ∀ x ∈ is, m x ≤ M := fun x hx => hle x (List.mem_cons_of_mem i hx)
    have ih_le := weightedSelPoly_le_mul_geom P Q M m is his
    simp only [weightedSelPoly, List.length_cons, geomPQ]
    rcases List.mem_cons.mp hy with rfl | hy_is
    · have h3pos : 0 < 3 ^ (Q * is.length) := Nat.pow_pos (by decide)
      have h1 : m y * 3 ^ (Q * is.length) < M * 3 ^ (Q * is.length) :=
        Nat.mul_lt_mul_of_pos_right hym h3pos
      have h2 : 2 ^ P * weightedSelPoly P Q m is ≤ 2 ^ P * (M * geomPQ P Q is.length) :=
        Nat.mul_le_mul_left _ ih_le
      calc m y * 3 ^ (Q * is.length) + 2 ^ P * weightedSelPoly P Q m is
          < M * 3 ^ (Q * is.length) + 2 ^ P * (M * geomPQ P Q is.length) := by omega
        _ = M * (3 ^ (Q * is.length) + 2 ^ P * geomPQ P Q is.length) := by ring
    · have ih' := ih his ⟨y, hy_is, hym⟩
      have h1 : m i * 3 ^ (Q * is.length) ≤ M * 3 ^ (Q * is.length) :=
        Nat.mul_le_mul_right _ (hle i List.mem_cons_self)
      have h2 : 2 ^ P * weightedSelPoly P Q m is < 2 ^ P * (M * geomPQ P Q is.length) :=
        Nat.mul_lt_mul_of_pos_left ih' (Nat.pow_pos (by decide))
      calc m i * 3 ^ (Q * is.length) + 2 ^ P * weightedSelPoly P Q m is
          < M * 3 ^ (Q * is.length) + 2 ^ P * (M * geomPQ P Q is.length) := by omega
        _ = M * (3 ^ (Q * is.length) + 2 ^ P * geomPQ P Q is.length) := by ring

theorem mul_geom_le_weightedSelPoly {k : ℕ} (P Q lo : ℕ) (m : Fin k → ℕ)
    (s : List (Fin k)) (hge : ∀ x ∈ s, lo ≤ m x) :
    lo * geomPQ P Q s.length ≤ weightedSelPoly P Q m s := by
  induction s with
  | nil => simp [weightedSelPoly, geomPQ]
  | cons i is ih =>
    have hi : lo ≤ m i := hge i List.mem_cons_self
    have his : ∀ x ∈ is, lo ≤ m x := fun x hx => hge x (List.mem_cons_of_mem i hx)
    simp only [weightedSelPoly, List.length_cons, geomPQ]
    have ih' := ih his
    have h1 : lo * 3 ^ (Q * is.length) ≤ m i * 3 ^ (Q * is.length) :=
      Nat.mul_le_mul_right _ hi
    have h2 : 2 ^ P * (lo * geomPQ P Q is.length) ≤ 2 ^ P * weightedSelPoly P Q m is :=
      Nat.mul_le_mul_left _ ih'
    calc lo * (3 ^ (Q * is.length) + 2 ^ P * geomPQ P Q is.length)
        = lo * 3 ^ (Q * is.length) + 2 ^ P * (lo * geomPQ P Q is.length) := by ring
      _ ≤ m i * 3 ^ (Q * is.length) + 2 ^ P * weightedSelPoly P Q m is := Nat.add_le_add h1 h2

private theorem mul_geom_lt_weightedSelPoly {k : ℕ} (P Q lo : ℕ) (m : Fin k → ℕ)
    (s : List (Fin k)) (hge : ∀ x ∈ s, lo ≤ m x) (hgt : ∃ y ∈ s, lo < m y) :
    lo * geomPQ P Q s.length < weightedSelPoly P Q m s := by
  induction s with
  | nil =>
    rcases hgt with ⟨_, hy, _⟩; simp at hy
  | cons i is ih =>
    rcases hgt with ⟨y, hy, hym⟩
    have his : ∀ x ∈ is, lo ≤ m x := fun x hx => hge x (List.mem_cons_of_mem i hx)
    have ih_ge := mul_geom_le_weightedSelPoly P Q lo m is his
    simp only [weightedSelPoly, List.length_cons, geomPQ]
    rcases List.mem_cons.mp hy with rfl | hy_is
    · have h3pos : 0 < 3 ^ (Q * is.length) := Nat.pow_pos (by decide)
      have h1 : lo * 3 ^ (Q * is.length) < m y * 3 ^ (Q * is.length) :=
        Nat.mul_lt_mul_of_pos_right hym h3pos
      have h2 : 2 ^ P * (lo * geomPQ P Q is.length) ≤ 2 ^ P * weightedSelPoly P Q m is :=
        Nat.mul_le_mul_left _ ih_ge
      calc lo * (3 ^ (Q * is.length) + 2 ^ P * geomPQ P Q is.length)
          = lo * 3 ^ (Q * is.length) + 2 ^ P * (lo * geomPQ P Q is.length) := by ring
        _ < m y * 3 ^ (Q * is.length) + 2 ^ P * weightedSelPoly P Q m is := by omega
    · have ih' := ih his ⟨y, hy_is, hym⟩
      have h1 : lo * 3 ^ (Q * is.length) ≤ m i * 3 ^ (Q * is.length) :=
        Nat.mul_le_mul_right _ (hge i List.mem_cons_self)
      have h2 : 2 ^ P * (lo * geomPQ P Q is.length) < 2 ^ P * weightedSelPoly P Q m is :=
        Nat.mul_lt_mul_of_pos_left ih' (Nat.pow_pos (by decide))
      calc lo * (3 ^ (Q * is.length) + 2 ^ P * geomPQ P Q is.length)
          = lo * 3 ^ (Q * is.length) + 2 ^ P * (lo * geomPQ P Q is.length) := by ring
        _ < m i * 3 ^ (Q * is.length) + 2 ^ P * weightedSelPoly P Q m is := by omega

private theorem rotateListLeft_len_append {α : Type*} (u v : List α) :
    rotateListLeft u.length (u ++ v) = v ++ u := by
  induction u generalizing v with
  | nil => simp [rotateListLeft]
  | cons x xs ih =>
    simp only [List.length_cons, rotateListLeft, rotateListLeft1, List.cons_append, List.append_assoc]
    simpa [List.append_assoc] using ih (v ++ [x])

private theorem exists_min_in_nonempty_list {α : Type*} (m : α → ℕ) :
    ∀ s : List α, s ≠ [] → ∃ i₀ ∈ s, ∀ x ∈ s, m i₀ ≤ m x
  | [], hs => absurd rfl hs
  | [x], _ => ⟨x, List.mem_cons_self, fun y hy => by
      simp only [List.mem_singleton] at hy; subst hy; exact le_rfl⟩
  | x :: y :: ys, _ => by
    obtain ⟨i₁, hi₁_mem, hi₁_min⟩ := exists_min_in_nonempty_list m (y :: ys) (by simp)
    by_cases h : m x ≤ m i₁
    · refine ⟨x, List.mem_cons_self, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact le_rfl
      · exact le_trans h (hi₁_min z hz')
    · refine ⟨i₁, List.mem_cons_of_mem x hi₁_mem, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · omega
      · exact hi₁_min z hz'

/-- **Minimum-Head Rotation Lemma:** any selector `s` on which `m` takes at least two distinct
values admits a rotation `s' = i₀ :: tail` whose head `i₀` minimizes `m` across `s'`. -/
theorem exists_min_rotation_of_nonconst {k : ℕ} (m : Fin k → ℕ) (s : List (Fin k))
    (hnc : ∃ x ∈ s, ∃ y ∈ s, m x ≠ m y) :
    ∃ (r : ℕ) (i₀ : Fin k) (tail : List (Fin k)),
      rotateListLeft r s = i₀ :: tail ∧
      (∀ x ∈ i₀ :: tail, m i₀ ≤ m x) ∧
      (∃ y ∈ i₀ :: tail, m i₀ < m y) := by
  rcases hnc with ⟨x, hx, y, hy, hxy⟩
  have hs_ne : s ≠ [] := fun h => by subst h; simp at hx
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := exists_min_in_nonempty_list m s hs_ne
  obtain ⟨pref, suf, hs_eq⟩ := List.append_of_mem hi₀_mem
  refine ⟨pref.length, i₀, suf ++ pref, ?_, ?_, ?_⟩
  · conv_lhs => rw [hs_eq]
    rw [rotateListLeft_len_append pref (i₀ :: suf)]
    simp
  · intro z hz
    have hz_rot : z ∈ rotateListLeft pref.length s := by
      have hrot : rotateListLeft pref.length s = i₀ :: (suf ++ pref) := by
        conv_lhs => rw [hs_eq]
        rw [rotateListLeft_len_append pref (i₀ :: suf)]
        simp
      rwa [hrot]
    exact hi₀_min z ((rotateListLeft_mem_iff pref.length z s).mp hz_rot)
  · have hx_ge := hi₀_min x hx
    have hy_ge := hi₀_min y hy
    have hlt : ∃ z ∈ s, m i₀ < m z := by
      by_cases hx_gt : m i₀ < m x
      · exact ⟨x, hx, hx_gt⟩
      · refine ⟨y, hy, ?_⟩
        omega
    rcases hlt with ⟨z, hz, hmz⟩
    have hz_rot : z ∈ i₀ :: (suf ++ pref) := by
      have h1 := (rotateListLeft_mem_iff pref.length z s).mpr hz
      have hrot : rotateListLeft pref.length s = i₀ :: (suf ++ pref) := by
        conv_lhs => rw [hs_eq]
        rw [rotateListLeft_len_append pref (i₀ :: suf)]
        simp
      rwa [hrot] at h1
    exact ⟨z, hz_rot, hmz⟩

/-- When `3^Q < 2^P` and `s' = i₀ :: tail` has minimum head `m i₀ ≤ m x` with `∃ y ∈ s', m i₀ < m y`,
rotating `s'` left by 1 block strictly changes `weightedSelPoly P Q m`. -/
theorem weightedSelPoly_rotate_ne_of_min_head {k : ℕ} (P Q : ℕ) (hlt : 3 ^ Q < 2 ^ P)
    (m : Fin k → ℕ) (i₀ : Fin k) (tail : List (Fin k))
    (hmin : ∀ x ∈ i₀ :: tail, m i₀ ≤ m x)
    (hgt : ∃ y ∈ i₀ :: tail, m i₀ < m y) :
    weightedSelPoly P Q m (rotateListLeft1 (i₀ :: tail)) ≠ weightedSelPoly P Q m (i₀ :: tail) := by
  have hlt_w := mul_geom_lt_weightedSelPoly P Q (m i₀) m (i₀ :: tail) hmin hgt
  simp only [List.length_cons] at hlt_w
  have hid := weightedSelPoly_shift_identity P Q m i₀ tail
  intro heq
  rw [heq, sub_self, mul_zero] at hid
  have hdiff_pos : (0 : ℤ) < (2 : ℤ) ^ P - (3 : ℤ) ^ Q := by
    have : (3 : ℤ) ^ Q < (2 : ℤ) ^ P := by exact_mod_cast hlt
    omega
  have hfac_neg : (m i₀ : ℤ) * (geomPQ P Q (tail.length + 1) : ℤ) -
      (weightedSelPoly P Q m (i₀ :: tail) : ℤ) < 0 := by
    have : (m i₀ * geomPQ P Q (tail.length + 1) : ℤ) < (weightedSelPoly P Q m (i₀ :: tail) : ℤ) := by
      exact_mod_cast hlt_w
    linarith
  have hprod : ((2 : ℤ) ^ P - (3 : ℤ) ^ Q) *
      ((m i₀ : ℤ) * (geomPQ P Q (tail.length + 1) : ℤ) -
        (weightedSelPoly P Q m (i₀ :: tail) : ℤ)) < 0 :=
    mul_neg_of_pos_of_neg hdiff_pos hfac_neg
  omega


end CollatzAnalytic.MultiBlockSynchronousClosure
