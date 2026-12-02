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
open CollatzAnalytic.SturmianDiscrepancyCycles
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
-- [Manuscript: Section 3, Eq. (k-ary-word) (sec:sync)]
def kBlocksWord {k : ℕ} (B : Fin k → List Bool) : List (Fin k) → List Bool
  | [] => []
  | i :: is => B i ++ kBlocksWord B is

/-- Weighted `k`-ary selector polynomial
`∑_{j} m(s[j]) * 2^(P * j) * 3^(Q * (N - 1 - j))`. -/
-- [Manuscript: Section 3, Eq. (weighted-sel-poly) (sec:sync)]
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

private theorem rotateListLeft1_length {α : Type*} (s : List α) :
    (rotateListLeft1 s).length = s.length := by
  cases s <;> simp [rotateListLeft1]

private theorem rotateListLeft_length {α : Type*} (r : ℕ) (s : List α) :
    (rotateListLeft r s).length = s.length := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih => simp [rotateListLeft, ih, rotateListLeft1_length]

private theorem rotateListLeft1_mem_iff {α : Type*} (x : α) (s : List α) :
    x ∈ rotateListLeft1 s ↔ x ∈ s := by
  cases s with
  | nil => simp [rotateListLeft1]
  | cons y ys => simp [rotateListLeft1, List.mem_cons]; tauto

private theorem rotateListLeft_mem_iff {α : Type*} (r : ℕ) (x : α) (s : List α) :
    x ∈ rotateListLeft r s ↔ x ∈ s := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih => simp [rotateListLeft, ih, rotateListLeft1_mem_iff]

private theorem rotateWordLeft_len_append (u v : List Bool) :
    rotateWordLeft u.length (u ++ v) = v ++ u := by
  induction u generalizing v with
  | nil => simp [rotateWordLeft]
  | cons x xs ih =>
    simp only [List.length_cons, rotateWordLeft, rotateWordLeft1, List.cons_append, List.append_assoc]
    simpa [List.append_assoc] using ih (v ++ [x])

private theorem rotateWordLeft_add (m n : ℕ) (w : List Bool) :
    rotateWordLeft (m + n) w = rotateWordLeft n (rotateWordLeft m w) := by
  induction m generalizing w with
  | zero => simp [rotateWordLeft]
  | succ m ih =>
    rw [show m + 1 + n = m + n + 1 by omega]
    simp only [rotateWordLeft]
    exact ih (rotateWordLeft1 w)

theorem rotateWordLeft_P_kBlocksWord {k : ℕ} (P : ℕ) (B : Fin k → List Bool)
    (hB : ∀ i, (B i).length = P) (s : List (Fin k)) :
    rotateWordLeft P (kBlocksWord B s) = kBlocksWord B (rotateListLeft1 s) := by
  cases s with
  | nil =>
    have hnil : ∀ r : ℕ, rotateWordLeft r [] = [] := by
      intro r; induction r with | zero => rfl | succ r ih => simp [rotateWordLeft, rotateWordLeft1, ih]
    simp [kBlocksWord, rotateListLeft1, hnil]
  | cons i is =>
    simp only [kBlocksWord, rotateListLeft1]
    rw [← hB i, rotateWordLeft_len_append, kBlocksWord_append]
    simp [kBlocksWord]

private theorem rotateWordLeft_mul_P_kBlocksWord {k : ℕ} (P : ℕ) (B : Fin k → List Bool)
    (hB : ∀ i, (B i).length = P) (r : ℕ) (s : List (Fin k)) :
    rotateWordLeft (r * P) (kBlocksWord B s) = kBlocksWord B (rotateListLeft r s) := by
  induction r generalizing s with
  | zero => simp [rotateWordLeft, rotateListLeft]
  | succ r ih =>
    rw [Nat.succ_mul, Nat.add_comm (r * P) P, rotateWordLeft_add P (r * P),
      rotateWordLeft_P_kBlocksWord P B hB, ih, rotateListLeft]

/-! ## 2. Exact `shortcutWordDrift` Decomposition & Weighted Shift Identity -/

/-- **Exact `k`-Ary Drift Decomposition:**
if every block `B i` has length `P`, weight `Q`, and drift `d₀ + 2^a * 3^b * m i`, then
`shortcutWordDrift (kBlocksWord B s) = d₀ * geomPQ P Q s.length + 2^a * 3^b * weightedSelPoly P Q m s`. -/
-- [Manuscript: Section 3, Theorem 3.2(1) (thm:kary-sync)]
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
-- [Manuscript: Section 3, Theorem 3.2(1) (thm:kary-sync)]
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

private theorem weightedSelPoly_le_mul_geom {k : ℕ} (P Q M : ℕ) (m : Fin k → ℕ)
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

private theorem weightedSelPoly_lt_mul_geom {k : ℕ} (P Q M : ℕ) (m : Fin k → ℕ)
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

private theorem mul_geom_le_weightedSelPoly {k : ℕ} (P Q lo : ℕ) (m : Fin k → ℕ)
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

/-! ## 3. General `k`-Ary Synchronous Subshift Exclusion Theorems -/

private theorem rotateListLeft_succ' {α : Type*} (r : ℕ) (s : List α) :
    rotateListLeft (r + 1) s = rotateListLeft1 (rotateListLeft r s) := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    change rotateListLeft (r + 1) (rotateListLeft1 s) =
      rotateListLeft1 (rotateListLeft r (rotateListLeft1 s))
    exact ih (rotateListLeft1 s)

private theorem dvd_rotateListLeft_of_dvd_kBlocksWord {k : ℕ} (P Q : ℕ) (hP : 1 ≤ P)
    (B : Fin k → List Bool) (h_len : ∀ i, (B i).length = P) (h_ones : ∀ i, shortcutOnes (B i) = Q)
    (hle : ∀ s : List (Fin k), 3 ^ (Q * s.length) ≤ 2 ^ (P * s.length)) :
    ∀ (r : ℕ) (s : List (Fin k)),
      let w := kBlocksWord B s
      let D := 2 ^ w.length - 3 ^ shortcutOnes w
      D ∣ shortcutWordDrift w →
      D ∣ shortcutWordDrift (kBlocksWord B (rotateListLeft r s)) := by
  have hstep1 : ∀ u : List (Fin k),
      let w := kBlocksWord B u
      let D := 2 ^ w.length - 3 ^ shortcutOnes w
      D ∣ shortcutWordDrift w →
      D ∣ shortcutWordDrift (kBlocksWord B (rotateListLeft1 u)) := by
    intro u w D hdiv
    cases u with
    | nil => simpa [rotateListLeft1] using hdiv
    | cons i is =>
      have hw_eq : kBlocksWord B (i :: is) = B i ++ kBlocksWord B is := rfl
      have hrot_eq : kBlocksWord B (rotateListLeft1 (i :: is)) = kBlocksWord B is ++ B i := by
        simp [rotateListLeft1, kBlocksWord_append, kBlocksWord]
      have hS : w.length = P + (kBlocksWord B is).length := by
        dsimp [w]; rw [hw_eq, List.length_append, h_len i]
      have hA : shortcutOnes w = Q + shortcutOnes (kBlocksWord B is) := by
        dsimp [w]; rw [hw_eq, shortcutOnes_append, h_ones i]
      have hrot_drift : shortcutWordDrift (kBlocksWord B is ++ B i) =
          3 ^ Q * shortcutWordDrift (kBlocksWord B is) +
            2 ^ (kBlocksWord B is).length * shortcutWordDrift (B i) := by
        rw [shortcutWordDrift_append, h_ones i]
      have hw_drift : shortcutWordDrift w =
          3 ^ shortcutOnes (kBlocksWord B is) * shortcutWordDrift (B i) +
            2 ^ P * shortcutWordDrift (kBlocksWord B is) := by
        dsimp [w]; rw [hw_eq, shortcutWordDrift_append, h_len i]
      have hD_le : 3 ^ (Q + shortcutOnes (kBlocksWord B is)) ≤ 2 ^ (P + (kBlocksWord B is).length) := by
        have hle_i := hle (i :: is)
        rw [List.length_cons, Nat.mul_succ, Nat.mul_succ,
          Nat.add_comm (Q * is.length) Q, Nat.add_comm (P * is.length) P,
          ← kBlocksWord_length P B h_len is, ← kBlocksWord_shortcutOnes Q B h_ones is] at hle_i
        exact hle_i
      have hrelZ : (2 : ℤ) ^ P * (shortcutWordDrift (kBlocksWord B is ++ B i) : ℤ) -
          (3 : ℤ) ^ Q * (shortcutWordDrift w : ℤ) =
          (D : ℤ) * (shortcutWordDrift (B i) : ℤ) := by
        have hD_Z : (D : ℤ) = (2 : ℤ) ^ (P + (kBlocksWord B is).length) -
            (3 : ℤ) ^ (Q + shortcutOnes (kBlocksWord B is)) := by
          dsimp [D]; rw [hS, hA, Nat.cast_sub hD_le]; push_cast; rfl
        rw [hD_Z, hrot_drift, hw_drift]
        push_cast
        rw [pow_add, pow_add]
        ring
      have hdivZ : (D : ℤ) ∣ (shortcutWordDrift w : ℤ) := Int.natCast_dvd_natCast.mpr hdiv
      have hdvd_mul : (D : ℤ) ∣ (2 : ℤ) ^ P * (shortcutWordDrift (kBlocksWord B (rotateListLeft1 (i :: is))) : ℤ) := by
        rw [hrot_eq]
        rcases hdivZ with ⟨t, ht⟩
        refine ⟨(shortcutWordDrift (B i) : ℤ) + (3 : ℤ) ^ Q * t, ?_⟩
        calc (2 : ℤ) ^ P * (shortcutWordDrift (kBlocksWord B is ++ B i) : ℤ)
            = (D : ℤ) * (shortcutWordDrift (B i) : ℤ) + (3 : ℤ) ^ Q * (shortcutWordDrift w : ℤ) := by
              linarith [hrelZ]
          _ = (D : ℤ) * (shortcutWordDrift (B i) : ℤ) + (3 : ℤ) ^ Q * ((D : ℤ) * t) := by
              rw [ht]
          _ = (D : ℤ) * ((shortcutWordDrift (B i) : ℤ) + (3 : ℤ) ^ Q * t) := by ring
      by_cases hD0 : D = 0
      · rw [hD0] at hdvd_mul ⊢
        simp only [Nat.cast_zero, zero_dvd_iff, mul_eq_zero] at hdvd_mul
        rcases hdvd_mul with h20 | hxz
        · exact absurd h20 (pow_ne_zero P (by decide))
        · have hxN : shortcutWordDrift (kBlocksWord B (rotateListLeft1 (i :: is))) = 0 := by
            exact_mod_cast hxz
          rw [hxN]
      · have hD_odd : Nat.Coprime D 2 := by
          apply Nat.Coprime.symm
          apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
          intro h2
          dsimp [D] at h2 hD0
          have h2_pow : 2 ∣ 2 ^ w.length := dvd_pow_self 2 (by rw [hS]; omega)
          have h2_le : 2 ^ w.length - 3 ^ shortcutOnes w + 3 ^ shortcutOnes w = 2 ^ w.length := by
            omega
          have h2_3 : 2 ∣ 3 ^ shortcutOnes w := by omega
          have h23 : Nat.Prime 2 := Nat.prime_two
          have h2_div3 := h23.dvd_of_dvd_pow h2_3
          norm_num at h2_div3
        have hcop_P : IsCoprime (D : ℤ) ((2 : ℤ) ^ P) := by
          have := (hD_odd.pow_right P).isCoprime
          simpa using this
        have hdvd_Z := hcop_P.dvd_of_dvd_mul_left hdvd_mul
        exact Int.natCast_dvd_natCast.mp hdvd_Z
  intro r
  induction r with
  | zero => intro s w D hdiv; simpa [rotateListLeft] using hdiv
  | succ r ih =>
    intro s w D hdiv
    have ih' := ih s hdiv
    have hstep := hstep1 (rotateListLeft r s)
    have hlen_eq : (kBlocksWord B (rotateListLeft r s)).length = w.length := by
      dsimp [w]; rw [kBlocksWord_length P B h_len, kBlocksWord_length P B h_len, rotateListLeft_length]
    have hones_eq : shortcutOnes (kBlocksWord B (rotateListLeft r s)) = shortcutOnes w := by
      dsimp [w]; rw [kBlocksWord_shortcutOnes Q B h_ones, kBlocksWord_shortcutOnes Q B h_ones,
        rotateListLeft_length]
    change (2 ^ (kBlocksWord B (rotateListLeft r s)).length -
        3 ^ shortcutOnes (kBlocksWord B (rotateListLeft r s))) ∣
        shortcutWordDrift (kBlocksWord B (rotateListLeft r s)) →
      (2 ^ (kBlocksWord B (rotateListLeft r s)).length -
        3 ^ shortcutOnes (kBlocksWord B (rotateListLeft r s))) ∣
        shortcutWordDrift (kBlocksWord B (rotateListLeft1 (rotateListLeft r s))) at hstep
    rw [hlen_eq, hones_eq] at hstep
    rw [rotateListLeft_succ']
    exact hstep ih'

/-- **General `k`-Ary Non-Constant Synchronous Subshift Closure:**
given `B : Fin k → List Bool` with shared block length `P ≥ 1`, ones-count `Q ≥ 1` (`3^Q < 2^P`),
and drift decomposition `C(B i) = d₀ + 2^a * 3^b * m i` (`0 ≤ m i ≤ M ≤ 2^P - 3^Q`),
for **every** `m`-non-constant selector `s : List (Fin k)`, the Collatz denominator does not divide
the Horner drift of `kBlocksWord B s`. -/
-- [Manuscript: Section 3, Theorem 3.2(1) (thm:kary-sync)]
theorem multi_block_synchronous_nonconst_no_integer_cycle
    {k : ℕ} (P Q d₀ a b M : ℕ) (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hlt : 3 ^ Q < 2 ^ P)
    (B : Fin k → List Bool) (m : Fin k → ℕ)
    (h_len : ∀ i, (B i).length = P)
    (h_ones : ∀ i, shortcutOnes (B i) = Q)
    (h_drift : ∀ i, shortcutWordDrift (B i) = d₀ + 2 ^ a * 3 ^ b * m i)
    (hm_le : ∀ i, m i ≤ M) (hM_le : M ≤ 2 ^ P - 3 ^ Q)
    (s : List (Fin k)) (hnc : ∃ x ∈ s, ∃ y ∈ s, m x ≠ m y) :
    ¬ ((2 ^ (kBlocksWord B s).length - 3 ^ shortcutOnes (kBlocksWord B s)) ∣
        shortcutWordDrift (kBlocksWord B s)) := by
  have hle_all : ∀ t : List (Fin k), 3 ^ (Q * t.length) ≤ 2 ^ (P * t.length) := by
    intro t
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left hlt.le t.length
  obtain ⟨r, i₀, tail, hrot_eq, hmin, hgt⟩ := exists_min_rotation_of_nonconst m s hnc
  set s' := i₀ :: tail
  have hs'_len : s'.length = s.length := by
    rw [← hrot_eq, rotateListLeft_length]
  intro hdiv
  have hdiv1 := dvd_rotateListLeft_of_dvd_kBlocksWord P Q hP B h_len h_ones hle_all r s hdiv
  have hdiv2 := dvd_rotateListLeft_of_dvd_kBlocksWord P Q hP B h_len h_ones hle_all (r + 1) s hdiv
  rw [hrot_eq] at hdiv1
  rw [rotateListLeft_succ', hrot_eq] at hdiv2
  set w := kBlocksWord B s
  set D := 2 ^ w.length - 3 ^ shortcutOnes w
  have hw_len : w.length = P * s.length := kBlocksWord_length P B h_len s
  have hw_ones : shortcutOnes w = Q * s.length := kBlocksWord_shortcutOnes Q B h_ones s
  have hD_eq : D = 2 ^ (P * s'.length) - 3 ^ (Q * s'.length) := by
    dsimp [D]; rw [hw_len, hw_ones, hs'_len]
  have hs_ne : s ≠ [] := by
    rcases hnc with ⟨x, hx, _⟩
    intro h; subst h; simp at hx
  have hs_pos : 1 ≤ s.length := List.length_pos_of_ne_nil hs_ne
  have hs'_pos : 1 ≤ s'.length := by simp [s']
  have hdrift1 := shortcutWordDrift_kBlocksWord_eq P Q d₀ a b B m h_len h_ones h_drift s'
  have hdrift2 := shortcutWordDrift_kBlocksWord_eq P Q d₀ a b B m h_len h_ones h_drift (rotateListLeft1 s')
  rw [rotateListLeft1_length] at hdrift2
  have hdiv1Z : (D : ℤ) ∣ (shortcutWordDrift (kBlocksWord B s') : ℤ) := Int.natCast_dvd_natCast.mpr hdiv1
  have hdiv2Z : (D : ℤ) ∣ (shortcutWordDrift (kBlocksWord B (rotateListLeft1 s')) : ℤ) :=
    Int.natCast_dvd_natCast.mpr hdiv2
  have hdiffZ : (D : ℤ) ∣ (2 : ℤ) ^ a * (3 : ℤ) ^ b *
      ((weightedSelPoly P Q m (rotateListLeft1 s') : ℤ) - (weightedSelPoly P Q m s' : ℤ)) := by
    have heq : (2 : ℤ) ^ a * (3 : ℤ) ^ b *
        ((weightedSelPoly P Q m (rotateListLeft1 s') : ℤ) - (weightedSelPoly P Q m s' : ℤ)) =
        (shortcutWordDrift (kBlocksWord B (rotateListLeft1 s')) : ℤ) -
          (shortcutWordDrift (kBlocksWord B s') : ℤ) := by
      rw [hdrift1, hdrift2]
      push_cast
      ring
    rw [heq]
    exact dvd_sub hdiv2Z hdiv1Z
  have hD_pos : 0 < D := by
    rw [hD_eq, Nat.pow_mul, Nat.pow_mul]
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hlt (by omega))
  have hD_cop : Nat.Coprime D (2 ^ a * 3 ^ b) := by
    have hdvd_eq : D = 2 ^ (P * s'.length) - 3 ^ (Q * s'.length) := hD_eq
    have hD_2 : Nat.Coprime D 2 := by
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      intro h2
      rw [hdvd_eq] at h2
      have hle' : 3 ^ (Q * s'.length) ≤ 2 ^ (P * s'.length) := hle_all s'
      have h2p : 2 ∣ 2 ^ (P * s'.length) := dvd_pow_self 2 (by nlinarith)
      have h2q : 2 ∣ 3 ^ (Q * s'.length) := by omega
      have h23 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2q
      norm_num at h23
    have hD_3 : Nat.Coprime D 3 := by
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
      intro h3
      rw [hdvd_eq] at h3
      have hle' : 3 ^ (Q * s'.length) ≤ 2 ^ (P * s'.length) := hle_all s'
      have h3q : 3 ∣ 3 ^ (Q * s'.length) := dvd_pow_self 3 (by nlinarith)
      have h3p : 3 ∣ 2 ^ (P * s'.length) := by omega
      have h32 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3p
      norm_num at h32
    exact (hD_2.pow_right a).mul_right (hD_3.pow_right b)
  have hcopZ : IsCoprime (D : ℤ) ((2 : ℤ) ^ a * (3 : ℤ) ^ b) := by
    simpa using hD_cop.isCoprime
  have hdvd_diffZ : (D : ℤ) ∣
      ((weightedSelPoly P Q m (rotateListLeft1 s') : ℤ) - (weightedSelPoly P Q m s' : ℤ)) :=
    hcopZ.dvd_of_dvd_mul_left hdiffZ
  have hdvd_abs : D ∣ Int.natAbs
      ((weightedSelPoly P Q m (rotateListLeft1 s') : ℤ) - (weightedSelPoly P Q m s' : ℤ)) :=
    Int.natCast_dvd.mp hdvd_diffZ
  have hne := weightedSelPoly_rotate_ne_of_min_head P Q hlt m i₀ tail hmin hgt
  have habs_pos : 0 < Int.natAbs
      ((weightedSelPoly P Q m (rotateListLeft1 s') : ℤ) - (weightedSelPoly P Q m s' : ℤ)) := by
    rw [Int.natAbs_pos]
    intro h0
    apply hne
    exact_mod_cast sub_eq_zero.mp h0
  have hD_le_abs := Nat.le_of_dvd habs_pos hdvd_abs
  have hM_pos : 0 < M := by
    rcases hgt with ⟨y, _, hym⟩
    have hyM := hm_le y
    omega
  have hstrict_hi : ∃ z ∈ s', m z < M := ⟨i₀, List.mem_cons_self, by
    rcases hgt with ⟨y, _, hym⟩; exact lt_of_lt_of_le hym (hm_le y)⟩
  have hstrict_lo : ∃ z ∈ s', 0 < m z := by
    rcases hgt with ⟨y, hy, hym⟩; exact ⟨y, hy, by omega⟩
  have hs'_lt : weightedSelPoly P Q m s' < M * geomPQ P Q s'.length :=
    weightedSelPoly_lt_mul_geom P Q M m s' (fun x _ => hm_le x) hstrict_hi
  have hr_lt : weightedSelPoly P Q m (rotateListLeft1 s') < M * geomPQ P Q s'.length := by
    rw [← rotateListLeft1_length s']
    refine weightedSelPoly_lt_mul_geom P Q M m (rotateListLeft1 s') (fun x _ => hm_le x) ?_
    rcases hstrict_hi with ⟨z, hz, hzm⟩
    exact ⟨z, (rotateListLeft1_mem_iff z s').mpr hz, hzm⟩
  have habs_lt : Int.natAbs
      ((weightedSelPoly P Q m (rotateListLeft1 s') : ℤ) - (weightedSelPoly P Q m s' : ℤ)) <
      M * geomPQ P Q s'.length := by
    zify
    have h1 : (weightedSelPoly P Q m s' : ℤ) < (M * geomPQ P Q s'.length : ℤ) := by
      exact_mod_cast hs'_lt
    have h2 : (weightedSelPoly P Q m (rotateListLeft1 s') : ℤ) < (M * geomPQ P Q s'.length : ℤ) := by
      exact_mod_cast hr_lt
    rw [abs_lt]
    constructor <;> omega
  have hMG_le_D : M * geomPQ P Q s'.length ≤ D := by
    have hmul : M * geomPQ P Q s'.length ≤ (2 ^ P - 3 ^ Q) * geomPQ P Q s'.length :=
      Nat.mul_le_mul_right _ hM_le
    rw [dPQ_mul_geomPQ P Q s'.length hlt.le] at hmul
    exact hD_eq ▸ hmul
  omega

/-- **All-Selector `k`-Ary Synchronous Subshift Closure (`k^N` words):**
adding `∀ i : Fin k, (2^P - 3^Q) ∤ C(B i)` closes **every** nonempty `s : List (Fin k)` (`s ≠ []`). -/
-- [Manuscript: Section 3, Theorem 3.2(2) (thm:kary-sync)]
theorem multi_block_synchronous_all_selectors_no_integer_cycle
    {k : ℕ} (P Q d₀ a b M : ℕ) (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hlt : 3 ^ Q < 2 ^ P)
    (B : Fin k → List Bool) (m : Fin k → ℕ)
    (h_len : ∀ i, (B i).length = P)
    (h_ones : ∀ i, shortcutOnes (B i) = Q)
    (h_drift : ∀ i, shortcutWordDrift (B i) = d₀ + 2 ^ a * 3 ^ b * m i)
    (hm_le : ∀ i, m i ≤ M) (hM_le : M ≤ 2 ^ P - 3 ^ Q)
    (h_base : ∀ i : Fin k, ¬ ((2 ^ P - 3 ^ Q) ∣ shortcutWordDrift (B i)))
    (s : List (Fin k)) (hs_ne : s ≠ []) :
    ¬ ((2 ^ (kBlocksWord B s).length - 3 ^ shortcutOnes (kBlocksWord B s)) ∣
        shortcutWordDrift (kBlocksWord B s)) := by
  by_cases hnc : ∃ x ∈ s, ∃ y ∈ s, m x ≠ m y
  · exact multi_block_synchronous_nonconst_no_integer_cycle P Q d₀ a b M hP hQ hlt B m
      h_len h_ones h_drift hm_le hM_le s hnc
  · push Not at hnc
    cases s with
    | nil => contradiction
    | cons i₀ tail =>
      have hconst : ∀ x ∈ i₀ :: tail, m x = m i₀ :=
        fun x hx => hnc x hx i₀ List.mem_cons_self
      have hW_lo : m i₀ * geomPQ P Q (i₀ :: tail).length ≤ weightedSelPoly P Q m (i₀ :: tail) :=
        mul_geom_le_weightedSelPoly P Q (m i₀) m (i₀ :: tail) fun x hx => (hconst x hx).ge
      have hW_hi : weightedSelPoly P Q m (i₀ :: tail) ≤ m i₀ * geomPQ P Q (i₀ :: tail).length :=
        weightedSelPoly_le_mul_geom P Q (m i₀) m (i₀ :: tail) fun x hx => (hconst x hx).le
      have hW_eq : weightedSelPoly P Q m (i₀ :: tail) = m i₀ * geomPQ P Q (i₀ :: tail).length :=
        le_antisymm hW_hi hW_lo
      have hc_eq : shortcutWordDrift (kBlocksWord B (i₀ :: tail)) =
          shortcutWordDrift (B i₀) * geomPQ P Q (i₀ :: tail).length := by
        rw [shortcutWordDrift_kBlocksWord_eq P Q d₀ a b B m h_len h_ones h_drift, hW_eq, h_drift i₀]
        ring
      have hlen_eq : (kBlocksWord B (i₀ :: tail)).length = P * (i₀ :: tail).length :=
        kBlocksWord_length P B h_len (i₀ :: tail)
      have hones_eq : shortcutOnes (kBlocksWord B (i₀ :: tail)) = Q * (i₀ :: tail).length :=
        kBlocksWord_shortcutOnes Q B h_ones (i₀ :: tail)
      have hD_eq : 2 ^ (kBlocksWord B (i₀ :: tail)).length - 3 ^ shortcutOnes (kBlocksWord B (i₀ :: tail)) =
          (2 ^ P - 3 ^ Q) * geomPQ P Q (i₀ :: tail).length := by
        rw [hlen_eq, hones_eq, dPQ_mul_geomPQ P Q (i₀ :: tail).length hlt.le]
      rw [hD_eq, hc_eq]
      intro hdiv
      have hG_pos : 0 < geomPQ P Q (i₀ :: tail).length := by
        simp only [List.length_cons, geomPQ]
        have : 0 < 3 ^ (Q * tail.length) := Nat.pow_pos (by decide)
        omega
      rcases hdiv with ⟨q, hq⟩
      have hmul : ((2 ^ P - 3 ^ Q) * q) * geomPQ P Q (i₀ :: tail).length =
          shortcutWordDrift (B i₀) * geomPQ P Q (i₀ :: tail).length := by
        linarith
      have hcancel := Nat.eq_of_mul_eq_mul_right hG_pos hmul
      exact h_base i₀ ⟨q, hcancel.symm⟩

/-! ## 4. Explicit Ternary `(5, 3)` (`3^N`) & High-Entropy 13-Ary `(7, 4)` (`13^N`, `h_top > 1/2`) Closures -/

/-- Ternary `(5, 3)` block alphabet (`11010`, `10110`, `11001`, drifts `23, 29, 31`). -/
def ternaryFiveThreeBlocks : Fin 3 → List Bool
  | 0 => [true, true, false, true, false]
  | 1 => [true, false, true, true, false]
  | 2 => [true, true, false, false, true]

/-- Half-drift weights `[0, 3, 4]` for `ternaryFiveThreeBlocks` (`d₀ = 23, a = 1, b = 0`). -/
def ternaryFiveThreeWeights : Fin 3 → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 4

/-- **Ternary `(5, 3)` Positive-Entropy Closure (`3^N` words):**
every nonempty word over `{11010, 10110, 11001}` (`M = 4 ≤ 5 = 2^5 - 3^3`) fails integer-cycle divisibility. -/
-- [Manuscript: Section 3, Corollary 3.3(1) (cor:high-entropy)]
theorem ternary_five_three_subshift_no_integer_cycle :
    Function.Injective ternaryFiveThreeBlocks ∧
    (∀ s : List (Fin 3), s ≠ [] →
      ¬ ((2 ^ (kBlocksWord ternaryFiveThreeBlocks s).length -
          3 ^ shortcutOnes (kBlocksWord ternaryFiveThreeBlocks s)) ∣
        shortcutWordDrift (kBlocksWord ternaryFiveThreeBlocks s))) := by
  have hinj : Function.Injective ternaryFiveThreeBlocks := by decide
  refine ⟨hinj, ?_⟩
  intro s hs
  exact multi_block_synchronous_all_selectors_no_integer_cycle 5 3 23 1 0 4
    (by decide) (by decide) (by decide)
    ternaryFiveThreeBlocks ternaryFiveThreeWeights
    (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide)
    (by decide)
    (fun i => by fin_cases i <;> decide)
    s hs

/-- High-entropy 13-ary `(7, 4)` block alphabet (all 13 length-7 weight-4 blocks with `2^7 - 3^4 = 47 ∤ drift`
and `drift = 65 + 2 * m` inside `[65, 157]`, span `M = 46 ≤ 47`). -/
def sevenFourBlocks : Fin 13 → List Bool
  | 0 => [true, true, true, true, false, false, false]
  | 1 => [true, true, true, false, true, false, false]
  | 2 => [true, true, false, true, true, false, false]
  | 3 => [true, true, true, false, false, true, false]
  | 4 => [true, true, false, true, false, true, false]
  | 5 => [true, false, true, true, true, false, false]
  | 6 => [true, false, true, true, false, true, false]
  | 7 => [true, true, true, false, false, false, true]
  | 8 => [true, true, false, false, true, true, false]
  | 9 => [true, true, false, true, false, false, true]
  | 10 => [true, false, true, false, true, true, false]
  | 11 => [true, false, true, true, false, false, true]
  | 12 => [true, true, false, false, true, false, true]

/-- Half-drift weights `[0, 4, 10, 12, 18, 19, 27, 28, 30, 34, 39, 43, 46]` for `sevenFourBlocks`. -/
def sevenFourWeights : Fin 13 → ℕ
  | 0 => 0
  | 1 => 4
  | 2 => 10
  | 3 => 12
  | 4 => 18
  | 5 => 19
  | 6 => 27
  | 7 => 28
  | 8 => 30
  | 9 => 34
  | 10 => 39
  | 11 => 43
  | 12 => 46

/-- **High-Entropy `(7, 4)` Subshift Closure (`13^N` words, `h_top = log₂(13)/7 ≈ 0.5286 > 1/2`):**
1. The `13` blocks in `sevenFourBlocks` are pairwise distinct (`Function.Injective sevenFourBlocks`),
   with `2 ^ 7 < 13 ^ 2` so topological entropy strictly exceeds `1/2` bit per symbol.
2. Every nonempty word over `sevenFourBlocks` (`13^N` sequences per block count `N`) fails
   integer-cycle divisibility. -/
-- [Manuscript: Section 3, Corollary 3.3(2) (cor:high-entropy)]
theorem high_entropy_seven_four_subshift_no_integer_cycle :
    Function.Injective sevenFourBlocks ∧
    2 ^ 7 < 13 ^ 2 ∧
    (∀ s : List (Fin 13), s ≠ [] →
      ¬ ((2 ^ (kBlocksWord sevenFourBlocks s).length -
          3 ^ shortcutOnes (kBlocksWord sevenFourBlocks s)) ∣
        shortcutWordDrift (kBlocksWord sevenFourBlocks s))) := by
  have hinj : Function.Injective sevenFourBlocks := by decide
  refine ⟨hinj, by decide, ?_⟩
  intro s hs
  exact multi_block_synchronous_all_selectors_no_integer_cycle 7 4 65 1 0 46
    (by decide) (by decide) (by decide)
    sevenFourBlocks sevenFourWeights
    (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide)
    (by decide)
    (fun i => by fin_cases i <;> decide)
    s hs

/-! ## 6. Universal `(2, b, 1)` Adjacent-Swap Synchronous Closure -/

/-- Generalized geometric series `G_{b,P,Q}(N) = ∑_{j=0}^{N-1} 2^(P*j) * b^(Q*(N-1-j))`. -/
def genGeom2b (b P Q : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => b ^ (Q * n) + 2 ^ P * genGeom2b b P Q n

/-- Generalized selector polynomial `P_{b,P,Q}(s)` for binary block alphabets under `(2, b, 1)`. -/
def genSelPoly2b (b P Q : ℕ) : List Bool → ℕ
  | [] => 0
  | bit :: bs => (if bit then b ^ (Q * bs.length) else 0) + 2 ^ P * genSelPoly2b b P Q bs

private theorem dPQ_mul_genGeom2b (b P Q N : ℕ) (hle : b ^ Q ≤ 2 ^ P) :
    (2 ^ P - b ^ Q) * genGeom2b b P Q N = 2 ^ (P * N) - b ^ (Q * N) := by
  have hleN : ∀ n : ℕ, b ^ (Q * n) ≤ 2 ^ (P * n) := fun n => by
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left hle n
  induction N with
  | zero => simp [genGeom2b]
  | succ n ih =>
    simp only [genGeom2b, Nat.mul_succ]
    have hpow2 : 2 ^ (P * n + P) = 2 ^ P * 2 ^ (P * n) := by rw [pow_add]; ring
    have hpowb : b ^ (Q * n + Q) = b ^ Q * b ^ (Q * n) := by rw [pow_add]; ring
    have hle_n := hleN n
    have hle_succ : b ^ (Q * n + Q) ≤ 2 ^ (P * n + P) := by
      simpa [Nat.mul_succ] using hleN (n + 1)
    zify [hle, hle_n, hle_succ] at ih ⊢
    rw [pow_add, pow_add]
    linear_combination (2 : ℤ) ^ P * ih

private theorem genHornerDrift_genBlocksWord_two_b (b P Q : ℕ) (B₀ B₁ : List Bool)
    (h₀_len : B₀.length = P) (h₁_len : B₁.length = P)
    (h₀_ones : shortcutOnes B₀ = Q) (h₁_ones : shortcutOnes B₁ = Q)
    (s : List Bool) :
    genHornerDrift (2 : ℤ) (b : ℤ) (genBlocksWord B₀ B₁ s) =
      genHornerDrift (2 : ℤ) (b : ℤ) B₀ * (genGeom2b b P Q s.length : ℤ) +
        (genHornerDrift (2 : ℤ) (b : ℤ) B₁ - genHornerDrift (2 : ℤ) (b : ℤ) B₀) *
          (genSelPoly2b b P Q s : ℤ) := by
  induction s with
  | nil => simp [genBlocksWord, genHornerDrift, genGeom2b, genSelPoly2b]
  | cons bit bs ih =>
    let blk := if bit then B₁ else B₀
    have hlen : blk.length = P := by cases bit <;> [exact h₀_len; exact h₁_len]
    change genHornerDrift (2 : ℤ) (b : ℤ) (blk ++ genBlocksWord B₀ B₁ bs) =
      genHornerDrift (2 : ℤ) (b : ℤ) B₀ * (genGeom2b b P Q (bs.length + 1) : ℤ) +
        (genHornerDrift (2 : ℤ) (b : ℤ) B₁ - genHornerDrift (2 : ℤ) (b : ℤ) B₀) *
          (genSelPoly2b b P Q (bit :: bs) : ℤ)
    rw [genHornerDrift_append, genBlocksWord_shortcutOnes Q B₀ B₁ h₀_ones h₁_ones bs, hlen, ih]
    cases bit <;>
      simp only [blk, Bool.false_eq_true, ↓reduceIte, genGeom2b, genSelPoly2b] <;>
      push_cast <;> ring

private theorem genSelPoly2b_le_genGeom2b (b P Q : ℕ) (s : List Bool) :
    genSelPoly2b b P Q s ≤ genGeom2b b P Q s.length := by
  induction s with
  | nil => simp [genSelPoly2b, genGeom2b]
  | cons bit bs ih =>
    cases bit
    · simp only [genSelPoly2b, Bool.false_eq_true, ↓reduceIte, zero_add,
        List.length_cons, genGeom2b]
      have h2 := Nat.mul_le_mul_left (2 ^ P) ih
      omega
    · simp only [genSelPoly2b, ↓reduceIte, List.length_cons, genGeom2b]
      have h2 := Nat.mul_le_mul_left (2 ^ P) ih
      omega

private theorem genSelPoly2b_pos_of_true_mem (b P Q : ℕ) (hb : 1 ≤ b) (s : List Bool)
    (ht : true ∈ s) :
    0 < genSelPoly2b b P Q s := by
  induction s with
  | nil => simp at ht
  | cons bit bs ih =>
    rcases List.mem_cons.mp ht with rfl | ht_bs
    · simp only [genSelPoly2b, ↓reduceIte]
      have hbpow : 0 < b ^ (Q * bs.length) := pow_pos (by omega) _
      omega
    · have ih' := ih ht_bs
      have h2 : 0 < 2 ^ P * genSelPoly2b b P Q bs :=
        Nat.mul_pos (pow_pos (by decide) P) ih'
      cases bit <;> simp only [genSelPoly2b, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem genSelPoly2b_lt_genGeom2b_of_false_mem (b P Q : ℕ) (hb : 1 ≤ b) (s : List Bool)
    (hf : false ∈ s) :
    genSelPoly2b b P Q s < genGeom2b b P Q s.length := by
  induction s with
  | nil => simp at hf
  | cons bit bs ih =>
    rcases List.mem_cons.mp hf with rfl | hf_bs
    · simp only [genSelPoly2b, Bool.false_eq_true, ↓reduceIte, zero_add,
        List.length_cons, genGeom2b]
      have hle := genSelPoly2b_le_genGeom2b b P Q bs
      have h2 : 2 ^ P * genSelPoly2b b P Q bs ≤ 2 ^ P * genGeom2b b P Q bs.length :=
        Nat.mul_le_mul_left _ hle
      have hbpow : 0 < b ^ (Q * bs.length) := pow_pos (by omega) _
      omega
    · have ih' := ih hf_bs
      have h2 : 2 ^ P * genSelPoly2b b P Q bs < 2 ^ P * genGeom2b b P Q bs.length :=
        Nat.mul_lt_mul_of_pos_left ih' (pow_pos (by decide) P)
      cases bit <;>
        simp only [genSelPoly2b, Bool.false_eq_true, ↓reduceIte, zero_add,
          List.length_cons, genGeom2b] <;> omega

private theorem genGeom2b_coprime_two_b_pow {b P Q N e f : ℕ}
    (hb_odd : Odd b) (hQ : 1 ≤ Q) (hlt : b ^ Q < 2 ^ P) (hN : 1 ≤ N) :
    Nat.Coprime (genGeom2b b P Q N) (2 ^ e * b ^ f) := by
  have hltN : b ^ (Q * N) < 2 ^ (P * N) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_lt_pow_left hlt (by omega)
  have hQN : 1 ≤ Q * N := Nat.mul_pos hQ hN
  have hPN : 1 ≤ P * N := by
    have h1 : 1 < 2 ^ P := lt_of_le_of_lt (Nat.one_le_pow Q b (by obtain ⟨t, rfl⟩ := hb_odd; omega)) hlt
    have hP : 1 ≤ P := by
      by_contra hP0
      have : P = 0 := by omega
      subst this; norm_num at h1
    exact Nat.mul_pos hP hN
  have hdvd : genGeom2b b P Q N ∣ 2 ^ (P * N) - b ^ (Q * N) :=
    ⟨2 ^ P - b ^ Q, by rw [mul_comm (genGeom2b b P Q N), dPQ_mul_genGeom2b b P Q N hlt.le]⟩
  have hodd_bQN : Odd (b ^ (Q * N)) := hb_odd.pow
  have heven_2PN : Even (2 ^ (P * N)) := by
    obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le hPN
    rw [hM, add_comm, pow_succ]
    exact ⟨2 ^ M, by ring⟩
  have hodd_diff : Odd (2 ^ (P * N) - b ^ (Q * N)) := by
    rcases hodd_bQN with ⟨m, hm⟩
    rcases heven_2PN with ⟨n, hn⟩
    refine ⟨n - m - 1, ?_⟩
    omega
  have hcop_diff_2 : Nat.Coprime (2 ^ (P * N) - b ^ (Q * N)) 2 :=
    Nat.coprime_two_right.mpr hodd_diff
  have hcop_diff_b : Nat.Coprime (2 ^ (P * N) - b ^ (Q * N)) b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd (2 ^ (P * N) - b ^ (Q * N)) b
    have hd_diff : d ∣ 2 ^ (P * N) - b ^ (Q * N) := Nat.gcd_dvd_left _ _
    have hd_b : d ∣ b := Nat.gcd_dvd_right _ _
    have hd_bQN : d ∣ b ^ (Q * N) := by
      obtain ⟨A', hA'⟩ := Nat.exists_eq_add_of_le hQN
      rw [hA', add_comm, pow_succ']
      exact dvd_mul_of_dvd_left hd_b _
    have hd_2PN : d ∣ 2 ^ (P * N) := by
      have hadd := dvd_add hd_diff hd_bQN
      rwa [Nat.sub_add_cancel hltN.le] at hadd
    have hcop_2PN_b : Nat.Coprime (2 ^ (P * N)) b :=
      (Nat.coprime_two_left.mpr hb_odd).pow_left (P * N)
    have hd_1 : d ∣ 1 := by
      rw [← hcop_2PN_b.gcd_eq_one]
      exact Nat.dvd_gcd hd_2PN hd_b
    exact Nat.dvd_one.mp hd_1
  have hcop_diff_smooth : Nat.Coprime (2 ^ (P * N) - b ^ (Q * N)) (2 ^ e * b ^ f) :=
    (hcop_diff_2.pow_right e).mul_right (hcop_diff_b.pow_right f)
  exact hcop_diff_smooth.coprime_dvd_left hdvd

/-- **Universal `(2, b, 1)` Adjacent-Swap Synchronous Closure:**
For **every** odd multiplier `b ≥ 1`, any adjacent-swap block pair
`B₀ = u ++ [true, false] ++ v`, `B₁ = u ++ [false, true] ++ v` satisfying `b ^ |B₀|₁ < 2 ^ |B₀|`,
and **every** non-constant selector `s : List Bool` (`true ∈ s ∧ false ∈ s`):
1. `((2 : ℤ)^|w| - (b : ℤ)^|w|₁)` never divides `C_{2,b}(w)` on `w = genBlocksWord B₀ B₁ s`;
2. `w` admits no `|w|`-periodic `IsGenAffineStep 2 b 1` integer trajectory. -/
-- [Manuscript: Section 6, Theorem 6.10 (thm:gen-2b-swap-sync)]
theorem gen_two_b_adjacent_swap_synchronous_nonconst_no_cycle
    (b : ℕ) (hb_odd : Odd b) (hb1 : 1 ≤ b) (u v : List Bool)
    (B₀ B₁ : List Bool)
    (hB₀ : B₀ = u ++ [true, false] ++ v)
    (hB₁ : B₁ = u ++ [false, true] ++ v)
    (hlt : b ^ shortcutOnes B₀ < 2 ^ B₀.length)
    (s : List Bool) (ht : true ∈ s) (hf : false ∈ s) :
    let w := genBlocksWord B₀ B₁ s
    ¬ (((2 : ℤ) ^ w.length - (b : ℤ) ^ shortcutOnes w) ∣
        genHornerDrift (2 : ℤ) (b : ℤ) w) ∧
    ∀ x : ℕ → ℤ,
      (∀ k, x (k + w.length) = x k) →
      (∀ k, IsGenAffineStep 2 b 1 (wordAt w (k % w.length)) (x k) (x (k + 1))) →
      False := by
  intro w
  set P := B₀.length
  set Q := shortcutOnes B₀
  have hB₁_len : B₁.length = P := by
    dsimp [P]; rw [hB₀, hB₁]; simp [List.length_append]
  have hB₁_ones : shortcutOnes B₁ = Q := by
    dsimp [Q]; rw [hB₀, hB₁]; simp [shortcutOnes_append, shortcutOnes]
  have hQ_pos : 1 ≤ Q := by
    dsimp [Q]; rw [hB₀]; simp [shortcutOnes_append, shortcutOnes]; omega
  have hswap : genHornerDrift (2 : ℤ) (b : ℤ) B₁ - genHornerDrift (2 : ℤ) (b : ℤ) B₀ =
      (2 : ℤ) ^ u.length * (b : ℤ) ^ shortcutOnes v := by
    rw [hB₀, hB₁]
    simpa using genHornerDrift_adjacent_swap (2 : ℤ) (b : ℤ) u v
  have hdrift := genHornerDrift_genBlocksWord_two_b b P Q B₀ B₁ rfl hB₁_len rfl hB₁_ones s
  rw [hswap] at hdrift
  have hw_len : w.length = P * s.length := genBlocksWord_length P B₀ B₁ rfl hB₁_len s
  have hw_ones : shortcutOnes w = Q * s.length :=
    genBlocksWord_shortcutOnes Q B₀ B₁ rfl hB₁_ones s
  have hd_eq : (2 : ℤ) ^ w.length - (b : ℤ) ^ shortcutOnes w =
      ((2 ^ P - b ^ Q : ℕ) : ℤ) * (genGeom2b b P Q s.length : ℤ) := by
    rw [hw_len, hw_ones]
    have hmulN := dPQ_mul_genGeom2b b P Q s.length hlt.le
    have hleN : b ^ (Q * s.length) ≤ 2 ^ (P * s.length) := by
      rw [Nat.pow_mul, Nat.pow_mul]
      exact Nat.pow_le_pow_left hlt.le s.length
    have hmulZ : ((2 ^ P - b ^ Q : ℕ) : ℤ) * (genGeom2b b P Q s.length : ℤ) =
        ((2 ^ (P * s.length) - b ^ (Q * s.length) : ℕ) : ℤ) := by
      exact_mod_cast hmulN
    rw [hmulZ, Nat.cast_sub hleN]
    push_cast
    rfl
  have hnd : ¬ (((2 : ℤ) ^ w.length - (b : ℤ) ^ shortcutOnes w) ∣
      genHornerDrift (2 : ℤ) (b : ℤ) w) := by
    intro hdvd
    rw [hd_eq] at hdvd
    have hdvd_G : (genGeom2b b P Q s.length : ℤ) ∣ genHornerDrift (2 : ℤ) (b : ℤ) w :=
      dvd_trans ⟨((2 ^ P - b ^ Q : ℕ) : ℤ), by ring⟩ hdvd
    change (genGeom2b b P Q s.length : ℤ) ∣ genHornerDrift (2 : ℤ) (b : ℤ) (genBlocksWord B₀ B₁ s)
      at hdvd_G
    rw [hdrift] at hdvd_G
    have hdvd_rem : (genGeom2b b P Q s.length : ℤ) ∣
        ((2 : ℤ) ^ u.length * (b : ℤ) ^ shortcutOnes v) * (genSelPoly2b b P Q s : ℤ) := by
      rcases hdvd_G with ⟨q, hq⟩
      refine ⟨q - genHornerDrift (2 : ℤ) (b : ℤ) B₀, ?_⟩
      linarith
    have hdvd_N : genGeom2b b P Q s.length ∣
        (2 ^ u.length * b ^ shortcutOnes v) * genSelPoly2b b P Q s := by
      exact Int.natCast_dvd_natCast.mp (by simpa using hdvd_rem)
    have hs_pos : 1 ≤ s.length := by
      cases s with
      | nil => simp at ht
      | cons _ _ => simp
    have hcop := genGeom2b_coprime_two_b_pow (e := u.length) (f := shortcutOnes v)
      hb_odd hQ_pos hlt hs_pos
    have hdvd_sel : genGeom2b b P Q s.length ∣ genSelPoly2b b P Q s :=
      hcop.dvd_of_dvd_mul_left hdvd_N
    have hsel_pos : 0 < genSelPoly2b b P Q s := genSelPoly2b_pos_of_true_mem b P Q hb1 s ht
    have hsel_lt : genSelPoly2b b P Q s < genGeom2b b P Q s.length :=
      genSelPoly2b_lt_genGeom2b_of_false_mem b P Q hb1 s hf
    have hge := Nat.le_of_dvd hsel_pos hdvd_sel
    omega
  refine ⟨hnd, ?_⟩
  intro x hx_per hstep
  have hcyc := periodic_genAffineStep_cycle_eq (a := 2) (b := b) (c := 1) w x hx_per hstep 0
  simp only [rotateWordLeft, one_mul] at hcyc
  exact hnd ⟨x 0, hcyc.symm⟩

end CollatzAnalytic.MultiBlockSynchronousClosure

#print axioms CollatzAnalytic.MultiBlockSynchronousClosure.kBlocksWord
#print axioms CollatzAnalytic.MultiBlockSynchronousClosure.weightedSelPoly
#print axioms CollatzAnalytic.MultiBlockSynchronousClosure.shortcutWordDrift_kBlocksWord_eq
#print axioms CollatzAnalytic.MultiBlockSynchronousClosure.weightedSelPoly_shift_identity
#print axioms CollatzAnalytic.MultiBlockSynchronousClosure.multi_block_synchronous_nonconst_no_integer_cycle
#print axioms CollatzAnalytic.MultiBlockSynchronousClosure.multi_block_synchronous_all_selectors_no_integer_cycle
#print axioms CollatzAnalytic.MultiBlockSynchronousClosure.ternary_five_three_subshift_no_integer_cycle
#print axioms CollatzAnalytic.MultiBlockSynchronousClosure.high_entropy_seven_four_subshift_no_integer_cycle
#print axioms CollatzAnalytic.MultiBlockSynchronousClosure.gen_two_b_adjacent_swap_synchronous_nonconst_no_cycle
