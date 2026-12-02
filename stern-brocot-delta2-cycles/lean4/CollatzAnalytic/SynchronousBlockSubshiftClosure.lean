/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LowSelfShiftSwapExclusion

/-!
# Stage 1 Side A: All-Selector Positive-Entropy Synchronous `{B₀, B₁}^N` Subshift Closure

Upgrades `LowSelfShiftSwapExclusion` (`t = 2` periodic slips) to **every** selector string
`s : List Bool` (`0 ≤ t ≤ N` block transitions, i.e., the entire $2^N$-word positive-entropy
synchronous subshift `{B₀, B₁}^N`) whenever:
1. `B₀, B₁` share length `P ≥ 1` and ones-count `Q ≥ 1` with `3^Q < 2^P`;
2. Their drift difference factors as `|drift B₁ - drift B₀| = 2^a * 3^b * m` with `1 ≤ m ≤ 2^P - 3^Q`;
3. For constant-selector exclusion, `(2^P - 3^Q)` does not divide `drift B₀` or `drift B₁`.

Main results:
- `shortcutWordDrift_genBlocksWord_eq`: exact selector-polynomial drift decomposition;
- `selPoly_rotateWordLeft1_ne` & `selPoly_rotateWordLeft1_diff_lt_geomPQ`: strict non-vanishing
  and sub-modulus discrepancy under block shift `rotateWordLeft P` for every non-constant `s`;
- `synchronous_subshift_nonconst_no_integer_cycle` & `synchronous_subshift_all_selectors_no_integer_cycle`;
- `five_three_subshift_all_selectors_no_integer_cycle`: all $2^N$ words in `{11010, 10110}^N`
  (`Δ ≤ 2`, topological entropy `1` bit per 5-bit block) cannot realize any integer Collatz cycle.
-/

namespace CollatzAnalytic.SynchronousBlockSubshiftClosure

open CollatzLean
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.LowSelfShiftSwapExclusion

/-! ## 1. Block Words and the Selector Polynomial `selPoly` -/

/-- Concatenation of `B₀` (`false`) and `B₁` (`true`) indexed by selector `s : List Bool`. -/
-- [Manuscript: Section 3, Eq. (sync-word)]
def genBlocksWord (B₀ B₁ : List Bool) : List Bool → List Bool
  | [] => []
  | b :: bs => (if b then B₁ else B₀) ++ genBlocksWord B₀ B₁ bs

/-- Selector polynomial `∑_{j : s[j] = true} 2^(P*j) * 3^(Q*(N - 1 - j))`. -/
-- [Manuscript: Section 3, Eq. (sel-poly)]
def selPoly (P Q : ℕ) : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 3 ^ (Q * bs.length) else 0) + 2 ^ P * selPoly P Q bs

theorem genBlocksWord_length (P : ℕ) (B₀ B₁ : List Bool)
    (h₀ : B₀.length = P) (h₁ : B₁.length = P) (s : List Bool) :
    (genBlocksWord B₀ B₁ s).length = P * s.length := by
  induction s with
  | nil => simp [genBlocksWord]
  | cons b bs ih =>
    cases b <;> simp only [genBlocksWord, Bool.false_eq_true, ↓reduceIte, List.length_append,
      h₀, h₁, ih, List.length_cons] <;> ring

theorem genBlocksWord_shortcutOnes (Q : ℕ) (B₀ B₁ : List Bool)
    (h₀ : shortcutOnes B₀ = Q) (h₁ : shortcutOnes B₁ = Q) (s : List Bool) :
    shortcutOnes (genBlocksWord B₀ B₁ s) = Q * s.length := by
  induction s with
  | nil => simp [genBlocksWord, shortcutOnes]
  | cons b bs ih =>
    cases b <;> simp only [genBlocksWord, Bool.false_eq_true, ↓reduceIte, shortcutOnes_append,
      h₀, h₁, ih, List.length_cons] <;> ring

theorem genBlocksWord_append (B₀ B₁ u v : List Bool) :
    genBlocksWord B₀ B₁ (u ++ v) = genBlocksWord B₀ B₁ u ++ genBlocksWord B₀ B₁ v := by
  induction u with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, genBlocksWord, ih, List.append_assoc]

private theorem rotateWordLeft_length_append (u v : List Bool) :
    rotateWordLeft u.length (u ++ v) = v ++ u := by
  induction u generalizing v with
  | nil => simp [rotateWordLeft]
  | cons x xs ih =>
    simp only [List.length_cons, rotateWordLeft, rotateWordLeft1, List.cons_append,
      List.append_assoc]
    simpa [List.append_assoc] using ih (v ++ [x])

theorem rotateWordLeft_P_genBlocksWord (P : ℕ) (B₀ B₁ : List Bool)
    (h₀ : B₀.length = P) (h₁ : B₁.length = P) (s : List Bool) :
    rotateWordLeft P (genBlocksWord B₀ B₁ s) = genBlocksWord B₀ B₁ (rotateWordLeft1 s) := by
  cases s with
  | nil =>
    have hnil : ∀ r : ℕ, rotateWordLeft r [] = [] := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => simp [rotateWordLeft, rotateWordLeft1, ih]
    simp [genBlocksWord, rotateWordLeft1, hnil]
  | cons b bs =>
    let blk := if b then B₁ else B₀
    have hlen : blk.length = P := by cases b <;> [exact h₀; exact h₁]
    simp only [genBlocksWord, rotateWordLeft1]
    change rotateWordLeft P (blk ++ genBlocksWord B₀ B₁ bs) =
      genBlocksWord B₀ B₁ (bs ++ [b])
    rw [← hlen, rotateWordLeft_length_append blk (genBlocksWord B₀ B₁ bs), genBlocksWord_append]
    cases b <;> simp [blk, genBlocksWord]

/-- Exact affine decomposition of `shortcutWordDrift (genBlocksWord B₀ B₁ s)` in `selPoly P Q s`. -/
-- [Manuscript: Section 3, Lemma 3.1(1) (lem:sel-poly)]
theorem shortcutWordDrift_genBlocksWord_eq (P Q : ℕ) (B₀ B₁ : List Bool)
    (h₀_len : B₀.length = P) (h₁_len : B₁.length = P)
    (h₀_ones : shortcutOnes B₀ = Q) (h₁_ones : shortcutOnes B₁ = Q)
    (s : List Bool) :
    (shortcutWordDrift (genBlocksWord B₀ B₁ s) : ℤ) =
      (shortcutWordDrift B₀ : ℤ) * (geomPQ P Q s.length : ℤ) +
        ((shortcutWordDrift B₁ : ℤ) - (shortcutWordDrift B₀ : ℤ)) * (selPoly P Q s : ℤ) := by
  induction s with
  | nil => simp [genBlocksWord, shortcutWordDrift, geomPQ, selPoly]
  | cons b bs ih =>
    let blk := if b then B₁ else B₀
    have hlen : blk.length = P := by cases b <;> [exact h₀_len; exact h₁_len]
    change (shortcutWordDrift (blk ++ genBlocksWord B₀ B₁ bs) : ℤ) =
      (shortcutWordDrift B₀ : ℤ) * (geomPQ P Q (bs.length + 1) : ℤ) +
        ((shortcutWordDrift B₁ : ℤ) - (shortcutWordDrift B₀ : ℤ)) * (selPoly P Q (b :: bs) : ℤ)
    rw [shortcutWordDrift_append, genBlocksWord_shortcutOnes Q B₀ B₁ h₀_ones h₁_ones bs, hlen]
    push_cast
    rw [ih]
    cases b <;> simp only [blk, Bool.false_eq_true, ↓reduceIte, geomPQ, selPoly] <;>
      push_cast <;> ring

/-! ## 2. Complementarity, Positivity, Sub-Modulus Bound & Non-Vanishing -/

-- [Manuscript: Section 3, Lemma 3.1(2) (lem:sel-poly)]
theorem selPoly_add_map_not (P Q : ℕ) (s : List Bool) :
    selPoly P Q s + selPoly P Q (s.map Bool.not) = geomPQ P Q s.length := by
  induction s with
  | nil => simp [selPoly, geomPQ]
  | cons b bs ih =>
    cases b <;>
      simp only [List.map_cons, Bool.not_false, Bool.not_true, selPoly, List.length_map,
        List.length_cons, Bool.false_eq_true, ↓reduceIte, geomPQ] <;>
      · rw [← ih, Nat.mul_add]; ring

theorem selPoly_le_geomPQ (P Q : ℕ) (s : List Bool) :
    selPoly P Q s ≤ geomPQ P Q s.length := by
  have h := selPoly_add_map_not P Q s
  omega

theorem selPoly_pos_of_true_mem (P Q : ℕ) (s : List Bool) (ht : true ∈ s) :
    0 < selPoly P Q s := by
  induction s with
  | nil => simp at ht
  | cons b bs ih =>
    rw [List.mem_cons] at ht
    cases b
    · rcases ht with h | h
      · contradiction
      · have hbs := ih h
        have h2pos : 0 < 2 ^ P := Nat.pow_pos (by decide)
        rw [selPoly]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        exact Nat.mul_pos h2pos hbs
    · rw [selPoly]
      simp only [↓reduceIte]
      have h3pos : 0 < 3 ^ (Q * bs.length) := Nat.pow_pos (by decide)
      omega

theorem selPoly_lt_geomPQ_of_false_mem (P Q : ℕ) (s : List Bool) (hf : false ∈ s) :
    selPoly P Q s < geomPQ P Q s.length := by
  have ht : true ∈ s.map Bool.not := List.mem_map.mpr ⟨false, hf, rfl⟩
  have hpos := selPoly_pos_of_true_mem P Q (s.map Bool.not) ht
  have hsum := selPoly_add_map_not P Q s
  omega

theorem selPoly_eq_zero_of_all_false (P Q : ℕ) (s : List Bool)
    (hf : ∀ b ∈ s, b = false) :
    selPoly P Q s = 0 := by
  induction s with
  | nil => rfl
  | cons b bs ih =>
    have hb : b = false := hf b (by simp)
    subst hb
    simp [selPoly, ih (fun x hx => hf x (by simp [hx]))]

theorem selPoly_eq_geomPQ_of_all_true (P Q : ℕ) (s : List Bool)
    (ht : ∀ b ∈ s, b = true) :
    selPoly P Q s = geomPQ P Q s.length := by
  have hnot0 : selPoly P Q (s.map Bool.not) = 0 := by
    apply selPoly_eq_zero_of_all_false
    intro x hx
    rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
    simp [ht b hb]
  have hsum := selPoly_add_map_not P Q s
  omega

/-- Clean `selPoly` right-extension by `false`: multiplies by `3^Q`. -/
private theorem selPoly_append_false_clean (P Q : ℕ) (bs : List Bool) :
    selPoly P Q (bs ++ [false]) = 3 ^ Q * selPoly P Q bs := by
  induction bs with
  | nil => simp [selPoly]
  | cons b bs ih =>
    simp only [List.cons_append, selPoly, List.length_append, List.length_cons, List.length_nil]
    rw [ih]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      ring
    · simp only [↓reduceIte]
      have hpow : 3 ^ (Q * (bs.length + 1)) = 3 ^ Q * 3 ^ (Q * bs.length) := by
        rw [Nat.mul_succ, add_comm (Q * bs.length) Q, pow_add]
      rw [hpow]
      ring

private theorem rotateWordLeft1_mem_iff (x : Bool) (s : List Bool) :
    x ∈ rotateWordLeft1 s ↔ x ∈ s := by
  cases s with
  | nil => simp [rotateWordLeft1]
  | cons b bs =>
    simp only [rotateWordLeft1, List.mem_append, List.mem_cons]
    tauto

private theorem rotateWordLeft1_length (s : List Bool) :
    (rotateWordLeft1 s).length = s.length := by
  cases s <;> simp [rotateWordLeft1]

private theorem rotateWordLeft1_map (f : Bool → Bool) (s : List Bool) :
    (rotateWordLeft1 s).map f = rotateWordLeft1 (s.map f) := by
  cases s <;> simp [rotateWordLeft1]

/-- Under `3^Q < 2^P`, shifting ANY non-constant selector `s` strictly changes `selPoly P Q s`. -/
-- [Manuscript: Section 3, Proof of Lemma 3.1(3) (lem:sel-poly)]
theorem selPoly_rotateWordLeft1_ne (P Q : ℕ) (hlt : 3 ^ Q < 2 ^ P)
    (s : List Bool) (ht : true ∈ s) (hf : false ∈ s) :
    selPoly P Q (rotateWordLeft1 s) ≠ selPoly P Q s := by
  cases s with
  | nil => simp at ht
  | cons b bs =>
    cases b
    · have ht_bs : true ∈ bs := by
        rcases List.mem_cons.mp ht with h | h
        · contradiction
        · exact h
      have hpos : 0 < selPoly P Q bs := selPoly_pos_of_true_mem P Q bs ht_bs
      have h1 : selPoly P Q (false :: bs) = 2 ^ P * selPoly P Q bs := by simp [selPoly]
      have h2 : selPoly P Q (rotateWordLeft1 (false :: bs)) = 3 ^ Q * selPoly P Q bs := by
        simp [rotateWordLeft1, selPoly_append_false_clean]
      rw [h1, h2]
      exact ne_of_lt (Nat.mul_lt_mul_of_pos_right hlt hpos)
    · have hf_bs : false ∈ bs := by
        rcases List.mem_cons.mp hf with h | h
        · contradiction
        · exact h
      let s' := (true :: bs).map Bool.not
      have ht' : true ∈ bs.map Bool.not := List.mem_map.mpr ⟨false, hf_bs, rfl⟩
      have hpos' : 0 < selPoly P Q (bs.map Bool.not) :=
        selPoly_pos_of_true_mem P Q (bs.map Bool.not) ht'
      have h1' : selPoly P Q s' = 2 ^ P * selPoly P Q (bs.map Bool.not) := by
        simp [s', List.map_cons, selPoly]
      have h2' : selPoly P Q (rotateWordLeft1 s') =
          3 ^ Q * selPoly P Q (bs.map Bool.not) := by
        simp [s', List.map_cons, rotateWordLeft1, selPoly_append_false_clean]
      have hne' : selPoly P Q (rotateWordLeft1 s') ≠ selPoly P Q s' := by
        rw [h1', h2']
        exact ne_of_lt (Nat.mul_lt_mul_of_pos_right hlt hpos')
      have hsum1 := selPoly_add_map_not P Q (true :: bs)
      change selPoly P Q (true :: bs) + selPoly P Q s' = geomPQ P Q (true :: bs).length at hsum1
      have hsum2 := selPoly_add_map_not P Q (rotateWordLeft1 (true :: bs))
      rw [rotateWordLeft1_length, rotateWordLeft1_map Bool.not (true :: bs)] at hsum2
      change selPoly P Q (rotateWordLeft1 (true :: bs)) + selPoly P Q (rotateWordLeft1 s') =
        geomPQ P Q (true :: bs).length at hsum2
      intro heq
      rw [heq] at hsum2
      apply hne'
      omega

/-- Discrepancy `|selPoly (rot s) - selPoly s|` stays strictly inside `(0, geomPQ P Q s.length)`. -/
-- [Manuscript: Section 3, Lemma 3.1(3) (lem:sel-poly)]
theorem selPoly_rotateWordLeft1_diff_lt_geomPQ (P Q : ℕ) (hlt : 3 ^ Q < 2 ^ P)
    (s : List Bool) (ht : true ∈ s) (hf : false ∈ s) :
    0 < |(selPoly P Q (rotateWordLeft1 s) : ℤ) - (selPoly P Q s : ℤ)| ∧
      |(selPoly P Q (rotateWordLeft1 s) : ℤ) - (selPoly P Q s : ℤ)| <
        (geomPQ P Q s.length : ℤ) := by
  have hne := selPoly_rotateWordLeft1_ne P Q hlt s ht hf
  have hpos_s : 0 < selPoly P Q s := selPoly_pos_of_true_mem P Q s ht
  have hlt_s : selPoly P Q s < geomPQ P Q s.length := selPoly_lt_geomPQ_of_false_mem P Q s hf
  have hpos_r : 0 < selPoly P Q (rotateWordLeft1 s) :=
    selPoly_pos_of_true_mem P Q (rotateWordLeft1 s) ((rotateWordLeft1_mem_iff true s).mpr ht)
  have hlt_r : selPoly P Q (rotateWordLeft1 s) < geomPQ P Q s.length := by
    simpa [rotateWordLeft1_length] using
      selPoly_lt_geomPQ_of_false_mem P Q (rotateWordLeft1 s) ((rotateWordLeft1_mem_iff false s).mpr hf)
  refine ⟨abs_pos.mpr ?_, ?_⟩
  · intro heq
    apply hne
    exact_mod_cast sub_eq_zero.mp heq
  · rw [abs_lt]
    constructor <;> omega

/-! ## 3. Shift-Divisibility Helper & Main Stage-1 Exclusion Theorems -/

private theorem dvd_rotateWordLeft_P_of_dvd_word {P Q : ℕ} (hP : 1 ≤ P)
    (u v : List Bool) (hu_len : u.length = P) (hu_ones : shortcutOnes u = Q)
    (hle : 3 ^ (Q + shortcutOnes v) ≤ 2 ^ (P + v.length)) :
    let w := u ++ v
    let D := 2 ^ w.length - 3 ^ shortcutOnes w
    D ∣ shortcutWordDrift w → D ∣ shortcutWordDrift (v ++ u) := by
  intro w D hdiv
  have hS : w.length = P + v.length := by simp [w, List.length_append, hu_len]
  have hA : shortcutOnes w = Q + shortcutOnes v := by simp [w, shortcutOnes_append, hu_ones]
  have hrot : shortcutWordDrift (v ++ u) =
      3 ^ Q * shortcutWordDrift v + 2 ^ v.length * shortcutWordDrift u := by
    rw [shortcutWordDrift_append, hu_ones]
  have hw_eq : shortcutWordDrift w =
      3 ^ shortcutOnes v * shortcutWordDrift u + 2 ^ P * shortcutWordDrift v := by
    dsimp [w]
    rw [shortcutWordDrift_append, hu_len]
  have hrelZ : (2 : ℤ) ^ P * (shortcutWordDrift (v ++ u) : ℤ) -
      (3 : ℤ) ^ Q * (shortcutWordDrift w : ℤ) =
      (D : ℤ) * (shortcutWordDrift u : ℤ) := by
    have hD_Z : (D : ℤ) = (2 : ℤ) ^ (P + v.length) - (3 : ℤ) ^ (Q + shortcutOnes v) := by
      dsimp [D]
      rw [hS, hA, Int.ofNat_sub hle]
      push_cast
      rfl
    rw [hrot, hw_eq, hD_Z]
    push_cast
    have h2 : (2 : ℤ) ^ (P + v.length) = (2 : ℤ) ^ P * (2 : ℤ) ^ v.length := by rw [pow_add]
    have h3 : (3 : ℤ) ^ (Q + shortcutOnes v) = (3 : ℤ) ^ Q * (3 : ℤ) ^ shortcutOnes v := by rw [pow_add]
    rw [h2, h3]
    ring
  have hdvdZ : (D : ℤ) ∣ (2 : ℤ) ^ P * (shortcutWordDrift (v ++ u) : ℤ) := by
    have hd1 : (D : ℤ) ∣ (3 : ℤ) ^ Q * (shortcutWordDrift w : ℤ) :=
      dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdiv) _
    have hd2 : (D : ℤ) ∣ (D : ℤ) * (shortcutWordDrift u : ℤ) := dvd_mul_right _ _
    have hsum : (D : ℤ) ∣ (D : ℤ) * (shortcutWordDrift u : ℤ) +
        (3 : ℤ) ^ Q * (shortcutWordDrift w : ℤ) := dvd_add hd2 hd1
    have heq : (2 : ℤ) ^ P * (shortcutWordDrift (v ++ u) : ℤ) =
        (D : ℤ) * (shortcutWordDrift u : ℤ) + (3 : ℤ) ^ Q * (shortcutWordDrift w : ℤ) := by linarith
    rwa [heq]
  have hdvd_nat : D ∣ 2 ^ P * shortcutWordDrift (v ++ u) := Int.natCast_dvd.mp hdvdZ
  have h3odd : 3 ^ (Q + shortcutOnes v) % 2 = 1 := by
    induction (Q + shortcutOnes v) with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have h2even : 2 ∣ 2 ^ (P + v.length) := dvd_pow_self 2 (by omega)
  have hDodd : D % 2 = 1 := by
    dsimp [D]
    rw [hS, hA]
    omega
  have hcop : Nat.Coprime D (2 ^ P) :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd => by
      have := Nat.mod_eq_zero_of_dvd hd
      omega).symm.pow_right P
  exact hcop.dvd_of_dvd_mul_left hdvd_nat

/-- **Non-Constant Positive-Entropy `{B₀, B₁}^N` Subshift Exclusion:**
for ANY two blocks `(B₀, B₁)` of shared `(P, Q)` (`1 ≤ P, 1 ≤ Q, 3^Q < 2^P`) whose drift gap
satisfies `|drift B₁ - drift B₀| = 2^a * 3^b * m` with `1 ≤ m ≤ 2^P - 3^Q` (`m = 1` for every
`{2, 3}`-smooth swap pair!), **every non-constant selector `s`** (`true ∈ s ∧ false ∈ s`)
fails `cycleDen w ∣ shortcutWordDrift w` unconditionally. -/
theorem synchronous_subshift_nonconst_no_integer_cycle
    (P Q a b m : ℕ) (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hlt : 3 ^ Q < 2 ^ P)
    (hm_pos : 1 ≤ m) (hm_le : m ≤ 2 ^ P - 3 ^ Q)
    (B₀ B₁ : List Bool)
    (h₀_len : B₀.length = P) (h₁_len : B₁.length = P)
    (h₀_ones : shortcutOnes B₀ = Q) (h₁_ones : shortcutOnes B₁ = Q)
    (hdiff : shortcutWordDrift B₁ + 2 ^ a * 3 ^ b * m = shortcutWordDrift B₀ ∨
      shortcutWordDrift B₀ + 2 ^ a * 3 ^ b * m = shortcutWordDrift B₁) :
    ∀ s : List Bool, true ∈ s → false ∈ s →
      ¬ (cycleDen (genBlocksWord B₀ B₁ s) ∣ shortcutWordDrift (genBlocksWord B₀ B₁ s)) := by
  intro s ht hf hdvd
  set w := genBlocksWord B₀ B₁ s
  set N := s.length
  have hN_pos : 1 ≤ N := List.length_pos_of_ne_nil (by rintro rfl; simp at ht)
  have hw_len : w.length = P * N := genBlocksWord_length P B₀ B₁ h₀_len h₁_len s
  have hw_ones : shortcutOnes w = Q * N := genBlocksWord_shortcutOnes Q B₀ B₁ h₀_ones h₁_ones s
  have hD_eq : cycleDen w = (2 ^ P - 3 ^ Q) * geomPQ P Q N := by
    unfold cycleDen
    rw [hw_len, hw_ones, dPQ_mul_geomPQ P Q N hlt.le]
  have hrot_dvd : cycleDen w ∣ shortcutWordDrift (rotateWordLeft P w) := by
    cases s with
    | nil => simp at ht
    | cons b bs =>
      let blk := if b then B₁ else B₀
      let tail := genBlocksWord B₀ B₁ bs
      have hblk_len : blk.length = P := by cases b <;> [exact h₀_len; exact h₁_len]
      have hblk_ones : shortcutOnes blk = Q := by cases b <;> [exact h₀_ones; exact h₁_ones]
      have hsplit : genBlocksWord B₀ B₁ (b :: bs) = blk ++ tail := rfl
      have hrot_blk : rotateWordLeft P (blk ++ tail) = tail ++ blk := by
        simpa [hblk_len] using rotateWordLeft_length_append blk tail
      have hle_tot : 3 ^ (Q + shortcutOnes tail) ≤ 2 ^ (P + tail.length) := by
        rw [genBlocksWord_length P B₀ B₁ h₀_len h₁_len bs,
          genBlocksWord_shortcutOnes Q B₀ B₁ h₀_ones h₁_ones bs]
        have hlen_c : P + P * bs.length = P * (bs.length + 1) := by ring
        have hones_c : Q + Q * bs.length = Q * (bs.length + 1) := by ring
        rw [hlen_c, hones_c]
        have hpow : (3 ^ Q) ^ (bs.length + 1) ≤ (2 ^ P) ^ (bs.length + 1) :=
          Nat.pow_le_pow_left hlt.le _
        simpa [Nat.pow_mul] using hpow
      have hd_sub := dvd_rotateWordLeft_P_of_dvd_word hP blk tail hblk_len hblk_ones hle_tot
      have hrot_eq : rotateWordLeft P w = tail ++ blk := by
        simpa [w, hsplit] using hrot_blk
      rw [hrot_eq]
      exact hd_sub hdvd
  have hrot_w : rotateWordLeft P w = genBlocksWord B₀ B₁ (rotateWordLeft1 s) :=
    rotateWordLeft_P_genBlocksWord P B₀ B₁ h₀_len h₁_len s
  have hw_drift := shortcutWordDrift_genBlocksWord_eq P Q B₀ B₁ h₀_len h₁_len h₀_ones h₁_ones s
  have hrot_drift := shortcutWordDrift_genBlocksWord_eq P Q B₀ B₁ h₀_len h₁_len h₀_ones h₁_ones
    (rotateWordLeft1 s)
  rw [rotateWordLeft1_length] at hrot_drift
  have hdiff_Z : (shortcutWordDrift (rotateWordLeft P w) : ℤ) - (shortcutWordDrift w : ℤ) =
      ((shortcutWordDrift B₁ : ℤ) - (shortcutWordDrift B₀ : ℤ)) *
        ((selPoly P Q (rotateWordLeft1 s) : ℤ) - (selPoly P Q s : ℤ)) := by
    rw [hrot_w, hrot_drift, hw_drift]
    ring
  have hdvd_diff : (cycleDen w : ℤ) ∣
      ((shortcutWordDrift (rotateWordLeft P w) : ℤ) - (shortcutWordDrift w : ℤ)) :=
    dvd_sub (Int.natCast_dvd_natCast.mpr hrot_dvd) (Int.natCast_dvd_natCast.mpr hdvd)
  rw [hdiff_Z] at hdvd_diff
  have hdvd_abs : cycleDen w ∣
      (m * ((selPoly P Q (rotateWordLeft1 s) : ℤ) - (selPoly P Q s : ℤ)).natAbs) *
        (2 ^ a * 3 ^ b) := by
    have hgap : (shortcutWordDrift B₁ : ℤ) - (shortcutWordDrift B₀ : ℤ) =
        -((2 ^ a * 3 ^ b * m : ℕ) : ℤ) ∨
        (shortcutWordDrift B₁ : ℤ) - (shortcutWordDrift B₀ : ℤ) =
        ((2 ^ a * 3 ^ b * m : ℕ) : ℤ) := by
      rcases hdiff with h1 | h2
      · left; zify at h1 ⊢; linarith
      · right; zify at h2 ⊢; linarith
    have hz : (cycleDen w : ℤ) ∣
        (((m * ((selPoly P Q (rotateWordLeft1 s) : ℤ) - (selPoly P Q s : ℤ)).natAbs) *
          (2 ^ a * 3 ^ b) : ℕ) : ℤ) := by
      have hcast_eq :
          (((m * ((selPoly P Q (rotateWordLeft1 s) : ℤ) - (selPoly P Q s : ℤ)).natAbs) *
            (2 ^ a * 3 ^ b) : ℕ) : ℤ) =
            ((2 ^ a * 3 ^ b * m : ℕ) : ℤ) *
              |(selPoly P Q (rotateWordLeft1 s) : ℤ) - (selPoly P Q s : ℤ)| := by
        rw [Nat.cast_mul, Nat.cast_mul, Int.natCast_natAbs]
        push_cast
        ring
      rw [hcast_eq]
      rcases hgap with hg | hg
      · rw [hg] at hdvd_diff
        rcases abs_choice ((selPoly P Q (rotateWordLeft1 s) : ℤ) - (selPoly P Q s : ℤ)) with h | h
        · rw [h]
          have hd' : (cycleDen w : ℤ) ∣
              -(((2 ^ a * 3 ^ b * m : ℕ) : ℤ) *
                ((selPoly P Q (rotateWordLeft1 s) : ℤ) - (selPoly P Q s : ℤ))) := by
            simpa [neg_mul] using hdvd_diff
          exact dvd_neg.mp hd'
        · rw [h]
          have heq : ((2 ^ a * 3 ^ b * m : ℕ) : ℤ) *
              -((selPoly P Q (rotateWordLeft1 s) : ℤ) - (selPoly P Q s : ℤ)) =
              -((2 ^ a * 3 ^ b * m : ℕ) : ℤ) *
                ((selPoly P Q (rotateWordLeft1 s) : ℤ) - (selPoly P Q s : ℤ)) := by ring
          rw [heq]
          exact hdvd_diff
      · rw [hg] at hdvd_diff
        rcases abs_choice ((selPoly P Q (rotateWordLeft1 s) : ℤ) - (selPoly P Q s : ℤ)) with h | h
        · rw [h]; exact hdvd_diff
        · rw [h]
          have heq : ((2 ^ a * 3 ^ b * m : ℕ) : ℤ) *
              -((selPoly P Q (rotateWordLeft1 s) : ℤ) - (selPoly P Q s : ℤ)) =
              -(((2 ^ a * 3 ^ b * m : ℕ) : ℤ) *
                ((selPoly P Q (rotateWordLeft1 s) : ℤ) - (selPoly P Q s : ℤ))) := by ring
          rw [heq]
          exact dvd_neg.mpr hdvd_diff
    exact Int.natCast_dvd.mp hz
  -- `Nat.Coprime (cycleDen w) (2^a * 3^b)` since `1 ≤ P * N` and `1 ≤ Q * N`
  have hle_tot : 3 ^ (Q * N) ≤ 2 ^ (P * N) := by
    have hpow : (3 ^ Q) ^ N ≤ (2 ^ P) ^ N := Nat.pow_le_pow_left hlt.le N
    simpa [Nat.pow_mul] using hpow
  have hD_odd : cycleDen w % 2 = 1 := by
    unfold cycleDen
    rw [hw_len, hw_ones]
    obtain ⟨t2, ht2⟩ := dvd_pow_self 2 (by nlinarith : P * N ≠ 0)
    have h3 : 3 ^ (Q * N) % 2 = 1 := by
      induction (Q * N) with
      | zero => decide
      | succ k ih => rw [pow_succ]; omega
    omega
  have hD_n3 : cycleDen w % 3 ≠ 0 := by
    unfold cycleDen
    rw [hw_len, hw_ones]
    obtain ⟨t3, ht3⟩ := dvd_pow_self 3 (by nlinarith : Q * N ≠ 0)
    have h2 : 2 ^ (P * N) % 3 ≠ 0 := by
      have hcop : Nat.Coprime (2 ^ (P * N)) 3 := (by decide : Nat.Coprime 2 3).pow_left (P * N)
      intro hm
      have h3d : 3 ∣ 2 ^ (P * N) := Nat.dvd_of_mod_eq_zero hm
      have h1 : 3 ∣ 1 := by
        have hg := Nat.dvd_gcd h3d (dvd_refl 3)
        rwa [hcop] at hg
      exact Nat.Prime.not_dvd_one Nat.prime_three h1
    omega
  have hcop23 : Nat.Coprime (cycleDen w) (2 ^ a * 3 ^ b) := by
    have hc2 : Nat.Coprime (cycleDen w) 2 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd => by
        have := Nat.mod_eq_zero_of_dvd hd; omega).symm
    have hc3 : Nat.Coprime (cycleDen w) 3 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun hd =>
        hD_n3 (Nat.mod_eq_zero_of_dvd hd)).symm
    exact (hc2.pow_right a).mul_right (hc3.pow_right b)
  have hdvd_m : cycleDen w ∣
      m * ((selPoly P Q (rotateWordLeft1 s) : ℤ) - (selPoly P Q s : ℤ)).natAbs :=
    hcop23.dvd_of_dvd_mul_right hdvd_abs
  have hbounds := selPoly_rotateWordLeft1_diff_lt_geomPQ P Q hlt s ht hf
  have hna_pos : 0 < ((selPoly P Q (rotateWordLeft1 s) : ℤ) - (selPoly P Q s : ℤ)).natAbs := by
    exact Int.natAbs_pos.mpr (by intro heq; have h0 := hbounds.1; rw [heq] at h0; simp at h0)
  have hna_lt : ((selPoly P Q (rotateWordLeft1 s) : ℤ) - (selPoly P Q s : ℤ)).natAbs <
      geomPQ P Q N := by
    zify
    exact hbounds.2
  have hprod_pos : 0 < m * ((selPoly P Q (rotateWordLeft1 s) : ℤ) - (selPoly P Q s : ℤ)).natAbs :=
    Nat.mul_pos hm_pos hna_pos
  have hprod_lt : m * ((selPoly P Q (rotateWordLeft1 s) : ℤ) - (selPoly P Q s : ℤ)).natAbs <
      cycleDen w := by
    rw [hD_eq]
    calc m * ((selPoly P Q (rotateWordLeft1 s) : ℤ) - (selPoly P Q s : ℤ)).natAbs
        ≤ (2 ^ P - 3 ^ Q) * ((selPoly P Q (rotateWordLeft1 s) : ℤ) - (selPoly P Q s : ℤ)).natAbs :=
          Nat.mul_le_mul_right _ hm_le
      _ < (2 ^ P - 3 ^ Q) * geomPQ P Q N :=
          Nat.mul_lt_mul_of_pos_left hna_lt (Nat.sub_pos_of_lt hlt)
  have hle_d := Nat.le_of_dvd hprod_pos hdvd_m
  omega

/-- **Complete All-Selector Positive-Entropy `{B₀, B₁}^N` Subshift Closure:**
combining `synchronous_subshift_nonconst_no_integer_cycle` with single-block non-divisibility
`(2^P - 3^Q) ∤ drift B₀` and `(2^P - 3^Q) ∤ drift B₁` rules out **all** $2^N$ words (`s ≠ []`). -/
-- [Manuscript: Section 3, Theorem 3.2(1) (thm:sync-closure)]
theorem synchronous_subshift_all_selectors_no_integer_cycle
    (P Q a b m : ℕ) (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hlt : 3 ^ Q < 2 ^ P)
    (hm_pos : 1 ≤ m) (hm_le : m ≤ 2 ^ P - 3 ^ Q)
    (B₀ B₁ : List Bool)
    (h₀_len : B₀.length = P) (h₁_len : B₁.length = P)
    (h₀_ones : shortcutOnes B₀ = Q) (h₁_ones : shortcutOnes B₁ = Q)
    (hdiff : shortcutWordDrift B₁ + 2 ^ a * 3 ^ b * m = shortcutWordDrift B₀ ∨
      shortcutWordDrift B₀ + 2 ^ a * 3 ^ b * m = shortcutWordDrift B₁)
    (hnd₀ : ¬ ((2 ^ P - 3 ^ Q) ∣ shortcutWordDrift B₀))
    (hnd₁ : ¬ ((2 ^ P - 3 ^ Q) ∣ shortcutWordDrift B₁)) :
    ∀ s : List Bool, s ≠ [] →
      ¬ (cycleDen (genBlocksWord B₀ B₁ s) ∣ shortcutWordDrift (genBlocksWord B₀ B₁ s)) := by
  intro s hs_ne hdvd
  by_cases ht : true ∈ s
  · by_cases hf : false ∈ s
    · exact synchronous_subshift_nonconst_no_integer_cycle P Q a b m hP hQ hlt hm_pos hm_le
        B₀ B₁ h₀_len h₁_len h₀_ones h₁_ones hdiff s ht hf hdvd
    · have hall_t : ∀ x ∈ s, x = true := by
        intro x hx
        cases x
        · exact absurd hx hf
        · rfl
      have hsel := selPoly_eq_geomPQ_of_all_true P Q s hall_t
      have hw_len : (genBlocksWord B₀ B₁ s).length = P * s.length :=
        genBlocksWord_length P B₀ B₁ h₀_len h₁_len s
      have hw_ones : shortcutOnes (genBlocksWord B₀ B₁ s) = Q * s.length :=
        genBlocksWord_shortcutOnes Q B₀ B₁ h₀_ones h₁_ones s
      have hD_eq : cycleDen (genBlocksWord B₀ B₁ s) = (2 ^ P - 3 ^ Q) * geomPQ P Q s.length := by
        unfold cycleDen; rw [hw_len, hw_ones, dPQ_mul_geomPQ P Q s.length hlt.le]
      have hdrift_z := shortcutWordDrift_genBlocksWord_eq P Q B₀ B₁ h₀_len h₁_len h₀_ones h₁_ones s
      rw [hsel] at hdrift_z
      have hdrift : shortcutWordDrift (genBlocksWord B₀ B₁ s) =
          shortcutWordDrift B₁ * geomPQ P Q s.length := by
        zify
        linarith
      rw [hD_eq, hdrift] at hdvd
      have hg_pos : 0 < geomPQ P Q s.length := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hs_ne).ne'
        rw [hk]
        have hmod := geomPQ_mod_two P Q k hP
        exact Nat.pos_of_ne_zero fun h0 => by rw [h0] at hmod; norm_num at hmod
      exact hnd₁ ((Nat.mul_dvd_mul_iff_right hg_pos).mp hdvd)
  · have hall_f : ∀ x ∈ s, x = false := by
      intro x hx
      cases x
      · rfl
      · exact absurd hx ht
    have hsel := selPoly_eq_zero_of_all_false P Q s hall_f
    have hw_len : (genBlocksWord B₀ B₁ s).length = P * s.length :=
      genBlocksWord_length P B₀ B₁ h₀_len h₁_len s
    have hw_ones : shortcutOnes (genBlocksWord B₀ B₁ s) = Q * s.length :=
      genBlocksWord_shortcutOnes Q B₀ B₁ h₀_ones h₁_ones s
    have hD_eq : cycleDen (genBlocksWord B₀ B₁ s) = (2 ^ P - 3 ^ Q) * geomPQ P Q s.length := by
      unfold cycleDen; rw [hw_len, hw_ones, dPQ_mul_geomPQ P Q s.length hlt.le]
    have hdrift_z := shortcutWordDrift_genBlocksWord_eq P Q B₀ B₁ h₀_len h₁_len h₀_ones h₁_ones s
    rw [hsel] at hdrift_z
    have hdrift : shortcutWordDrift (genBlocksWord B₀ B₁ s) =
        shortcutWordDrift B₀ * geomPQ P Q s.length := by
      zify
      simpa using hdrift_z
    rw [hD_eq, hdrift] at hdvd
    have hg_pos : 0 < geomPQ P Q s.length := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hs_ne).ne'
      rw [hk]
      have hmod := geomPQ_mod_two P Q k hP
      exact Nat.pos_of_ne_zero fun h0 => by rw [h0] at hmod; norm_num at hmod
    exact hnd₀ ((Nat.mul_dvd_mul_iff_right hg_pos).mp hdvd)

/-! ## 4. Concrete Instantiation on `{11010, 10110}^N` (`Δ ≤ 2`, Topological Entropy 1/5) -/

def block5Base : List Bool := [true, true, false, true, false]
def block5Slip : List Bool := [true, false, true, true, false]

theorem block5_specs :
    block5Base.length = 5 ∧ shortcutOnes block5Base = 3 ∧
    block5Slip.length = 5 ∧ shortcutOnes block5Slip = 3 ∧
    3 ^ 3 < 2 ^ 5 ∧
    shortcutWordDrift block5Base + 2 ^ 1 * 3 ^ 1 * 1 = shortcutWordDrift block5Slip ∧
    ¬ ((2 ^ 5 - 3 ^ 3) ∣ shortcutWordDrift block5Base) ∧
    ¬ ((2 ^ 5 - 3 ^ 3) ∣ shortcutWordDrift block5Slip) := by
  decide

/-- **Every** word in `{11010, 10110}^N` (`N ≥ 1`, all `2^N` selectors, arbitrary `Δ = 2` transition
count `0 ≤ t ≤ N`) fails `cycleDen w ∣ shortcutWordDrift w`. -/
theorem five_three_subshift_all_selectors_no_integer_cycle :
    ∀ s : List Bool, s ≠ [] →
      ¬ (cycleDen (genBlocksWord block5Base block5Slip s) ∣
        shortcutWordDrift (genBlocksWord block5Base block5Slip s)) :=
  synchronous_subshift_all_selectors_no_integer_cycle 5 3 1 1 1
    (by decide) (by decide) block5_specs.2.2.2.2.1 (by decide) (by decide)
    block5Base block5Slip
    block5_specs.1 block5_specs.2.2.1
    block5_specs.2.1 block5_specs.2.2.2.1
    (Or.inr block5_specs.2.2.2.2.2.1)
    block5_specs.2.2.2.2.2.2.1 block5_specs.2.2.2.2.2.2.2

/-! ## 5. Coprime Positive-Entropy `{11010, 10110}^N ++ 110` Closure via Stammer–Selector Squeeze -/

/-- Coprime suffix block `[true, true, false]` (`length = 3, ones = 2, drift = 5`). -/
def tail3 : List Bool := [true, true, false]

/-- Asynchronous coprime word `genBlocksWord block5Base block5Slip s ++ tail3` (`gcd(5N+3, 3N+2) = 1`). -/
def coprime5Word (s : List Bool) : List Bool :=
  genBlocksWord block5Base block5Slip s ++ tail3

theorem tail3_specs :
    tail3.length = 3 ∧ shortcutOnes tail3 = 2 ∧ shortcutWordDrift tail3 = 5 := by
  decide

theorem coprime5Word_length (s : List Bool) :
    (coprime5Word s).length = 5 * s.length + 3 := by
  simp [coprime5Word, tail3_specs.1, genBlocksWord_length 5 block5Base block5Slip
    block5_specs.1 block5_specs.2.2.1 s]

theorem coprime5Word_shortcutOnes (s : List Bool) :
    shortcutOnes (coprime5Word s) = 3 * s.length + 2 := by
  simp [coprime5Word, shortcutOnes_append, tail3_specs.2.1,
    genBlocksWord_shortcutOnes 3 block5Base block5Slip block5_specs.2.1 block5_specs.2.2.2.1 s]

theorem coprime5Word_coprime (s : List Bool) :
    Nat.Coprime (coprime5Word s).length (shortcutOnes (coprime5Word s)) := by
  rw [coprime5Word_length, coprime5Word_shortcutOnes, Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_one_of_dvd_one
  have hz : ((Nat.gcd (5 * s.length + 3) (3 * s.length + 2) : ℕ) : ℤ) ∣
      (5 : ℤ) * ((3 * s.length + 2 : ℕ) : ℤ) - (3 : ℤ) * ((5 * s.length + 3 : ℕ) : ℤ) :=
    dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) _)
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _)
  have heq : (5 : ℤ) * ((3 * s.length + 2 : ℕ) : ℤ) -
      (3 : ℤ) * ((5 * s.length + 3 : ℕ) : ℤ) = 1 := by
    push_cast; ring
  rw [heq] at hz
  exact Int.natCast_dvd.mp hz

private theorem five_three_coprime_ratio : ∀ N : ℕ, 1 ≤ N →
    3 ^ (3 * N + 2) < 2 ^ (5 * N + 3) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow2 : 2 ^ (5 * (k + 1) + 3) = 32 * 2 ^ (5 * k + 3) := by
      rw [show 5 * (k + 1) + 3 = (5 * k + 3) + 5 by ring, pow_add]; ring
    have hpow3 : 3 ^ (3 * (k + 1) + 2) = 27 * 3 ^ (3 * k + 2) := by
      rw [show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by ring, pow_add]; ring
    rw [hpow2, hpow3]
    omega

theorem coprime5Word_ratio (s : List Bool) (hs : 1 ≤ s.length) :
    3 ^ shortcutOnes (coprime5Word s) < 2 ^ (coprime5Word s).length := by
  rw [coprime5Word_length, coprime5Word_shortcutOnes]
  exact five_three_coprime_ratio s.length hs

/-- **Exact Coprime Stammer–Selector Identity (`five_mul_drift_coprime5Word_eq`):**
for every non-empty selector `s`,
`5 * drift(coprime5Word s) = 29 * D + 54 * (3^(3*N) + 5 * selPoly 5 3 s)`. -/
theorem five_mul_drift_coprime5Word_eq (s : List Bool) (hs : 1 ≤ s.length) :
    5 * shortcutWordDrift (coprime5Word s) =
      29 * cycleDen (coprime5Word s) + 54 * (3 ^ (3 * s.length) + 5 * selPoly 5 3 s) := by
  set N := s.length
  set u := genBlocksWord block5Base block5Slip s
  have hu_len : u.length = 5 * N :=
    genBlocksWord_length 5 block5Base block5Slip block5_specs.1 block5_specs.2.2.1 s
  have hdrift_w : shortcutWordDrift (coprime5Word s) =
      9 * shortcutWordDrift u + 5 * 2 ^ (5 * N) := by
    dsimp [coprime5Word]
    rw [shortcutWordDrift_append, tail3_specs.2.1, tail3_specs.2.2, hu_len]
    ring
  have hdrift_u := shortcutWordDrift_genBlocksWord_eq 5 3 block5Base block5Slip
    block5_specs.1 block5_specs.2.2.1 block5_specs.2.1 block5_specs.2.2.2.1 s
  have hb0 : shortcutWordDrift block5Base = 23 := by decide
  have hb1 : shortcutWordDrift block5Slip = 29 := by decide
  rw [hb0, hb1] at hdrift_u
  have hdg : (5 : ℤ) * (geomPQ 5 3 N : ℤ) = (2 : ℤ) ^ (5 * N) - (3 : ℤ) ^ (3 * N) := by
    have hnat := dPQ_mul_geomPQ 5 3 N (by decide : 3 ^ 3 ≤ 2 ^ 5)
    have hle : 3 ^ (3 * N) ≤ 2 ^ (5 * N) := by
      have hp : (3 ^ 3) ^ N ≤ (2 ^ 5) ^ N := Nat.pow_le_pow_left (by decide) N
      simpa [Nat.pow_mul] using hp
    zify [hle, show 3 ^ 3 ≤ 2 ^ 5 by decide] at hnat
    exact hnat
  have hD_lt := coprime5Word_ratio s hs
  have hD_z : (cycleDen (coprime5Word s) : ℤ) =
      8 * (2 : ℤ) ^ (5 * N) - 9 * (3 : ℤ) ^ (3 * N) := by
    unfold cycleDen
    rw [coprime5Word_length, coprime5Word_shortcutOnes]
    have hle : 3 ^ (3 * N + 2) ≤ 2 ^ (5 * N + 3) := by
      simpa [coprime5Word_length, coprime5Word_shortcutOnes] using hD_lt.le
    rw [Int.ofNat_sub hle]
    push_cast
    rw [pow_add, pow_add]
    ring
  zify
  rw [hdrift_w, hD_z]
  push_cast
  have h5u : (5 : ℤ) * (shortcutWordDrift u : ℤ) =
      23 * ((2 : ℤ) ^ (5 * N) - (3 : ℤ) ^ (3 * N)) + 30 * (selPoly 5 3 s : ℤ) := by
    calc (5 : ℤ) * (shortcutWordDrift u : ℤ)
        = 23 * ((5 : ℤ) * (geomPQ 5 3 N : ℤ)) + 30 * (selPoly 5 3 s : ℤ) := by
            rw [hdrift_u]; ring
      _ = 23 * ((2 : ℤ) ^ (5 * N) - (3 : ℤ) ^ (3 * N)) + 30 * (selPoly 5 3 s : ℤ) := by
            rw [hdg]
  calc (5 : ℤ) * (9 * (shortcutWordDrift u : ℤ) + 5 * (2 : ℤ) ^ (5 * N))
      = 9 * ((5 : ℤ) * (shortcutWordDrift u : ℤ)) + 25 * (2 : ℤ) ^ (5 * N) := by ring
    _ = 9 * (23 * ((2 : ℤ) ^ (5 * N) - (3 : ℤ) ^ (3 * N)) + 30 * (selPoly 5 3 s : ℤ)) +
          25 * (2 : ℤ) ^ (5 * N) := by rw [h5u]
    _ = 29 * (8 * (2 : ℤ) ^ (5 * N) - 9 * (3 : ℤ) ^ (3 * N)) +
          54 * ((3 : ℤ) ^ (3 * N) + 5 * (selPoly 5 3 s : ℤ)) := by ring

private theorem five_three_coprime_gap_bound :
    ∀ N : ℕ, 2 ≤ N → 9 * 3 ^ (3 * N) < 7 * 2 ^ (5 * N) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow2 : 2 ^ (5 * (k + 1)) = 32 * 2 ^ (5 * k) := by
      rw [show 5 * (k + 1) = 5 * k + 5 by ring, pow_add]; ring
    have hpow3 : 3 ^ (3 * (k + 1)) = 27 * 3 ^ (3 * k) := by
      rw [show 3 * (k + 1) = 3 * k + 3 by ring, pow_add]; ring
    rw [hpow2, hpow3]
    omega

/-- **Complete Coprime Positive-Entropy `{11010, 10110}^N ++ 110` Cycle Exclusion:**
for **every** non-empty selector `s : List Bool` (all `2^N` coprime words with `gcd(5N+3, 3N+2) = 1`,
covering high-Hamming-distance Paley/Golomb selectors such as `S = 58, A = 35`),
`cycleDen (coprime5Word s) ∤ shortcutWordDrift (coprime5Word s)`. -/
theorem five_three_coprime_subshift_all_selectors_no_integer_cycle :
    ∀ s : List Bool, s ≠ [] →
      ¬ (cycleDen (coprime5Word s) ∣ shortcutWordDrift (coprime5Word s)) := by
  intro s hs_ne hdvd
  have hs_pos : 1 ≤ s.length := List.length_pos_of_ne_nil hs_ne
  rcases eq_or_lt_of_le hs_pos with hs1 | hs2
  · cases s with
    | nil => contradiction
    | cons b bs =>
      have hbs : bs = [] := by
        simp only [List.length_cons] at hs1
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hbs
      cases b <;> exact absurd hdvd (by decide)
  · set N := s.length
    set D := cycleDen (coprime5Word s)
    set R := 3 ^ (3 * N) + 5 * selPoly 5 3 s
    have hle_ratio : 3 ^ (3 * N + 2) ≤ 2 ^ (5 * N + 3) := by
      have h := (coprime5Word_ratio s hs_pos).le
      rwa [coprime5Word_length, coprime5Word_shortcutOnes] at h
    have hD_odd : D % 2 = 1 := by
      dsimp [D]
      unfold cycleDen
      rw [coprime5Word_length, coprime5Word_shortcutOnes]
      change (2 ^ (5 * N + 3) - 3 ^ (3 * N + 2)) % 2 = 1
      obtain ⟨t2, ht2⟩ := dvd_pow_self 2 (by omega : 5 * N + 3 ≠ 0)
      have h3 : 3 ^ (3 * N + 2) % 2 = 1 := by
        induction (3 * N + 2) with
        | zero => decide
        | succ k ih => rw [pow_succ]; omega
      omega
    have hD_n3 : D % 3 ≠ 0 := by
      dsimp [D]
      unfold cycleDen
      rw [coprime5Word_length, coprime5Word_shortcutOnes]
      change (2 ^ (5 * N + 3) - 3 ^ (3 * N + 2)) % 3 ≠ 0
      obtain ⟨t3, ht3⟩ := dvd_pow_self 3 (by omega : 3 * N + 2 ≠ 0)
      have h2 : 2 ^ (5 * N + 3) % 3 ≠ 0 := by
        have hcop : Nat.Coprime (2 ^ (5 * N + 3)) 3 := (by decide : Nat.Coprime 2 3).pow_left _
        intro hm
        have h3d : 3 ∣ 2 ^ (5 * N + 3) := Nat.dvd_of_mod_eq_zero hm
        have h1 : 3 ∣ 1 := by
          have hg := Nat.dvd_gcd h3d (dvd_refl 3)
          rwa [hcop] at hg
        exact Nat.Prime.not_dvd_one Nat.prime_three h1
      omega
    have hcop54 : Nat.Coprime D 54 := by
      have hc2 : Nat.Coprime D 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd => by
          have := Nat.mod_eq_zero_of_dvd hd; omega).symm
      have hc3 : Nat.Coprime D 3 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun hd =>
          hD_n3 (Nat.mod_eq_zero_of_dvd hd)).symm
      simpa using hc2.mul_right (hc3.pow_right 3)
    have hdvd_5 : D ∣ 5 * shortcutWordDrift (coprime5Word s) := dvd_mul_of_dvd_right hdvd 5
    rw [five_mul_drift_coprime5Word_eq s hs_pos] at hdvd_5
    have hdvd_54R : D ∣ 54 * R := (Nat.dvd_add_right (dvd_mul_left D 29)).mp hdvd_5
    have hdvd_R : D ∣ R := hcop54.dvd_of_dvd_mul_left hdvd_54R
    have hR_pos : 0 < R := by
      dsimp [R]; positivity
    have hsel_le : selPoly 5 3 s ≤ geomPQ 5 3 N := selPoly_le_geomPQ 5 3 s
    have h5g : 5 * geomPQ 5 3 N = 2 ^ (5 * N) - 3 ^ (3 * N) :=
      dPQ_mul_geomPQ 5 3 N (by decide : 3 ^ 3 ≤ 2 ^ 5)
    have h3le2 : 3 ^ (3 * N) ≤ 2 ^ (5 * N) := by
      have hp : (3 ^ 3) ^ N ≤ (2 ^ 5) ^ N := Nat.pow_le_pow_left (by decide) N
      simpa [Nat.pow_mul] using hp
    have hR_le : R ≤ 2 ^ (5 * N) := by
      dsimp [R]
      have h5sel : 5 * selPoly 5 3 s ≤ 2 ^ (5 * N) - 3 ^ (3 * N) := by
        rw [← h5g]; exact Nat.mul_le_mul_left 5 hsel_le
      omega
    have hgap := five_three_coprime_gap_bound N hs2
    have hD_gt : 2 ^ (5 * N) < D := by
      dsimp [D]
      unfold cycleDen
      rw [coprime5Word_length, coprime5Word_shortcutOnes,
        show 5 * N + 3 = (5 * N) + 3 by ring, show 3 * N + 2 = (3 * N) + 2 by ring,
        pow_add, pow_add]
      omega
    have hle_D := Nat.le_of_dvd hR_pos hdvd_R
    omega

/-! ## 6. Universal Adjacent-Swap Synchronous Closure & Uniform Height Sandwich -/

/-- **Universal Single-Swap Subshift Closure:**
for ANY decomposition `B₀ = u ++ [true, false] ++ v` and `B₁ = u ++ [false, true] ++ v` with
`3^Q < 2^P`, `B₁` and `B₀` automatically differ by `2^|u| * 3^ones(v) * 1` (`m = 1 ≤ 2^P - 3^Q`),
so **every non-constant selector** `s` (`true ∈ s ∧ false ∈ s`) fails `cycleDen w ∣ drift w`
without needing single-block non-divisibility hypotheses `(2^P - 3^Q) ∤ drift Bᵢ`. -/
-- [Manuscript: Section 3, Theorem 3.2(2) (thm:sync-closure)]
theorem adjacent_swap_synchronous_nonconst_no_integer_cycle
    (u v : List Bool)
    (hlt : 3 ^ shortcutOnes (u ++ [true, false] ++ v) < 2 ^ (u ++ [true, false] ++ v).length) :
    let B₀ := u ++ [true, false] ++ v
    let B₁ := u ++ [false, true] ++ v
    ∀ s : List Bool, true ∈ s → false ∈ s →
      ¬ (cycleDen (genBlocksWord B₀ B₁ s) ∣ shortcutWordDrift (genBlocksWord B₀ B₁ s)) := by
  intro B₀ B₁ s ht hf
  set P := B₀.length
  set Q := shortcutOnes B₀
  have hP : 1 ≤ P := by dsimp [P, B₀]; simp; omega
  have hQ : 1 ≤ Q := by
    have ho : Q = shortcutOnes u + (1 + shortcutOnes v) := by
      dsimp [Q, B₀]
      simp [shortcutOnes_append, shortcutOnes]
    omega
  have h₁_len : B₁.length = P := by
    dsimp [P, B₀, B₁]; simp
  have h₁_ones : shortcutOnes B₁ = Q := by
    dsimp [Q, B₀, B₁]; simp [shortcutOnes_append, shortcutOnes]
  have hdiff : shortcutWordDrift B₀ + 2 ^ u.length * 3 ^ shortcutOnes v * 1 = shortcutWordDrift B₁ := by
    simpa [B₀, B₁] using (shortcutWordDrift_adjacent_swap u v).symm
  have hgap_pos : 1 ≤ 2 ^ P - 3 ^ Q := by
    change 3 ^ Q < 2 ^ P at hlt
    omega
  exact synchronous_subshift_nonconst_no_integer_cycle P Q u.length (shortcutOnes v) 1
    hP hQ hlt (by decide) hgap_pos B₀ B₁ rfl h₁_len rfl h₁_ones (Or.inr hdiff) s ht hf

/-- **Uniform Rational Height Sandwich on Synchronous Subshifts:**
for any equal-`(P, Q)` pair `(B₀, B₁)` with `3^Q < 2^P` and `drift B₀ ≤ drift B₁`, every selector
`s : List Bool` obeys `drift B₀ / (2^P - 3^Q) ≤ drift(W(s)) / D(W(s)) ≤ drift B₁ / (2^P - 3^Q)`. -/
-- [Manuscript: Section 3, Remark 3.3 (rem:sync-height)]
theorem synchronous_subshift_drift_sandwich
    (P Q : ℕ) (hlt : 3 ^ Q < 2 ^ P)
    (B₀ B₁ : List Bool)
    (h₀_len : B₀.length = P) (h₁_len : B₁.length = P)
    (h₀_ones : shortcutOnes B₀ = Q) (h₁_ones : shortcutOnes B₁ = Q)
    (hle : shortcutWordDrift B₀ ≤ shortcutWordDrift B₁)
    (s : List Bool) :
    shortcutWordDrift B₀ * cycleDen (genBlocksWord B₀ B₁ s) ≤
      (2 ^ P - 3 ^ Q) * shortcutWordDrift (genBlocksWord B₀ B₁ s) ∧
    (2 ^ P - 3 ^ Q) * shortcutWordDrift (genBlocksWord B₀ B₁ s) ≤
      shortcutWordDrift B₁ * cycleDen (genBlocksWord B₀ B₁ s) := by
  have hD : cycleDen (genBlocksWord B₀ B₁ s) = (2 ^ P - 3 ^ Q) * geomPQ P Q s.length := by
    unfold cycleDen
    rw [genBlocksWord_length P B₀ B₁ h₀_len h₁_len s,
      genBlocksWord_shortcutOnes Q B₀ B₁ h₀_ones h₁_ones s,
      dPQ_mul_geomPQ P Q s.length hlt.le]
  have hdr := shortcutWordDrift_genBlocksWord_eq P Q B₀ B₁ h₀_len h₁_len h₀_ones h₁_ones s
  have hsel_le : selPoly P Q s ≤ geomPQ P Q s.length := selPoly_le_geomPQ P Q s
  zify [hlt.le] at hle hsel_le hD ⊢
  rw [hD, hdr]
  have hd_pos : (0 : ℤ) ≤ (2 : ℤ) ^ P - (3 : ℤ) ^ Q := by
    have hlt_z : (3 : ℤ) ^ Q ≤ (2 : ℤ) ^ P := by exact_mod_cast hlt.le
    linarith
  have hsel_nn : (0 : ℤ) ≤ (selPoly P Q s : ℤ) := Int.natCast_nonneg _
  have hgap_nn : (0 : ℤ) ≤ (shortcutWordDrift B₁ : ℤ) - (shortcutWordDrift B₀ : ℤ) := by linarith
  have h1 : (0 : ℤ) ≤ ((shortcutWordDrift B₁ : ℤ) - (shortcutWordDrift B₀ : ℤ)) * (selPoly P Q s : ℤ) :=
    mul_nonneg hgap_nn hsel_nn
  have h2 : ((shortcutWordDrift B₁ : ℤ) - (shortcutWordDrift B₀ : ℤ)) * (selPoly P Q s : ℤ) ≤
      ((shortcutWordDrift B₁ : ℤ) - (shortcutWordDrift B₀ : ℤ)) * (geomPQ P Q s.length : ℤ) :=
    mul_le_mul_of_nonneg_left hsel_le hgap_nn
  constructor
  · have hm := mul_le_mul_of_nonneg_left h1 hd_pos
    linarith
  · have hm := mul_le_mul_of_nonneg_left h2 hd_pos
    linarith

/-! ## 7. Non-Vacuity (`> 2^27`, length `35` & coprime length `33`) and 5-foil verification:
1. Paley-like 7-block `{11010, 10110}^7` word (`35` bits, `21` ones, `D = 2^35 - 3^21 > 2^27`) excluded;
2. Coprime 6-block `{11010, 10110}^6 ++ 110` word (`33` bits, `20` ones, `gcd = 1`, `D > 2^27`) excluded;
3. `3n - 1` at `5` (`2^3 < 3^2`);
4. `ℤ[1/6]` `ghostWord28` (`D = 2^28 - 9 > 2^27`, `D ∤ 5`);
5. `5n + 1` at `13` (`2^10 - 5^3 ≠ 2^10 - 3^3`);
6. `3n + 13` at `211` (`13 ∣ 13 * 5`). -/
example :
    (2 ^ 27 < cycleDen (genBlocksWord block5Base block5Slip
      [true, false, true, true, false, false, true])) ∧
    ¬ (cycleDen (genBlocksWord block5Base block5Slip [true, false, true, true, false, false, true]) ∣
      shortcutWordDrift (genBlocksWord block5Base block5Slip
        [true, false, true, true, false, false, true])) ∧
    (2 ^ 27 < cycleDen (coprime5Word [true, false, true, false, true, true])) ∧
    ¬ (cycleDen (coprime5Word [true, false, true, false, true, true]) ∣
      shortcutWordDrift (coprime5Word [true, false, true, false, true, true])) ∧
    (2 ^ 3 < 3 ^ 2) ∧
    (¬ ((2 : ℤ) ^ 28 - 9) ∣ 5 ∧ (2 : ℤ) ^ 27 < (2 : ℤ) ^ 28 - 9) ∧
    ((2 : ℤ) ^ 10 - 5 ^ 3 = 899 ∧ (2 : ℤ) ^ 10 - 3 ^ 3 = 997) ∧
    (13 ∣ 13 * 5) := by
  refine ⟨by decide, five_three_subshift_all_selectors_no_integer_cycle _ (by simp),
    by decide, five_three_coprime_subshift_all_selectors_no_integer_cycle _ (by simp),
    by decide, ⟨by norm_num, by norm_num⟩, by decide, by decide⟩

end CollatzAnalytic.SynchronousBlockSubshiftClosure

#print axioms CollatzAnalytic.SynchronousBlockSubshiftClosure.shortcutWordDrift_genBlocksWord_eq
#print axioms CollatzAnalytic.SynchronousBlockSubshiftClosure.selPoly_rotateWordLeft1_ne
#print axioms CollatzAnalytic.SynchronousBlockSubshiftClosure.selPoly_rotateWordLeft1_diff_lt_geomPQ
#print axioms CollatzAnalytic.SynchronousBlockSubshiftClosure.synchronous_subshift_nonconst_no_integer_cycle
#print axioms CollatzAnalytic.SynchronousBlockSubshiftClosure.synchronous_subshift_all_selectors_no_integer_cycle
#print axioms CollatzAnalytic.SynchronousBlockSubshiftClosure.five_three_subshift_all_selectors_no_integer_cycle
#print axioms CollatzAnalytic.SynchronousBlockSubshiftClosure.five_mul_drift_coprime5Word_eq
#print axioms CollatzAnalytic.SynchronousBlockSubshiftClosure.five_three_coprime_subshift_all_selectors_no_integer_cycle
#print axioms CollatzAnalytic.SynchronousBlockSubshiftClosure.adjacent_swap_synchronous_nonconst_no_integer_cycle
#print axioms CollatzAnalytic.SynchronousBlockSubshiftClosure.synchronous_subshift_drift_sandwich
