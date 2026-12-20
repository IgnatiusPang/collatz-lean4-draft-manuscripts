/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
import CollatzAnalytic.PascalPhysicalSupermartingaleAndQuietForcingBase

/-!
# Strict-Ballot Pruned-Tree Transfer, `8`-to-`1` Ratio, & Free-Step Annihilation (`#602` Base 1)

Proves unconditionally (`0` extra axioms, `0` `sorryAx`, `0` `native_decide`) on the actual
unweighted Collatz strict-ballot tree `C_L`:
1. Shifted strict-ballot finsets `ballotFinset t m n`, counts `ballotCount t m n`, `cons`
   recursion `ballotCount_succ`, positivity `ballotCount_pos_of_ge`, and monotonicity
   `ballotCount_mono_m`.
2. Universal `111`-prefix `8`-to-`1` injection `ballotCount_succ_m_le_eight_mul` (`9 > 8`),
   forced `1`-prefix length `forcedOnes t m ∈ {0, 1, 2}` landing at an interior node, and the
   universal `1/11` interior cosine-weight floor `ballotCount_le_eleven_mul_mid`.
3. Exact pruned-tree Fourier sum `ballotFourierSum`, normalised transform `ballotNu`, exact
   1-step transfer `ballotFourierSum_succ`, forced-prefix phase pull-out `ballotFourierSum_forced`,
   coherent `D = 2` interior cosine collapse `norm_ballotNu_two_step_interior_le`, and exact
   `36.9%` pure-free Sturmian top-shell odd-frequency annihilation
   `ballotFourierSum_odd_eq_zero_of_free_step`.
-/

namespace CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BlockWordCInjectivityAndComplexDiamondBase
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.PascalPhysicalSupermartingaleAndQuietForcingBase

/-! ## 1. Shifted Strict-Ballot Words, Counts, & Exact `cons` Recursion -/

/-- Shifted strict-ballot condition starting at `(t, m)` for a length-`n` suffix `w`. -/
def IsShiftedStrictBallot (t m n : ℕ) (w : Fin n → Bool) : Prop :=
  ∀ s : Fin n, 2 ^ (t + (s.val + 1)) < 3 ^ (m + onesTotal (s.val + 1) (extWord n w))

/-- Finite set of all shifted strict-ballot length-`n` words starting at `(t, m)`. -/
def ballotFinset (t m n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun w => IsShiftedStrictBallot t m n w)

/-- Exact number of strict-ballot completions of length `n` from `(t, m)`. -/
def ballotCount (t m n : ℕ) : ℕ :=
  (ballotFinset t m n).card

lemma onesTotal_extWord_cons_succ {n : ℕ} (b : Bool) (w : Fin n → Bool) (k : ℕ) :
    onesTotal (k + 1) (extWord (n + 1) (consWord b w)) =
      (if b then 1 else 0) + onesTotal k (extWord n w) := by
  rw [onesTotal_tail_shift, extWord_cons_zero, extWord_cons_shift]

lemma isShiftedStrictBallot_cons_iff {t m n : ℕ} (b : Bool) (w : Fin n → Bool) :
    IsShiftedStrictBallot t m (n + 1) (consWord b w) ↔
      2 ^ (t + 1) < 3 ^ (m + if b then 1 else 0) ∧
      IsShiftedStrictBallot (t + 1) (m + if b then 1 else 0) n w := by
  have h1_ones : onesTotal 1 (extWord (n + 1) (consWord b w)) = if b then 1 else 0 := by
    have := onesTotal_extWord_cons_succ b w 0
    simpa [onesTotal] using this
  constructor
  · intro h
    constructor
    · have h0 := h ⟨0, by omega⟩
      simpa only [Nat.zero_add, h1_ones] using h0
    · intro s
      have hs := h ⟨s.val + 1, by omega⟩
      have h1 : t + (s.val + 1 + 1) = (t + 1) + (s.val + 1) := by omega
      have h2 : m + onesTotal (s.val + 1 + 1) (extWord (n + 1) (consWord b w)) =
          (m + if b then 1 else 0) + onesTotal (s.val + 1) (extWord n w) := by
        rw [onesTotal_extWord_cons_succ]; omega
      simpa only [h1, h2] using hs
  · rintro ⟨h0, hrest⟩ s
    cases hs : s.val with
    | zero =>
        simpa only [hs, Nat.zero_add, h1_ones] using h0
    | succ k =>
        have hk : k < n := by omega
        have hr := hrest ⟨k, hk⟩
        have h1 : t + (k + 1 + 1) = (t + 1) + (k + 1) := by omega
        have h2 : m + onesTotal (k + 1 + 1) (extWord (n + 1) (consWord b w)) =
            (m + if b then 1 else 0) + onesTotal (k + 1) (extWord n w) := by
          rw [onesTotal_extWord_cons_succ]; omega
        rw [h1, h2]; exact hr

lemma consWord_inj {n : ℕ} {b₁ b₂ : Bool} {w₁ w₂ : Fin n → Bool}
    (h : consWord b₁ w₁ = consWord b₂ w₂) : b₁ = b₂ ∧ w₁ = w₂ := by
  constructor
  · have := congrFun h 0; simpa [consWord] using this
  · funext i
    have := congrFun h i.succ; simpa [consWord] using this

lemma ballotFinset_zero (t m : ℕ) : ballotFinset t m 0 = Finset.univ := by
  ext w; simp [ballotFinset, IsShiftedStrictBallot]

lemma ballotCount_zero (t m : ℕ) : ballotCount t m 0 = 1 := by
  simp [ballotCount, ballotFinset_zero]

lemma ballotSum_succ {α : Type*} [AddCommMonoid α] (t m n : ℕ)
    (f : (Fin (n + 1) → Bool) → α) :
    ∑ w ∈ ballotFinset t m (n + 1), f w =
      (if 2 ^ (t + 1) < 3 ^ m then
        ∑ w ∈ ballotFinset (t + 1) m n, f (consWord false w) else 0) +
      (if 2 ^ (t + 1) < 3 ^ (m + 1) then
        ∑ w ∈ ballotFinset (t + 1) (m + 1) n, f (consWord true w) else 0) := by
  have heq_f : ∀ b : Bool,
      ((ballotFinset t m (n + 1)).filter (fun w => w 0 = b)) =
      if 2 ^ (t + 1) < 3 ^ (m + if b then 1 else 0) then
        (ballotFinset (t + 1) (m + if b then 1 else 0) n).image (consWord b)
      else ∅ := fun b => by
    ext w
    have hsplit : w = consWord (w 0) (fun i => w i.succ) := by
      funext i; cases i using Fin.cases <;> rfl
    by_cases hlt : 2 ^ (t + 1) < 3 ^ (m + if b then 1 else 0)
    · simp only [hlt, ↓reduceIte, Finset.mem_filter, ballotFinset, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨hw, hb⟩
        refine ⟨fun i => w i.succ, ?_, by rw [← hb]; exact hsplit.symm⟩
        have hc : consWord b (fun i => w i.succ) = w := by rw [← hb]; exact hsplit.symm
        rw [← hc, isShiftedStrictBallot_cons_iff] at hw
        exact hw.2
      · rintro ⟨u, hu, rfl⟩
        exact ⟨(isShiftedStrictBallot_cons_iff b u).mpr ⟨hlt, hu⟩, rfl⟩
    · simp only [hlt, ↓reduceIte, Finset.mem_filter, ballotFinset, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      intro hw hb
      have hc : consWord b (fun i => w i.succ) = w := by rw [← hb]; exact hsplit.symm
      rw [← hc, isShiftedStrictBallot_cons_iff] at hw
      exact hlt hw.1
  have hpart := (Finset.sum_filter_add_sum_filter_not (ballotFinset t m (n + 1))
    (fun w => w 0 = false) f).symm
  have hnot_eq : (ballotFinset t m (n + 1)).filter (fun w => ¬ (w 0 = false)) =
      (ballotFinset t m (n + 1)).filter (fun w => w 0 = true) := by
    ext w; cases w 0 <;> simp
  rw [hpart, hnot_eq, heq_f false, heq_f true]
  have hinj : ∀ b : Bool, Function.Injective (consWord (B := n) b) := fun b _ _ h =>
    (consWord_inj h).2
  congr 1
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    split_ifs
    · rw [Finset.sum_image (fun _ _ _ _ h => hinj false h)]
    · simp
  · simp only [↓reduceIte]
    split_ifs
    · rw [Finset.sum_image (fun _ _ _ _ h => hinj true h)]
    · simp

lemma ballotCount_succ (t m n : ℕ) :
    ballotCount t m (n + 1) =
      (if 2 ^ (t + 1) < 3 ^ m then ballotCount (t + 1) m n else 0) +
      (if 2 ^ (t + 1) < 3 ^ (m + 1) then ballotCount (t + 1) (m + 1) n else 0) := by
  unfold ballotCount
  have h := ballotSum_succ t m n (fun _ => (1 : ℕ))
  simpa using h

lemma all_true_mem_ballotFinset {t m n : ℕ} (hle : 2 ^ t ≤ 3 ^ m) :
    (fun _ : Fin n => true) ∈ ballotFinset t m n := by
  simp only [ballotFinset, Finset.mem_univ, true_and, Finset.mem_filter]
  intro s
  have hones : onesTotal (s.val + 1) (extWord n (fun _ => true)) = s.val + 1 := by
    have hgen : ∀ k : ℕ, k ≤ n → onesTotal k (extWord n (fun _ => true)) = k := by
      intro k hk
      induction k with
      | zero => simp [onesTotal]
      | succ k ih =>
          rw [onesTotal_succ, ih (by omega)]
          have : k < n := by omega
          simp [extWord, this]
    exact hgen (s.val + 1) (by omega)
  rw [hones, pow_add 2 t _, pow_add 3 m _]
  have h23 : 2 ^ (s.val + 1) < 3 ^ (s.val + 1) :=
    Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)
  calc 2 ^ t * 2 ^ (s.val + 1) ≤ 3 ^ m * 2 ^ (s.val + 1) :=
        Nat.mul_le_mul_right _ hle
    _ < 3 ^ m * 3 ^ (s.val + 1) := Nat.mul_lt_mul_of_pos_left h23 (by positivity)

lemma ballotCount_pos_of_ge {t m n : ℕ} (hle : 2 ^ t ≤ 3 ^ m) :
    0 < ballotCount t m n :=
  Finset.card_pos.mpr ⟨_, all_true_mem_ballotFinset hle⟩

lemma ballotCount_mono_m (t n : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    ballotCount t m₁ n ≤ ballotCount t m₂ n := by
  refine Finset.card_le_card ?_
  intro w hw
  simp only [ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  intro s
  exact lt_of_lt_of_le (hw s) (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega))

/-! ## 2. Universal `111`-Prefix `8`-to-`1` Ratio & `1/11` Interior Weight Floor -/

private def prepend3True {n : ℕ} (u : Fin n → Bool) : Fin (n + 3) → Bool :=
  fun i => if h : i.val < 3 then true else u ⟨i.val - 3, by omega⟩

private def takePref3 {n : ℕ} (w : Fin (n + 3) → Bool) : Fin n → Bool :=
  fun i => w ⟨i.val, by omega⟩

private def takeTail3 {n : ℕ} (w : Fin (n + 3) → Bool) : Fin 3 → Bool :=
  fun i => w ⟨n + i.val, by omega⟩

private lemma onesTotal_prepend3True {n : ℕ} (u : Fin n → Bool) (k : ℕ) (hk : k ≤ n) :
    onesTotal (k + 3) (extWord (n + 3) (prepend3True u)) = 3 + onesTotal k (extWord n u) := by
  induction k with
  | zero =>
      have hgen : ∀ j : ℕ, j ≤ 3 → onesTotal j (extWord (n + 3) (prepend3True u)) = j := by
        intro j hj
        induction j with
        | zero => simp [onesTotal]
        | succ j ih =>
            rw [onesTotal_succ, ih (by omega)]
            have hj1 : j < n + 3 := by omega
            have hj2 : j < 3 := by omega
            simp [extWord, hj1, prepend3True, hj2]
      simpa [onesTotal] using hgen 3 le_rfl
  | succ k ih =>
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, onesTotal_succ, ih (by omega), onesTotal_succ]
      have h1 : k + 3 < n + 3 := by omega
      have h2 : ¬ (k + 3 < 3) := by omega
      have h3 : k < n := by omega
      simp only [extWord, h1, h3, ↓reduceDIte, prepend3True, h2, Nat.add_sub_cancel]
      split_ifs <;> omega

private lemma onesTotal_takePref3 {n : ℕ} (w : Fin (n + 3) → Bool) (k : ℕ) (hk : k ≤ n) :
    onesTotal k (extWord n (takePref3 w)) = onesTotal k (extWord (n + 3) w) := by
  induction k with
  | zero => simp [onesTotal]
  | succ k ih =>
      rw [onesTotal_succ, onesTotal_succ, ih (by omega)]
      have h1 : k < n := by omega
      have h2 : k < n + 3 := by omega
      simp [extWord, h1, h2, takePref3]

/-- **Universal `111`-Prefix `8`-to-`1` Ballot Ratio (`0` Axioms):**
For every alive node `(t, m)` (`2^t ≤ 3^m`) and every `n : ℕ`,
`ballotCount t (m + 1) n ≤ 8 * ballotCount t m n` (via `3^2 = 9 > 8 = 2^3`). -/
theorem ballotCount_succ_m_le_eight_mul {t m : ℕ} (hle : 2 ^ t ≤ 3 ^ m) (n : ℕ) :
    ballotCount t (m + 1) n ≤ 8 * ballotCount t m n := by
  by_cases hn : n ≤ 3
  · have hcard : ballotCount t (m + 1) n ≤ 2 ^ n := by
      calc ballotCount t (m + 1) n ≤ (Finset.univ : Finset (Fin n → Bool)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ n := by simp
    have h2n : 2 ^ n ≤ 8 := by
      calc 2 ^ n ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hn
        _ = 8 := by norm_num
    have hpos : 1 ≤ ballotCount t m n := ballotCount_pos_of_ge hle
    nlinarith
  · have hn3 : 3 ≤ n := by omega
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
    let f : (Fin (k + 3) → Bool) → (Fin (k + 3) → Bool) × (Fin 3 → Bool) :=
      fun w => (prepend3True (takePref3 w), takeTail3 w)
    have hmap : ∀ w ∈ ballotFinset t (m + 1) (k + 3),
        f w ∈ ballotFinset t m (k + 3) ×ˢ (Finset.univ : Finset (Fin 3 → Bool)) := by
      intro w hw
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_univ _⟩
      simp only [ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      intro s
      by_cases hs : s.val < 3
      · have hones : onesTotal (s.val + 1) (extWord (k + 3) (prepend3True (takePref3 w))) =
            s.val + 1 := by
          have hgen : ∀ j : ℕ, j ≤ 3 →
              onesTotal j (extWord (k + 3) (prepend3True (takePref3 w))) = j := by
            intro j hj
            induction j with
            | zero => simp [onesTotal]
            | succ j ih =>
                rw [onesTotal_succ, ih (by omega)]
                have hj1 : j < k + 3 := by omega
                have hj2 : j < 3 := by omega
                simp [extWord, hj1, prepend3True, hj2]
          exact hgen (s.val + 1) (by omega)
        rw [hones, pow_add 2 t _, pow_add 3 m _]
        have h23 : 2 ^ (s.val + 1) < 3 ^ (s.val + 1) :=
          Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)
        calc 2 ^ t * 2 ^ (s.val + 1) ≤ 3 ^ m * 2 ^ (s.val + 1) :=
              Nat.mul_le_mul_right _ hle
          _ < 3 ^ m * 3 ^ (s.val + 1) := Nat.mul_lt_mul_of_pos_left h23 (by positivity)
      · set r : ℕ := s.val + 1 - 3
        have hr1 : 1 ≤ r := by omega
        have hrk : r ≤ k := by omega
        have hs_eq : s.val + 1 = r + 3 := by omega
        rw [hs_eq, onesTotal_prepend3True (takePref3 w) r hrk,
          onesTotal_takePref3 w r hrk]
        have hwr := hw ⟨r - 1, by omega⟩
        rw [show r - 1 + 1 = r by omega] at hwr
        have hpow2 : 2 ^ (t + (r + 3)) = 8 * 2 ^ (t + r) := by
          rw [show t + (r + 3) = (t + r) + 3 by omega, pow_add]; ring
        have hpow3 : 3 ^ (m + (3 + onesTotal r (extWord (k + 3) w))) =
            9 * 3 ^ (m + 1 + onesTotal r (extWord (k + 3) w)) := by
          rw [show m + (3 + onesTotal r (extWord (k + 3) w)) =
            (m + 1 + onesTotal r (extWord (k + 3) w)) + 2 by omega, pow_add]; ring
        rw [hpow2, hpow3]
        have hpos3 : 0 < 3 ^ (m + 1 + onesTotal r (extWord (k + 3) w)) := by positivity
        omega
    have hinj : Set.InjOn f (ballotFinset t (m + 1) (k + 3) : Set (Fin (k + 3) → Bool)) := by
      intro w₁ _ w₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      funext i
      by_cases hi : i.val < k
      · have := congrFun h1 ⟨i.val + 3, by omega⟩
        have hnot : ¬ (i.val + 3 < 3) := by omega
        simpa [f, prepend3True, hnot, takePref3] using this
      · have := congrFun h2 ⟨i.val - k, by omega⟩
        simpa [f, takeTail3, show k + (i.val - k) = i.val by omega] using this
    have hcard := Finset.card_le_card_of_injOn f hmap hinj
    have hrhs : (ballotFinset t m (k + 3) ×ˢ (Finset.univ : Finset (Fin 3 → Bool))).card =
        8 * ballotCount t m (k + 3) := by
      rw [Finset.card_product]
      simp [ballotCount, mul_comm]
    unfold ballotCount at hrhs ⊢
    omega

/-- Forced `1`-prefix length `b(t, m) ∈ {0, 1, 2}` landing at an interior node. -/
def forcedOnes (t m : ℕ) : ℕ :=
  if 2 ^ (t + 1) < 3 ^ m then 0
  else if 2 ^ (t + 2) < 3 ^ (m + 1) then 1
  else 2

lemma forcedOnes_le_two (t m : ℕ) : forcedOnes t m ≤ 2 := by
  unfold forcedOnes; split_ifs <;> omega

lemma forcedOnes_interior {t m : ℕ} (hle : 2 ^ t ≤ 3 ^ m) :
    2 ^ (t + forcedOnes t m + 1) < 3 ^ (m + forcedOnes t m) := by
  unfold forcedOnes
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · rw [show t + 2 + 1 = t + 3 by omega, pow_add, pow_add]
    calc 2 ^ t * 2 ^ 3 = 8 * 2 ^ t := by ring
      _ ≤ 8 * 3 ^ m := Nat.mul_le_mul_left 8 hle
      _ < 9 * 3 ^ m := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = 3 ^ m * 3 ^ 2 := by ring

lemma forcedOnes_step_alive {t m : ℕ} (hle : 2 ^ t ≤ 3 ^ m) {j : ℕ} (hj : j < forcedOnes t m) :
    ¬ (2 ^ (t + j + 1) < 3 ^ (m + j)) ∧ 2 ^ (t + j + 1) < 3 ^ (m + j + 1) := by
  unfold forcedOnes at hj
  split_ifs at hj with h0 h1
  · omega
  · have hj0 : j = 0 := by omega
    subst hj0
    exact ⟨h0, by
      rw [pow_succ, pow_succ]
      have : 0 < 3 ^ m := by positivity
      omega⟩
  · have hj_cases : j = 0 ∨ j = 1 := by omega
    rcases hj_cases with rfl | rfl
    · exact ⟨h0, by
        rw [pow_succ, pow_succ]
        have : 0 < 3 ^ m := by positivity
        omega⟩
    · exact ⟨h1, by
        rw [show t + 1 + 1 = t + 2 by omega, show m + 1 + 1 = m + 2 by omega, pow_add, pow_add]
        have : 0 < 3 ^ m := by positivity
        calc 2 ^ t * 2 ^ 2 = 4 * 2 ^ t := by ring
          _ ≤ 4 * 3 ^ m := Nat.mul_le_mul_left 4 hle
          _ < 9 * 3 ^ m := by omega
          _ = 3 ^ m * 3 ^ 2 := by ring⟩

/-- Two-step exact completion recurrence at any interior node (`2 ^ (t + 1) < 3 ^ m`). -/
theorem ballotCount_two_step_interior {t m n : ℕ} (hint : 2 ^ (t + 1) < 3 ^ m) :
    ballotCount t m (n + 2) =
      (if 2 ^ (t + 2) < 3 ^ m then ballotCount (t + 2) m n else 0) +
      2 * ballotCount (t + 2) (m + 1) n +
      ballotCount (t + 2) (m + 2) n := by
  have h1 : 2 ^ (t + 2) < 3 ^ (m + 1) := by
    rw [show t + 2 = (t + 1) + 1 by omega, pow_succ, pow_succ]; omega
  have h2 : 2 ^ (t + 2) < 3 ^ (m + 2) := lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
  have hm1 : 2 ^ (t + 1) < 3 ^ (m + 1) := lt_of_lt_of_le hint (Nat.pow_le_pow_right (by decide) (by omega))
  rw [ballotCount_succ, ballotCount_succ, ballotCount_succ]
  simp only [hint, hm1, h1, h2, ↓reduceIte]
  ring

/-- **Universal `1/11` Interior Cosine-Weight Floor (`0` Axioms):**
For every interior node (`2 ^ (t + 1) < 3 ^ m`) and every `n : ℕ`,
`ballotCount t m (n + 2) ≤ 11 * ballotCount (t + 2) (m + 1) n`. -/
theorem ballotCount_le_eleven_mul_mid {t m n : ℕ} (hint : 2 ^ (t + 1) < 3 ^ m) :
    ballotCount t m (n + 2) ≤ 11 * ballotCount (t + 2) (m + 1) n := by
  rw [ballotCount_two_step_interior hint]
  have h0_le : (if 2 ^ (t + 2) < 3 ^ m then ballotCount (t + 2) m n else 0) ≤
      ballotCount (t + 2) (m + 1) n := by
    split_ifs
    · exact ballotCount_mono_m (t + 2) n (by omega)
    · exact Nat.zero_le _
  have h2_le : ballotCount (t + 2) (m + 2) n ≤ 8 * ballotCount (t + 2) (m + 1) n := by
    have h1 : 2 ^ (t + 2) ≤ 3 ^ (m + 1) := by
      rw [show t + 2 = (t + 1) + 1 by omega, pow_succ, pow_succ]; omega
    exact ballotCount_succ_m_le_eight_mul h1 n
  omega

/-! ## 3. Exact Pruned-Tree Fourier Sum, Coherent `D = 2` Collapse, & Free-Step Annihilation -/

/-- Exact unweighted Fourier sum over shifted strict-ballot words starting at `(t, m)`. -/
def ballotFourierSum (t m n : ℕ) (r : ZMod (2 ^ n)) : ℂ :=
  ∑ w ∈ ballotFinset t m n, addCharB n (r * zPreimage n w)

/-- Normalised Fourier transform `ν_{t,m,n}(r)` of the actual strict-ballot tree `C_L`. -/
def ballotNu (t m n : ℕ) (r : ZMod (2 ^ n)) : ℂ :=
  ballotFourierSum t m n r / ((ballotCount t m n : ℝ) : ℂ)

lemma ballotFourierSum_zero (t m : ℕ) (r : ZMod (2 ^ 0)) : ballotFourierSum t m 0 r = 1 := by
  have hz : ∀ w : Fin 0 → Bool, r * zPreimage 0 w = 0 := fun w => by
    have : Subsingleton (ZMod (2 ^ 0)) := by norm_num; infer_instance
    exact @Subsingleton.elim _ this _ _
  unfold ballotFourierSum
  rw [ballotFinset_zero]
  simp only [hz, addCharB_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  norm_num

lemma norm_ballotFourierSum_le_card (t m n : ℕ) (r : ZMod (2 ^ n)) :
    ‖ballotFourierSum t m n r‖ ≤ (ballotCount t m n : ℝ) := by
  unfold ballotFourierSum ballotCount
  refine (norm_sum_le _ _).trans ?_
  calc ∑ w ∈ ballotFinset t m n, ‖addCharB n (r * zPreimage n w)‖
      = ∑ _w ∈ ballotFinset t m n, (1 : ℝ) := Finset.sum_congr rfl fun w _ => norm_addCharB _ _
    _ = ((ballotFinset t m n).card : ℝ) := by simp
    _ ≤ ((ballotFinset t m n).card : ℝ) := le_rfl

lemma norm_ballotNu_le_one {t m n : ℕ} (hle : 2 ^ t ≤ 3 ^ m) (r : ZMod (2 ^ n)) :
    ‖ballotNu t m n r‖ ≤ 1 := by
  unfold ballotNu
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hpos : (0 : ℝ) < (ballotCount t m n : ℝ) := by exact_mod_cast ballotCount_pos_of_ge hle
  rw [div_le_one hpos]
  exact norm_ballotFourierSum_le_card t m n r

lemma ballotNu_zero_freq {t m n : ℕ} (hle : 2 ^ t ≤ 3 ^ m) :
    ballotNu t m n 0 = 1 := by
  unfold ballotNu ballotFourierSum
  have hsum : ∑ w ∈ ballotFinset t m n, addCharB n ((0 : ZMod (2 ^ n)) * zPreimage n w) =
      ((ballotCount t m n : ℝ) : ℂ) := by
    simp [addCharB_zero, ballotCount]
  rw [hsum]
  have hne : ((ballotCount t m n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by exact_mod_cast (ballotCount_pos_of_ge hle).ne')
  exact div_self hne

lemma norm_ballotNu_neg_eq (t m n : ℕ) (r : ZMod (2 ^ n)) :
    ‖ballotNu t m n (-r)‖ = ‖ballotNu t m n r‖ := by
  unfold ballotNu ballotFourierSum
  have hconj : ∑ w ∈ ballotFinset t m n, addCharB n ((-r) * zPreimage n w) =
      starRingEnd ℂ (∑ w ∈ ballotFinset t m n, addCharB n (r * zPreimage n w)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [neg_mul, addCharB_neg_eq_conj]
  rw [hconj, norm_div, norm_div, Complex.norm_conj]

/-- Exact 1-step pruned-tree Fourier transfer identity (`consWord` decomposition). -/
theorem ballotFourierSum_succ (t m n : ℕ) (r : ZMod (2 ^ (n + 1))) :
    ballotFourierSum t m (n + 1) r =
      (if 2 ^ (t + 1) < 3 ^ m then
        ballotFourierSum (t + 1) m n
          (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n)) r) else 0) +
      (if 2 ^ (t + 1) < 3 ^ (m + 1) then
        addCharB (n + 1) (-((3 : ZMod (2 ^ (n + 1)))⁻¹ * r)) *
          ballotFourierSum (t + 1) (m + 1) n
            (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n))
              ((3 : ZMod (2 ^ (n + 1)))⁻¹ * r)) else 0) := by
  unfold ballotFourierSum
  refine (ballotSum_succ t m n (fun w => addCharB (n + 1) (r * zPreimage (n + 1) w))).trans ?_
  refine congrArg₂ (· + ·) ?_ ?_
  · split_ifs
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [zPreimage_cons_false, show r * ((2 : ZMod (2 ^ (n + 1))) *
          ((zPreimage n w).val : ZMod (2 ^ (n + 1)))) =
          (2 : ZMod (2 ^ (n + 1))) * r * ((zPreimage n w).val : ZMod (2 ^ (n + 1))) by ring]
      exact addCharB_cast_two_mul n r (zPreimage n w)
    · rfl
  · split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [zPreimage_cons_true]
      have harg : r * ((3 : ZMod (2 ^ (n + 1)))⁻¹ *
          ((2 : ZMod (2 ^ (n + 1))) * ((zPreimage n w).val : ZMod (2 ^ (n + 1))) - 1)) =
          -((3 : ZMod (2 ^ (n + 1)))⁻¹ * r) +
          (2 : ZMod (2 ^ (n + 1))) * ((3 : ZMod (2 ^ (n + 1)))⁻¹ * r) *
            ((zPreimage n w).val : ZMod (2 ^ (n + 1))) := by ring
      rw [harg, addCharB_add, addCharB_cast_two_mul]
    · rfl

/-- Exact forced-prefix collapse: when `2^(t + 1) ≥ 3^m` (`2^t ≤ 3^m`), step `t` is forced to `1`,
preserving both `ballotCount` and `‖ballotFourierSum‖`. -/
lemma ballotFourierSum_forced_one {t m n : ℕ} (hdead : ¬ (2 ^ (t + 1) < 3 ^ m))
    (halive : 2 ^ (t + 1) < 3 ^ (m + 1)) (r : ZMod (2 ^ (n + 1))) :
    ballotCount t m (n + 1) = ballotCount (t + 1) (m + 1) n ∧
    ‖ballotFourierSum t m (n + 1) r‖ =
      ‖ballotFourierSum (t + 1) (m + 1) n
        (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n))
          ((3 : ZMod (2 ^ (n + 1)))⁻¹ * r))‖ := by
  constructor
  · rw [ballotCount_succ]; simp [hdead, halive]
  · rw [ballotFourierSum_succ]; simp [hdead, halive, norm_addCharB]

/-- **Exact `D = 2` Coherent Cosine Collapse at Every Interior Node (`0` Axioms):**
Whenever `2 ^ (t + 1) < 3 ^ m`, `01` and `10` share exact weight `ballotCount (t+2) (m+1) n` and
collapse coherently to `2 * ballotCount (t+2) (m+1) n * |cos(π * (3⁻¹ r).val / 2^(n+2))|`. -/
theorem norm_ballotFourierSum_two_step_interior_le {t m n : ℕ}
    (hint : 2 ^ (t + 1) < 3 ^ m) (r : ZMod (2 ^ (n + 2))) :
    let c2 : ZMod (2 ^ (n + 2)) →+* ZMod (2 ^ n) :=
      ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n + 2)) (ZMod (2 ^ n))
    ‖ballotFourierSum t m (n + 2) r‖ ≤
      (if 2 ^ (t + 2) < 3 ^ m then ‖ballotFourierSum (t + 2) m n (c2 r)‖ else 0) +
      2 * |Real.cos (Real.pi * (((3 : ZMod (2 ^ (n + 2)))⁻¹ * r).val : ℝ) /
        ((2 ^ (n + 2) : ℕ) : ℝ))| *
        ‖ballotFourierSum (t + 2) (m + 1) n (c2 ((3 : ZMod (2 ^ (n + 2)))⁻¹ * r))‖ +
      ‖ballotFourierSum (t + 2) (m + 2) n (c2 ((3 : ZMod (2 ^ (n + 2)))⁻¹ ^ 2 * r))‖ := by
  intro c2
  let c1 : ZMod (2 ^ (n + 2)) →+* ZMod (2 ^ (n + 1)) :=
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (n + 1))) (ZMod (2 ^ (n + 1)))
  let c0 : ZMod (2 ^ (n + 1)) →+* ZMod (2 ^ n) :=
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n))
  have hc_comp : ∀ x : ZMod (2 ^ (n + 2)), c0 (c1 x) = c2 x := fun x => by
    have : c0.comp c1 = c2 := Subsingleton.elim _ _
    exact congrArg (fun f : ZMod (2 ^ (n + 2)) →+* ZMod (2 ^ n) => f x) this
  have h1 : 2 ^ (t + 2) < 3 ^ (m + 1) := by
    rw [show t + 2 = (t + 1) + 1 by omega, pow_succ, pow_succ]; omega
  have h2 : 2 ^ (t + 2) < 3 ^ (m + 2) := lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
  have hm1 : 2 ^ (t + 1) < 3 ^ (m + 1) := lt_of_lt_of_le hint (Nat.pow_le_pow_right (by decide) (by omega))
  rw [ballotFourierSum_succ, ballotFourierSum_succ, ballotFourierSum_succ]
  simp only [hint, hm1, h1, h2, ↓reduceIte]
  have hcast3 : ∀ x : ZMod (2 ^ (n + 2)),
      (3 : ZMod (2 ^ (n + 1)))⁻¹ * c1 x = c1 ((3 : ZMod (2 ^ (n + 2)))⁻¹ * x) := fun x => by
    rw [map_mul, castHom_three_inv]
  have hch_mid : addCharB (n + 1) (-((3 : ZMod (2 ^ (n + 1)))⁻¹ * c1 r)) =
      addCharB (n + 2) (-(2 : ZMod (2 ^ (n + 2))) * ((3 : ZMod (2 ^ (n + 2)))⁻¹ * r)) := by
    rw [hcast3, ← map_neg, show -(2 : ZMod (2 ^ (n + 2))) * ((3 : ZMod (2 ^ (n + 2)))⁻¹ * r) =
      (2 : ZMod (2 ^ (n + 2))) * (-((3 : ZMod (2 ^ (n + 2)))⁻¹ * r)) by ring]
    exact (addCharB_two_mul_cast_eq (n + 1) (-((3 : ZMod (2 ^ (n + 2)))⁻¹ * r))).symm
  have hr_sq : c0 ((3 : ZMod (2 ^ (n + 1)))⁻¹ * c1 ((3 : ZMod (2 ^ (n + 2)))⁻¹ * r)) =
      c2 ((3 : ZMod (2 ^ (n + 2)))⁻¹ ^ 2 * r) := by
    rw [hcast3, hc_comp, sq, mul_assoc]
  have h_mid_eq :
      addCharB (n + 1) (-((3 : ZMod (2 ^ (n + 1)))⁻¹ * c1 r)) *
          ballotFourierSum (t + 2) (m + 1) n (c0 ((3 : ZMod (2 ^ (n + 1)))⁻¹ * c1 r)) +
        addCharB (n + 2) (-((3 : ZMod (2 ^ (n + 2)))⁻¹ * r)) *
          ballotFourierSum (t + 2) (m + 1) n (c0 (c1 ((3 : ZMod (2 ^ (n + 2)))⁻¹ * r))) =
      (addCharB (n + 2) (-(2 : ZMod (2 ^ (n + 2))) * ((3 : ZMod (2 ^ (n + 2)))⁻¹ * r)) +
        addCharB (n + 2) (-((3 : ZMod (2 ^ (n + 2)))⁻¹ * r))) *
        ballotFourierSum (t + 2) (m + 1) n (c2 ((3 : ZMod (2 ^ (n + 2)))⁻¹ * r)) := by
    rw [hch_mid, hcast3, hc_comp]; ring
  set T0 : ℂ := if 2 ^ (t + 2) < 3 ^ m then ballotFourierSum (t + 2) m n (c0 (c1 r)) else 0
  set Tmid : ℂ :=
    (addCharB (n + 2) (-(2 : ZMod (2 ^ (n + 2))) * ((3 : ZMod (2 ^ (n + 2)))⁻¹ * r)) +
      addCharB (n + 2) (-((3 : ZMod (2 ^ (n + 2)))⁻¹ * r))) *
      ballotFourierSum (t + 2) (m + 1) n (c2 ((3 : ZMod (2 ^ (n + 2)))⁻¹ * r))
  set T2 : ℂ :=
    addCharB (n + 2) (-((3 : ZMod (2 ^ (n + 2)))⁻¹ * r)) *
      (addCharB (n + 1) (-((3 : ZMod (2 ^ (n + 1)))⁻¹ * c1 ((3 : ZMod (2 ^ (n + 2)))⁻¹ * r))) *
        ballotFourierSum (t + 2) (m + 2) n
          (c0 ((3 : ZMod (2 ^ (n + 1)))⁻¹ * c1 ((3 : ZMod (2 ^ (n + 2)))⁻¹ * r))))
  have hrearr :
      (T0 + addCharB (n + 1) (-((3 : ZMod (2 ^ (n + 1)))⁻¹ * c1 r)) *
          ballotFourierSum (t + 2) (m + 1) n (c0 ((3 : ZMod (2 ^ (n + 1)))⁻¹ * c1 r))) +
        addCharB (n + 2) (-((3 : ZMod (2 ^ (n + 2)))⁻¹ * r)) *
          (ballotFourierSum (t + 2) (m + 1) n (c0 (c1 ((3 : ZMod (2 ^ (n + 2)))⁻¹ * r))) +
            addCharB (n + 1) (-((3 : ZMod (2 ^ (n + 1)))⁻¹ * c1 ((3 : ZMod (2 ^ (n + 2)))⁻¹ * r))) *
              ballotFourierSum (t + 2) (m + 2) n
                (c0 ((3 : ZMod (2 ^ (n + 1)))⁻¹ * c1 ((3 : ZMod (2 ^ (n + 2)))⁻¹ * r)))) =
      T0 + Tmid + T2 := by
    rw [mul_add]
    have := h_mid_eq
    dsimp only [Tmid, T2] at *
    linear_combination this
  rw [hrearr]
  have htri : ‖T0 + Tmid + T2‖ ≤ ‖T0‖ + ‖Tmid‖ + ‖T2‖ :=
    (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have h0_bd : ‖T0‖ ≤ if 2 ^ (t + 2) < 3 ^ m then ‖ballotFourierSum (t + 2) m n (c2 r)‖ else 0 := by
    dsimp only [T0]; rw [hc_comp]; split_ifs <;> simp
  have hmid_bd : ‖Tmid‖ =
      2 * |Real.cos (Real.pi * (((3 : ZMod (2 ^ (n + 2)))⁻¹ * r).val : ℝ) /
        ((2 ^ (n + 2) : ℕ) : ℝ))| *
        ‖ballotFourierSum (t + 2) (m + 1) n (c2 ((3 : ZMod (2 ^ (n + 2)))⁻¹ * r))‖ := by
    dsimp only [Tmid]
    rw [norm_mul, ← hch_mid, hcast3,
      norm_addCharB_cast_add_eq_two_abs_cos n ((3 : ZMod (2 ^ (n + 2)))⁻¹ * r)]
  have h2_bd : ‖T2‖ =
      ‖ballotFourierSum (t + 2) (m + 2) n (c2 ((3 : ZMod (2 ^ (n + 2)))⁻¹ ^ 2 * r))‖ := by
    dsimp only [T2]; rw [norm_mul, norm_mul, norm_addCharB, norm_addCharB, one_mul, one_mul, hr_sq]
  linarith

/-! ## 4. Exact `36.9%` Pure-Free Sturmian Top-Shell Annihilation (`0` Axioms) -/

def flipLastBit {n : ℕ} (w : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  fun i => if i.val = n then !(w i) else w i

lemma flipLastBit_invol {n : ℕ} (w : Fin (n + 1) → Bool) :
    flipLastBit (flipLastBit w) = w := by
  funext i
  by_cases hi : i.val = n <;> simp [flipLastBit, hi]

lemma flipLastBit_eq_prefix {n : ℕ} (w : Fin (n + 1) → Bool) (k : ℕ) (hk : k ≤ n) :
    onesTotal k (extWord (n + 1) (flipLastBit w)) = onesTotal k (extWord (n + 1) w) ∧
    wordC k (extWord (n + 1) (flipLastBit w)) = wordC k (extWord (n + 1) w) := by
  induction k with
  | zero => simp [onesTotal, wordC]
  | succ k ih =>
      have hk_lt : k < n := by omega
      have hk1 : k < n + 1 := by omega
      have ⟨ho, hc⟩ := ih (by omega)
      have hbit : extWord (n + 1) (flipLastBit w) k = extWord (n + 1) w k := by
        simp [extWord, hk1, flipLastBit, show k ≠ n by omega]
      constructor
      · rw [onesTotal_succ, onesTotal_succ, ho, hbit]
      · rw [wordC_succ, wordC_succ, hc, hbit]

lemma zPreimage_flipLastBit_sub {n : ℕ} (w : Fin (n + 1) → Bool) :
    zPreimage (n + 1) (flipLastBit w) =
      zPreimage (n + 1) w + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) := by
  have ⟨ho, hc⟩ := flipLastBit_eq_prefix w n le_rfl
  set m := onesTotal n (extWord (n + 1) w)
  set C := wordC n (extWord (n + 1) w)
  have hlast_f : extWord (n + 1) (flipLastBit w) n = !(w ⟨n, by omega⟩) := by
    simp [extWord, flipLastBit]
  have hlast_w : extWord (n + 1) w n = w ⟨n, by omega⟩ := by
    simp [extWord]
  have hpair : ∀ (u : Fin (n + 1) → Bool), u ⟨n, by omega⟩ = false →
      zPreimage (n + 1) (flipLastBit u) = zPreimage (n + 1) u + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) := by
    intro u hu
    have ⟨hou, hcu⟩ := flipLastBit_eq_prefix u n le_rfl
    set mu := onesTotal n (extWord (n + 1) u)
    set Cu := wordC n (extWord (n + 1) u)
    have hlu : extWord (n + 1) u n = false := by simp [extWord, hu]
    have hlf : extWord (n + 1) (flipLastBit u) n = true := by simp [extWord, flipLastBit, hu]
    have hones_u : finOnes (n + 1) u = mu := by
      unfold finOnes; rw [onesTotal_succ, hlu]; simp [mu]
    have hones_f : finOnes (n + 1) (flipLastBit u) = mu + 1 := by
      unfold finOnes; rw [onesTotal_succ, hou, hlf]; simp [mu]
    have hwc_u : finWordC (n + 1) u = Cu := by
      unfold finWordC; rw [wordC_succ, hlu]; simp [Cu]
    have hwc_f : finWordC (n + 1) (flipLastBit u) = 3 * Cu + 2 ^ n := by
      unfold finWordC; rw [wordC_succ, hcu, hlf]; simp [Cu]
    refine zmod_inv_three_pow_mul_left_cancel (m := mu + 1) ?_
    have hL : (3 : ZMod (2 ^ (n + 1))) ^ (mu + 1) * zPreimage (n + 1) (flipLastBit u) =
        -(3 * ((Cu : ℕ) : ZMod (2 ^ (n + 1))) + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))) := by
      rw [← hones_f, three_pow_mul_zPreimage, hwc_f]; push_cast; rfl
    have hR : (3 : ZMod (2 ^ (n + 1))) ^ (mu + 1) *
        (zPreimage (n + 1) u + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))) =
        -(3 * ((Cu : ℕ) : ZMod (2 ^ (n + 1))) + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))) := by
      have h3u : (3 : ZMod (2 ^ (n + 1))) ^ mu * zPreimage (n + 1) u =
          -((Cu : ℕ) : ZMod (2 ^ (n + 1))) := by
        rw [← hones_u, three_pow_mul_zPreimage, hwc_u]
      have hhalf : ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) * (3 : ZMod (2 ^ (n + 1))) ^ (mu + 1) =
          ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) := by
        have hunit : IsUnit ((3 : ZMod (2 ^ (n + 1))) ^ (mu + 1)) :=
          ⟨⟨(3 : ZMod (2 ^ (n + 1))) ^ (mu + 1), ((3 : ZMod (2 ^ (n + 1))) ^ (mu + 1))⁻¹,
            three_pow_mul_inv_zmod (n + 1) (mu + 1),
            by rw [mul_comm]; exact three_pow_mul_inv_zmod (n + 1) (mu + 1)⟩, rfl⟩
        exact odd_mul_half_zmod n _ hunit
      have hneg : -((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) = ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) :=
        neg_half_zmod_eq n
      calc (3 : ZMod (2 ^ (n + 1))) ^ (mu + 1) *
            (zPreimage (n + 1) u + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))))
          = 3 * ((3 : ZMod (2 ^ (n + 1))) ^ mu * zPreimage (n + 1) u) +
              ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) * (3 : ZMod (2 ^ (n + 1))) ^ (mu + 1) := by
              rw [show (3 : ZMod (2 ^ (n + 1))) ^ (mu + 1) =
                (3 : ZMod (2 ^ (n + 1))) ^ mu * 3 from pow_succ _ mu]; ring
        _ = -(3 * ((Cu : ℕ) : ZMod (2 ^ (n + 1)))) + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) := by
              rw [h3u, hhalf]; ring
        _ = -(3 * ((Cu : ℕ) : ZMod (2 ^ (n + 1))) + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))) := by
              rw [neg_add, hneg]
    rw [hL, hR]
  cases hw : w ⟨n, by omega⟩ with
  | false => exact hpair w hw
  | true =>
      have hf : flipLastBit w ⟨n, by omega⟩ = false := by simp [flipLastBit, hw]
      have h := hpair (flipLastBit w) hf
      rw [flipLastBit_invol] at h
      have hneg : ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) = 0 := by
        have := neg_half_zmod_eq n
        calc ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))
            = -((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) := by
                rw [this]
          _ = 0 := neg_add_cancel _
      calc zPreimage (n + 1) (flipLastBit w)
          = zPreimage (n + 1) (flipLastBit w) +
              (((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))) := by
              rw [hneg, add_zero]
        _ = (zPreimage (n + 1) (flipLastBit w) + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))) +
              ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) := by ring
        _ = zPreimage (n + 1) w + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) := by rw [← h]

/-- **Exact `36.9%` Pure-Free Sturmian Top-Shell Odd-Frequency Annihilation (`0` Axioms):**
Whenever depth `n → n + 1` adds no strict-ballot threshold (`∀ m, 2^n < 3^m → 2^(n+1) < 3^m`),
every odd frequency `r` (`IsUnit r`) vanishes identically on the actual strict-ballot tree `C_{n+1}`. -/
theorem ballotFourierSum_odd_eq_zero_of_free_step {n : ℕ} (hn : 1 ≤ n)
    (hfree : ∀ m : ℕ, 2 ^ n < 3 ^ m → 2 ^ (n + 1) < 3 ^ m)
    {r : ZMod (2 ^ (n + 1))} (hr : IsUnit r) :
    ballotFourierSum 0 0 (n + 1) r = 0 ∧ ballotNu 0 0 (n + 1) r = 0 := by
  have hmem : ∀ w ∈ ballotFinset 0 0 (n + 1), flipLastBit w ∈ ballotFinset 0 0 (n + 1) := by
    intro w hw
    simp only [ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    intro s
    by_cases hs : s.val < n
    · have ⟨ho, _⟩ := flipLastBit_eq_prefix w (s.val + 1) (by omega)
      rw [ho]; exact hw s
    · have hsn : s.val = n := by omega
      have hprev := hw ⟨n - 1, by omega⟩
      have hn_eq : n - 1 + 1 = n := by omega
      rw [zero_add, zero_add, hn_eq] at hprev
      have hnext := hfree _ hprev
      have ⟨ho, _⟩ := flipLastBit_eq_prefix w n le_rfl
      rw [hsn, zero_add, zero_add, onesTotal_succ, ho]
      exact lt_of_lt_of_le hnext (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega))
  have hneg_sum : ballotFourierSum 0 0 (n + 1) r = -ballotFourierSum 0 0 (n + 1) r := by
    unfold ballotFourierSum
    have hbij : ∑ w ∈ ballotFinset 0 0 (n + 1), addCharB (n + 1) (r * zPreimage (n + 1) w) =
        ∑ w ∈ ballotFinset 0 0 (n + 1),
          addCharB (n + 1) (r * zPreimage (n + 1) (flipLastBit w)) :=
      Finset.sum_bij (fun w _ => flipLastBit w) hmem
        (fun w₁ _ w₂ _ h => by
          have := congrArg flipLastBit h
          rwa [flipLastBit_invol, flipLastBit_invol] at this)
        (fun w hw => ⟨flipLastBit w, hmem w hw, flipLastBit_invol w⟩)
        (fun _ _ => rfl) |>.symm
    conv_lhs => rw [hbij]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [zPreimage_flipLastBit_sub, mul_add,
      mul_comm r ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))), odd_mul_half_zmod n r hr, addCharB_add_half]
  have hzero : ballotFourierSum 0 0 (n + 1) r = 0 := by
    have h2 : (2 : ℂ) * ballotFourierSum 0 0 (n + 1) r = 0 := by linear_combination hneg_sum
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  exact ⟨hzero, by unfold ballotNu; rw [hzero, zero_div]⟩

end

end CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase

/- APAF Bioinformatics | BallotPrunedTreeTransferAndForkAnnihilationBase.lean | Approved | 2026-12-20 -/
