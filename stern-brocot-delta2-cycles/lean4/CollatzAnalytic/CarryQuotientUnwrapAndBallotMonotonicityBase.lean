/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.EvenStepBallotSwapAndTrapezoidTransferBase

/-!
# Carry-Quotient Unwrapping, Fibre Injectivity, & Ballot Survival Monotonicity Base (`#586` Base)

Foundational module for `#586` (`CarryQuotientUnwrapAndEffectiveTwoLogCore`):
1. **Elementary `11`-Prefix Injection (`Fib(B_{P,M}) ↪ C_{2P+2,M+2}`):**
   Prepending two `1`-bits injects every even-step ballot word (and hence every swap fibre
   `wordOfSkel σ τ`) directly into strict forward-ballot words `IsStrictBallotWord (2 * P + 2)`
   with zero Stirling asymptotics.
2. **Bipartite Single-One-Flip Double-Counting Ballot Monotonicity:**
   For `1 ≤ m ≤ 2 * r`, defines finite completion sets `ballotCompletions r m s j` and proves
   exact double counting `m * card(r, m, s, j) ≤ (2 * r - m + 1) * card(r, m - 1, s, j + 1)`,
   yielding exact survival monotonicity `ψ(s, j) ≤ ψ(s, j + 1)`.
3. **Fibre `3^M` Injectivity, Exact Carry-Quotient Unwrapping, & `2`-Adic Reciprocal Window:**
   Proves `3^M ∤ wordC (wordOfSkel σ τ₁) - wordC (wordOfSkel σ τ₂)` for distinct choices in
   `skelSwapChoices σ`, derives `wrapVal σ inv2B M τ + q * 3^M = linSum σ inv2B M τ` with
   `q ≤ swapCount σ`, proves the `2`-adic reciprocal window congruence matching `-3^(-j-1)` at
   offset `2 * P - 2 * s`, and proves `3^(σ(s+1)) * swapGen (s+1) ≡ 4 * swapGen s [ZMOD 3^M]`.
-/

namespace CollatzAnalytic.CarryQuotientUnwrapAndBallotMonotonicityBase

noncomputable section

open scoped BigOperators Classical
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.EvenStepBallotSwapAndTrapezoidTransferBase

/-! ## 1. Elementary `11`-Prefix Injection (`Fib(B_{P,M}) ↪ C_{2P+2, M+2}`) -/

/-- Prepend two `1`-bits (`true`) to a parity word `w : ℕ → Bool`. -/
def prependTT (w : ℕ → Bool) : ℕ → Bool :=
  fun t => if t < 2 then true else w (t - 2)

lemma onesTotal_prependTT (w : ℕ → Bool) :
    ∀ n : ℕ, onesTotal (n + 2) (prependTT w) = onesTotal n w + 2 := by
  intro n
  induction n with
  | zero =>
      rw [show (0 + 2 : ℕ) = 1 + 1 by rfl, onesTotal_succ, onesTotal_succ]
      simp [prependTT, onesTotal]
  | succ n ih =>
      rw [show (n + 1 + 2 : ℕ) = (n + 2) + 1 by omega, onesTotal_succ, ih, onesTotal_succ]
      simp [prependTT, show ¬ n + 2 < 2 by omega]
      omega

private lemma onesTotal_mono (w : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) :
    onesTotal a w ≤ onesTotal b w := by
  have hdiff : b = a + (b - a) := by omega
  rw [hdiff]
  clear hab hdiff
  induction (b - a) with
  | zero => simp
  | succ d ih =>
      rw [← add_assoc, onesTotal_succ]
      exact ih.trans (Nat.le_add_right _ _)

/-- Prepending `11` turns any `evenStepBallotWord P w` into a strict forward-ballot word of
length `2 * P + 2` with odd count `onesTotal (2 * P) w + 2`. -/
theorem evenStepBallot_prependTT_strictBallot {P : ℕ} {w : ℕ → Bool}
    (hw : evenStepBallotWord P w) :
    IsStrictBallotWord (2 * P + 2) (prependTT w) ∧
      onesTotal (2 * P + 2) (prependTT w) = onesTotal (2 * P) w + 2 := by
  refine ⟨fun t ht1 ht2 => ?_, onesTotal_prependTT w (2 * P)⟩
  rcases Nat.lt_trichotomy t 2 with ht_lt2 | rfl | ht_gt2
  · have ht_eq1 : t = 1 := by omega
    rw [ht_eq1, show (1 : ℕ) = 0 + 1 by rfl, onesTotal_succ]
    simp [prependTT, onesTotal]
  · rw [show (2 : ℕ) = 1 + 1 by rfl, onesTotal_succ, onesTotal_succ]
    simp [prependTT, onesTotal]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, t = k + 2 := ⟨t - 2, by omega⟩
    let s : ℕ := k / 2
    have hsP : s ≤ P := by omega
    have hpow2_le : 2 * s + 2 ≤ t := by omega
    have hones_mono : onesTotal (2 * s + 2) (prependTT w) ≤ onesTotal t (prependTT w) :=
      onesTotal_mono (prependTT w) hpow2_le
    have hpref : 4 ^ s < 3 ^ onesTotal (2 * s) w ∨ s = 0 := by
      rcases eq_or_ne s 0 with hs0 | hne
      · right; exact hs0
      · left; exact hw s (Nat.pos_of_ne_zero hne) hsP
    have ht_lt_add : t ≤ 2 * s + 3 := by omega
    have hbase : 2 ^ t ≤ 2 ^ (2 * s + 3) := Nat.pow_le_pow_right (by norm_num) ht_lt_add
    rcases hpref with h4 | hs0
    · have h3_pow : 3 ^ (onesTotal (2 * s) w + 2) ≤ 3 ^ onesTotal t (prependTT w) := by
        rw [← onesTotal_prependTT w (2 * s)]
        exact Nat.pow_le_pow_right (by norm_num) hones_mono
      have h4_eq : 4 ^ s = 2 ^ (2 * s) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      have h23 : 2 ^ (2 * s + 3) = 8 * 4 ^ s := by
        rw [pow_add, ← h4_eq]; norm_num; ring
      have h32 : 3 ^ (onesTotal (2 * s) w + 2) = 9 * 3 ^ onesTotal (2 * s) w := by
        rw [pow_add]; norm_num; ring
      calc 2 ^ t ≤ 2 ^ (2 * s + 3) := hbase
        _ = 8 * 4 ^ s := h23
        _ < 9 * 3 ^ onesTotal (2 * s) w := by omega
        _ = 3 ^ (onesTotal (2 * s) w + 2) := h32.symm
        _ ≤ 3 ^ onesTotal t (prependTT w) := h3_pow
    · have ht_eq3 : t = 3 := by omega
      have h2_le_ones : 2 ≤ onesTotal 3 (prependTT w) := by
        have hm := onesTotal_prependTT w 0
        simp at hm
        calc 2 = onesTotal 2 (prependTT w) := hm.symm
          _ ≤ onesTotal 3 (prependTT w) := onesTotal_mono (prependTT w) (by omega)
      have h9 : 9 ≤ 3 ^ onesTotal 3 (prependTT w) := by
        calc (9 : ℕ) = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ onesTotal 3 (prependTT w) := Nat.pow_le_pow_right (by norm_num) h2_le_ones
      rw [ht_eq3]
      calc (2 : ℕ) ^ 3 = 8 := by norm_num
        _ < 9 := by norm_num
        _ ≤ 3 ^ onesTotal 3 (prependTT w) := h9

/-- Finite set of `Fin (2 * P) → Bool` words satisfying `evenStepBallotWord P` and total weight `M`. -/
def finEvenStepBallotWords (P M : ℕ) : Finset (Fin (2 * P) → Bool) :=
  Finset.univ.filter fun f =>
    evenStepBallotWord P (fun t => if h : t < 2 * P then f ⟨t, h⟩ else false) ∧
      onesTotal (2 * P) (fun t => if h : t < 2 * P then f ⟨t, h⟩ else false) = M

/-- Finite set of `Fin L → Bool` words satisfying `IsStrictBallotWord L` and total weight `M`. -/
def finStrictBallotWords (L M : ℕ) : Finset (Fin L → Bool) :=
  Finset.univ.filter fun f =>
    IsStrictBallotWord L (fun t => if h : t < L then f ⟨t, h⟩ else false) ∧
      onesTotal L (fun t => if h : t < L then f ⟨t, h⟩ else false) = M

theorem fib_evenStepBallot_card_le_strictBallot_add_two (P M : ℕ) :
    (finEvenStepBallotWords P M).card ≤ (finStrictBallotWords (2 * P + 2) (M + 2)).card := by
  let emb : (Fin (2 * P) → Bool) → (Fin (2 * P + 2) → Bool) :=
    fun f i => if hi : i.val < 2 then true else f ⟨i.val - 2, by omega⟩
  refine Finset.card_le_card_of_injOn emb ?_ ?_
  · intro f hf
    simp only [finEvenStepBallotWords, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and] at hf
    let wf : ℕ → Bool := fun t => if h : t < 2 * P then f ⟨t, h⟩ else false
    have hw := evenStepBallot_prependTT_strictBallot hf.1
    have hcongr : ∀ t < 2 * P + 2,
        (if h : t < 2 * P + 2 then emb f ⟨t, h⟩ else false) = prependTT wf t := by
      intro t ht
      dsimp only [emb, prependTT, wf]
      split_ifs
      all_goals first | rfl | omega
    simp only [finStrictBallotWords, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro k hk1 hk2
      rw [onesTotal_congr (fun j hj => hcongr j (by omega))]
      exact hw.1 k hk1 hk2
    · rw [onesTotal_congr (fun j hj => hcongr j hj), hw.2, hf.2]
  · intro f₁ _ f₂ _ heq
    ext ⟨k, hk⟩
    have hcon := congrFun heq ⟨k + 2, by omega⟩
    simpa [emb, show ¬ k + 2 < 2 by omega] using hcon

/-! ## 2. Bipartite Single-One-Flip Double-Counting Ballot Survival Monotonicity -/

/-- Valid remaining length-`2 * r` completions from prefix `(2 * s, j)` with exact odd count `m`. -/
def ballotCompletions (r m s j : ℕ) : Finset (Fin (2 * r) → Bool) :=
  Finset.univ.filter fun v =>
    (Finset.univ.filter fun i : Fin (2 * r) => v i = true).card = m ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ r →
        4 ^ (s + t) < 3 ^ (j + (Finset.univ.filter fun i : Fin (2 * r) => i.val < 2 * t ∧ v i = true).card)

private lemma filter_true_update_false_card {n : ℕ} (v : Fin n → Bool) {i : Fin n}
    (hi : v i = true) :
    (Finset.univ.filter fun x : Fin n => Function.update v i false x = true).card =
      (Finset.univ.filter fun x : Fin n => v x = true).card - 1 := by
  have hfilt :
      (Finset.univ.filter fun x : Fin n => Function.update v i false x = true) =
        (Finset.univ.filter fun x : Fin n => v x = true).erase i := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hxi : x = i
    · subst hxi; simp
    · rw [Function.update_of_ne hxi]; tauto
  have him : i ∈ Finset.univ.filter (fun x : Fin n => v x = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  rw [hfilt, Finset.card_erase_of_mem him]

private lemma filter_prefix_true_update_false_le {n K : ℕ} (v : Fin n → Bool) (i : Fin n) :
    (Finset.univ.filter fun x : Fin n => x.val < K ∧ v x = true).card ≤
      1 + (Finset.univ.filter fun x : Fin n => x.val < K ∧ Function.update v i false x = true).card := by
  let S := Finset.univ.filter fun x : Fin n => x.val < K ∧ v x = true
  let T := Finset.univ.filter fun x : Fin n => x.val < K ∧ Function.update v i false x = true
  have hsub : S ⊆ insert i T := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_insert]
    by_cases hxi : x = i
    · left; exact hxi
    · right
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hx.2.1, by rw [Function.update_of_ne hxi]; exact hx.2.2⟩
  have hcard := Finset.card_le_card hsub
  have hle : (insert i T).card ≤ 1 + T.card := by
    have := Finset.card_insert_le i T
    omega
  exact hcard.trans hle

private lemma filter_false_card_complement {n m : ℕ} (v : Fin n → Bool)
    (hm : (Finset.univ.filter fun x : Fin n => v x = true).card = m) :
    (Finset.univ.filter fun x : Fin n => v x = false).card = n - m := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun x => v x = true)
  have hneg :
      (Finset.univ.filter fun x : Fin n => ¬ v x = true) =
        Finset.univ.filter fun x : Fin n => v x = false := by
    ext x; simp
  rw [Finset.card_univ, Fintype.card_fin, hm, hneg] at hsplit
  omega

/-- Exact bipartite double-counting bound and survival monotonicity:
`m * |C(r, m, s, j)| ≤ (2*r - m + 1) * |C(r, m - 1, s, j + 1)|` and
`ψ(s, j) ≤ ψ(s, j + 1)`. -/
theorem evenStepBallot_completion_double_count {r m s j : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * r) :
    m * (ballotCompletions r m s j).card ≤
      (2 * r - m + 1) * (ballotCompletions r (m - 1) s (j + 1)).card ∧
    ((ballotCompletions r m s j).card : ℝ) / (Nat.choose (2 * r) m : ℝ) ≤
      ((ballotCompletions r (m - 1) s (j + 1)).card : ℝ) /
        (Nat.choose (2 * r) (m - 1) : ℝ) := by
  let lhsPairs :=
    (ballotCompletions r m s j).sigma fun v =>
      Finset.univ.filter (fun i : Fin (2 * r) => v i = true)
  let rhsPairs :=
    (ballotCompletions r (m - 1) s (j + 1)).sigma fun v =>
      Finset.univ.filter (fun i : Fin (2 * r) => v i = false)
  have h_lhs_card : lhsPairs.card = m * (ballotCompletions r m s j).card := by
    rw [Finset.card_sigma]
    have hconst : ∀ v ∈ ballotCompletions r m s j,
        (Finset.univ.filter (fun i : Fin (2 * r) => v i = true)).card = m := fun v hv =>
      (Finset.mem_filter.mp hv).2.1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have h_rhs_card : rhsPairs.card =
      (2 * r - m + 1) * (ballotCompletions r (m - 1) s (j + 1)).card := by
    rw [Finset.card_sigma]
    have hconst : ∀ v ∈ ballotCompletions r (m - 1) s (j + 1),
        (Finset.univ.filter (fun i : Fin (2 * r) => v i = false)).card = 2 * r - m + 1 := by
      intro v hv
      have hfc := filter_false_card_complement v (Finset.mem_filter.mp hv).2.1
      omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have h_inj : lhsPairs.card ≤ rhsPairs.card := by
    refine Finset.card_le_card_of_injOn (fun p => ⟨Function.update p.1 p.2 false, p.2⟩) ?_ ?_
    · rintro ⟨v, i⟩ hp
      rw [Finset.mem_coe, Finset.mem_sigma] at hp
      rcases hp with ⟨hv, hi⟩
      dsimp only at hv hi
      rw [ballotCompletions, Finset.mem_filter] at hv
      rw [Finset.mem_filter] at hi
      rcases hv.2 with ⟨hm_v, hbal_v⟩
      have hi_true : v i = true := hi.2
      rw [Finset.mem_coe, Finset.mem_sigma]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun t ht1 htr => ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      · rw [filter_true_update_false_card v hi_true, hm_v]
      · have hle := filter_prefix_true_update_false_le v i (K := 2 * t)
        have hbal := hbal_v t ht1 htr
        have hexp : j + (Finset.univ.filter fun x : Fin (2 * r) => x.val < 2 * t ∧ v x = true).card ≤
            (j + 1) + (Finset.univ.filter fun x : Fin (2 * r) =>
              x.val < 2 * t ∧ Function.update v i false x = true).card := by omega
        exact lt_of_lt_of_le hbal (Nat.pow_le_pow_right (by norm_num) hexp)
    · rintro ⟨v₁, i₁⟩ hp₁ ⟨v₂, i₂⟩ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
      rcases hp₁ with ⟨_, hi₁⟩
      rcases hp₂ with ⟨_, hi₂⟩
      dsimp only at hi₁ hi₂
      rw [Finset.mem_filter] at hi₁ hi₂
      have hi_eq : i₁ = i₂ := congrArg Sigma.snd heq
      subst hi_eq
      have hv_up : Function.update v₁ i₁ false = Function.update v₂ i₁ false := by
        simpa using congrArg Sigma.fst heq
      have hv_eq : v₁ = v₂ := by
        ext x
        by_cases hxi : x = i₁
        · subst hxi; rw [hi₁.2, hi₂.2]
        · have hx := congrFun hv_up x
          rwa [Function.update_of_ne hxi, Function.update_of_ne hxi] at hx
      cases hv_eq; rfl
  have hmain : m * (ballotCompletions r m s j).card ≤
      (2 * r - m + 1) * (ballotCompletions r (m - 1) s (j + 1)).card := by
    rwa [← h_lhs_card, ← h_rhs_card]
  refine ⟨hmain, ?_⟩
  have hchoose : m * Nat.choose (2 * r) m = (2 * r - m + 1) * Nat.choose (2 * r) (m - 1) := by
    have hmul := Nat.choose_succ_right_eq (2 * r) (m - 1)
    have hm_succ : (m - 1) + 1 = m := by omega
    have hsub : 2 * r - (m - 1) = 2 * r - m + 1 := by omega
    rw [hm_succ, hsub] at hmul
    rw [mul_comm, hmul, mul_comm]
  have hc1_pos : (0 : ℝ) < (Nat.choose (2 * r) m : ℝ) := by
    exact_mod_cast Nat.choose_pos hm2
  have hc0_pos : (0 : ℝ) < (Nat.choose (2 * r) (m - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m - 1 ≤ 2 * r)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  rw [div_le_div_iff₀ hc1_pos hc0_pos]
  have hmain_r : (m : ℝ) * ((ballotCompletions r m s j).card : ℝ) ≤
      ((2 * r - m + 1 : ℕ) : ℝ) * ((ballotCompletions r (m - 1) s (j + 1)).card : ℝ) := by
    exact_mod_cast hmain
  have hchoose_r : (m : ℝ) * (Nat.choose (2 * r) m : ℝ) =
      ((2 * r - m + 1 : ℕ) : ℝ) * (Nat.choose (2 * r) (m - 1) : ℝ) := by
    exact_mod_cast hchoose
  nlinarith

/-! ## 3. Swap-Fibre `3^M` Injectivity, Carry-Quotient Unwrap, & `2`-Adic Reciprocal Window -/

/-- Flipping bit `swapBit τ s` is `0` when `τ s = true` (`pair (1, 0)`) and `1` when `τ s = false`
(`pair (0, 1)`), adding `3^(remOnesAfter σ s) * 2^(2 * s)` to `wordC`. -/
def swapBit {P : ℕ} (τ : Fin P → Bool) (s : Fin P) : ℕ :=
  if τ s then 0 else 1

private lemma remOnesAfter_add_le {P M : ℕ} {σ : Fin P → Fin 3} (hM : (∑ i : Fin P, (σ i).val) = M)
    (s : Fin P) (hs1 : (σ s).val = 1) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin P => j.val < s.val), (σ j).val) + 1 +
      remOnesAfter σ s = M := by
  have hpart :
      (Finset.univ : Finset (Fin P)) =
        insert s ((Finset.univ.filter fun j : Fin P => j.val < s.val) ∪
          (Finset.univ.filter fun j : Fin P => s.val < j.val)) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and]
    rcases Nat.lt_trichotomy j.val s.val with hlt | heq | hgt
    · simp [hlt]
    · simp [Fin.ext heq]
    · simp [hgt]
  have hdisj : Disjoint
      (Finset.univ.filter fun j : Fin P => j.val < s.val)
      (Finset.univ.filter fun j : Fin P => s.val < j.val) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_filter] at hj1 hj2
    omega
  have hnin : s ∉ (Finset.univ.filter fun j : Fin P => j.val < s.val) ∪
      (Finset.univ.filter fun j : Fin P => s.val < j.val) := by
    simp
  have hsum_all : (∑ i ∈ (Finset.univ : Finset (Fin P)), (σ i).val) =
      (σ s).val +
        ((∑ j ∈ Finset.univ.filter (fun j : Fin P => j.val < s.val), (σ j).val) +
          remOnesAfter σ s) := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_insert hnin, Finset.sum_union hdisj]
    rfl
  omega

private lemma not_three_dvd_two_pow (k : ℕ) : ¬ ((3 : ℤ) ∣ (2 : ℤ) ^ k) := by
  intro hd
  have hcop : IsCoprime (3 : ℤ) ((2 : ℤ) ^ k) :=
    IsCoprime.pow_right (by decide : IsCoprime (3 : ℤ) 2)
  have h1 : (3 : ℤ) ∣ 1 := hcop.dvd_of_dvd_mul_left (by rw [mul_one]; exact hd)
  omega

/-- Strict `3^M` injectivity across every swap fibre `skelSwapChoices σ`: distinct choices never
collide modulo `3^M` (equivalently `T^(2*P)` is strictly injective on `skelSwapChoices σ`). -/
theorem swap_fiber_three_adic_injective {P M : ℕ} {σ : Fin P → Fin 3}
    (hM : (∑ i : Fin P, (σ i).val) = M)
    {τ₁ τ₂ : Fin P → Bool} (hτ₁ : τ₁ ∈ skelSwapChoices σ) (hτ₂ : τ₂ ∈ skelSwapChoices σ)
    (hne : τ₁ ≠ τ₂) :
    ¬ ((3 : ℤ) ^ M ∣
      (wordC (2 * P) (wordOfSkel σ τ₁) : ℤ) - (wordC (2 * P) (wordOfSkel σ τ₂) : ℤ)) := by
  let diff := Finset.univ.filter fun s : Fin P => τ₁ s ≠ τ₂ s
  have hne_diff : diff.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext s
    by_contra hs
    have hm : s ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
    rw [hemp] at hm
    exact Finset.notMem_empty s hm
  let s_star : Fin P := diff.max' hne_diff
  have hs_mem : s_star ∈ diff := Finset.max'_mem diff hne_diff
  have hs_ne : τ₁ s_star ≠ τ₂ s_star := (Finset.mem_filter.mp hs_mem).2
  have hs1 : (σ s_star).val = 1 := by
    by_contra hn1
    simp only [skelSwapChoices, Finset.mem_filter, Finset.mem_univ, true_and] at hτ₁ hτ₂
    exact hs_ne (by rw [hτ₁ s_star hn1, hτ₂ s_star hn1])
  have hrem_le : remOnesAfter σ s_star + 1 ≤ M := by
    have := remOnesAfter_add_le hM s_star hs1
    omega
  have hdvd_le : (3 : ℤ) ^ (remOnesAfter σ s_star + 1) ∣ (3 : ℤ) ^ M :=
    pow_dvd_pow (3 : ℤ) hrem_le
  intro hdivM
  have hdiv_r1 : (3 : ℤ) ^ (remOnesAfter σ s_star + 1) ∣
      (wordC (2 * P) (wordOfSkel σ τ₁) : ℤ) - (wordC (2 * P) (wordOfSkel σ τ₂) : ℤ) :=
    dvd_trans hdvd_le hdivM
  rw [wordC_wordOfSkel_eq P σ τ₁, wordC_wordOfSkel_eq P σ τ₂] at hdiv_r1
  push_cast at hdiv_r1
  rw [← Finset.sum_sub_distrib] at hdiv_r1
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin P))
    (fun s => (3 : ℤ) ^ remOnesAfter σ s * (2 : ℤ) ^ (2 * s.val) * (pairWordC (σ s) (τ₁ s) : ℤ) -
      (3 : ℤ) ^ remOnesAfter σ s * (2 : ℤ) ^ (2 * s.val) * (pairWordC (σ s) (τ₂ s) : ℤ))
    (Finset.mem_univ s_star)
  have h_erase_div : (3 : ℤ) ^ (remOnesAfter σ s_star + 1) ∣
      ∑ s ∈ Finset.univ.erase s_star,
        ((3 : ℤ) ^ remOnesAfter σ s * (2 : ℤ) ^ (2 * s.val) * (pairWordC (σ s) (τ₁ s) : ℤ) -
         (3 : ℤ) ^ remOnesAfter σ s * (2 : ℤ) ^ (2 * s.val) * (pairWordC (σ s) (τ₂ s) : ℤ)) := by
    refine Finset.dvd_sum fun s hs => ?_
    rw [Finset.mem_erase] at hs
    by_cases hτ_eq : τ₁ s = τ₂ s
    · rw [hτ_eq, sub_self]; exact dvd_zero _
    · have hs_in : s ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_eq⟩
      have hs_le : s ≤ s_star := Finset.le_max' diff s hs_in
      have hs_lt : s.val < s_star.val := lt_of_le_of_ne hs_le (Fin.val_ne_of_ne hs.1)
      have hs1_r : remOnesAfter σ s_star + 1 ≤ remOnesAfter σ s := by
        let A := Finset.univ.filter fun j : Fin P => s.val < j.val
        let B := Finset.univ.filter fun j : Fin P => s_star.val < j.val
        have hsub : insert s_star B ⊆ A := by
          intro j hj
          rw [Finset.mem_insert, Finset.mem_filter] at hj
          rw [Finset.mem_filter]
          rcases hj with rfl | hj
          · exact ⟨Finset.mem_univ _, hs_lt⟩
          · exact ⟨Finset.mem_univ _, lt_trans hs_lt hj.2⟩
        have hnin_b : s_star ∉ B := by simp [B]
        have hsum : (∑ j ∈ insert s_star B, (σ j).val) ≤ ∑ j ∈ A, (σ j).val :=
          Finset.sum_le_sum_of_subset hsub
        rw [Finset.sum_insert hnin_b, hs1] at hsum
        simpa [A, B, remOnesAfter, add_comm] using hsum
      have hpow : (3 : ℤ) ^ (remOnesAfter σ s_star + 1) ∣ (3 : ℤ) ^ remOnesAfter σ s :=
        pow_dvd_pow (3 : ℤ) hs1_r
      have hterm : (3 : ℤ) ^ remOnesAfter σ s * (2 : ℤ) ^ (2 * s.val) * (pairWordC (σ s) (τ₁ s) : ℤ) -
          (3 : ℤ) ^ remOnesAfter σ s * (2 : ℤ) ^ (2 * s.val) * (pairWordC (σ s) (τ₂ s) : ℤ) =
          (3 : ℤ) ^ remOnesAfter σ s *
            ((2 : ℤ) ^ (2 * s.val) * ((pairWordC (σ s) (τ₁ s) : ℤ) - (pairWordC (σ s) (τ₂ s) : ℤ))) := by
        ring
      rw [hterm]
      exact dvd_mul_of_dvd_left hpow _
  have hstar_div := (dvd_add_left h_erase_div).mp (by rwa [hsplit])
  have hpair_diff :
      ((pairWordC (σ s_star) (τ₁ s_star) : ℤ) - (pairWordC (σ s_star) (τ₂ s_star) : ℤ) = 1) ∨
      ((pairWordC (σ s_star) (τ₁ s_star) : ℤ) - (pairWordC (σ s_star) (τ₂ s_star) : ℤ) = -1) := by
    cases h1 : τ₁ s_star <;> cases h2 : τ₂ s_star <;>
      simp [pairWordC, hs1, h1, h2] at hs_ne ⊢
  have hfac :
      (3 : ℤ) ^ remOnesAfter σ s_star * (2 : ℤ) ^ (2 * s_star.val) * (pairWordC (σ s_star) (τ₁ s_star) : ℤ) -
        (3 : ℤ) ^ remOnesAfter σ s_star * (2 : ℤ) ^ (2 * s_star.val) * (pairWordC (σ s_star) (τ₂ s_star) : ℤ) =
      (3 : ℤ) ^ remOnesAfter σ s_star *
        ((2 : ℤ) ^ (2 * s_star.val) *
          ((pairWordC (σ s_star) (τ₁ s_star) : ℤ) - (pairWordC (σ s_star) (τ₂ s_star) : ℤ))) := by ring
  rw [hfac, pow_succ] at hstar_div
  have h3_dvd_rem : (3 : ℤ) ^ remOnesAfter σ s_star * 3 ∣
      (3 : ℤ) ^ remOnesAfter σ s_star *
        ((2 : ℤ) ^ (2 * s_star.val) *
          ((pairWordC (σ s_star) (τ₁ s_star) : ℤ) - (pairWordC (σ s_star) (τ₂ s_star) : ℤ))) := hstar_div
  have h3_pos : (0 : ℤ) < (3 : ℤ) ^ remOnesAfter σ s_star := by positivity
  have h3_dvd_core := (mul_dvd_mul_iff_left h3_pos.ne').mp h3_dvd_rem
  rcases hpair_diff with h1 | hm1
  · rw [h1, mul_one] at h3_dvd_core
    exact not_three_dvd_two_pow (2 * s_star.val) h3_dvd_core
  · rw [hm1, mul_neg_one, dvd_neg] at h3_dvd_core
    exact not_three_dvd_two_pow (2 * s_star.val) h3_dvd_core

/-- Unwrapped linear generator for pair `s` in skeleton `σ` relative to `inv2B ≡ 2^(-2P) [3^M]`. -/
def swapGen {P : ℕ} (σ : Fin P → Fin 3) (inv2B M : ℕ) (s : Fin P) : ℕ :=
  (3 ^ remOnesAfter σ s * 2 ^ (2 * s.val) * inv2B) % 3 ^ M

/-- Base wrapped fibre output at `τ = const true`. -/
def swapBaseY0 {P : ℕ} (σ : Fin P → Fin 3) (inv2B M : ℕ) : ℕ :=
  (wordC (2 * P) (wordOfSkel σ (fun _ => true)) * inv2B) % 3 ^ M

/-- Wrapped `mod 3^M` output of `τ` inside the swap fibre of `σ`. -/
def swapWrapVal {P : ℕ} (σ : Fin P → Fin 3) (inv2B M : ℕ) (τ : Fin P → Bool) : ℕ :=
  (wordC (2 * P) (wordOfSkel σ τ) * inv2B) % 3 ^ M

/-- Unwrapped integer-range linear subset sum over `S₁(σ)`. -/
def swapLinSum {P : ℕ} (σ : Fin P → Fin 3) (inv2B M : ℕ) (τ : Fin P → Bool) : ℕ :=
  swapBaseY0 σ inv2B M +
    ∑ s ∈ Finset.univ.filter (fun i : Fin P => (σ i).val = 1),
      swapBit τ s * swapGen σ inv2B M s

private lemma pairWordC_eq_true_add_swapBit (a : Fin 3) (b : Bool) :
    pairWordC a b = pairWordC a true + (if a.val = 1 then if b then 0 else 1 else 0) := by
  have ha := a.isLt
  rcases hv : a.val with _ | _ | _ | n
  · simp [pairWordC, hv]
  · cases b <;> simp [pairWordC, hv]
  · simp [pairWordC, hv]
  · omega

/-- Exact `wordC` additive decomposition over `swapBit τ s` on `S₁(σ)`. -/
theorem wordC_wordOfSkel_eq_base_add {P : ℕ} (σ : Fin P → Fin 3) (τ : Fin P → Bool) :
    wordC (2 * P) (wordOfSkel σ τ) =
      wordC (2 * P) (wordOfSkel σ (fun _ => true)) +
        ∑ s ∈ Finset.univ.filter (fun i : Fin P => (σ i).val = 1),
          swapBit τ s * (3 ^ remOnesAfter σ s * 2 ^ (2 * s.val)) := by
  rw [wordC_wordOfSkel_eq P σ τ, wordC_wordOfSkel_eq P σ (fun _ => true)]
  have hterm : ∀ s : Fin P,
      3 ^ remOnesAfter σ s * 2 ^ (2 * s.val) * pairWordC (σ s) (τ s) =
        3 ^ remOnesAfter σ s * 2 ^ (2 * s.val) * pairWordC (σ s) true +
          (if (σ s).val = 1 then swapBit τ s * (3 ^ remOnesAfter σ s * 2 ^ (2 * s.val)) else 0) := by
    intro s
    rw [pairWordC_eq_true_add_swapBit (σ s) (τ s), mul_add]
    by_cases h1 : (σ s).val = 1
    · simp only [h1, ↓reduceIte, swapBit]; ring
    · simp [h1]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  exact (Finset.sum_filter (fun s : Fin P => (σ s).val = 1)
    (fun s : Fin P => swapBit τ s * (3 ^ remOnesAfter σ s * 2 ^ (2 * s.val)))).symm

/-- **Exact Carry-Quotient Unwrapping Identity:**
`swapWrapVal σ inv2B M τ = swapLinSum σ inv2B M τ % 3^M` and there exists a bounded carry
quotient `q ≤ swapCount σ` with `swapWrapVal + q * 3^M = swapLinSum`. -/
theorem evenStepBallot_fiber_carry_quotient_unwrap {P M : ℕ} (σ : Fin P → Fin 3)
    (inv2B : ℕ) (τ : Fin P → Bool) :
    swapWrapVal σ inv2B M τ = swapLinSum σ inv2B M τ % 3 ^ M ∧
      ∃ q : ℕ, q ≤ swapCount σ ∧
        swapWrapVal σ inv2B M τ + q * 3 ^ M = swapLinSum σ inv2B M τ := by
  let Q : ℕ := 3 ^ M
  have hQ_pos : 0 < Q := by positivity
  let S1 := Finset.univ.filter fun i : Fin P => (σ i).val = 1
  have hcong : wordC (2 * P) (wordOfSkel σ τ) * inv2B ≡ swapLinSum σ inv2B M τ [MOD Q] := by
    rw [wordC_wordOfSkel_eq_base_add σ τ, add_mul, Finset.sum_mul]
    dsimp [swapLinSum, swapBaseY0, swapGen, Q]
    refine Nat.ModEq.add (Nat.mod_modEq _ Q).symm ?_
    change (∑ s ∈ S1, swapBit τ s * (3 ^ remOnesAfter σ s * 2 ^ (2 * s.val)) * inv2B) ≡
      (∑ s ∈ S1, swapBit τ s * ((3 ^ remOnesAfter σ s * 2 ^ (2 * s.val) * inv2B) % 3 ^ M)) [MOD 3 ^ M]
    rw [Nat.ModEq, Finset.sum_nat_mod, Finset.sum_nat_mod _ (3 ^ M)]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_assoc]
    rcases hτ : τ s with _ | _ <;> simp [swapBit, hτ]
  have hwrap : swapWrapVal σ inv2B M τ = swapLinSum σ inv2B M τ % Q := hcong
  have hlt : swapLinSum σ inv2B M τ < (swapCount σ + 1) * Q := by
    have hy0_lt : swapBaseY0 σ inv2B M < Q := Nat.mod_lt _ hQ_pos
    have hsum_le : (∑ s ∈ S1, swapBit τ s * swapGen σ inv2B M s) ≤ S1.card * Q := by
      calc (∑ s ∈ S1, swapBit τ s * swapGen σ inv2B M s)
          ≤ ∑ _s ∈ S1, Q := Finset.sum_le_sum fun s _ => by
            have hgen : swapGen σ inv2B M s < Q := Nat.mod_lt _ hQ_pos
            cases hτ : τ s <;> simp [swapBit, hτ, hgen.le]
        _ = S1.card * Q := by rw [Finset.sum_const, smul_eq_mul]
    have hcard_eq : S1.card = swapCount σ := rfl
    change swapBaseY0 σ inv2B M + ∑ s ∈ S1, swapBit τ s * swapGen σ inv2B M s < (swapCount σ + 1) * Q
    rw [hcard_eq] at hsum_le
    nlinarith
  refine ⟨hwrap, swapLinSum σ inv2B M τ / Q, ?_, ?_⟩
  · have hq_lt : swapLinSum σ inv2B M τ / Q < swapCount σ + 1 :=
      Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    omega
  · rw [hwrap, add_comm, mul_comm]
    exact Nat.div_add_mod (swapLinSum σ inv2B M τ) Q

/-- **Exact `2`-Adic Reciprocal Window Congruence:**
At any pair index `s` with `(σ s).val = 1`, `j_s + 1 + remOnesAfter σ s = M`, and
`E = 2 * P - 2 * s`, `swapGen σ inv2B M s` matches `-3^M * ⌊(-3^(-(j_s+1)) mod 2^(E+k)) / 2^E⌋ mod 2^k`. -/
theorem swap_generator_two_adic_reciprocal_window {P M k beta_Ek inv2B : ℕ}
    {σ : Fin P → Fin 3} (hM : (∑ i : Fin P, (σ i).val) = M)
    (s : Fin P) (hs1 : (σ s).val = 1)
    (hinv : (2 ^ (2 * P) * inv2B) % 3 ^ M = 1)
    (hbeta : (1 + 3 ^ ((∑ j ∈ Finset.univ.filter (fun j : Fin P => j.val < s.val), (σ j).val) + 1) * beta_Ek) %
      2 ^ (2 * P - 2 * s.val + k) = 0) :
    ((3 : ℤ) ^ M * ((beta_Ek / 2 ^ (2 * P - 2 * s.val) : ℕ) : ℤ) +
      (swapGen σ inv2B M s : ℤ)) % ((2 : ℤ) ^ k) = 0 := by
  let E : ℕ := 2 * P - 2 * s.val
  let j_s : ℕ := ∑ j ∈ Finset.univ.filter (fun j : Fin P => j.val < s.val), (σ j).val
  let rem : ℕ := remOnesAfter σ s
  have hM_sum : j_s + 1 + rem = M := remOnesAfter_add_le hM s hs1
  let d : ℕ := swapGen σ inv2B M s
  have hd_lt : d < 3 ^ M := Nat.mod_lt _ (by positivity)
  have hE_add : 2 * s.val + E = 2 * P := by have := s.isLt; dsimp [E]; omega
  have hcong3 : (2 ^ E * d : ℤ) ≡ (3 ^ rem : ℤ) [ZMOD (3 ^ M : ℤ)] := by
    have hd_mod : (d : ℤ) ≡ (3 ^ rem * 2 ^ (2 * s.val) * inv2B : ℤ) [ZMOD (3 ^ M : ℤ)] := by
      dsimp [d, swapGen, rem]
      exact_mod_cast (Nat.mod_modEq _ (3 ^ M))
    have hinv_z : ((2 ^ (2 * P) * inv2B : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD (3 ^ M : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      have hdm : 2 ^ (2 * P) * inv2B = (2 ^ (2 * P) * inv2B / 3 ^ M) * 3 ^ M + 1 := by
        have := Nat.div_add_mod (2 ^ (2 * P) * inv2B) (3 ^ M)
        rw [hinv] at this
        linarith
      refine ⟨-((2 ^ (2 * P) * inv2B / 3 ^ M : ℕ) : ℤ), ?_⟩
      have hdm_z : ((2 ^ (2 * P) * inv2B : ℕ) : ℤ) =
          ((2 ^ (2 * P) * inv2B / 3 ^ M : ℕ) : ℤ) * (3 : ℤ) ^ M + 1 := by
        exact_mod_cast hdm
      linarith
    calc (2 ^ E * d : ℤ)
        ≡ 2 ^ E * (3 ^ rem * 2 ^ (2 * s.val) * inv2B : ℤ) [ZMOD (3 ^ M : ℤ)] := hd_mod.mul_left _
      _ = (3 ^ rem : ℤ) * ((2 ^ (2 * s.val) * 2 ^ E : ℕ) * (inv2B : ℤ)) := by
          push_cast; ring
      _ = (3 ^ rem : ℤ) * ((2 ^ (2 * P) * inv2B : ℕ) : ℤ) := by
          rw [← pow_add, hE_add]; push_cast; ring
      _ ≡ (3 ^ rem : ℤ) * 1 [ZMOD (3 ^ M : ℤ)] := hinv_z.mul_left _
      _ = (3 ^ rem : ℤ) := mul_one _
  have hdvd3 : (3 : ℤ) ^ M ∣ (2 : ℤ) ^ E * (d : ℤ) - (3 : ℤ) ^ rem := by
    exact (Int.modEq_iff_dvd.mp hcong3.symm)
  obtain ⟨t_z, ht_eq⟩ := hdvd3
  have ht_nonneg : 0 ≤ t_z := by
    have hpow_lt : (3 : ℤ) ^ rem < (3 : ℤ) ^ M := by
      exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hpos : -(3 : ℤ) ^ M < (2 : ℤ) ^ E * (d : ℤ) - (3 : ℤ) ^ rem := by
      have : (0 : ℤ) ≤ (2 : ℤ) ^ E * (d : ℤ) := by positivity
      linarith
    rw [ht_eq] at hpos
    have hmul_pos : 0 < (3 : ℤ) ^ M * (t_z + 1) := by linarith
    have hsum_pos : 0 < t_z + 1 := pos_of_mul_pos_right hmul_pos (by positivity)
    omega
  have ht_lt : t_z < (2 : ℤ) ^ E := by
    have hlt : (2 : ℤ) ^ E * (d : ℤ) - (3 : ℤ) ^ rem < (2 : ℤ) ^ E * (3 : ℤ) ^ M := by
      have h1 : (2 : ℤ) ^ E * (d : ℤ) < (2 : ℤ) ^ E * (3 : ℤ) ^ M :=
        mul_lt_mul_of_pos_left (by exact_mod_cast hd_lt) (by positivity)
      have h2 : (1 : ℤ) ≤ (3 : ℤ) ^ rem := by exact_mod_cast Nat.one_le_pow rem 3 (by norm_num)
      linarith
    rw [ht_eq] at hlt
    have hmul_pos : 0 < (3 : ℤ) ^ M * ((2 : ℤ) ^ E - t_z) := by linarith
    have hdiff_pos : 0 < (2 : ℤ) ^ E - t_z := pos_of_mul_pos_right hmul_pos (by positivity)
    omega
  let t : ℕ := t_z.toNat
  have ht_coe : (t : ℤ) = t_z := Int.toNat_of_nonneg ht_nonneg
  have ht_lt_nat : t < 2 ^ E := by exact_mod_cast ht_coe.symm ▸ ht_lt
  have hmain_nat : (2 ^ E * d : ℤ) = (3 : ℤ) ^ rem * (1 + (3 : ℤ) ^ (j_s + 1) * (t : ℤ)) := by
    have hm_split : (3 : ℤ) ^ M = (3 : ℤ) ^ rem * (3 : ℤ) ^ (j_s + 1) := by
      rw [← hM_sum, add_comm (j_s + 1) rem, pow_add]
    calc (2 ^ E * d : ℤ)
        = (3 : ℤ) ^ rem + (3 : ℤ) ^ M * t_z := by linarith [ht_eq]
      _ = (3 : ℤ) ^ rem + (3 : ℤ) ^ rem * (3 : ℤ) ^ (j_s + 1) * (t : ℤ) := by rw [hm_split, ht_coe]
      _ = (3 : ℤ) ^ rem * (1 + (3 : ℤ) ^ (j_s + 1) * (t : ℤ)) := by ring
  have hmod_Ek : (2 ^ (E + k) : ℤ) ∣ 1 + (3 : ℤ) ^ (j_s + 1) * (beta_Ek : ℤ) := by
    exact_mod_cast Nat.dvd_of_mod_eq_zero hbeta
  have hmod_E : (2 ^ E : ℤ) ∣ 1 + (3 : ℤ) ^ (j_s + 1) * (beta_Ek : ℤ) :=
    dvd_trans (pow_dvd_pow (2 : ℤ) (Nat.le_add_right E k)) hmod_Ek
  have ht_div_E : (2 ^ E : ℤ) ∣ 1 + (3 : ℤ) ^ (j_s + 1) * (t : ℤ) := by
    have hd1 : (2 ^ E : ℤ) ∣ (3 : ℤ) ^ rem * (1 + (3 : ℤ) ^ (j_s + 1) * (t : ℤ)) :=
      ⟨(d : ℤ), hmain_nat.symm⟩
    have hcop : IsCoprime ((2 : ℤ) ^ E) ((3 : ℤ) ^ rem) :=
      IsCoprime.pow (by decide : IsCoprime (2 : ℤ) 3)
    exact hcop.dvd_of_dvd_mul_left hd1
  have hsub_t : (2 ^ E : ℤ) ∣ (3 : ℤ) ^ (j_s + 1) * (((beta_Ek % 2 ^ E : ℕ) : ℤ) - (t : ℤ)) := by
    have hsplit_b : (beta_Ek : ℤ) = (2 ^ E : ℤ) * ((beta_Ek / 2 ^ E : ℕ) : ℤ) +
        ((beta_Ek % 2 ^ E : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod beta_Ek (2 ^ E)).symm
    have hsub := dvd_sub hmod_E ht_div_E
    have hid : (1 + (3 : ℤ) ^ (j_s + 1) * (beta_Ek : ℤ)) - (1 + (3 : ℤ) ^ (j_s + 1) * (t : ℤ)) =
        (2 ^ E : ℤ) * ((3 : ℤ) ^ (j_s + 1) * ((beta_Ek / 2 ^ E : ℕ) : ℤ)) +
          (3 : ℤ) ^ (j_s + 1) * (((beta_Ek % 2 ^ E : ℕ) : ℤ) - (t : ℤ)) := by
      rw [hsplit_b]; ring
    rw [hid] at hsub
    exact (dvd_add_right ⟨_, rfl⟩).mp hsub
  have hcop_j : IsCoprime ((2 : ℤ) ^ E) ((3 : ℤ) ^ (j_s + 1)) :=
    IsCoprime.pow (by decide : IsCoprime (2 : ℤ) 3)
  have hrem_dvd := hcop_j.dvd_of_dvd_mul_left hsub_t
  have hrem_lt : beta_Ek % 2 ^ E < 2 ^ E := Nat.mod_lt beta_Ek (by positivity)
  have hrem_eq : beta_Ek % 2 ^ E = t := by
    have hbd : |((beta_Ek % 2 ^ E : ℕ) : ℤ) - (t : ℤ)| < (2 : ℤ) ^ E := by
      rw [abs_lt]; constructor <;> linarith [show (0 : ℤ) ≤ (beta_Ek % 2 ^ E : ℕ) by positivity,
        show ((beta_Ek % 2 ^ E : ℕ) : ℤ) < (2 : ℤ) ^ E by exact_mod_cast hrem_lt,
        show (0 : ℤ) ≤ (t : ℤ) by positivity]
    by_contra hne
    have hnz : ((beta_Ek % 2 ^ E : ℕ) : ℤ) - (t : ℤ) ≠ 0 := by
      intro hz; apply hne; exact_mod_cast sub_eq_zero.mp hz
    have hdabs : (2 ^ E : ℤ) ∣ |((beta_Ek % 2 ^ E : ℕ) : ℤ) - (t : ℤ)| := by
      rcases abs_choice (((beta_Ek % 2 ^ E : ℕ) : ℤ) - (t : ℤ)) with hc | hc <;> rw [hc]
      · exact hrem_dvd
      · exact hrem_dvd.neg_right
    have hle := Int.le_of_dvd (abs_pos.mpr hnz) hdabs
    linarith
  have hmul_Ek : (2 ^ (E + k) : ℤ) ∣
      (2 ^ E : ℤ) * ((3 : ℤ) ^ M * ((beta_Ek / 2 ^ E : ℕ) : ℤ) + (d : ℤ)) := by
    have hm_split : (3 : ℤ) ^ M = (3 : ℤ) ^ rem * (3 : ℤ) ^ (j_s + 1) := by
      rw [← hM_sum, add_comm (j_s + 1) rem, pow_add]
    have hsplit_b : (beta_Ek : ℤ) = (2 ^ E : ℤ) * ((beta_Ek / 2 ^ E : ℕ) : ℤ) + (t : ℤ) := by
      rw [← hrem_eq]
      exact_mod_cast (Nat.div_add_mod beta_Ek (2 ^ E)).symm
    have hprod : (2 ^ (E + k) : ℤ) ∣ (3 : ℤ) ^ rem * (1 + (3 : ℤ) ^ (j_s + 1) * (beta_Ek : ℤ)) :=
      dvd_mul_of_dvd_right hmod_Ek _
    have hid : (3 : ℤ) ^ rem * (1 + (3 : ℤ) ^ (j_s + 1) * (beta_Ek : ℤ)) =
        (2 ^ E : ℤ) * ((3 : ℤ) ^ M * ((beta_Ek / 2 ^ E : ℕ) : ℤ) + (d : ℤ)) := by
      calc (3 : ℤ) ^ rem * (1 + (3 : ℤ) ^ (j_s + 1) * (beta_Ek : ℤ))
          = (3 : ℤ) ^ rem * (1 + (3 : ℤ) ^ (j_s + 1) * ((2 ^ E : ℤ) * ((beta_Ek / 2 ^ E : ℕ) : ℤ) + (t : ℤ))) := by
              rw [hsplit_b]
        _ = (3 : ℤ) ^ rem * (1 + (3 : ℤ) ^ (j_s + 1) * (t : ℤ)) +
              (2 ^ E : ℤ) * (((3 : ℤ) ^ rem * (3 : ℤ) ^ (j_s + 1)) * ((beta_Ek / 2 ^ E : ℕ) : ℤ)) := by ring
        _ = (2 ^ E : ℤ) * (d : ℤ) + (2 ^ E : ℤ) * ((3 : ℤ) ^ M * ((beta_Ek / 2 ^ E : ℕ) : ℤ)) := by
              rw [← hmain_nat, ← hm_split]
        _ = _ := by ring
    rwa [hid] at hprod
  rw [pow_add] at hmul_Ek
  have h2E_pos : (0 : ℤ) < (2 : ℤ) ^ E := by positivity
  exact Int.emod_eq_zero_of_dvd ((mul_dvd_mul_iff_left h2E_pos.ne').mp hmul_Ek)

/-- Exact step congruence linking consecutive swap generators:
`3^(σ (s + 1)) * swapGen (s + 1) ≡ 4 * swapGen s [ZMOD 3^M]`. -/
theorem swap_generator_step_congruence {P M : ℕ} (σ : Fin P → Fin 3) (inv2B : ℕ)
    (s : ℕ) (hs : s + 1 < P) :
    ((3 : ℤ) ^ (σ ⟨s + 1, hs⟩).val * (swapGen σ inv2B M ⟨s + 1, hs⟩ : ℤ)) ≡
      (4 * (swapGen σ inv2B M ⟨s, Nat.lt_of_succ_lt hs⟩ : ℤ)) [ZMOD (3 ^ M : ℤ)] := by
  let s0 : Fin P := ⟨s, Nat.lt_of_succ_lt hs⟩
  let s1 : Fin P := ⟨s + 1, hs⟩
  have hrem : remOnesAfter σ s0 = (σ s1).val + remOnesAfter σ s1 := by
    let A := Finset.univ.filter fun j : Fin P => s0.val < j.val
    let B := Finset.univ.filter fun j : Fin P => s1.val < j.val
    have hA : A = insert s1 B := by
      ext j
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, s0, s1]
      omega
    have hnin : s1 ∉ B := by simp [B, s1]
    simp only [remOnesAfter]
    change ∑ j ∈ A, (σ j).val = (σ s1).val + ∑ j ∈ B, (σ j).val
    rw [hA, Finset.sum_insert hnin]
  have hmod1 : (swapGen σ inv2B M s1 : ℤ) ≡
      ((3 ^ remOnesAfter σ s1 * 2 ^ (2 * (s + 1)) * inv2B : ℕ) : ℤ) [ZMOD (3 ^ M : ℤ)] := by
    exact_mod_cast (Nat.mod_modEq _ (3 ^ M))
  have hmod0 : (swapGen σ inv2B M s0 : ℤ) ≡
      ((3 ^ remOnesAfter σ s0 * 2 ^ (2 * s) * inv2B : ℕ) : ℤ) [ZMOD (3 ^ M : ℤ)] := by
    exact_mod_cast (Nat.mod_modEq _ (3 ^ M))
  have heq : (3 : ℤ) ^ (σ s1).val * ((3 ^ remOnesAfter σ s1 * 2 ^ (2 * (s + 1)) * inv2B : ℕ) : ℤ) =
      4 * ((3 ^ remOnesAfter σ s0 * 2 ^ (2 * s) * inv2B : ℕ) : ℤ) := by
    push_cast
    rw [hrem, pow_add, show 2 * (s + 1) = 2 * s + 2 by omega, pow_add]
    norm_num
    ring
  exact (hmod1.mul_left _).trans (heq ▸ (hmod0.mul_left 4).symm)

end

end CollatzAnalytic.CarryQuotientUnwrapAndBallotMonotonicityBase

-- APAF Bioinformatics | CarryQuotientUnwrapAndBallotMonotonicityBase.lean | Approved | 2026-12-18
