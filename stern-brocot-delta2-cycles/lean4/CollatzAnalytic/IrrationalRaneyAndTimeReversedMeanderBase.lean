import Mathlib.Tactic
import CollatzAnalytic.SpitzerBallotLowerBoundCore

/-!
# Irrational Raney Cyclic Shift Lemma & Time-Reversed Cramér Weight Base (Campaign 47, Track 47A)

This module proves:
1. Pure-`Nat` irrational Raney shift lower bound (`irrational_raney_shift_card_lower_bound`):
   for any word `u : Fin n -> Bool` of length `n >= 1` with `a` ones satisfying
   `2 ^ (n + k) < 3 ^ a`, at least `k + 1` cyclic shifts satisfy `2 ^ t < 3 ^ ones(s, t)`
   for every nonempty prefix `1 <= t <= n`.
2. Word reversal (`revWord`), Cramér word weights (`cramerWordWeight`) with exact
   reversal invariance (`cramerWordWeight_rev`), and normalization (`cramerWordWeight_sum_eq_one`).
-/

namespace CollatzAnalytic.IrrationalRaneyAndTimeReversedMeanderBase

open scoped BigOperators
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore

section IrrationalRaney

/-- Periodic extension of a binary word `u : Fin n -> Bool` (`0 < n`) to `Nat -> Bool`. -/
def periodicBit {n : Nat} (hn : 0 < n) (u : Fin n -> Bool) (j : Nat) : Bool :=
  u ⟨j % n, Nat.mod_lt j hn⟩

/-- Number of `true` entries in `periodicBit hn u` on `[0, m)`. -/
def prefOnes {n : Nat} (hn : 0 < n) (u : Fin n -> Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => prefOnes hn u m + if periodicBit hn u m then 1 else 0

lemma prefOnes_succ {n : Nat} (hn : 0 < n) (u : Fin n -> Bool) (m : Nat) :
    prefOnes hn u (m + 1) = prefOnes hn u m + if periodicBit hn u m then 1 else 0 :=
  rfl

lemma prefOnes_mono {n : Nat} (hn : 0 < n) (u : Fin n -> Bool) {i j : Nat} (hij : i ≤ j) :
    prefOnes hn u i ≤ prefOnes hn u j := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih => exact le_trans ih (Nat.le_add_right _ _)

lemma prefOnes_succ_le {n : Nat} (hn : 0 < n) (u : Fin n -> Bool) (m : Nat) :
    prefOnes hn u (m + 1) ≤ prefOnes hn u m + 1 := by
  rw [prefOnes_succ]
  cases periodicBit hn u m <;> simp

lemma prefOnes_n_eq_card {n : Nat} (hn : 0 < n) (u : Fin n -> Bool) :
    prefOnes hn u n = (Finset.univ.filter (fun i : Fin n => u i = true)).card := by
  have h_gen : ∀ m ≤ n, prefOnes hn u m =
      (Finset.univ.filter (fun i : Fin n => i.1 < m ∧ u i = true)).card := by
    intro m hm
    induction m with
    | zero => simp [prefOnes]
    | succ m ih =>
        have ih_m := ih (Nat.le_of_succ_le hm)
        have hlt : m < n := hm
        have hmod : m % n = m := Nat.mod_eq_of_lt hlt
        rw [prefOnes_succ, ih_m]
        simp only [periodicBit, hmod]
        cases hbit : u ⟨m, hlt⟩
        · have h_eq :
              Finset.univ.filter (fun i : Fin n => i.1 < m + 1 ∧ u i = true) =
                Finset.univ.filter (fun i : Fin n => i.1 < m ∧ u i = true) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro ⟨hlt1, hui⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt1 with h_lt | h_eq
              · exact ⟨h_lt, hui⟩
              · have heqi : i = ⟨m, hlt⟩ := Fin.ext h_eq
                subst heqi
                simp [hbit] at hui
            · intro ⟨h_lt, hui⟩
              exact ⟨Nat.lt_succ_of_lt h_lt, hui⟩
          rw [← h_eq]
          simp
        · have h_eq :
              Finset.univ.filter (fun i : Fin n => i.1 < m + 1 ∧ u i = true) =
                insert ⟨m, hlt⟩ (Finset.univ.filter (fun i : Fin n => i.1 < m ∧ u i = true)) := by
            ext i
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro ⟨hlt1, hui⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt1 with h_lt | h_eq
              · exact Or.inr ⟨h_lt, hui⟩
              · exact Or.inl (Fin.ext h_eq)
            · rintro (rfl | ⟨h_lt, hui⟩)
              · exact ⟨Nat.lt_succ_self m, hbit⟩
              · exact ⟨Nat.lt_succ_of_lt h_lt, hui⟩
          have hnot : (⟨m, hlt⟩ : Fin n) ∉
              Finset.univ.filter (fun i : Fin n => i.1 < m ∧ u i = true) := by
            simp
          rw [h_eq, Finset.card_insert_of_notMem hnot]
          simp
  simpa using h_gen n le_rfl

lemma periodicBit_add_n {n : Nat} (hn : 0 < n) (u : Fin n -> Bool) (j : Nat) :
    periodicBit hn u (j + n) = periodicBit hn u j := by
  simp [periodicBit, Nat.add_mod_right]

lemma prefOnes_add_n {n : Nat} (hn : 0 < n) (u : Fin n -> Bool) (j : Nat) :
    prefOnes hn u (j + n) = prefOnes hn u j + prefOnes hn u n := by
  induction j with
  | zero => simp [prefOnes]
  | succ j ih =>
      have h1 : j + 1 + n = (j + n) + 1 := by omega
      rw [h1, prefOnes_succ, prefOnes_succ, ih, periodicBit_add_n hn u j]
      omega

lemma prefOnes_add_mul_n {n : Nat} (hn : 0 < n) (u : Fin n -> Bool) (q j : Nat) :
    prefOnes hn u (j + q * n) = prefOnes hn u j + q * prefOnes hn u n := by
  induction q with
  | zero => simp
  | succ q ih =>
      have h1 : j + (q + 1) * n = (j + q * n) + n := by ring
      rw [h1, prefOnes_add_n hn u, ih]
      ring

/-- Cyclic good shift predicate: every nonempty prefix of length `1 <= t <= n` starting at `s`
satisfies `2 ^ t < 3 ^ ones`. -/
def IsGoodRaneyShift {n : Nat} (hn : 0 < n) (u : Fin n -> Bool) (s : Fin n) : Prop :=
  ∀ t : Nat, 1 ≤ t → t ≤ n →
    2 ^ t < 3 ^ (prefOnes hn u (s.1 + t) - prefOnes hn u s.1)

noncomputable instance {n : Nat} (hn : 0 < n) (u : Fin n -> Bool) :
    DecidablePred (IsGoodRaneyShift hn u) :=
  Classical.decPred _

private lemma min_score_exists {n : Nat} (hn : 0 < n) (u : Fin n -> Bool) :
    ∃ j0 : Fin n, ∀ i : Fin n,
      3 ^ prefOnes hn u j0.1 * 2 ^ i.1 ≤ 3 ^ prefOnes hn u i.1 * 2 ^ j0.1 := by
  let f : Fin n → Rat := fun i => (3 : Rat) ^ prefOnes hn u i.1 / (2 : Rat) ^ i.1
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rcases Finset.exists_min_image Finset.univ f hne with ⟨j0, _, hj0⟩
  refine ⟨j0, fun i => ?_⟩
  have hle : f j0 ≤ f i := hj0 i (Finset.mem_univ i)
  have hpos_j0 : (0 : Rat) < (2 : Rat) ^ j0.1 := by positivity
  have hpos_i : (0 : Rat) < (2 : Rat) ^ i.1 := by positivity
  have hq : (3 : Rat) ^ prefOnes hn u j0.1 * (2 : Rat) ^ i.1 ≤
      (3 : Rat) ^ prefOnes hn u i.1 * (2 : Rat) ^ j0.1 := by
    dsimp [f] at hle
    exact (div_le_div_iff₀ hpos_j0 hpos_i).mp hle
  exact_mod_cast hq

private lemma min_score_all_nat {n : Nat} (hn : 0 < n) (u : Fin n -> Bool)
    (a k : Nat) (ha : prefOnes hn u n = a) (hk : 2 ^ (n + k) < 3 ^ a)
    (j0 : Fin n) (hj0 : ∀ i : Fin n,
      3 ^ prefOnes hn u j0.1 * 2 ^ i.1 ≤ 3 ^ prefOnes hn u i.1 * 2 ^ j0.1) :
    ∀ s : Nat, 3 ^ prefOnes hn u j0.1 * 2 ^ s ≤ 3 ^ prefOnes hn u s * 2 ^ j0.1 := by
  have h23 : 2 ^ n < 3 ^ a :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hk
  intro s
  have hdiv : n * (s / n) + s % n = s := Nat.div_add_mod s n
  have hquot : s = s % n + (s / n) * n := by linarith
  let rem : Fin n := ⟨s % n, Nat.mod_lt s hn⟩
  have hrem := hj0 rem
  have hpow : (2 ^ n) ^ (s / n) ≤ (3 ^ a) ^ (s / n) :=
    Nat.pow_le_pow_left (le_of_lt h23) (s / n)
  have hmul := Nat.mul_le_mul hrem hpow
  have hLHS : 3 ^ prefOnes hn u j0.1 * 2 ^ s =
      (3 ^ prefOnes hn u j0.1 * 2 ^ rem.1) * (2 ^ n) ^ (s / n) := by
    conv_lhs => rw [hquot, pow_add, pow_mul]
    ring
  have hRHS : 3 ^ prefOnes hn u s * 2 ^ j0.1 =
      (3 ^ prefOnes hn u rem.1 * 2 ^ j0.1) * (3 ^ a) ^ (s / n) := by
    conv_lhs => rw [hquot, prefOnes_add_mul_n hn u (s / n) (s % n), ha, pow_add, mul_comm (s / n) a, pow_mul]
    change (3 ^ prefOnes hn u rem.1 * (3 ^ a) ^ (s / n)) * 2 ^ j0.1 =
      3 ^ prefOnes hn u rem.1 * 2 ^ j0.1 * (3 ^ a) ^ (s / n)
    ring
  rw [hLHS, hRHS]
  exact hmul

private lemma good_shift_mod {n : Nat} (hn : 0 < n) (u : Fin n -> Bool) (j : Nat)
    (hgood : ∀ t : Nat, 1 ≤ t → t ≤ n →
      2 ^ t * 3 ^ prefOnes hn u j < 3 ^ prefOnes hn u (j + t)) :
    IsGoodRaneyShift hn u ⟨j % n, Nat.mod_lt j hn⟩ := by
  intro t ht1 htn
  have hdiv : n * (j / n) + j % n = j := Nat.div_add_mod j n
  have hj_eq : j = j % n + (j / n) * n := by linarith
  have hjt : j + t = (j % n + t) + (j / n) * n := by linarith
  have hLHS : prefOnes hn u j = prefOnes hn u (j % n) + (j / n) * prefOnes hn u n := by
    conv_lhs => rw [hj_eq]
    exact prefOnes_add_mul_n hn u (j / n) (j % n)
  have hRHS : prefOnes hn u (j + t) =
      prefOnes hn u (j % n + t) + (j / n) * prefOnes hn u n := by
    conv_lhs => rw [hjt]
    exact prefOnes_add_mul_n hn u (j / n) (j % n + t)
  have h_raw := hgood t ht1 htn
  rw [hLHS, hRHS, pow_add, pow_add] at h_raw
  have hmono : prefOnes hn u (j % n) ≤ prefOnes hn u (j % n + t) :=
    prefOnes_mono hn u (Nat.le_add_right _ _)
  have hsplit : prefOnes hn u (j % n + t) =
      (prefOnes hn u (j % n + t) - prefOnes hn u (j % n)) + prefOnes hn u (j % n) := by omega
  have h_re : 2 ^ t * (3 ^ prefOnes hn u (j % n) * 3 ^ ((j / n) * prefOnes hn u n)) <
      3 ^ (prefOnes hn u (j % n + t) - prefOnes hn u (j % n)) *
        (3 ^ prefOnes hn u (j % n) * 3 ^ ((j / n) * prefOnes hn u n)) := by
    calc
      2 ^ t * (3 ^ prefOnes hn u (j % n) * 3 ^ ((j / n) * prefOnes hn u n))
        = 2 ^ t * (3 ^ prefOnes hn u (j % n) * 3 ^ ((j / n) * prefOnes hn u n)) := rfl
      _ < (3 ^ prefOnes hn u (j % n + t)) * 3 ^ ((j / n) * prefOnes hn u n) := h_raw
      _ = 3 ^ (prefOnes hn u (j % n + t) - prefOnes hn u (j % n)) *
            (3 ^ prefOnes hn u (j % n) * 3 ^ ((j / n) * prefOnes hn u n)) := by
          conv_lhs => rw [hsplit, pow_add]
          ring
  exact Nat.lt_of_mul_lt_mul_right h_re

private lemma mod_eq_imp_zero_of_lt_diff {a b n : Nat} (hab : a < b) (hdiff : b - a < n)
    (hmod : a % n = b % n) : False := by
  have ha := Nat.div_add_mod a n
  have hb := Nat.div_add_mod b n
  have hle : a / n ≤ b / n := Nat.div_le_div_right (le_of_lt hab)
  have hneq : a / n ≠ b / n := by
    intro heq
    rw [heq, hmod] at ha
    omega
  have hlt : a / n + 1 ≤ b / n := Nat.lt_of_le_of_ne hle hneq
  have hmul : n * (a / n + 1) ≤ n * (b / n) := Nat.mul_le_mul_left n hlt
  have hexp : n * (a / n + 1) = n * (a / n) + n := by ring
  omega

/-- Pure-`Nat` irrational Raney theorem: if a cyclic binary word of length `n >= 1` has `a` ones
and satisfies `2 ^ (n + k) < 3 ^ a`, then at least `k + 1` distinct cyclic shifts have
`2 ^ t < 3 ^ ones(s, t)` on all nonempty prefixes `1 <= t <= n`. -/
theorem irrational_raney_shift_card_lower_bound {n : Nat} (hn : 0 < n)
    (u : Fin n -> Bool) (k : Nat)
    (hk : 2 ^ (n + k) < 3 ^ (Finset.univ.filter (fun i : Fin n => u i = true)).card) :
    k + 1 ≤ (Finset.univ.filter (IsGoodRaneyShift hn u)).card := by
  let a := (Finset.univ.filter (fun i : Fin n => u i = true)).card
  have ha : prefOnes hn u n = a := prefOnes_n_eq_card hn u
  rcases min_score_exists hn u with ⟨j0, hj0⟩
  have h_all := min_score_all_nat hn u a k ha hk j0 hj0
  let S : Nat → Finset Nat := fun r =>
    (Finset.Ico j0.1 (j0.1 + n)).filter (fun j =>
      3 ^ prefOnes hn u j * 2 ^ j0.1 ≤ 2 ^ (r + j) * 3 ^ prefOnes hn u j0.1)
  have hj0_mem : ∀ r : Nat, j0.1 ∈ S r := by
    intro r
    simp only [S, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨le_rfl, Nat.lt_add_of_pos_right hn⟩, ?_⟩
    calc
      3 ^ prefOnes hn u j0.1 * 2 ^ j0.1
        ≤ 3 ^ prefOnes hn u j0.1 * (2 ^ r * 2 ^ j0.1) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
      _ = 2 ^ (r + j0.1) * 3 ^ prefOnes hn u j0.1 := by rw [pow_add]; ring
  let maxS : Nat → Nat := fun r => (S r).max' (⟨j0.1, hj0_mem r⟩)
  have hmaxS_mem : ∀ r : Nat, maxS r ∈ S r := fun r => Finset.max'_mem (S r) ⟨j0.1, hj0_mem r⟩
  have hmaxS_bound : ∀ r : Nat, j0.1 ≤ maxS r ∧ maxS r < j0.1 + n := fun r =>
    Finset.mem_Ico.mp (Finset.mem_filter.mp (hmaxS_mem r)).1
  have hmaxS_ineq : ∀ r : Nat,
      3 ^ prefOnes hn u (maxS r) * 2 ^ j0.1 ≤
        2 ^ (r + maxS r) * 3 ^ prefOnes hn u j0.1 := fun r =>
    (Finset.mem_filter.mp (hmaxS_mem r)).2
  have h_end_gt :
      2 ^ (k + (j0.1 + n)) * 3 ^ prefOnes hn u j0.1 <
        3 ^ prefOnes hn u (j0.1 + n) * 2 ^ j0.1 := by
    rw [prefOnes_add_n hn u j0.1, ha]
    have hL : 2 ^ (k + (j0.1 + n)) * 3 ^ prefOnes hn u j0.1 =
        2 ^ (n + k) * (3 ^ prefOnes hn u j0.1 * 2 ^ j0.1) := by
      have h_exp : k + (j0.1 + n) = (n + k) + j0.1 := by omega
      rw [h_exp, pow_add]; ring
    have hR : 3 ^ (prefOnes hn u j0.1 + a) * 2 ^ j0.1 =
        3 ^ a * (3 ^ prefOnes hn u j0.1 * 2 ^ j0.1) := by
      rw [pow_add]; ring
    rw [hL, hR]
    exact Nat.mul_lt_mul_of_pos_right hk (by positivity)
  have h_step : ∀ r : Nat, r + 1 ≤ k → maxS r + 1 ∈ S (r + 1) := by
    intro r hrk
    set m := maxS r
    have hm_b := hmaxS_bound r
    have hm_ineq := hmaxS_ineq r
    have hm_succ_lt : m + 1 < j0.1 + n := by
      by_contra h_ge
      have h_eq : m + 1 = j0.1 + n := by omega
      have hpos_m : 0 < 2 ^ (r + m) * 3 ^ prefOnes hn u j0.1 := by positivity
      have h_le_3 : 3 ^ prefOnes hn u (j0.1 + n) * 2 ^ j0.1 ≤
          3 * (2 ^ (r + m) * 3 ^ prefOnes hn u j0.1) := by
        calc
          3 ^ prefOnes hn u (j0.1 + n) * 2 ^ j0.1
            = 3 ^ prefOnes hn u (m + 1) * 2 ^ j0.1 := by rw [h_eq]
          _ ≤ 3 ^ (prefOnes hn u m + 1) * 2 ^ j0.1 :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (prefOnes_succ_le hn u m))
          _ = 3 * (3 ^ prefOnes hn u m * 2 ^ j0.1) := by rw [pow_succ]; ring
          _ ≤ 3 * (2 ^ (r + m) * 3 ^ prefOnes hn u j0.1) :=
              Nat.mul_le_mul_left 3 hm_ineq
      have h34 : 3 * (2 ^ (r + m) * 3 ^ prefOnes hn u j0.1) <
          4 * (2 ^ (r + m) * 3 ^ prefOnes hn u j0.1) := by omega
      have h4_eq : 4 * (2 ^ (r + m) * 3 ^ prefOnes hn u j0.1) =
          2 ^ (r + 2 + m) * 3 ^ prefOnes hn u j0.1 := by
        rw [show r + 2 + m = (r + m) + 2 by omega, pow_add]; ring
      have h_pow_k : 2 ^ (r + 2 + m) ≤ 2 ^ (k + 1 + m) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hk_eq : 2 ^ (k + 1 + m) * 3 ^ prefOnes hn u j0.1 =
          2 ^ (k + (j0.1 + n)) * 3 ^ prefOnes hn u j0.1 := by
        rw [show k + 1 + m = k + (m + 1) by omega, h_eq]
      have h_lt_end : 3 * (2 ^ (r + m) * 3 ^ prefOnes hn u j0.1) <
          2 ^ (k + (j0.1 + n)) * 3 ^ prefOnes hn u j0.1 := by
        calc
          3 * (2 ^ (r + m) * 3 ^ prefOnes hn u j0.1)
            < 4 * (2 ^ (r + m) * 3 ^ prefOnes hn u j0.1) := h34
          _ = 2 ^ (r + 2 + m) * 3 ^ prefOnes hn u j0.1 := h4_eq
          _ ≤ 2 ^ (k + 1 + m) * 3 ^ prefOnes hn u j0.1 := Nat.mul_le_mul_right _ h_pow_k
          _ = 2 ^ (k + (j0.1 + n)) * 3 ^ prefOnes hn u j0.1 := hk_eq
      exact (lt_irrefl _) (lt_of_le_of_lt h_le_3 (lt_trans h_lt_end h_end_gt))
    simp only [S, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, hm_succ_lt⟩, ?_⟩
    have h34_le : 3 * (2 ^ (r + m) * 3 ^ prefOnes hn u j0.1) ≤
        4 * (2 ^ (r + m) * 3 ^ prefOnes hn u j0.1) := by omega
    calc
      3 ^ prefOnes hn u (m + 1) * 2 ^ j0.1
        ≤ 3 ^ (prefOnes hn u m + 1) * 2 ^ j0.1 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (prefOnes_succ_le hn u m))
      _ = 3 * (3 ^ prefOnes hn u m * 2 ^ j0.1) := by rw [pow_succ]; ring
      _ ≤ 3 * (2 ^ (r + m) * 3 ^ prefOnes hn u j0.1) := Nat.mul_le_mul_left 3 hm_ineq
      _ ≤ 4 * (2 ^ (r + m) * 3 ^ prefOnes hn u j0.1) := h34_le
      _ = 2 ^ (r + 1 + (m + 1)) * 3 ^ prefOnes hn u j0.1 := by
          rw [show r + 1 + (m + 1) = (r + m) + 2 by omega, pow_add]; ring
  have h_strict_mono : ∀ r1 r2 : Nat, r1 < r2 → r2 ≤ k → maxS r1 < maxS r2 := by
    intro r1 r2 hlt hr2
    have h_succ_mono : ∀ r : Nat, r + 1 ≤ k → maxS r < maxS (r + 1) := by
      intro r hr
      exact Nat.lt_of_succ_le (Finset.le_max' (S (r + 1)) (maxS r + 1) (h_step r hr))
    induction hlt with
    | refl => exact h_succ_mono r1 hr2
    | @step r _ ih =>
        exact lt_trans (ih (Nat.le_of_succ_le hr2)) (h_succ_mono r hr2)
  have h_maxS_good : ∀ r : Nat, r ≤ k →
      IsGoodRaneyShift hn u ⟨maxS r % n, Nat.mod_lt (maxS r) hn⟩ := by
    intro r hrk
    apply good_shift_mod hn u (maxS r)
    intro t ht1 htn
    have hm_ineq := hmaxS_ineq r
    by_cases h_in : maxS r + t < j0.1 + n
    · have hnot : maxS r + t ∉ S r := by
        intro hmem
        have hle := Finset.le_max' (S r) (maxS r + t) hmem
        change maxS r + t ≤ maxS r at hle
        omega
      simp only [S, Finset.mem_filter, Finset.mem_Ico, not_and, not_le] at hnot
      have hm_b := hmaxS_bound r
      have h_gt := hnot ⟨by omega, h_in⟩
      have h_mul : 2 ^ t * 3 ^ prefOnes hn u (maxS r) * 2 ^ j0.1 <
          3 ^ prefOnes hn u (maxS r + t) * 2 ^ j0.1 := by
        calc
          2 ^ t * 3 ^ prefOnes hn u (maxS r) * 2 ^ j0.1
            = 2 ^ t * (3 ^ prefOnes hn u (maxS r) * 2 ^ j0.1) := by ring
          _ ≤ 2 ^ t * (2 ^ (r + maxS r) * 3 ^ prefOnes hn u j0.1) :=
              Nat.mul_le_mul_left _ hm_ineq
          _ = 2 ^ (r + (maxS r + t)) * 3 ^ prefOnes hn u j0.1 := by
              rw [show r + (maxS r + t) = t + (r + maxS r) by omega, pow_add]; ring
          _ < 3 ^ prefOnes hn u (maxS r + t) * 2 ^ j0.1 := h_gt
      exact Nat.lt_of_mul_lt_mul_right h_mul
    · let s := maxS r + t - n
      have hm_b := hmaxS_bound r
      have hs_eq : maxS r + t = s + n := by omega
      have hs_all := h_all s
      have h_pow_rk : 2 ^ (r + s + n) ≤ 2 ^ (k + s + n) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h_mul : 2 ^ t * 3 ^ prefOnes hn u (maxS r) * 2 ^ j0.1 <
          3 ^ prefOnes hn u (maxS r + t) * 2 ^ j0.1 := by
        calc
          2 ^ t * 3 ^ prefOnes hn u (maxS r) * 2 ^ j0.1
            = 2 ^ t * (3 ^ prefOnes hn u (maxS r) * 2 ^ j0.1) := by ring
          _ ≤ 2 ^ t * (2 ^ (r + maxS r) * 3 ^ prefOnes hn u j0.1) :=
              Nat.mul_le_mul_left _ hm_ineq
          _ = 2 ^ (r + s + n) * 3 ^ prefOnes hn u j0.1 := by
              have h_exp : r + s + n = t + (r + maxS r) := by omega
              rw [h_exp, pow_add]; ring
          _ ≤ 2 ^ (k + s + n) * 3 ^ prefOnes hn u j0.1 :=
              Nat.mul_le_mul_right _ h_pow_rk
          _ = 2 ^ (n + k) * (3 ^ prefOnes hn u j0.1 * 2 ^ s) := by
              rw [show k + s + n = (n + k) + s by omega, pow_add]; ring
          _ < 3 ^ a * (3 ^ prefOnes hn u j0.1 * 2 ^ s) :=
              Nat.mul_lt_mul_of_pos_right hk (by positivity)
          _ ≤ 3 ^ a * (3 ^ prefOnes hn u s * 2 ^ j0.1) :=
              Nat.mul_le_mul_left _ hs_all
          _ = 3 ^ prefOnes hn u (maxS r + t) * 2 ^ j0.1 := by
              rw [hs_eq, prefOnes_add_n hn u s, ha, pow_add]; ring
      exact Nat.lt_of_mul_lt_mul_right h_mul
  let φ : Fin (k + 1) → Fin n := fun r => ⟨maxS r.1 % n, Nat.mod_lt (maxS r.1) hn⟩
  have hφ_inj : Function.Injective φ := by
    intro r1 r2 h_eq
    have h_mod : maxS r1.1 % n = maxS r2.1 % n := Fin.ext_iff.mp h_eq
    by_contra hne
    rcases lt_trichotomy r1.1 r2.1 with h12 | h12 | h12
    · have hlt : maxS r1.1 < maxS r2.1 := h_strict_mono r1.1 r2.1 h12 (Nat.le_of_lt_succ r2.2)
      have hb1 := hmaxS_bound r1.1
      have hb2 := hmaxS_bound r2.1
      exact mod_eq_imp_zero_of_lt_diff hlt (by omega) h_mod
    · exact hne (Fin.ext h12)
    · have hlt : maxS r2.1 < maxS r1.1 := h_strict_mono r2.1 r1.1 h12 (Nat.le_of_lt_succ r1.2)
      have hb1 := hmaxS_bound r1.1
      have hb2 := hmaxS_bound r2.1
      exact mod_eq_imp_zero_of_lt_diff hlt (by omega) h_mod.symm
  have hφ_mem : ∀ r : Fin (k + 1), φ r ∈ Finset.univ.filter (IsGoodRaneyShift hn u) := by
    intro r
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_maxS_good r.1 (Nat.le_of_lt_succ r.2)⟩
  calc
    k + 1 = (Finset.univ : Finset (Fin (k + 1))).card := by simp
    _ = ((Finset.univ : Finset (Fin (k + 1))).image φ).card :=
        (Finset.card_image_of_injective Finset.univ hφ_inj).symm
    _ ≤ (Finset.univ.filter (IsGoodRaneyShift hn u)).card := by
        apply Finset.card_le_card
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
        exact hφ_mem r

end IrrationalRaney

section TimeReversalAndCramerWeight

/-- Reverse a binary word `u : Fin n -> Bool` using `Fin.rev`. -/
def revWord {n : Nat} (u : Fin n -> Bool) : Fin n -> Bool :=
  fun i => u i.rev

@[simp]
lemma revWord_revWord {n : Nat} (u : Fin n -> Bool) : revWord (revWord u) = u := by
  ext i
  simp [revWord]

lemma revWord_ones_card {n : Nat} (u : Fin n -> Bool) :
    (Finset.univ.filter (fun i : Fin n => revWord u i = true)).card =
      (Finset.univ.filter (fun i : Fin n => u i = true)).card := by
  refine Finset.card_bij (fun i _ => i.rev) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i j _ _ h
    exact Fin.rev_injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨j.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [revWord] using hj⟩,
      by simp⟩

/-- Normalized Cramér weight of a binary word `u : Fin n -> Bool`. -/
noncomputable def cramerWordWeight {n : Nat} (u : Fin n -> Bool) : ℝ :=
  let a := (Finset.univ.filter (fun i : Fin n => u i = true)).card
  cramerP0 ^ a * cramerQ0 ^ (n - a)

lemma cramerWordWeight_nonneg {n : Nat} (u : Fin n -> Bool) : 0 ≤ cramerWordWeight u := by
  dsimp [cramerWordWeight]
  have hp : 0 < cramerP0 := cramerP0_pos
  have hq : 0 < cramerQ0 := cramerQ0_pos
  positivity

lemma cramerWordWeight_rev {n : Nat} (u : Fin n -> Bool) :
    cramerWordWeight (revWord u) = cramerWordWeight u := by
  simp [cramerWordWeight, revWord_ones_card]

lemma finOnesPrefix_self {K : ℕ} (w : Fin K → Bool) :
    finOnesPrefix K w = (Finset.univ.filter (fun i : Fin K => w i = true)).card := by
  simp [finOnesPrefix]

lemma cramerWordWeight_eq_pow_finOnes {K : ℕ} (w : Fin K → Bool) :
    cramerWordWeight w = cramerP0 ^ finOnesPrefix K w * cramerQ0 ^ (K - finOnesPrefix K w) := by
  rw [finOnesPrefix_self]; rfl

lemma finOnesPrefix_le {K t : ℕ} (w : Fin K → Bool) : finOnesPrefix t w ≤ K :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin K)

private def consSplitEquiv (n : Nat) : (Bool × (Fin n -> Bool)) ≃ (Fin (n + 1) -> Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun u := (u 0, fun i => u i.succ)
  left_inv p := by
    rcases p with ⟨b, v⟩
    ext <;> simp [Fin.cons]
  right_inv u := by
    ext i
    cases i using Fin.cases <;> rfl

lemma cramerWordWeight_sum_eq_one (n : Nat) :
    ∑ u : Fin n -> Bool, cramerWordWeight u = 1 := by
  induction n with
  | zero =>
      have h0 : cramerWordWeight (fun i : Fin 0 => Fin.elim0 i) = 1 := by
        simp [cramerWordWeight]
      rw [Finset.sum_eq_single (fun i : Fin 0 => Fin.elim0 i)]
      · exact h0
      · intro u _ hne
        exact False.elim (hne (Subsingleton.elim u _))
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
  | succ n ih =>
      rw [← Equiv.sum_comp (consSplitEquiv n)]
      have hterm : ∀ b : Bool, ∀ v : Fin n -> Bool,
          cramerWordWeight (Fin.cons b v) =
            (if b then cramerP0 else cramerQ0) * cramerWordWeight v := by
        intro b v
        have h_card :
            (Finset.univ.filter (fun i : Fin (n + 1) => (Fin.cons b v : Fin (n + 1) -> Bool) i = true)).card =
              (if b then 1 else 0) +
                (Finset.univ.filter (fun i : Fin n => v i = true)).card := by
          have h_split :
              Finset.univ.filter (fun i : Fin (n + 1) => (Fin.cons b v : Fin (n + 1) -> Bool) i = true) =
                (if b then {0} else ∅) ∪
                  (Finset.univ.filter (fun i : Fin n => v i = true)).image Fin.succ := by
            ext i
            cases i using Fin.cases with
            | zero => cases b <;> simp
            | succ j => cases b <;> simp
          have h_disj : Disjoint (if b then ({0} : Finset (Fin (n + 1))) else ∅)
              ((Finset.univ.filter (fun i : Fin n => v i = true)).image Fin.succ) := by
            cases b <;> simp
          rw [h_split, Finset.card_union_of_disjoint h_disj,
            Finset.card_image_of_injective _ (Fin.succ_injective n)]
          cases b <;> simp
        set av := (Finset.univ.filter (fun i : Fin n => v i = true)).card
        have hav_le : av ≤ n := by
          calc
            av ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
            _ = n := Fintype.card_fin n
        dsimp [cramerWordWeight]
        rw [h_card]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
          have hsub : n + 1 - av = (n - av) + 1 := by omega
          rw [hsub, pow_succ]
          ring
        · simp only [↓reduceIte]
          have hsub : n + 1 - (1 + av) = n - av := by omega
          rw [hsub, add_comm 1 av, pow_succ]
          ring
      simp_rw [Fintype.sum_prod_type]
      calc
        ∑ b : Bool, ∑ v : Fin n -> Bool, cramerWordWeight (consSplitEquiv n (b, v))
          = ∑ b : Bool, ∑ v : Fin n -> Bool,
              (if b then cramerP0 else cramerQ0) * cramerWordWeight v := by
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => hterm b v
        _ = (∑ b : Bool, (if b then cramerP0 else cramerQ0)) *
              (∑ v : Fin n -> Bool, cramerWordWeight v) := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = (cramerP0 + cramerQ0) * 1 := by
              rw [ih]
              simp
        _ = 1 := by rw [cramerP0_add_cramerQ0, mul_one]

end TimeReversalAndCramerWeight

section NatDriftMaxSplitting

lemma natDrift_ge_zero_of_max {m : ℕ} (u : Fin m → Bool) (j₀ : Fin (m + 1))
    (hmax : ∀ j : Fin (m + 1), natDrift m u j ≤ natDrift m u j₀) :
    cramerP0 * (j₀.val : ℝ) ≤ (finOnesPrefix j₀.val u : ℝ) := by
  have h0 := hmax 0; unfold natDrift at h0
  rw [Fin.val_zero, finOnesPrefix_zero, pow_zero, one_mul, Nat.sub_zero] at h0
  have hj0_le : j₀.val ≤ m := Nat.lt_succ_iff.mp j₀.isLt
  have hpow : 2 ^ j₀.val ≤ 3 ^ finOnesPrefix j₀.val u := by
    rw [show 2 ^ m = 2 ^ j₀.val * 2 ^ (m - j₀.val) by rw [← pow_add, Nat.add_sub_cancel' hj0_le]] at h0
    exact Nat.le_of_mul_le_mul_right h0 (by positivity)
  have hlog := Real.log_le_log (by positivity)
    (by exact_mod_cast hpow : (2 : ℝ) ^ j₀.val ≤ (3 : ℝ) ^ finOnesPrefix j₀.val u)
  rw [Real.log_pow, Real.log_pow] at hlog
  unfold cramerP0; rw [div_mul_eq_mul_div, div_le_iff₀ (Real.log_pos (by norm_num))]
  linarith only [hlog]

private lemma two_pow_ne_three_pow_ir (d a : ℕ) (hd : 1 ≤ d) : 2 ^ d ≠ 3 ^ a := by
  intro heq; rcases d with _ | d
  · omega
  · have h2 : 2 ^ (d + 1) % 2 = 0 := by rw [pow_succ]; simp
    have hodd : 3 ^ a % 2 = 1 := by
      clear heq; induction a with | zero => simp | succ n ih => rw [pow_succ]; omega
    have hmod := congrArg (· % 2) heq; rw [h2, hodd] at hmod; exact absurd hmod (by decide)

lemma natDrift_ne_of_lt {m : ℕ} (u : Fin m → Bool) {j₁ j₂ : Fin (m + 1)} (hlt : j₁.val < j₂.val) :
    natDrift m u j₁ ≠ natDrift m u j₂ := by
  have ha_le : finOnesPrefix j₁.val u ≤ finOnesPrefix j₂.val u := by
    unfold finOnesPrefix; exact Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact ⟨lt_of_lt_of_le hi.1 hlt.le, hi.2⟩
  have hj2_le : j₂.val ≤ m := Nat.lt_succ_iff.mp j₂.isLt
  have hbase_pos : 0 < 3 ^ finOnesPrefix j₁.val u * 2 ^ (m - j₂.val) := by positivity
  have h1 : natDrift m u j₁ = (3 ^ finOnesPrefix j₁.val u * 2 ^ (m - j₂.val)) * 2 ^ (j₂.val - j₁.val) := by
    unfold natDrift; rw [show m - j₁.val = (m - j₂.val) + (j₂.val - j₁.val) by omega, pow_add]; ring
  have h2 : natDrift m u j₂ =
      (3 ^ finOnesPrefix j₁.val u * 2 ^ (m - j₂.val)) * 3 ^ (finOnesPrefix j₂.val u - finOnesPrefix j₁.val u) := by
    have hpow3 : 3 ^ finOnesPrefix j₂.val u =
        3 ^ finOnesPrefix j₁.val u * 3 ^ (finOnesPrefix j₂.val u - finOnesPrefix j₁.val u) := by
      rw [← pow_add, Nat.add_sub_cancel' ha_le]
    unfold natDrift; rw [hpow3]; ring
  rw [h1, h2]
  exact fun h => two_pow_ne_three_pow_ir (j₂.val - j₁.val) _ (by omega) (Nat.mul_left_cancel hbase_pos h)

lemma finOnesPrefix_sub_rev {m j₀ d : ℕ} (hj₀ : j₀ ≤ m) (hd : d ≤ j₀) (u : Fin m → Bool) :
    let u₁ : Fin j₀ → Bool := fun i => u ⟨j₀ - 1 - i.val, by have := i.isLt; omega⟩
    finOnesPrefix j₀ u - finOnesPrefix (j₀ - d) u = finOnesPrefix d u₁ := by
  intro u₁; unfold finOnesPrefix
  have hsplit : Finset.univ.filter (fun i : Fin m => i.val < j₀ ∧ u i = true) =
      Finset.univ.filter (fun i : Fin m => i.val < j₀ - d ∧ u i = true) ∪
      Finset.univ.filter (fun i : Fin m => j₀ - d ≤ i.val ∧ i.val < j₀ ∧ u i = true) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hw : u i = true <;> [simp only [hw, and_true]; simp [hw]] <;> omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin m => i.val < j₀ - d ∧ u i = true))
      (Finset.univ.filter (fun i : Fin m => j₀ - d ≤ i.val ∧ i.val < j₀ ∧ u i = true)) := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel_left]
  refine Finset.card_bij
    (fun i hi => ⟨j₀ - 1 - i.val, by
      have h1 := (Finset.mem_filter.mp hi).2.1; have h2 := (Finset.mem_filter.mp hi).2.2.1; omega⟩)
    ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, u₁] at hi ⊢
    have hi_1 := hi.1; have hi_2 := hi.2.1
    exact ⟨by omega, by simpa [show (⟨j₀ - 1 - (j₀ - 1 - i.val), by omega⟩ : Fin m) = i from (Fin.ext (by dsimp only; omega))] using hi.2.2⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, u₁] at hi
    have hi_lt := i.isLt; have hi_d := hi.1
    refine ⟨⟨j₀ - 1 - i.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega, hi.2⟩,
      Fin.ext ?_⟩
    dsimp only; omega

lemma finOnesPrefix_sub_suf {m j₀ d : ℕ} (hjd : j₀ + d ≤ m) (u : Fin m → Bool) :
    let u₂ : Fin (m - j₀) → Bool := fun i => u ⟨j₀ + i.val, by have := i.isLt; omega⟩
    finOnesPrefix (j₀ + d) u - finOnesPrefix j₀ u = finOnesPrefix d u₂ := by
  intro u₂; unfold finOnesPrefix
  have hsplit : Finset.univ.filter (fun i : Fin m => i.val < j₀ + d ∧ u i = true) =
      Finset.univ.filter (fun i : Fin m => i.val < j₀ ∧ u i = true) ∪
      Finset.univ.filter (fun i : Fin m => j₀ ≤ i.val ∧ i.val < j₀ + d ∧ u i = true) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hw : u i = true <;> [simp only [hw, and_true]; simp [hw]] <;> omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin m => i.val < j₀ ∧ u i = true))
      (Finset.univ.filter (fun i : Fin m => j₀ ≤ i.val ∧ i.val < j₀ + d ∧ u i = true)) := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel_left]
  refine Finset.card_bij
    (fun i hi => ⟨i.val - j₀, by
      have h1 := (Finset.mem_filter.mp hi).2.1; have h2 := (Finset.mem_filter.mp hi).2.2.1; omega⟩)
    ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, u₂] at hi ⊢
    have hi_1 := hi.1; have hi_2 := hi.2.1
    exact ⟨by omega, by simpa [show (⟨j₀ + (i.val - j₀), by omega⟩ : Fin m) = i from (Fin.ext (by dsimp only; omega))] using hi.2.2⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, u₂] at hi
    have hi_lt := i.isLt; have hi_d := hi.1
    refine ⟨⟨j₀ + i.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega, hi.2⟩,
      Fin.ext ?_⟩
    dsimp only; omega

lemma natDrift_max_splits {m : ℕ} (u : Fin m → Bool) (j₀ : Fin (m + 1))
    (hmax : ∀ j : Fin (m + 1), natDrift m u j ≤ natDrift m u j₀) :
    (fun i : Fin j₀.val => u ⟨j₀.val - 1 - i.val, by have := i.isLt; have := j₀.isLt; omega⟩) ∈ ballotPosWords j₀.val ∧
    (fun i : Fin (m - j₀.val) => u ⟨j₀.val + i.val, by have := i.isLt; omega⟩) ∈ ballotNegWords (m - j₀.val) := by
  have hj0_le : j₀.val ≤ m := Nat.lt_succ_iff.mp j₀.isLt
  let u₁ : Fin j₀.val → Bool := fun i => u ⟨j₀.val - 1 - i.val, by have := i.isLt; omega⟩
  let u₂ : Fin (m - j₀.val) → Bool := fun i => u ⟨j₀.val + i.val, by have := i.isLt; omega⟩
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun d hd1 hdj => ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun d hd1 hdm => ?_⟩⟩
  · let j : Fin (m + 1) := ⟨j₀.val - d, by omega⟩
    have hlt : natDrift m u j < natDrift m u j₀ := lt_of_le_of_ne (hmax j) (natDrift_ne_of_lt u (by dsimp [j]; omega))
    have hpref := finOnesPrefix_sub_rev hj0_le hdj u
    have ha_le : finOnesPrefix j.val u ≤ finOnesPrefix j₀.val u := by
      unfold finOnesPrefix; exact Finset.card_le_card fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact ⟨by dsimp [j] at hi; omega, hi.2⟩
    have h1 : natDrift m u j = (3 ^ finOnesPrefix j.val u * 2 ^ (m - j₀.val)) * 2 ^ d := by
      unfold natDrift; rw [show m - j.val = (m - j₀.val) + d by dsimp [j]; omega, pow_add]; ring
    have h2 : natDrift m u j₀ = (3 ^ finOnesPrefix j.val u * 2 ^ (m - j₀.val)) * 3 ^ finOnesPrefix d u₁ := by
      have ha_eq : finOnesPrefix j₀.val u = finOnesPrefix j.val u + finOnesPrefix d u₁ := by
        rw [← hpref]; change finOnesPrefix j₀.val u = finOnesPrefix (j₀.val - d) u + (finOnesPrefix j₀.val u - finOnesPrefix (j₀.val - d) u)
        dsimp [j] at *; omega
      unfold natDrift; rw [ha_eq, pow_add]; ring
    rw [h1, h2] at hlt; exact Nat.lt_of_mul_lt_mul_left hlt
  · let j : Fin (m + 1) := ⟨j₀.val + d, by omega⟩
    have hlt : natDrift m u j < natDrift m u j₀ :=
      lt_of_le_of_ne (hmax j) (natDrift_ne_of_lt u (by dsimp [j]; omega)).symm
    have hpref := finOnesPrefix_sub_suf (by omega : j₀.val + d ≤ m) u
    have ha_le : finOnesPrefix j₀.val u ≤ finOnesPrefix j.val u := by
      unfold finOnesPrefix; exact Finset.card_le_card fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact ⟨by dsimp [j]; omega, hi.2⟩
    have h1 : natDrift m u j = (3 ^ finOnesPrefix j₀.val u * 2 ^ (m - j.val)) * 3 ^ finOnesPrefix d u₂ := by
      have ha_eq : finOnesPrefix j.val u = finOnesPrefix j₀.val u + finOnesPrefix d u₂ := by
        rw [← hpref]; change finOnesPrefix (j₀.val + d) u = finOnesPrefix j₀.val u + (finOnesPrefix (j₀.val + d) u - finOnesPrefix j₀.val u)
        dsimp [j] at *; omega
      unfold natDrift; rw [ha_eq, pow_add]; ring
    have h2 : natDrift m u j₀ = (3 ^ finOnesPrefix j₀.val u * 2 ^ (m - j.val)) * 2 ^ d := by
      unfold natDrift; rw [show m - j₀.val = (m - j.val) + d by dsimp [j]; omega, pow_add]; ring
    rw [h1, h2] at hlt; exact Nat.lt_of_mul_lt_mul_left hlt

lemma cramerWordWeight_split_at {m j₀ : ℕ} (hj₀ : j₀ ≤ m) (u : Fin m → Bool) :
    let u₁ : Fin j₀ → Bool := fun i => u ⟨j₀ - 1 - i.val, by have := i.isLt; omega⟩
    let u₂ : Fin (m - j₀) → Bool := fun i => u ⟨j₀ + i.val, by have := i.isLt; omega⟩
    finOnesPrefix j₀ u₁ = finOnesPrefix j₀ u ∧
    cramerWordWeight u = cramerWordWeight u₁ * cramerWordWeight u₂ := by
  intro u₁ u₂
  have h1 : finOnesPrefix j₀ u₁ = finOnesPrefix j₀ u := by
    simpa [finOnesPrefix_zero] using (finOnesPrefix_sub_rev hj₀ le_rfl u).symm
  have h2 : finOnesPrefix (m - j₀) u₂ = finOnesPrefix m u - finOnesPrefix j₀ u := by
    simpa [Nat.add_sub_cancel' hj₀] using (finOnesPrefix_sub_suf (by omega : j₀ + (m - j₀) ≤ m) u).symm
  have hle_j : finOnesPrefix j₀ u ≤ finOnesPrefix m u := by
    unfold finOnesPrefix; exact Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact ⟨by omega, hi.2⟩
  have hle_m : finOnesPrefix m u ≤ m := finOnesPrefix_le u
  have hle_1 : finOnesPrefix j₀ u₁ ≤ j₀ := finOnesPrefix_le u₁
  let A₁ := finOnesPrefix j₀ u
  let A₂ := finOnesPrefix m u - finOnesPrefix j₀ u
  have hA1_le : A₁ ≤ j₀ := by dsimp [A₁]; rw [← h1]; exact hle_1
  have hA2_le : A₂ ≤ m - j₀ := by dsimp [A₂]; rw [← h2]; exact finOnesPrefix_le u₂
  have hAm : finOnesPrefix m u = A₁ + A₂ := by dsimp [A₁, A₂]; omega
  refine ⟨h1, ?_⟩
  rw [cramerWordWeight_eq_pow_finOnes, cramerWordWeight_eq_pow_finOnes, cramerWordWeight_eq_pow_finOnes, h1, h2]
  change cramerP0 ^ finOnesPrefix m u * cramerQ0 ^ (m - finOnesPrefix m u) =
    (cramerP0 ^ A₁ * cramerQ0 ^ (j₀ - A₁)) * (cramerP0 ^ A₂ * cramerQ0 ^ (m - j₀ - A₂))
  rw [hAm, show m - (A₁ + A₂) = (j₀ - A₁) + (m - j₀ - A₂) by omega,
    pow_add, pow_add]
  ring

end NatDriftMaxSplitting

end CollatzAnalytic.IrrationalRaneyAndTimeReversedMeanderBase

/- APAF Bioinformatics | IrrationalRaneyAndTimeReversedMeanderBase.lean | Approved | 2026-12-13 -/
