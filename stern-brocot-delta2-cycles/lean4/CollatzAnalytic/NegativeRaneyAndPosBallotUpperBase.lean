/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.NegativeBallotWienerHopfBase

/-!
# Negative Irrational Raney & Symmetric `posBallotMass` Upper Bound (`Track 48A` Part 1a)

Establishes the negative irrational Raney cyclic shift theorem, centered Cramér binomial
moments, `negBallotMass_ge_inv_sqrt`, antitonicity of `posBallotMass`, and
`posBallotMass_le_inv_sqrt` (`posBallotMass K ≤ 16 / Real.sqrt K`).
-/

namespace CollatzAnalytic.NegativeRaneyAndPosBallotUpperBase

open scoped BigOperators Classical
open Real
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore
open CollatzAnalytic.IrrationalRaneyAndTimeReversedMeanderBase
open CollatzAnalytic.NegativeBallotWienerHopfBase

/-! ## 1. Negative Irrational Raney Cyclic Shift Lemma -/

/-- Negative cyclic good shift predicate: every nonempty prefix of length `1 ≤ t ≤ n` starting
at `s` satisfies `3 ^ ones(s, t) < 2 ^ t`. -/
def IsGoodNegRaneyShift {n : ℕ} (hn : 0 < n) (u : Fin n → Bool) (s : Fin n) : Prop :=
  ∀ t : ℕ, 1 ≤ t → t ≤ n →
    3 ^ (prefOnes hn u (s.1 + t) - prefOnes hn u s.1) < 2 ^ t

noncomputable instance {n : ℕ} (hn : 0 < n) (u : Fin n → Bool) :
    DecidablePred (IsGoodNegRaneyShift hn u) :=
  Classical.decPred _

private lemma neg_raney_max_score {n : ℕ} (hn : 0 < n) (u : Fin n → Bool) :
    ∃ j0 : Fin n, ∀ i : Fin n,
      3 ^ prefOnes hn u i.1 * 2 ^ j0.1 ≤ 3 ^ prefOnes hn u j0.1 * 2 ^ i.1 := by
  let f : Fin n → ℚ := fun i => (3 : ℚ) ^ prefOnes hn u i.1 / (2 : ℚ) ^ i.1
  rcases Finset.exists_max_image Finset.univ f ⟨⟨0, hn⟩, Finset.mem_univ _⟩ with ⟨j0, _, hj0⟩
  refine ⟨j0, fun i => ?_⟩
  have hle : f i ≤ f j0 := hj0 i (Finset.mem_univ i)
  have hq : (3 : ℚ) ^ prefOnes hn u i.1 * (2 : ℚ) ^ j0.1 ≤
      (3 : ℚ) ^ prefOnes hn u j0.1 * (2 : ℚ) ^ i.1 :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mp hle
  exact_mod_cast hq

private lemma neg_raney_all_nat {n : ℕ} (hn : 0 < n) (u : Fin n → Bool)
    (a k : ℕ) (ha : prefOnes hn u n = a) (hk : 3 ^ a * 2 ^ k < 2 ^ n)
    (j0 : Fin n) (hj0 : ∀ i : Fin n,
      3 ^ prefOnes hn u i.1 * 2 ^ j0.1 ≤ 3 ^ prefOnes hn u j0.1 * 2 ^ i.1) :
    ∀ s : ℕ, 3 ^ prefOnes hn u s * 2 ^ j0.1 ≤ 3 ^ prefOnes hn u j0.1 * 2 ^ s := by
  have h32 : 3 ^ a ≤ 2 ^ n :=
    le_of_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hk)
  intro s
  have hquot : s = s % n + (s / n) * n := by have := Nat.div_add_mod s n; linarith
  let rem : Fin n := ⟨s % n, Nat.mod_lt s hn⟩
  have hmul := Nat.mul_le_mul (hj0 rem) (Nat.pow_le_pow_left h32 (s / n))
  have hLHS : 3 ^ prefOnes hn u s * 2 ^ j0.1 =
      (3 ^ prefOnes hn u rem.1 * 2 ^ j0.1) * (3 ^ a) ^ (s / n) := by
    conv_lhs => rw [hquot, prefOnes_add_mul_n hn u (s / n) (s % n), ha, pow_add, mul_comm (s / n) a, pow_mul]
    ring
  have hRHS : 3 ^ prefOnes hn u j0.1 * 2 ^ s =
      (3 ^ prefOnes hn u j0.1 * 2 ^ rem.1) * (2 ^ n) ^ (s / n) := by
    conv_lhs => rw [hquot, pow_add, pow_mul]
    ring
  rw [hLHS, hRHS]; exact hmul

private lemma neg_raney_good_shift_mod {n : ℕ} (hn : 0 < n) (u : Fin n → Bool) (j : ℕ)
    (hgood : ∀ t : ℕ, 1 ≤ t → t ≤ n →
      3 ^ prefOnes hn u (j + t) < 2 ^ t * 3 ^ prefOnes hn u j) :
    IsGoodNegRaneyShift hn u ⟨j % n, Nat.mod_lt j hn⟩ := by
  intro t ht1 htn
  have hj_eq : j = j % n + (j / n) * n := by have := Nat.div_add_mod j n; linarith
  have hjt : j + t = (j % n + t) + (j / n) * n := by linarith
  have hLHS : prefOnes hn u j = prefOnes hn u (j % n) + (j / n) * prefOnes hn u n := by
    conv_lhs => rw [hj_eq]; exact prefOnes_add_mul_n hn u (j / n) (j % n)
  have hRHS : prefOnes hn u (j + t) = prefOnes hn u (j % n + t) + (j / n) * prefOnes hn u n := by
    conv_lhs => rw [hjt]; exact prefOnes_add_mul_n hn u (j / n) (j % n + t)
  have h_raw := hgood t ht1 htn
  rw [hLHS, hRHS, pow_add, pow_add] at h_raw
  have hmono : prefOnes hn u (j % n) ≤ prefOnes hn u (j % n + t) :=
    prefOnes_mono hn u (Nat.le_add_right _ _)
  have hsplit : prefOnes hn u (j % n + t) =
      (prefOnes hn u (j % n + t) - prefOnes hn u (j % n)) + prefOnes hn u (j % n) := by omega
  have h_re : 3 ^ (prefOnes hn u (j % n + t) - prefOnes hn u (j % n)) *
        (3 ^ prefOnes hn u (j % n) * 3 ^ ((j / n) * prefOnes hn u n)) <
      2 ^ t * (3 ^ prefOnes hn u (j % n) * 3 ^ ((j / n) * prefOnes hn u n)) := by
    calc 3 ^ (prefOnes hn u (j % n + t) - prefOnes hn u (j % n)) *
            (3 ^ prefOnes hn u (j % n) * 3 ^ ((j / n) * prefOnes hn u n))
        = (3 ^ (prefOnes hn u (j % n + t) - prefOnes hn u (j % n)) * 3 ^ prefOnes hn u (j % n)) *
            3 ^ ((j / n) * prefOnes hn u n) := by ring
      _ = 3 ^ prefOnes hn u (j % n + t) * 3 ^ ((j / n) * prefOnes hn u n) := by
          conv_rhs => rw [hsplit, pow_add]
      _ < _ := h_raw
  exact Nat.lt_of_mul_lt_mul_right h_re

private lemma neg_raney_mod_contradict {a b n : ℕ} (hab : a < b) (hdiff : b - a < n)
    (hmod : a % n = b % n) : False := by
  have ha := Nat.div_add_mod a n; have hb := Nat.div_add_mod b n
  have hle : a / n ≤ b / n := Nat.div_le_div_right hab.le
  have hneq : a / n ≠ b / n := fun heq => by rw [heq, hmod] at ha; omega
  have hlt : a / n + 1 ≤ b / n := Nat.lt_of_le_of_ne hle hneq
  have hmul : n * (a / n + 1) ≤ n * (b / n) := Nat.mul_le_mul_left n hlt
  have hexp : n * (a / n + 1) = n * (a / n) + n := by ring
  omega

/-- Pure-`ℕ` negative irrational Raney theorem: if a cyclic binary word of length `n ≥ 1` has
`a` ones and satisfies `3 ^ a * 2 ^ k < 2 ^ n`, then at least `k + 1` distinct cyclic shifts
satisfy `3 ^ ones(s, t) < 2 ^ t` on all nonempty prefixes `1 ≤ t ≤ n`. -/
theorem irrational_neg_raney_shift_card_lower_bound {n : ℕ} (hn : 0 < n)
    (u : Fin n → Bool) (k : ℕ)
    (hk : 3 ^ (Finset.univ.filter (fun i : Fin n => u i = true)).card * 2 ^ k < 2 ^ n) :
    k + 1 ≤ (Finset.univ.filter (IsGoodNegRaneyShift hn u)).card := by
  let a := (Finset.univ.filter (fun i : Fin n => u i = true)).card
  have ha : prefOnes hn u n = a := prefOnes_n_eq_card hn u
  rcases neg_raney_max_score hn u with ⟨j0, hj0⟩
  have h_all := neg_raney_all_nat hn u a k ha hk j0 hj0
  let S : ℕ → Finset ℕ := fun r =>
    (Finset.Ico j0.1 (j0.1 + n)).filter (fun j =>
      3 ^ prefOnes hn u j0.1 * 2 ^ j ≤ 2 ^ r * 3 ^ prefOnes hn u j * 2 ^ j0.1)
  have hj0_mem : ∀ r : ℕ, j0.1 ∈ S r := fun r => by
    simp only [S, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨le_rfl, Nat.lt_add_of_pos_right hn⟩, ?_⟩
    calc 3 ^ prefOnes hn u j0.1 * 2 ^ j0.1
        ≤ 2 ^ r * (3 ^ prefOnes hn u j0.1 * 2 ^ j0.1) := Nat.le_mul_of_pos_left _ (by positivity)
      _ = 2 ^ r * 3 ^ prefOnes hn u j0.1 * 2 ^ j0.1 := by ring
  let maxS : ℕ → ℕ := fun r => (S r).max' ⟨j0.1, hj0_mem r⟩
  have hmaxS_mem : ∀ r : ℕ, maxS r ∈ S r := fun r => Finset.max'_mem (S r) ⟨j0.1, hj0_mem r⟩
  have hmaxS_bound : ∀ r : ℕ, j0.1 ≤ maxS r ∧ maxS r < j0.1 + n := fun r =>
    Finset.mem_Ico.mp (Finset.mem_filter.mp (hmaxS_mem r)).1
  have hmaxS_ineq : ∀ r : ℕ,
      3 ^ prefOnes hn u j0.1 * 2 ^ maxS r ≤ 2 ^ r * 3 ^ prefOnes hn u (maxS r) * 2 ^ j0.1 := fun r =>
    (Finset.mem_filter.mp (hmaxS_mem r)).2
  have h_step : ∀ r : ℕ, r + 1 ≤ k → maxS r + 1 ∈ S (r + 1) := fun r hrk => by
    set m := maxS r
    have hm_b := hmaxS_bound r
    have hm_ineq := hmaxS_ineq r
    have hm_succ_lt : m + 1 < j0.1 + n := by
      by_contra h_ge
      have h_eq : m + 1 = j0.1 + n := by omega
      have h_le_a : 3 ^ prefOnes hn u m ≤ 3 ^ a * 3 ^ prefOnes hn u j0.1 := calc
        3 ^ prefOnes hn u m ≤ 3 ^ prefOnes hn u (m + 1) :=
          Nat.pow_le_pow_right (by omega) (prefOnes_mono hn u (Nat.le_succ m))
        _ = 3 ^ a * 3 ^ prefOnes hn u j0.1 := by rw [h_eq, prefOnes_add_n hn u j0.1, ha, pow_add]; ring
      have hmul : 3 ^ prefOnes hn u j0.1 * 2 ^ (m + 1) ≤
          2 ^ (r + 1) * 3 ^ a * 2 ^ j0.1 * 3 ^ prefOnes hn u j0.1 := calc
        3 ^ prefOnes hn u j0.1 * 2 ^ (m + 1)
            = 2 * (3 ^ prefOnes hn u j0.1 * 2 ^ m) := by rw [pow_succ]; ring
        _ ≤ 2 * (2 ^ r * 3 ^ prefOnes hn u m * 2 ^ j0.1) := Nat.mul_le_mul_left 2 hm_ineq
        _ ≤ 2 * (2 ^ r * (3 ^ a * 3 ^ prefOnes hn u j0.1) * 2 ^ j0.1) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h_le_a))
        _ = 2 ^ (r + 1) * 3 ^ a * 2 ^ j0.1 * 3 ^ prefOnes hn u j0.1 := by rw [pow_succ']; ring
      have h2m_lt : 2 ^ (r + 1) * 3 ^ a * 2 ^ j0.1 * 3 ^ prefOnes hn u j0.1 <
          3 ^ prefOnes hn u j0.1 * 2 ^ (m + 1) := by
        have hp : 2 ^ (r + 1) * 3 ^ a < 2 ^ n :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hrk)) (by rw [mul_comm]; exact hk)
        calc 2 ^ (r + 1) * 3 ^ a * 2 ^ j0.1 * 3 ^ prefOnes hn u j0.1
            = (2 ^ (r + 1) * 3 ^ a) * (2 ^ j0.1 * 3 ^ prefOnes hn u j0.1) := by ring
          _ < 2 ^ n * (2 ^ j0.1 * 3 ^ prefOnes hn u j0.1) := Nat.mul_lt_mul_of_pos_right hp (by positivity)
          _ = 3 ^ prefOnes hn u j0.1 * 2 ^ (m + 1) := by rw [h_eq, pow_add]; ring
      exact (lt_irrefl _) (lt_of_le_of_lt hmul h2m_lt)
    simp only [S, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, hm_succ_lt⟩, ?_⟩
    have h3m : 3 ^ prefOnes hn u m ≤ 3 ^ prefOnes hn u (m + 1) :=
      Nat.pow_le_pow_right (by omega) (prefOnes_mono hn u (Nat.le_succ m))
    calc 3 ^ prefOnes hn u j0.1 * 2 ^ (m + 1) = 2 * (3 ^ prefOnes hn u j0.1 * 2 ^ m) := by rw [pow_succ]; ring
      _ ≤ 2 * (2 ^ r * 3 ^ prefOnes hn u m * 2 ^ j0.1) := Nat.mul_le_mul_left 2 hm_ineq
      _ ≤ 2 * (2 ^ r * 3 ^ prefOnes hn u (m + 1) * 2 ^ j0.1) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3m))
      _ = 2 ^ (r + 1) * 3 ^ prefOnes hn u (m + 1) * 2 ^ j0.1 := by rw [pow_succ']; ring
  have h_strict_mono : ∀ r1 r2 : ℕ, r1 < r2 → r2 ≤ k → maxS r1 < maxS r2 := fun r1 r2 hlt hr2 => by
    have h_succ_mono : ∀ r : ℕ, r + 1 ≤ k → maxS r < maxS (r + 1) := fun r hr =>
      Nat.lt_of_succ_le (Finset.le_max' (S (r + 1)) (maxS r + 1) (h_step r hr))
    induction hlt with
    | refl => exact h_succ_mono r1 hr2
    | @step r _ ih => exact lt_trans (ih (Nat.le_of_succ_le hr2)) (h_succ_mono r hr2)
  have h_maxS_good : ∀ r : ℕ, r ≤ k →
      IsGoodNegRaneyShift hn u ⟨maxS r % n, Nat.mod_lt (maxS r) hn⟩ := fun r hrk => by
    apply neg_raney_good_shift_mod hn u (maxS r)
    intro t ht1 htn
    have hm_ineq := hmaxS_ineq r
    by_cases h_in : maxS r + t < j0.1 + n
    · have hnot : maxS r + t ∉ S r := fun hmem => by
        have hle := Finset.le_max' (S r) (maxS r + t) hmem
        change maxS r + t ≤ maxS r at hle; omega
      simp only [S, Finset.mem_filter, Finset.mem_Ico, not_and] at hnot
      have hm_b := hmaxS_bound r
      have h_gt : 2 ^ r * 3 ^ prefOnes hn u (maxS r + t) * 2 ^ j0.1 <
          3 ^ prefOnes hn u j0.1 * 2 ^ (maxS r + t) := Nat.lt_of_not_ge (hnot ⟨by omega, h_in⟩)
      have h_mul : 2 ^ r * 3 ^ prefOnes hn u (maxS r + t) * 2 ^ j0.1 <
          2 ^ t * 3 ^ prefOnes hn u (maxS r) * (2 ^ r * 2 ^ j0.1) := by
        calc 2 ^ r * 3 ^ prefOnes hn u (maxS r + t) * 2 ^ j0.1
            < 3 ^ prefOnes hn u j0.1 * 2 ^ (maxS r + t) := h_gt
          _ = 2 ^ t * (3 ^ prefOnes hn u j0.1 * 2 ^ maxS r) := by rw [pow_add]; ring
          _ ≤ 2 ^ t * (2 ^ r * 3 ^ prefOnes hn u (maxS r) * 2 ^ j0.1) := Nat.mul_le_mul_left _ hm_ineq
          _ = 2 ^ t * 3 ^ prefOnes hn u (maxS r) * (2 ^ r * 2 ^ j0.1) := by ring
      have h_mul' : 3 ^ prefOnes hn u (maxS r + t) * (2 ^ r * 2 ^ j0.1) <
          (2 ^ t * 3 ^ prefOnes hn u (maxS r)) * (2 ^ r * 2 ^ j0.1) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using h_mul
      exact Nat.lt_of_mul_lt_mul_right h_mul'
    · let s := maxS r + t - n
      have hm_b := hmaxS_bound r
      have hs_eq : maxS r + t = s + n := by omega
      have hs_all := h_all s
      have h_pow_rk : 2 ^ r * 3 ^ a ≤ 2 ^ k * 3 ^ a :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hrk)
      have h_mul : 2 ^ r * 3 ^ prefOnes hn u (maxS r + t) * 2 ^ j0.1 <
          2 ^ t * 3 ^ prefOnes hn u (maxS r) * (2 ^ r * 2 ^ j0.1) := by
        calc 2 ^ r * 3 ^ prefOnes hn u (maxS r + t) * 2 ^ j0.1
            = 2 ^ r * 3 ^ a * (3 ^ prefOnes hn u s * 2 ^ j0.1) := by
              rw [hs_eq, prefOnes_add_n hn u s, ha, pow_add]; ring
          _ ≤ 2 ^ r * 3 ^ a * (3 ^ prefOnes hn u j0.1 * 2 ^ s) := Nat.mul_le_mul_left _ hs_all
          _ ≤ 2 ^ k * 3 ^ a * (3 ^ prefOnes hn u j0.1 * 2 ^ s) := Nat.mul_le_mul_right _ h_pow_rk
          _ < 2 ^ n * (3 ^ prefOnes hn u j0.1 * 2 ^ s) :=
              Nat.mul_lt_mul_of_pos_right (by rw [mul_comm]; exact hk) (by positivity)
          _ = 2 ^ t * (3 ^ prefOnes hn u j0.1 * 2 ^ maxS r) := by
              have hexp : s + n = t + maxS r := by omega
              calc 2 ^ n * (3 ^ prefOnes hn u j0.1 * 2 ^ s) = 3 ^ prefOnes hn u j0.1 * 2 ^ (s + n) := by
                    rw [pow_add]; ring
                _ = 3 ^ prefOnes hn u j0.1 * 2 ^ (t + maxS r) := by rw [hexp]
                _ = _ := by rw [pow_add]; ring
          _ ≤ 2 ^ t * (2 ^ r * 3 ^ prefOnes hn u (maxS r) * 2 ^ j0.1) := Nat.mul_le_mul_left _ hm_ineq
          _ = 2 ^ t * 3 ^ prefOnes hn u (maxS r) * (2 ^ r * 2 ^ j0.1) := by ring
      have h_mul' : 3 ^ prefOnes hn u (maxS r + t) * (2 ^ r * 2 ^ j0.1) <
          (2 ^ t * 3 ^ prefOnes hn u (maxS r)) * (2 ^ r * 2 ^ j0.1) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using h_mul
      exact Nat.lt_of_mul_lt_mul_right h_mul'
  let φ : Fin (k + 1) → Fin n := fun r => ⟨maxS r.1 % n, Nat.mod_lt (maxS r.1) hn⟩
  have hφ_inj : Function.Injective φ := fun r1 r2 h_eq => by
    have h_mod : maxS r1.1 % n = maxS r2.1 % n := Fin.ext_iff.mp h_eq
    by_contra hne
    rcases lt_trichotomy r1.1 r2.1 with h12 | h12 | h12
    · exact neg_raney_mod_contradict (h_strict_mono r1.1 r2.1 h12 (Nat.le_of_lt_succ r2.2))
        (by have := hmaxS_bound r1.1; have := hmaxS_bound r2.1; omega) h_mod
    · exact hne (Fin.ext h12)
    · exact neg_raney_mod_contradict (h_strict_mono r2.1 r1.1 h12 (Nat.le_of_lt_succ r1.2))
        (by have := hmaxS_bound r1.1; have := hmaxS_bound r2.1; omega) h_mod.symm
  calc k + 1 = (Finset.univ : Finset (Fin (k + 1))).card := by simp
    _ = ((Finset.univ : Finset (Fin (k + 1))).image φ).card :=
        (Finset.card_image_of_injective Finset.univ hφ_inj).symm
    _ ≤ (Finset.univ.filter (IsGoodNegRaneyShift hn u)).card :=
        Finset.card_le_card fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_maxS_good r.1 (Nat.le_of_lt_succ r.2)⟩

/-! ## 2. Public Cramér Binomial Moments, Shift Equivalence, & `posBallotMass ≤ 16 / √K` -/

private def pbu_consEquiv (n : ℕ) : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun u := (u 0, fun i => u i.succ)
  left_inv p := by rcases p with ⟨b, v⟩; ext <;> simp [Fin.cons]
  right_inv u := by ext i; cases i using Fin.cases <;> rfl

private lemma pbu_finOnes_cons {n : ℕ} (b : Bool) (v : Fin n → Bool) :
    finOnesPrefix (n + 1) (Fin.cons b v : Fin (n + 1) → Bool) =
      (if b then 1 else 0) + finOnesPrefix n v := by
  rw [finOnesPrefix_self, finOnesPrefix_self]
  have hs : Finset.univ.filter (fun i : Fin (n + 1) => (Fin.cons b v : Fin (n + 1) → Bool) i = true) =
      (if b then {0} else ∅) ∪ (Finset.univ.filter (fun i : Fin n => v i = true)).image Fin.succ := by
    ext i; cases i using Fin.cases with | zero => cases b <;> simp | succ j => cases b <;> simp
  have hd : Disjoint (if b then ({0} : Finset (Fin (n + 1))) else ∅)
      ((Finset.univ.filter (fun i : Fin n => v i = true)).image Fin.succ) := by cases b <;> simp
  rw [hs, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (Fin.succ_injective n)]
  cases b <;> simp

private lemma pbu_weight_cons {n : ℕ} (b : Bool) (v : Fin n → Bool) :
    cramerWordWeight (Fin.cons b v : Fin (n + 1) → Bool) =
      (if b then cramerP0 else cramerQ0) * cramerWordWeight v := by
  rw [cramerWordWeight_eq_pow_finOnes, cramerWordWeight_eq_pow_finOnes, pbu_finOnes_cons]
  have hle : finOnesPrefix n v ≤ n := finOnesPrefix_le v
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add,
      show n + 1 - finOnesPrefix n v = (n - finOnesPrefix n v) + 1 by omega, pow_succ]; ring
  · simp only [↓reduceIte, add_comm 1 (finOnesPrefix n v), pow_succ]
    rw [show n + 1 - (finOnesPrefix n v + 1) = n - finOnesPrefix n v by omega]; ring

/-- Public Cramér binomial centered moments (`E[X] = 0`, `E[X^2] = r p q`, `E[X^4] ≤ 3 (r p q)^2 + r p q`). -/
theorem cramer_word_centered_moments (r : ℕ) :
    (∑ w : Fin r → Bool, cramerWordWeight w * ((finOnesPrefix r w : ℝ) - cramerP0 * (r : ℝ))) = 0 ∧
    (∑ w : Fin r → Bool, cramerWordWeight w * ((finOnesPrefix r w : ℝ) - cramerP0 * (r : ℝ)) ^ 2) =
      (r : ℝ) * (cramerP0 * cramerQ0) ∧
    (∑ w : Fin r → Bool, cramerWordWeight w * ((finOnesPrefix r w : ℝ) - cramerP0 * (r : ℝ)) ^ 4) ≤
      3 * ((r : ℝ) * (cramerP0 * cramerQ0)) ^ 2 + (r : ℝ) * (cramerP0 * cramerQ0) := by
  let p := cramerP0; let q := cramerQ0
  have hpq : p + q = 1 := cramerP0_add_cramerQ0
  have hy1 : p * (1 - p) + q * (0 - p) = 0 := by rw [show 1 - p = q by linarith]; ring
  have hy2 : p * (1 - p) ^ 2 + q * (0 - p) ^ 2 = p * q := by rw [show 1 - p = q by linarith]; nlinarith [hpq]
  have hy4 : p * (1 - p) ^ 4 + q * (0 - p) ^ 4 ≤ p * q := by
    have hfact : p * q ^ 4 + q * (0 - p) ^ 4 = p * q * ((q + p) * ((q + p) ^ 2 - 3 * q * p)) := by ring
    rw [show 1 - p = q by linarith, hfact, show q + p = 1 by linarith]
    nlinarith [mul_pos cramerP0_pos cramerQ0_pos]
  induction r with
  | zero => simp [finOnesPrefix_self, cramerWordWeight]
  | succ r ih =>
      let X : (Fin r → Bool) → ℝ := fun v => (finOnesPrefix r v : ℝ) - p * (r : ℝ)
      let Y : Bool → ℝ := fun b => (if b then (1 : ℝ) else 0) - p
      let wB : Bool → ℝ := fun b => if b = true then p else q
      have hX_split : ∀ (b : Bool) (v : Fin r → Bool),
          (finOnesPrefix (r + 1) (Fin.cons b v) : ℝ) - p * ((r + 1 : ℕ) : ℝ) = Y b + X v := by
        intro b v; rw [pbu_finOnes_cons]; push_cast; dsimp [X, Y]; cases b <;> simp <;> ring
      have hY1 : ∑ b : Bool, wB b * Y b = 0 := by simp only [Fintype.sum_bool, wB, Y, ↓reduceIte, Bool.false_eq_true]; nlinarith [hpq]
      have hY2 : ∑ b : Bool, wB b * (Y b) ^ 2 = p * q := by simp only [Fintype.sum_bool, wB, Y, ↓reduceIte, Bool.false_eq_true]; nlinarith [hy2]
      have hY4 : ∑ b : Bool, wB b * (Y b) ^ 4 ≤ p * q := by simp only [Fintype.sum_bool, wB, Y, ↓reduceIte, Bool.false_eq_true]; nlinarith [hy4]
      have hsum_b : ∑ b : Bool, wB b = 1 := by simp only [Fintype.sum_bool, wB, ↓reduceIte, Bool.false_eq_true]; exact hpq
      have hsum_w := cramerWordWeight_sum_eq_one r
      refine ⟨?_, ?_, ?_⟩
      · rw [← Equiv.sum_comp (pbu_consEquiv r), Fintype.sum_prod_type]
        calc ∑ b : Bool, ∑ v : Fin r → Bool,
                cramerWordWeight (Fin.cons b v) * ((finOnesPrefix (r + 1) (Fin.cons b v) : ℝ) - p * ((r + 1 : ℕ) : ℝ))
            = ∑ b : Bool, ∑ v : Fin r → Bool, ((wB b * Y b) * cramerWordWeight v + wB b * (cramerWordWeight v * X v)) := by
                refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => ?_
                rw [pbu_weight_cons, hX_split]; dsimp [wB]; ring
          _ = (∑ b : Bool, wB b * Y b) * (∑ v : Fin r → Bool, cramerWordWeight v) +
              (∑ b : Bool, wB b) * (∑ v : Fin r → Bool, cramerWordWeight v * X v) := by
                simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          _ = 0 := by dsimp [X, p, q] at *; rw [ih.1, hsum_b, hsum_w, hY1]; ring
      · rw [← Equiv.sum_comp (pbu_consEquiv r), Fintype.sum_prod_type]
        calc ∑ b : Bool, ∑ v : Fin r → Bool,
                cramerWordWeight (Fin.cons b v) * ((finOnesPrefix (r + 1) (Fin.cons b v) : ℝ) - p * ((r + 1 : ℕ) : ℝ)) ^ 2
            = ∑ b : Bool, ∑ v : Fin r → Bool,
                ((wB b * Y b ^ 2) * cramerWordWeight v + 2 * ((wB b * Y b) * (cramerWordWeight v * X v)) +
                  wB b * (cramerWordWeight v * X v ^ 2)) := by
                refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => ?_
                rw [pbu_weight_cons, hX_split]; dsimp [wB]; ring
          _ = (∑ b : Bool, wB b * Y b ^ 2) * (∑ v : Fin r → Bool, cramerWordWeight v) +
              2 * ((∑ b : Bool, wB b * Y b) * (∑ v : Fin r → Bool, cramerWordWeight v * X v)) +
              (∑ b : Bool, wB b) * (∑ v : Fin r → Bool, cramerWordWeight v * X v ^ 2) := by
                simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          _ = ((r + 1 : ℕ) : ℝ) * (p * q) := by
                dsimp [X, p, q] at *; rw [ih.2.1, ih.1, hsum_b, hsum_w, hY1, hY2]; push_cast; ring
      · rw [← Equiv.sum_comp (pbu_consEquiv r), Fintype.sum_prod_type]
        have h4 : ∑ b : Bool, ∑ v : Fin r → Bool,
              cramerWordWeight (Fin.cons b v) * ((finOnesPrefix (r + 1) (Fin.cons b v) : ℝ) - p * ((r + 1 : ℕ) : ℝ)) ^ 4 =
            (∑ b : Bool, wB b * Y b ^ 4) * (∑ v : Fin r → Bool, cramerWordWeight v) +
            4 * ((∑ b : Bool, wB b * Y b ^ 3) * (∑ v : Fin r → Bool, cramerWordWeight v * X v)) +
            6 * ((∑ b : Bool, wB b * Y b ^ 2) * (∑ v : Fin r → Bool, cramerWordWeight v * X v ^ 2)) +
            4 * ((∑ b : Bool, wB b * Y b) * (∑ v : Fin r → Bool, cramerWordWeight v * X v ^ 3)) +
            (∑ b : Bool, wB b) * (∑ v : Fin r → Bool, cramerWordWeight v * X v ^ 4) := by
          calc ∑ b : Bool, ∑ v : Fin r → Bool,
                  cramerWordWeight (Fin.cons b v) * ((finOnesPrefix (r + 1) (Fin.cons b v) : ℝ) - p * ((r + 1 : ℕ) : ℝ)) ^ 4
              = ∑ b : Bool, ∑ v : Fin r → Bool,
                  ((wB b * Y b ^ 4) * cramerWordWeight v +
                    4 * ((wB b * Y b ^ 3) * (cramerWordWeight v * X v)) +
                    6 * ((wB b * Y b ^ 2) * (cramerWordWeight v * X v ^ 2)) +
                    4 * ((wB b * Y b) * (cramerWordWeight v * X v ^ 3)) +
                    wB b * (cramerWordWeight v * X v ^ 4)) := by
                  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => ?_
                  rw [pbu_weight_cons, hX_split]; dsimp [wB]; ring
            _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        change ∑ b : Bool, ∑ v : Fin r → Bool,
            cramerWordWeight (Fin.cons b v) * ((finOnesPrefix (r + 1) (Fin.cons b v) : ℝ) - p * ((r + 1 : ℕ) : ℝ)) ^ 4 ≤ _
        rw [h4]
        rw [show (∑ v : Fin r → Bool, cramerWordWeight v * X v) = 0 from ih.1,
          show (∑ v : Fin r → Bool, cramerWordWeight v * X v ^ 2) = (r : ℝ) * (p * q) from ih.2.1,
          hsum_w, hY1, hY2, hsum_b]
        simp only [mul_one, mul_zero, zero_mul, one_mul, add_zero]
        have h_pq : 0 ≤ (cramerP0 * cramerQ0) ^ 2 := sq_nonneg _
        have h_r : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        have h_bound : 3 * ((r : ℝ) * (cramerP0 * cramerQ0)) ^ 2 + 6 * (r : ℝ) * (cramerP0 * cramerQ0) ^ 2 ≤
            3 * (((r + 1 : ℕ) : ℝ) * (cramerP0 * cramerQ0)) ^ 2 := by push_cast; nlinarith
        push_cast at h_bound ⊢; linarith [ih.2.2, hY4, h_bound]

/-- Lower bound `√r / 8 ≤ ∑ w, cramerWordWeight w * |X w|` and symmetric positive/negative tails. -/
theorem cramer_centered_abs_expectation_ge_inv_eight {r : ℕ} (hr : 1 ≤ r) :
    let X : (Fin r → Bool) → ℝ := fun w => (finOnesPrefix r w : ℝ) - cramerP0 * (r : ℝ)
    Real.sqrt (r : ℝ) / 8 ≤ ∑ w : Fin r → Bool, cramerWordWeight w * |X w| ∧
    Real.sqrt (r : ℝ) / 16 ≤ ∑ w : Fin r → Bool, cramerWordWeight w * max 0 (X w) ∧
    Real.sqrt (r : ℝ) / 16 ≤ ∑ w : Fin r → Bool, cramerWordWeight w * max 0 (-X w) := by
  intro X
  have hm := cramer_word_centered_moments r
  let M₂ : ℝ := (r : ℝ) * (cramerP0 * cramerQ0)
  let M₄ : ℝ := 3 * M₂ ^ 2 + M₂
  have hpq_lb : (1 / 6 : ℝ) ≤ cramerP0 * cramerQ0 := by
    rw [show cramerQ0 = 1 - cramerP0 by linarith [cramerP0_add_cramerQ0]]; nlinarith [cramerP0_bounds.1, cramerP0_bounds.2]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hM₂_pos : 0 < M₂ := by dsimp [M₂]; nlinarith
  have hM₂_ge : (1 / 6 : ℝ) ≤ M₂ := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    calc (1 / 6 : ℝ) = 1 * (1 / 6) := (one_mul _).symm
      _ ≤ M₂ := mul_le_mul hr1 hpq_lb (by norm_num) hr_pos.le
  have hM₄_le : M₄ ≤ 9 * M₂ ^ 2 := by dsimp [M₄]; nlinarith
  have hcs1 : M₂ ^ 2 ≤ (∑ w, cramerWordWeight w * |X w|) * (∑ w, cramerWordWeight w * |X w| ^ 3) := by
    have h_eq : M₂ = ∑ w : Fin r → Bool, Real.sqrt (cramerWordWeight w * |X w|) *
        Real.sqrt (cramerWordWeight w * |X w| ^ 3) := by
      dsimp [X, M₂]; rw [← hm.2.1]; refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Real.sqrt_mul (mul_nonneg (cramerWordWeight_nonneg w) (abs_nonneg _)),
        show cramerWordWeight w * |X w| * (cramerWordWeight w * |X w| ^ 3) =
          (cramerWordWeight w * |X w| ^ 2) ^ 2 by ring,
        sq_abs, Real.sqrt_sq (mul_nonneg (cramerWordWeight_nonneg w) (sq_nonneg _))]
    rw [h_eq]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans_eq (congrArg₂ (· * ·)
      (Finset.sum_congr rfl fun w _ => Real.sq_sqrt (mul_nonneg (cramerWordWeight_nonneg w) (abs_nonneg _)))
      (Finset.sum_congr rfl fun w _ => Real.sq_sqrt (mul_nonneg (cramerWordWeight_nonneg w) (by positivity))))
  have hcs2 : (∑ w : Fin r → Bool, cramerWordWeight w * |X w| ^ 3) ^ 2 ≤ M₂ * M₄ := by
    have h_eq : ∑ w : Fin r → Bool, cramerWordWeight w * |X w| ^ 3 =
        ∑ w : Fin r → Bool, (Real.sqrt (cramerWordWeight w) * |X w|) * (Real.sqrt (cramerWordWeight w) * X w ^ 2) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      have hsq := Real.sq_sqrt (cramerWordWeight_nonneg w)
      have habs : |X w| ^ 3 = |X w| * X w ^ 2 := by rw [pow_succ, sq_abs]; ring
      calc cramerWordWeight w * |X w| ^ 3 = (Real.sqrt (cramerWordWeight w) ^ 2) * (|X w| * X w ^ 2) := by rw [hsq, habs]
        _ = _ := by ring
    rw [h_eq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r → Bool))
      (fun w => Real.sqrt (cramerWordWeight w) * |X w|) (fun w => Real.sqrt (cramerWordWeight w) * X w ^ 2)
    have h2 : ∑ w : Fin r → Bool, (Real.sqrt (cramerWordWeight w) * |X w|) ^ 2 = M₂ := by
      dsimp [X, M₂]; rw [← hm.2.1]; refine Finset.sum_congr rfl fun w _ => by
        rw [mul_pow, Real.sq_sqrt (cramerWordWeight_nonneg w), sq_abs]
    have h4 : ∑ w : Fin r → Bool, (Real.sqrt (cramerWordWeight w) * X w ^ 2) ^ 2 ≤ M₄ :=
      (Finset.sum_congr rfl fun w _ => by rw [mul_pow, Real.sq_sqrt (cramerWordWeight_nonneg w)]; ring :
        _ = ∑ w, cramerWordWeight w * X w ^ 4).trans_le hm.2.2
    rw [h2] at hcs; exact hcs.trans (mul_le_mul_of_nonneg_left h4 hM₂_pos.le)
  let E1 := ∑ w : Fin r → Bool, cramerWordWeight w * |X w|
  have hE1_nn : 0 ≤ E1 := Finset.sum_nonneg fun w _ => mul_nonneg (cramerWordWeight_nonneg w) (abs_nonneg _)
  have hpow : M₂ ^ 4 ≤ E1 ^ 2 * (M₂ * M₄) := calc
    M₂ ^ 4 = (M₂ ^ 2) ^ 2 := by ring
    _ ≤ (E1 * ∑ w, cramerWordWeight w * |X w| ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hcs1 2
    _ = E1 ^ 2 * (∑ w, cramerWordWeight w * |X w| ^ 3) ^ 2 := mul_pow _ _ 2
    _ ≤ E1 ^ 2 * (M₂ * M₄) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg E1)
  have hdiv : M₂ ^ 3 ≤ E1 ^ 2 * M₄ := by nlinarith [hM₂_pos]
  have hE1_sq : M₂ / 9 ≤ E1 ^ 2 := by
    have : M₂ ^ 3 ≤ E1 ^ 2 * (9 * M₂ ^ 2) := hdiv.trans (mul_le_mul_of_nonneg_left hM₄_le (sq_nonneg _))
    nlinarith [sq_pos_of_pos hM₂_pos]
  have h64 : (r : ℝ) / 64 ≤ E1 ^ 2 := by dsimp [M₂] at hE1_sq ⊢; nlinarith [hpq_lb, hr_pos]
  have hE_abs : Real.sqrt (r : ℝ) / 8 ≤ E1 := by
    have hsq := Real.sqrt_le_sqrt h64
    rw [Real.sqrt_sq hE1_nn, show (r : ℝ) / 64 = (Real.sqrt (r : ℝ) / 8) ^ 2 by
      rw [div_pow, Real.sq_sqrt hr_pos.le]; ring, Real.sqrt_sq (by positivity)] at hsq
    exact hsq
  have hpos_part : Real.sqrt (r : ℝ) / 16 ≤ ∑ w, cramerWordWeight w * max 0 (X w) := by
    have h_sum_2 : 2 * ∑ w, cramerWordWeight w * max 0 (X w) = (∑ w, cramerWordWeight w * X w) + E1 := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
      have : 2 * max 0 (X w) = X w + |X w| := by
        rcases le_total (X w) 0 with hle | hle <;> simp [hle, abs_of_nonneg, abs_of_nonpos]; linarith
      rw [mul_left_comm, this, mul_add]
    rw [hm.1, zero_add] at h_sum_2; linarith
  have hneg_part : Real.sqrt (r : ℝ) / 16 ≤ ∑ w, cramerWordWeight w * max 0 (-X w) := by
    have h_sum_2 : 2 * ∑ w, cramerWordWeight w * max 0 (-X w) = E1 - (∑ w, cramerWordWeight w * X w) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
      have : 2 * max 0 (-X w) = |X w| - X w := by
        rcases le_total (X w) 0 with hle | hle <;> simp [hle, abs_of_nonneg, abs_of_nonpos]; linarith
      rw [mul_left_comm, this, mul_sub]
    rw [hm.1, sub_zero] at h_sum_2; linarith
  exact ⟨hE_abs, hpos_part, hneg_part⟩

/-- Public cyclic index shift equivalence on `Fin r`. -/
def raneyShiftFin {r : ℕ} (hr : 0 < r) (s : Fin r) : Fin r ≃ Fin r where
  toFun i := ⟨(s.1 + i.1) % r, Nat.mod_lt _ hr⟩
  invFun j := ⟨(r - s.1 % r + j.1) % r, Nat.mod_lt _ hr⟩
  left_inv i := Fin.ext (by
    dsimp only; have := Nat.mod_lt s.1 hr; have := Nat.div_add_mod s.1 r
    have hmul : (s.1 / r + 1) * r = r * (s.1 / r) + r := by ring
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show r - s.1 % r + (s.1 + i.1) = i.1 + (s.1 / r + 1) * r by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2])
  right_inv j := Fin.ext (by
    dsimp only; have := Nat.mod_lt s.1 hr; have := Nat.div_add_mod s.1 r
    have hmul : (s.1 / r + 1) * r = r * (s.1 / r) + r := by ring
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show s.1 + (r - s.1 % r + j.1) = j.1 + (s.1 / r + 1) * r by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2])

lemma finOnesPrefix_raneyShift_sub {r : ℕ} (hr : 0 < r) (w : Fin r → Bool) (s : Fin r)
    {t : ℕ} (ht : t ≤ r) :
    finOnesPrefix t (w ∘ raneyShiftFin hr s) = prefOnes hr w (s.1 + t) - prefOnes hr w s.1 := by
  induction t with
  | zero => simp [finOnesPrefix]
  | succ t ih =>
      have htr : t < r := ht
      have h_step : finOnesPrefix (t + 1) (w ∘ raneyShiftFin hr s) =
          finOnesPrefix t (w ∘ raneyShiftFin hr s) +
            if w (raneyShiftFin hr s ⟨t, htr⟩) = true then 1 else 0 := by
        simp only [finOnesPrefix]
        have h_f : Finset.univ.filter (fun i : Fin r => i.val < t + 1 ∧ (w ∘ raneyShiftFin hr s) i = true) =
            (if w (raneyShiftFin hr s ⟨t, htr⟩) = true then {⟨t, htr⟩} else ∅) ∪
              Finset.univ.filter (fun i : Fin r => i.val < t ∧ (w ∘ raneyShiftFin hr s) i = true) := by
          ext i; cases hb : w (raneyShiftFin hr s ⟨t, htr⟩)
          · simp only [Bool.false_eq_true, ↓reduceIte, Finset.empty_union, Finset.mem_filter,
              Finset.mem_univ, true_and, Function.comp_apply]
            exact ⟨fun ⟨hlt, hw⟩ => by rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | rfl <;> [exact ⟨h1, hw⟩; simp [hb] at hw],
              fun ⟨h1, hw⟩ => ⟨Nat.lt_succ_of_lt h1, hw⟩⟩
          · simp only [↓reduceIte, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
              Finset.mem_univ, true_and, Function.comp_apply]
            constructor
            · intro ⟨hlt, hw⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h_eq
              · exact Or.inr ⟨h1, hw⟩
              · exact Or.inl (Fin.ext h_eq)
            · rintro (rfl | ⟨h1, hw⟩)
              · exact ⟨Nat.lt_succ_self t, hb⟩
              · exact ⟨Nat.lt_succ_of_lt h1, hw⟩
        have hdisj : Disjoint (if w (raneyShiftFin hr s ⟨t, htr⟩) = true then ({⟨t, htr⟩} : Finset (Fin r)) else ∅)
            (Finset.univ.filter (fun i : Fin r => i.val < t ∧ (w ∘ raneyShiftFin hr s) i = true)) := by
          cases w (raneyShiftFin hr s ⟨t, htr⟩) <;> simp
        rw [h_f, Finset.card_union_of_disjoint hdisj]
        cases w (raneyShiftFin hr s ⟨t, htr⟩) <;> simp [add_comm]
      have hmono := prefOnes_mono hr w (Nat.le_add_right s.1 t)
      rw [h_step, ih (Nat.le_of_succ_le ht), show s.1 + (t + 1) = (s.1 + t) + 1 by omega, prefOnes_succ]
      dsimp [periodicBit, raneyShiftFin]; exact (Nat.sub_add_comm hmono).symm

lemma cramerWordWeight_raneyShift {r : ℕ} (hr : 0 < r) (s : Fin r) (w : Fin r → Bool) :
    cramerWordWeight (w ∘ raneyShiftFin hr s) = cramerWordWeight w := by
  have hcard : (Finset.univ.filter (fun i : Fin r => (w ∘ raneyShiftFin hr s) i = true)).card =
      (Finset.univ.filter (fun i : Fin r => w i = true)).card :=
    Finset.card_bij (fun i _ => raneyShiftFin hr s i)
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h => (raneyShiftFin hr s).injective h)
      (fun j hj => ⟨(raneyShiftFin hr s).symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp hj).2⟩, (raneyShiftFin hr s).apply_symm_apply j⟩)
  unfold cramerWordWeight; simp only [Function.comp_apply] at hcard ⊢; rw [hcard]

/-- Symmetric lower bound: `1 / (16 * √r) ≤ negBallotMass r` for all `r ≥ 1`. -/
theorem negBallotMass_ge_inv_sqrt {r : ℕ} (hr : 1 ≤ r) :
    1 / (16 * Real.sqrt (r : ℝ)) ≤ negBallotMass r := by
  let X : (Fin r → Bool) → ℝ := fun w => (finOnesPrefix r w : ℝ) - cramerP0 * (r : ℝ)
  have hneg := (cramer_centered_abs_expectation_ge_inv_eight hr).2.2
  change Real.sqrt (r : ℝ) / 16 ≤ ∑ w : Fin r → Bool, cramerWordWeight w * max 0 (-X w) at hneg
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hgood_neg : ∀ w : Fin r → Bool,
      max 0 (-X w) ≤ ((Finset.univ.filter (IsGoodNegRaneyShift hr w)).card : ℝ) := fun w => by
    by_cases hpos : 0 < -X w
    · let k := Nat.floor (-X w)
      have hk_le : (k : ℝ) ≤ -X w := Nat.floor_le hpos.le
      have hk_lt : -X w < (k : ℝ) + 1 := Nat.lt_floor_add_one (-X w)
      have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hpow_neg : 3 ^ finOnesPrefix r w * 2 ^ k < 2 ^ r := by
        have h_ak_lt : (finOnesPrefix r w : ℝ) + (k : ℝ) * cramerP0 < cramerP0 * (r : ℝ) := by
          dsimp [X] at hpos hk_le
          by_cases hk0 : k = 0
          · have hk0' : (k : ℝ) = 0 := by exact_mod_cast hk0
            rw [hk0']; simp; linarith
          · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
            have : (k : ℝ) * cramerP0 < (k : ℝ) := by nlinarith [cramerP0_bounds.2]
            linarith
        have hmul3 := mul_lt_mul_of_pos_right h_ak_lt hlog3
        have hc_eq : cramerP0 * Real.log 3 = Real.log 2 := by unfold cramerP0; field_simp [hlog3.ne']
        have hlog : Real.log ((3 : ℝ) ^ finOnesPrefix r w * (2 : ℝ) ^ k) < Real.log ((2 : ℝ) ^ r) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
          calc (finOnesPrefix r w : ℝ) * Real.log 3 + (k : ℝ) * Real.log 2
              = ((finOnesPrefix r w : ℝ) + (k : ℝ) * cramerP0) * Real.log 3 := by rw [← hc_eq]; ring
            _ < (cramerP0 * (r : ℝ)) * Real.log 3 := hmul3
            _ = (r : ℝ) * Real.log 2 := by rw [← hc_eq]; ring
        exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog
      rw [finOnesPrefix_self] at hpow_neg
      have hran : (k : ℝ) + 1 ≤ ((Finset.univ.filter (IsGoodNegRaneyShift hr w)).card : ℝ) := by
        exact_mod_cast irrational_neg_raney_shift_card_lower_bound hr w k hpow_neg
      rw [max_eq_right hpos.le]; linarith
    · rw [max_eq_left (not_lt.mp hpos)]; exact Nat.cast_nonneg _
  let shiftE : Fin r → ((Fin r → Bool) ≃ (Fin r → Bool)) := fun s =>
    { toFun := fun w => w ∘ raneyShiftFin hr s
      invFun := fun v => v ∘ (raneyShiftFin hr s).symm
      left_inv := fun w => by ext i; simp
      right_inv := fun v => by ext i; simp }
  have h_double : ∑ w : Fin r → Bool, cramerWordWeight w * max 0 (-X w) ≤ (r : ℝ) * negBallotMass r := by
    calc ∑ w : Fin r → Bool, cramerWordWeight w * max 0 (-X w)
        ≤ ∑ w : Fin r → Bool, cramerWordWeight w * ((Finset.univ.filter (IsGoodNegRaneyShift hr w)).card : ℝ) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hgood_neg w) (cramerWordWeight_nonneg w)
      _ = ∑ w : Fin r → Bool, ∑ s : Fin r, if IsGoodNegRaneyShift hr w s then cramerWordWeight w else 0 := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
          exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
      _ = ∑ s : Fin r, ∑ w : Fin r → Bool, if IsGoodNegRaneyShift hr w s then cramerWordWeight w else 0 := Finset.sum_comm
      _ ≤ ∑ _s : Fin r, negBallotMass r := by
          refine Finset.sum_le_sum fun s _ => ?_
          unfold negBallotMass
          rw [← Finset.sum_filter (p := fun w => IsGoodNegRaneyShift hr w s)]
          calc ∑ w ∈ Finset.univ.filter (fun w => IsGoodNegRaneyShift hr w s), cramerWordWeight w
              = ∑ w ∈ Finset.univ.filter (fun w => IsGoodNegRaneyShift hr w s), cramerWordWeight (shiftE s w) :=
                Finset.sum_congr rfl fun w _ => (cramerWordWeight_raneyShift hr s w).symm
            _ = ∑ v ∈ (Finset.univ.filter (fun w => IsGoodNegRaneyShift hr w s)).image (shiftE s), cramerWordWeight v :=
                (Finset.sum_image (fun _ _ _ _ h => (shiftE s).injective h)).symm
            _ ≤ ∑ v ∈ ballotNegWords r, cramerWordWeight v :=
                Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => by
                  rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
                  rw [ballotNegWords, Finset.mem_filter]
                  exact ⟨Finset.mem_univ _, fun t ht1 htr => by
                    change 3 ^ finOnesPrefix t (w ∘ raneyShiftFin hr s) < 2 ^ t
                    rw [finOnesPrefix_raneyShift_sub hr w s htr]; exact (Finset.mem_filter.mp hw).2 t ht1 htr⟩)
                  (fun _ _ _ => cramerWordWeight_nonneg _)
      _ = (r : ℝ) * negBallotMass r := by simp [Fintype.card_fin]
  have h1 : Real.sqrt (r : ℝ) / 16 ≤ (r : ℝ) * negBallotMass r := hneg.trans h_double
  have hsqrt_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
  have hdiv : 1 / (16 * Real.sqrt (r : ℝ)) = (Real.sqrt (r : ℝ) / 16) / (r : ℝ) := by
    have : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
    field_simp [hsqrt_pos.ne', hr_pos.ne']; linarith
  rw [hdiv]; exact div_le_of_le_mul₀ hr_pos.le (negBallotMass_nonneg r) (by linarith)

lemma pbu_finOnes_castSucc_snoc {K t : ℕ} (ht : t ≤ K) (v : Fin K → Bool) (b : Bool) :
    finOnesPrefix t (Fin.snoc v b) = finOnesPrefix t v := by
  simp only [finOnesPrefix]
  refine Finset.card_bij
    (fun (i : Fin (K + 1)) hi => (⟨i.1, by rw [Finset.mem_filter] at hi; exact Nat.lt_of_lt_of_le hi.2.1 ht⟩ : Fin K))
    ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hcast : i = (⟨i.1, lt_of_lt_of_le hi.1 ht⟩ : Fin K).castSucc := Fin.ext rfl
    rw [hcast, Fin.snoc_castSucc] at hi; exact hi
  · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1, by rw [Fin.snoc_castSucc]; exact hj.2⟩, Fin.ext rfl⟩

/-- Public `snoc` equivalence `(Fin K → Bool) × Bool ≃ (Fin (K + 1) → Bool)`. -/
def snocWordEquiv (K : ℕ) : (Fin K → Bool) × Bool ≃ (Fin (K + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun w := (fun i => w i.castSucc, w (Fin.last K))
  left_inv p := by rcases p with ⟨v, b⟩; exact Prod.ext (funext fun _ => by simp) (by simp)
  right_inv w := by ext i; cases i using Fin.lastCases with | last => exact Fin.snoc_last _ _ | cast j => exact Fin.snoc_castSucc _ _ j

lemma finOnesPrefix_snoc {K : ℕ} (v : Fin K → Bool) (b : Bool) :
    finOnesPrefix (K + 1) (Fin.snoc v b) = finOnesPrefix K v + (if b then 1 else 0) := by
  rw [finOnesPrefix_self, finOnesPrefix_self]
  have hs : Finset.univ.filter (fun i : Fin (K + 1) => (Fin.snoc v b : Fin (K + 1) → Bool) i = true) =
      (if b then {Fin.last K} else ∅) ∪ (Finset.univ.filter (fun i : Fin K => v i = true)).image Fin.castSucc := by
    ext i; cases i using Fin.lastCases with
    | last => cases b <;> simp [Fin.castSucc_ne_last]
    | cast j => cases b <;> simp [Fin.snoc_castSucc, Fin.castSucc_ne_last]
  have hd : Disjoint (if b then ({Fin.last K} : Finset (Fin (K + 1))) else ∅)
      ((Finset.univ.filter (fun i : Fin K => v i = true)).image Fin.castSucc) := by
    cases b <;> simp [Fin.castSucc_ne_last]
  rw [hs, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (Fin.castSucc_injective K)]
  cases b <;> simp [add_comm]

lemma cramerWordWeight_snocWord {K : ℕ} (v : Fin K → Bool) (b : Bool) :
    cramerWordWeight (Fin.snoc v b) = (if b then cramerP0 else cramerQ0) * cramerWordWeight v := by
  rw [cramerWordWeight_eq_pow_finOnes, cramerWordWeight_eq_pow_finOnes, finOnesPrefix_snoc]
  have hle : finOnesPrefix K v ≤ K := finOnesPrefix_le v
  rw [finOnesPrefix_self]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [show K + 1 - (Finset.univ.filter (fun i : Fin K => v i = true)).card =
      (K - (Finset.univ.filter (fun i : Fin K => v i = true)).card) + 1 by
      rw [← finOnesPrefix_self]; omega, pow_succ]; ring
  · simp only [↓reduceIte]
    rw [show K + 1 - ((Finset.univ.filter (fun i : Fin K => v i = true)).card + 1) =
      K - (Finset.univ.filter (fun i : Fin K => v i = true)).card by
      rw [← finOnesPrefix_self]; omega, show (Finset.univ.filter (fun i : Fin K => v i = true)).card + 1 =
      (Finset.univ.filter (fun i : Fin K => v i = true)).card + 1 from rfl, pow_succ]; ring

lemma posBallotMass_antitone_succ (K : ℕ) : posBallotMass (K + 1) ≤ posBallotMass K := by
  have hsub : ∀ v b, Fin.snoc v b ∈ ballotPosWords (K + 1) → v ∈ ballotPosWords K := by
    intro v b hw; rw [ballotPosWords, Finset.mem_filter] at hw ⊢
    refine ⟨Finset.mem_univ _, fun t ht1 htK => ?_⟩
    rw [← pbu_finOnes_castSucc_snoc htK v b]; exact hw.2 t ht1 (Nat.le_succ_of_le htK)
  have hL : posBallotMass (K + 1) = ∑ v : Fin K → Bool, ∑ b : Bool,
      if Fin.snoc v b ∈ ballotPosWords (K + 1) then cramerWordWeight (Fin.snoc v b) else 0 := by
    let g : (Fin (K + 1) → Bool) → ℝ := fun w => if w ∈ ballotPosWords (K + 1) then cramerWordWeight w else 0
    have hsum1 : posBallotMass (K + 1) = ∑ w : Fin (K + 1) → Bool, g w := by
      unfold posBallotMass; rw [← Finset.sum_filter (p := fun w => w ∈ ballotPosWords (K + 1)) (s := Finset.univ)]
      congr 1; ext w; simp
    rw [hsum1, ← Equiv.sum_comp (snocWordEquiv K) g, Fintype.sum_prod_type]; rfl
  have hR : posBallotMass K = ∑ v : Fin K → Bool, if v ∈ ballotPosWords K then cramerWordWeight v else 0 := by
    unfold posBallotMass
    rw [← Finset.sum_filter (p := fun v => v ∈ ballotPosWords K) (s := Finset.univ)]
    congr 1; ext v; simp
  rw [hL, hR]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases hv : v ∈ ballotPosWords K
  · simp only [hv, ↓reduceIte]
    have hle : ∑ b : Bool, (if Fin.snoc v b ∈ ballotPosWords (K + 1) then cramerWordWeight (Fin.snoc v b) else 0) ≤
        ∑ b : Bool, cramerWordWeight (Fin.snoc v b) :=
      Finset.sum_le_sum fun b _ => by split_ifs <;> [exact le_rfl; exact cramerWordWeight_nonneg _]
    refine hle.trans_eq ?_
    simp only [Fintype.sum_bool, cramerWordWeight_snocWord, ↓reduceIte, Bool.false_eq_true]
    rw [← add_mul, cramerP0_add_cramerQ0, one_mul]
  · simp only [hv, ↓reduceIte]
    exact le_of_eq (Finset.sum_eq_zero fun b _ => by
      have hnot : Fin.snoc v b ∉ ballotPosWords (K + 1) := fun h => hv (hsub v b h)
      simp [hnot])

lemma posBallotMass_antitone {m n : ℕ} (h : m ≤ n) : posBallotMass n ≤ posBallotMass m := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih => exact (posBallotMass_antitone_succ k).trans ih

/-- Symmetric `O(1 / √K)` upper bound on positive Cramér ballot mass (`Track 48A`). -/
theorem posBallotMass_le_inv_sqrt {K : ℕ} (hK : 1 ≤ K) :
    posBallotMass K ≤ 16 / Real.sqrt (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
  have hsum_neg : Real.sqrt (K : ℝ) / 16 ≤ ∑ r ∈ Finset.Icc 1 K, negBallotMass r := calc
    Real.sqrt (K : ℝ) / 16
        = ∑ _r ∈ Finset.Icc 1 K, 1 / (16 * Real.sqrt (K : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega, nsmul_eq_mul]
          have : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt hK_pos.le
          field_simp [hsqrtK_pos.ne']; linarith
      _ ≤ ∑ r ∈ Finset.Icc 1 K, 1 / (16 * Real.sqrt (r : ℝ)) := Finset.sum_le_sum fun r hr => by
          have hr_pos : 0 < r := (Finset.mem_Icc.mp hr).1
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast (Finset.mem_Icc.mp hr).2)) (by norm_num))
      _ ≤ ∑ r ∈ Finset.Icc 1 K, negBallotMass r :=
          Finset.sum_le_sum fun r hr => negBallotMass_ge_inv_sqrt (Finset.mem_Icc.mp hr).1
  have hconv : posBallotMass K * ∑ r ∈ Finset.Icc 1 K, negBallotMass r ≤ 1 := calc
    posBallotMass K * ∑ r ∈ Finset.Icc 1 K, negBallotMass r
        = ∑ r ∈ Finset.Icc 1 K, negBallotMass r * posBallotMass K := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ ∑ r ∈ Finset.Icc 1 K, negBallotMass r * posBallotMass (K - r) := Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left (posBallotMass_antitone (Nat.sub_le K r)) (negBallotMass_nonneg r)
      _ ≤ ∑ m ∈ Finset.range (K + 1), negBallotMass m * posBallotMass (K - m) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun r hr => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hr).2; omega))
            (fun _ _ _ => mul_nonneg (negBallotMass_nonneg _) (posBallotMass_nonneg _))
      _ = 1 := wiener_hopf_cramer_conv K
  rw [le_div_iff₀ hsqrtK_pos]; nlinarith [posBallotMass_nonneg K]

end CollatzAnalytic.NegativeRaneyAndPosBallotUpperBase

-- APAF Bioinformatics | NegativeRaneyAndPosBallotUpperBase.lean | Approved | 2026-12-13
