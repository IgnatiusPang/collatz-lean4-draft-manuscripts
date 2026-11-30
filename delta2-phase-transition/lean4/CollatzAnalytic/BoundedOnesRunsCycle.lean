import Mathlib.Tactic
import CollatzLean.CycleCarryLaw
import CollatzLean.ClusterCollisionCalculus
import CollatzLean.NegativeCycles

/-!
# Phase 67 Track 7: Collatz cycles with a bounded number of binary runs of ones

`CollatzLean.onesRuns n` (from `CollatzLean/CycleCarryLaw.lean`) counts the positions `i` with bit
`i` of `n` set and bit `i + 1` clear, i.e. the maximal blocks of consecutive `1`s.

Main results (popcount unrestricted, every period):

* `onesRuns_syracuseStep_of_onesRuns_eq_one`, `no_nontrivial_syracuse_cycle_onesRuns_le_one`
  (`K = 1`);
* `first_step_exit_or_survivorFamily`, `survivorFamily_exit`, `onesRuns_le_two_exit`,
  `no_nontrivial_syracuse_cycle_onesRuns_le_two` (`K = 2`);
* `minus_cycle_five_onesRuns_le_two` (`3n - 1` foil), `nonvacuous_above_two_pow_27`.

Lower-bound certificates for `onesRuns` are the exact concatenation laws
`onesRuns_two_pow_mul`, `onesRuns_append_ones`, `onesRuns_append_far_one`: a number written as
`x` followed by a block of ones (or by zeros and a final one) has `onesRuns x` plus one runs.
The proof is a finite carry computation with the `+1`; `K = 3` is not attempted.
-/

namespace CollatzAnalytic.BoundedOnesRunsCycle

open CollatzLean

example : onesRuns 5 = 2 := by decide
example : onesRuns 7 = 1 := by decide
example : onesRuns 26 = 2 := by decide
example : onesRuns 44 = 2 := by decide

/-! ### Concatenation laws for `onesRuns` -/

theorem onesRuns_two_mul (x : ℕ) : onesRuns (2 * x) = onesRuns x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rfl
  · rw [onesRuns_step (2 * x) (by omega)]
    have h1 : 2 * x / 2 = x := by omega
    have h2 : ¬ (2 * x % 2 = 1 ∧ 2 * x / 2 % 2 = 0) := by omega
    rw [h1]; simp

theorem onesRuns_two_mul_add_one (x : ℕ) :
    onesRuns (2 * x + 1) = onesRuns x + (if x % 2 = 0 then 1 else 0) := by
  rw [onesRuns_step (2 * x + 1) (by omega)]
  have h1 : (2 * x + 1) / 2 = x := by omega
  rw [h1]
  by_cases h : x % 2 = 0
  · have h' : (2 * x + 1) % 2 = 1 ∧ x % 2 = 0 := ⟨by omega, h⟩
    simp [h']
  · have h' : ¬((2 * x + 1) % 2 = 1 ∧ x % 2 = 0) := by omega
    simp [h]

theorem onesRuns_two_pow_mul (k x : ℕ) : onesRuns (2 ^ k * x) = onesRuns x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc, onesRuns_two_mul, ih]

theorem onesRuns_append_ones (k x : ℕ) (hk : 1 ≤ k) :
    onesRuns (2 ^ k * x + (2 ^ k - 1)) = onesRuns x + (if x % 2 = 0 then 1 else 0) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · have : 2 ^ (0 + 1) * x + (2 ^ (0 + 1) - 1) = 2 * x + 1 := by norm_num
      rw [this, onesRuns_two_mul_add_one]
    · have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hpe : 2 ^ k % 2 = 0 := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [pow_succ]; omega
      have e : 2 ^ (k + 1) * x + (2 ^ (k + 1) - 1) = 2 * (2 ^ k * x + (2 ^ k - 1)) + 1 := by
        rw [pow_succ]
        have : 2 ^ k * 2 * x = 2 * (2 ^ k * x) := by ring
        omega
      have hodd : (2 ^ k * x + (2 ^ k - 1)) % 2 = 1 := by
        have : 2 ^ k * x % 2 = 0 := by rw [Nat.mul_mod, hpe]; simp
        omega
      have hno : ¬((2 ^ k * x + (2 ^ k - 1)) % 2 = 0) := by omega
      rw [e, onesRuns_two_mul_add_one, ih (by omega)]; simp [hno]

theorem onesRuns_append_far_one (k x : ℕ) (hk : 2 ≤ k) :
    onesRuns (2 ^ k * x + 1) = onesRuns x + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e : 2 ^ (j + 1) * x + 1 = 2 * (2 ^ j * x) + 1 := by rw [pow_succ]; ring
  have hpe : 2 ^ j * x % 2 = 0 := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [pow_succ, Nat.mul_mod, Nat.mul_mod (2 ^ i) 2]; simp
  rw [e, onesRuns_two_mul_add_one, onesRuns_two_pow_mul]; simp [hpe]

theorem onesRuns_pos (x : ℕ) (hx : 0 < x) : 1 ≤ onesRuns x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [onesRuns_step x hx]
    by_cases h : x % 2 = 1 ∧ x / 2 % 2 = 0
    · simp only [h, and_self, ↓reduceIte]; omega
    · have := ih (x / 2) (by omega) (by omega)
      omega


theorem onesRuns_append_ones_even (k x : ℕ) (hk : 1 ≤ k) (hx : x % 2 = 0) :
    onesRuns (2 ^ k * x + (2 ^ k - 1)) = onesRuns x + 1 := by
  rw [onesRuns_append_ones k x hk]; simp [hx]

/-! ### Syracuse step on a trailing block of ones -/

theorem syracuseStep_eq_of_factor (n v r : ℕ) (h : 3 * n + 1 = 2 ^ v * r) (hr : r % 2 = 1) :
    syracuseStep n = r := by
  unfold syracuseStep
  rw [h]
  exact oddPart_two_pow_mul_odd_62 v r hr

theorem two_pow_succ_even (j : ℕ) : 2 ^ (j + 1) % 2 = 0 := by
  rw [pow_succ]; omega

/-- Rising step: `x·1^(j+2) ↦ (3x+2)·1^(j+1)`. -/
theorem syracuseStep_append_ones (j x : ℕ) :
    syracuseStep (2 ^ (j + 2) * x + (2 ^ (j + 2) - 1))
      = 2 ^ (j + 1) * (3 * x + 2) + (2 ^ (j + 1) - 1) := by
  have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have e2 : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
  have e1 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  have m2 : 4 * 2 ^ j * x = 4 * (2 ^ j * x) := by ring
  have m1 : 2 * 2 ^ j * (3 * x + 2) = 6 * (2 ^ j * x) + 4 * 2 ^ j := by ring
  apply syracuseStep_eq_of_factor _ 1
  · rw [e2, e1, m2, m1]; omega
  · rw [e1, m1]; omega

theorem iterSyracuse_two_append_ones (j x : ℕ) :
    iterSyracuse 2 (2 ^ (j + 3) * x + (2 ^ (j + 3) - 1))
      = 2 ^ (j + 1) * (9 * x + 8) + (2 ^ (j + 1) - 1) := by
  have h1 : syracuseStep (2 ^ (j + 3) * x + (2 ^ (j + 3) - 1))
      = 2 ^ (j + 2) * (3 * x + 2) + (2 ^ (j + 2) - 1) := syracuseStep_append_ones (j + 1) x
  have h2 := syracuseStep_append_ones j (3 * x + 2)
  have e : 3 * (3 * x + 2) + 2 = 9 * x + 8 := by ring
  rw [e] at h2
  show syracuseStep (syracuseStep _) = _
  rw [h1, h2]

theorem iterSyracuse_three_append_ones (j x : ℕ) :
    iterSyracuse 3 (2 ^ (j + 4) * x + (2 ^ (j + 4) - 1))
      = 2 ^ (j + 1) * (27 * x + 26) + (2 ^ (j + 1) - 1) := by
  have h1 : syracuseStep (2 ^ (j + 4) * x + (2 ^ (j + 4) - 1))
      = 2 ^ (j + 3) * (3 * x + 2) + (2 ^ (j + 3) - 1) := syracuseStep_append_ones (j + 2) x
  have h2 := iterSyracuse_two_append_ones j (3 * x + 2)
  have e : 9 * (3 * x + 2) + 8 = 27 * x + 26 := by ring
  rw [e] at h2
  show iterSyracuse 2 (syracuseStep _) = _
  rw [h1, h2]

/-! ### Normal forms -/

theorem exists_append_ones (n : ℕ) (hodd : n % 2 = 1) :
    ∃ c m, 1 ≤ c ∧ m % 2 = 0 ∧ n = 2 ^ c * m + (2 ^ c - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n / 2 % 2 = 0
    · exact ⟨1, n / 2, le_refl 1, h, by norm_num; omega⟩
    · obtain ⟨c, m, hc, hm, e⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨c + 1, m, by omega, hm, ?_⟩
      have hp : 1 ≤ 2 ^ c := Nat.one_le_two_pow
      have e2 : 2 ^ (c + 1) * m = 2 * (2 ^ c * m) := by ring
      have e3 : 2 ^ (c + 1) = 2 * 2 ^ c := by ring
      rw [e2, e3]; omega

theorem odd_onesRuns_eq_one (M : ℕ) (hodd : M % 2 = 1) (h : onesRuns M = 1) :
    ∃ p, 1 ≤ p ∧ M + 1 = 2 ^ p := by
  obtain ⟨c, m, hc, hm, e⟩ := exists_append_ones M hodd
  have hr := onesRuns_append_ones_even c m hc hm
  rw [← e, h] at hr
  have hm0 : m = 0 := by
    by_contra hne
    have := onesRuns_pos m (by omega)
    omega
  subst hm0
  have hp : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  exact ⟨c, hc, by omega⟩

/-- `3·2^(q+1) - 1 = 10 1^(q+1)` has two runs. -/
theorem onesRuns_three_mul_two_pow_sub_one (q Q : ℕ) (hQ : Q = 2 ^ (q + 1)) :
    onesRuns (3 * Q - 1) = 2 := by
  have hp : 1 ≤ 2 ^ (q + 1) := Nat.one_le_two_pow
  have e : 3 * Q - 1 = 2 ^ (q + 1) * 2 + (2 ^ (q + 1) - 1) := by omega
  rw [e, onesRuns_append_ones_even (q + 1) 2 (by omega) (by omega)]
  rfl

/-- `3·(2^p - 1)` has at least two runs for `p ≥ 2` and at least three for `p ≥ 3`. -/
theorem onesRuns_three_mul_mersenne (p M : ℕ) (hM : M + 1 = 2 ^ p) :
    (2 ≤ p → 2 ≤ onesRuns (3 * M)) ∧ (3 ≤ p → 3 ≤ onesRuns (3 * M)) := by
  rcases Nat.lt_or_ge p 2 with hp | hp
  · exact ⟨fun h => by omega, fun h => by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  have hq : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have e2 : 2 ^ (q + 2) = 4 * 2 ^ q := by ring
  have e : 3 * M = 2 * (2 * (3 * 2 ^ q - 1)) + 1 := by omega
  have hr : onesRuns (3 * M) = onesRuns (3 * 2 ^ q - 1) + 1 := by
    rw [e, onesRuns_two_mul_add_one, onesRuns_two_mul]; simp
  refine ⟨fun _ => ?_, fun h3 => ?_⟩
  · have := onesRuns_pos (3 * 2 ^ q - 1) (by omega)
    omega
  · obtain ⟨i, rfl⟩ : ∃ i, q = i + 1 := ⟨q - 1, by omega⟩
    rw [hr, onesRuns_three_mul_two_pow_sub_one i _ rfl]

/-! ### `K = 1` -/

/-- `K = 1`, all `n`: an odd `n > 1` with a single run of ones (a Mersenne number) is sent by
one Syracuse step to a number with exactly two runs. -/
theorem onesRuns_syracuseStep_of_onesRuns_eq_one (n : ℕ) (hodd : n % 2 = 1) (hn : 1 < n)
    (h : onesRuns n = 1) : onesRuns (syracuseStep n) = 2 := by
  obtain ⟨p, hp, e⟩ := odd_onesRuns_eq_one n hodd h
  obtain ⟨j, rfl⟩ : ∃ j, p = j + 2 := by
    refine ⟨p - 2, ?_⟩
    rcases Nat.lt_or_ge p 2 with h2 | h2
    · have : p = 1 := by omega
      subst this; norm_num at e; omega
    · omega
  have hq : 1 ≤ 2 ^ (j + 2) := Nat.one_le_two_pow
  have en : n = 2 ^ (j + 2) * 0 + (2 ^ (j + 2) - 1) := by omega
  rw [en, syracuseStep_append_ones j 0,
    onesRuns_append_ones_even (j + 1) _ (by omega) (by omega)]
  rfl

theorem syracuseStep_one : syracuseStep 1 = 1 :=
  syracuseStep_eq_of_factor 1 2 1 (by norm_num) (by norm_num)

theorem iterSyracuse_one (k : ℕ) : iterSyracuse k 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => show iterSyracuse k (syracuseStep 1) = 1; rw [syracuseStep_one, ih]

/-- `K = 1` cycle corollary (every period): a Syracuse cycle through an odd `n` all of whose
vertices have at most one run of ones is the fixed point `1`. -/
theorem no_nontrivial_syracuse_cycle_onesRuns_le_one (n : ℕ) (hodd : n % 2 = 1)
    (hruns : ∀ k, onesRuns (iterSyracuse k n) ≤ 1) : n = 1 := by
  by_contra hne
  have h0 := hruns 0
  have h1 := hruns 1
  have hpos := onesRuns_pos n (by omega)
  have h2 := onesRuns_syracuseStep_of_onesRuns_eq_one n hodd (by omega)
    (by have : iterSyracuse 0 n = n := rfl
        rw [this] at h0; omega)
  have : iterSyracuse 1 n = syracuseStep n := rfl
  rw [this] at h1; omega

/-! ### `K = 2` -/

/-- The odd numbers with at most two runs of ones that can survive one Syracuse step inside the
class: `x·1^c` with `x ∈ {0, 10₂, 100₂}`, `2^(p+2) - 3 = 1^p 0 1`, `2^(g+1) + 1` (`g ≥ 3`), `25`. -/
def SurvivorFamily (n : ℕ) : Prop :=
  (∃ c x, 1 ≤ c ∧ (x = 0 ∨ x = 2 ∨ x = 4) ∧ n = 2 ^ c * x + (2 ^ c - 1)) ∨
  (∃ p, 1 ≤ p ∧ n + 3 = 2 ^ (p + 2)) ∨
  (∃ g, 3 ≤ g ∧ n = 2 ^ (g + 1) + 1) ∨
  n = 25

/-- The twelve odd numbers with at most two runs whose Syracuse orbit falls to `1` inside the
class. -/
def smallFallers : List ℕ := [1, 3, 5, 7, 9, 11, 13, 17, 19, 25, 29, 33]

private theorem onesRuns_gap_block (g p M : ℕ) (hg : 1 ≤ g) (hp : 1 ≤ p) (hM : M + 1 = 2 ^ p)
    (hne : ¬(p = 1 ∧ g ≤ 2)) : 2 ≤ onesRuns (3 * (2 ^ g * M) + 2) := by
  obtain ⟨i, rfl⟩ : ∃ i, g = i + 1 := ⟨g - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hq : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have eq1 : 2 ^ (q + 1) = 2 * 2 ^ q := by ring
  have e : 3 * (2 ^ (i + 1) * M) + 2 = 2 * (2 ^ i * (3 * M) + 1) := by ring
  rw [e, onesRuns_two_mul]
  have hX := onesRuns_three_mul_mersenne (q + 1) M hM
  rcases i with _ | _ | i
  · have hq1 : 1 ≤ q := by omega
    have e' : 2 ^ 0 * (3 * M) + 1 = 2 * (3 * 2 ^ (q - 1 + 1) - 1) := by
      have : q - 1 + 1 = q := by omega
      rw [this]; omega
    rw [e', onesRuns_two_mul, onesRuns_three_mul_two_pow_sub_one (q - 1) _ rfl]
  · have hq1 : 1 ≤ q := by omega
    have e' : 2 ^ (0 + 1) * (3 * M) + 1 = 2 * (3 * M) + 1 := by norm_num
    rw [e', onesRuns_two_mul_add_one]
    have := hX.1 (by omega)
    omega
  · rw [onesRuns_append_far_one (i + 1 + 1) (3 * M) (by omega)]
    have := onesRuns_pos (3 * M) (by omega)
    omega

/-- `K = 2`, first step, all `(p, g, c)`: an odd `n` with at most two runs of ones either leaves
the class at the first Syracuse step or lies in `SurvivorFamily`. -/
theorem first_step_exit_or_survivorFamily (n : ℕ) (hodd : n % 2 = 1) (h : onesRuns n ≤ 2) :
    3 ≤ onesRuns (syracuseStep n) ∨ SurvivorFamily n := by
  obtain ⟨c, m, hc, hm, e⟩ := exists_append_ones n hodd
  have hr := onesRuns_append_ones_even c m hc hm
  rw [← e] at hr
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · exact Or.inr (Or.inl ⟨c, 0, hc, Or.inl rfl, e⟩)
  have hm1 : onesRuns m = 1 := by
    have := onesRuns_pos m hmpos
    omega
  obtain ⟨g, M, hModd, em⟩ := Nat.exists_eq_two_pow_mul_odd (n := m) (by omega)
  have hMo : M % 2 = 1 := Nat.odd_iff.mp hModd
  have hg : 1 ≤ g := by
    by_contra hg0
    have : g = 0 := by omega
    subst this; norm_num at em; omega
  have hM1 : onesRuns M = 1 := by rw [em, onesRuns_two_pow_mul] at hm1; exact hm1
  obtain ⟨p, hp, hM⟩ := odd_onesRuns_eq_one M hMo hM1
  have hX := onesRuns_three_mul_mersenne p M hM
  rcases Nat.lt_or_ge c 2 with hc2 | hc2
  · -- trailing run of length one: `n = 2 m + 1`
    have hc1 : c = 1 := by omega
    subst hc1
    have en : n = 2 * m + 1 := by rw [e]; norm_num
    obtain ⟨i, rfl⟩ : ∃ i, g = i + 1 := ⟨g - 1, by omega⟩
    rcases i with _ | i
    · refine Or.inr (Or.inr (Or.inl ⟨p, hp, ?_⟩))
      have : 2 ^ (p + 2) = 4 * 2 ^ p := by ring
      rw [this, en, em]; norm_num; omega
    · have hi : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      have hstep : syracuseStep n = 2 ^ (i + 1) * (3 * M) + 1 := by
        apply syracuseStep_eq_of_factor _ 2
        · rw [en, em]; ring
        · have : 2 ^ (i + 1) * (3 * M) = 2 * (2 ^ i * (3 * M)) := by ring
          rw [this]; omega
      rcases i with _ | i
      · have e' : 2 ^ (0 + 1) * (3 * M) + 1 = 2 * (3 * M) + 1 := by norm_num
        have hruns : onesRuns (syracuseStep n) = onesRuns (3 * M) := by
          rw [hstep, e', onesRuns_two_mul_add_one]
          have : ¬ (3 * M % 2 = 0) := by omega
          simp [this]
        rcases Nat.lt_or_ge p 3 with hp3 | hp3
        · have hp12 : p = 1 ∨ p = 2 := by omega
          rcases hp12 with rfl | rfl
          · have : M = 1 := by norm_num at hM; omega
            subst this
            exact Or.inr (Or.inl ⟨1, 4, le_refl 1, Or.inr (Or.inr rfl),
              by rw [en, em]; norm_num⟩)
          · have : M = 3 := by norm_num at hM; omega
            subst this
            exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [en, em]; norm_num))))
        · exact Or.inl (by rw [hruns]; exact hX.2 hp3)
      · have hruns : onesRuns (syracuseStep n) = onesRuns (3 * M) + 1 := by
          rw [hstep, onesRuns_append_far_one (i + 1 + 1) (3 * M) (by omega)]
        rcases Nat.lt_or_ge p 2 with hp2 | hp2
        · have : p = 1 := by omega
          subst this
          have : M = 1 := by norm_num at hM; omega
          subst this
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨i + 1 + 1 + 1, by omega, ?_⟩)))
          rw [en, em]; ring
        · exact Or.inl (by rw [hruns]; have := hX.1 hp2; omega)
  · -- trailing run of length at least two: rising step
    obtain ⟨j, rfl⟩ : ∃ j, c = j + 2 := ⟨c - 2, by omega⟩
    by_cases hfam : p = 1 ∧ g ≤ 2
    · obtain ⟨rfl, hg2⟩ := hfam
      have hMe : M = 1 := by norm_num at hM; omega
      subst hMe
      have hg12 : g = 1 ∨ g = 2 := by omega
      rcases hg12 with rfl | rfl
      · exact Or.inr (Or.inl ⟨j + 2, 2, by omega, Or.inr (Or.inl rfl),
          by rw [e, em]; norm_num⟩)
      · exact Or.inr (Or.inl ⟨j + 2, 4, by omega, Or.inr (Or.inr rfl),
          by rw [e, em]; norm_num⟩)
    · left
      rw [e, syracuseStep_append_ones j m,
        onesRuns_append_ones_even (j + 1) _ (by omega) (by omega)]
      have := onesRuns_gap_block g p M hg hp hM hfam
      rw [← em] at this
      omega

/-- `K = 2`, the surviving families: each member is one of the twelve small fallers or leaves the
class within three Syracuse steps. -/
theorem survivorFamily_exit (n : ℕ) (hfam : SurvivorFamily n) :
    n ∈ smallFallers ∨ ∃ k, 1 ≤ k ∧ k ≤ 3 ∧ 3 ≤ onesRuns (iterSyracuse k n) := by
  rcases hfam with ⟨c, x, hc, hx, rfl⟩ | ⟨p, hp, e⟩ | ⟨g, hg, rfl⟩ | rfl
  · rcases Nat.lt_or_ge c 3 with hc3 | hc3
    · have hc12 : c = 1 ∨ c = 2 := by omega
      left
      rcases hc12 with rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> decide
    · rcases hx with rfl | hx
      · rcases Nat.lt_or_ge c 4 with hc4 | hc4
        · have : c = 3 := by omega
          subst this; left; decide
        · obtain ⟨j, rfl⟩ : ∃ j, c = j + 4 := ⟨c - 4, by omega⟩
          refine Or.inr ⟨3, by omega, by omega, ?_⟩
          rw [iterSyracuse_three_append_ones j 0,
            onesRuns_append_ones_even (j + 1) _ (by omega) (by omega)]
          decide
      · obtain ⟨j, rfl⟩ : ∃ j, c = j + 3 := ⟨c - 3, by omega⟩
        refine Or.inr ⟨2, by omega, by omega, ?_⟩
        rw [iterSyracuse_two_append_ones j x,
          onesRuns_append_ones_even (j + 1) _ (by omega) (by omega)]
        rcases hx with rfl | rfl <;> decide
  · rcases Nat.lt_or_ge p 4 with hp4 | hp4
    · have hp123 : p = 1 ∨ p = 2 ∨ p = 3 := by omega
      left
      rcases hp123 with rfl | rfl | rfl
      · have : n = 5 := by norm_num at e; omega
        subst this; decide
      · have : n = 13 := by norm_num at e; omega
        subst this; decide
      · have : n = 29 := by norm_num at e; omega
        subst this; decide
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 4 := ⟨p - 4, by omega⟩
      have hq : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      have e6 : 2 ^ (q + 4 + 2) = 64 * 2 ^ q := by ring
      have e3 : 2 ^ (q + 3) = 8 * 2 ^ q := by ring
      have hstep : syracuseStep n = 2 ^ (q + 3) * 2 + (2 ^ (q + 3) - 1) := by
        apply syracuseStep_eq_of_factor _ 3 <;> rw [e3] <;> omega
      refine Or.inr ⟨3, by omega, by omega, ?_⟩
      show 3 ≤ onesRuns (iterSyracuse 2 (syracuseStep n))
      rw [hstep, iterSyracuse_two_append_ones q 2,
        onesRuns_append_ones_even (q + 1) _ (by omega) (by omega)]
      decide
  · rcases Nat.lt_or_ge g 5 with hg5 | hg5
    · have hg34 : g = 3 ∨ g = 4 := by omega
      left
      rcases hg34 with rfl | rfl <;> decide
    · obtain ⟨l, rfl⟩ : ∃ l, g = l + 5 := ⟨g - 5, by omega⟩
      have hl : 1 ≤ 2 ^ l := Nat.one_le_two_pow
      have e6 : 2 ^ (l + 5 + 1) = 64 * 2 ^ l := by ring
      have e4 : 2 ^ (l + 4) = 16 * 2 ^ l := by ring
      have e2 : 2 ^ (l + 2) = 4 * 2 ^ l := by ring
      have hstep : syracuseStep (2 ^ (l + 5 + 1) + 1) = 2 ^ (l + 4) * 3 + 1 := by
        apply syracuseStep_eq_of_factor _ 2 <;> rw [e4] <;> omega
      have hstep2 : syracuseStep (2 ^ (l + 4) * 3 + 1) = 2 ^ (l + 2) * 9 + 1 := by
        apply syracuseStep_eq_of_factor _ 2 <;> rw [e2] <;> omega
      refine Or.inr ⟨2, by omega, by omega, ?_⟩
      show 3 ≤ onesRuns (syracuseStep (syracuseStep _))
      rw [hstep, hstep2, onesRuns_append_far_one (l + 2) 9 (by omega)]
      decide
  · left; decide

/-- `K = 2`, all `n`: an odd `n` with at most two runs of ones is one of the twelve small fallers
or one of its first three Syracuse iterates has at least three runs. -/
theorem onesRuns_le_two_exit (n : ℕ) (hodd : n % 2 = 1) (h : onesRuns n ≤ 2) :
    n ∈ smallFallers ∨ ∃ k, 1 ≤ k ∧ k ≤ 3 ∧ 3 ≤ onesRuns (iterSyracuse k n) := by
  rcases first_step_exit_or_survivorFamily n hodd h with h1 | hfam
  · exact Or.inr ⟨1, le_refl 1, by omega, h1⟩
  · exact survivorFamily_exit n hfam

private theorem syr_small :
    syracuseStep 3 = 5 ∧ syracuseStep 5 = 1 ∧ syracuseStep 7 = 11 ∧ syracuseStep 9 = 7 ∧
    syracuseStep 11 = 17 ∧ syracuseStep 13 = 5 ∧ syracuseStep 17 = 13 ∧ syracuseStep 19 = 29 ∧
    syracuseStep 25 = 19 ∧ syracuseStep 29 = 11 ∧ syracuseStep 33 = 25 :=
  ⟨syracuseStep_eq_of_factor 3 1 5 (by norm_num) (by norm_num),
   syracuseStep_eq_of_factor 5 4 1 (by norm_num) (by norm_num),
   syracuseStep_eq_of_factor 7 1 11 (by norm_num) (by norm_num),
   syracuseStep_eq_of_factor 9 2 7 (by norm_num) (by norm_num),
   syracuseStep_eq_of_factor 11 1 17 (by norm_num) (by norm_num),
   syracuseStep_eq_of_factor 13 3 5 (by norm_num) (by norm_num),
   syracuseStep_eq_of_factor 17 2 13 (by norm_num) (by norm_num),
   syracuseStep_eq_of_factor 19 1 29 (by norm_num) (by norm_num),
   syracuseStep_eq_of_factor 25 2 19 (by norm_num) (by norm_num),
   syracuseStep_eq_of_factor 29 3 11 (by norm_num) (by norm_num),
   syracuseStep_eq_of_factor 33 2 25 (by norm_num) (by norm_num)⟩

/-- Each of the twelve small fallers reaches `1` (inside the class) within eight Syracuse steps. -/
theorem smallFallers_reach_one (n : ℕ) (hn : n ∈ smallFallers) : iterSyracuse 8 n = 1 := by
  obtain ⟨h3, h5, h7, h9, h11, h13, h17, h19, h25, h29, h33⟩ := syr_small
  simp only [smallFallers, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [iterSyracuse, syracuseStep_one, h3, h5, h7, h9, h11, h13, h17, h19, h25, h29, h33]

private theorem iterSyracuse_mul_period (p n : ℕ) (hcyc : iterSyracuse p n = n) (j : ℕ) :
    iterSyracuse (j * p) n = n := by
  induction j with
  | zero => simp [iterSyracuse]
  | succ j ih => rw [Nat.succ_mul, iterSyracuse_add, ih, hcyc]

/-- `K = 2` cycle corollary, every period `p ≥ 1` (all `m`): a Syracuse cycle through an odd `n`
all of whose vertices have at most two runs of ones is the fixed point `1`. Popcount is
unrestricted. -/
theorem no_nontrivial_syracuse_cycle_onesRuns_le_two (n p : ℕ) (hodd : n % 2 = 1) (hp : 1 ≤ p)
    (hcyc : iterSyracuse p n = n) (hruns : ∀ k, onesRuns (iterSyracuse k n) ≤ 2) : n = 1 := by
  rcases onesRuns_le_two_exit n hodd (hruns 0) with hsmall | ⟨k, _, _, hk⟩
  · have h8 := smallFallers_reach_one n hsmall
    have hper := iterSyracuse_mul_period p n hcyc 8
    have hsplit : 8 * p = 8 + (8 * p - 8) := by omega
    rw [hsplit, iterSyracuse_add, h8, iterSyracuse_one] at hper
    exact hper.symm
  · have := hruns k
    omega

/-! ### Foil record and non-vacuity -/

/-- `3n - 1` foil: every vertex of the nontrivial `3n - 1` cycle `5 → 14 → 7 → 20 → 10 → 5` has at
most two runs of ones (odd vertices `5 = 101₂`, `7 = 111₂`). So the `K = 2` exclusion above is
specific to `+1`. Lab note (`simulations/discovery/bounded_ones_runs_cycle_lab.py`): `5n + 1` also
has no nontrivial cycle inside `onesRuns ≤ 2` in the scanned range, so the `K = 2` result is a
small-class fact and not a slope-sensitive mechanism; `K = 3` is not attempted here (the `3n - 1`
cycle of `17` and the `5n + 1` cycles of `13` and `17` live inside `onesRuns ≤ 3`). -/
theorem minus_cycle_five_onesRuns_le_two :
    iterCollatzMinus 5 5 = 5 ∧ ∀ k, onesRuns (iterCollatzMinus k 5) ≤ 2 := by
  refine ⟨by decide, fun k => ?_⟩
  have hmem : iterCollatzMinus k 5 ∈ [5, 14, 7, 20, 10] := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [iterCollatzMinus_succ_right]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ih
      rcases ih with h | h | h | h | h <;> rw [h] <;> decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h <;> rw [h] <;> decide

example : onesRuns 5 = 2 ∧ onesRuns 7 = 1 := by decide

/-- Explicit exit for the family `1^p 0 1 = 2^(q+6) - 3`: the third Syracuse iterate is
`27·2^(q+1) - 1`, with three runs. -/
theorem iterSyracuse_three_two_pow_sub_three (q : ℕ) :
    iterSyracuse 3 (2 ^ (q + 6) - 3) = 2 ^ (q + 1) * 26 + (2 ^ (q + 1) - 1) ∧
    onesRuns (iterSyracuse 3 (2 ^ (q + 6) - 3)) = 3 := by
  have hq : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have e6 : 2 ^ (q + 6) = 64 * 2 ^ q := by ring
  have e3 : 2 ^ (q + 3) = 8 * 2 ^ q := by ring
  have hstep : syracuseStep (2 ^ (q + 6) - 3) = 2 ^ (q + 3) * 2 + (2 ^ (q + 3) - 1) := by
    apply syracuseStep_eq_of_factor _ 3 <;> rw [e3] <;> omega
  have h3 : iterSyracuse 3 (2 ^ (q + 6) - 3) = 2 ^ (q + 1) * 26 + (2 ^ (q + 1) - 1) := by
    show iterSyracuse 2 (syracuseStep _) = _
    rw [hstep, iterSyracuse_two_append_ones q 2]
  refine ⟨h3, ?_⟩
  rw [h3, onesRuns_append_ones_even (q + 1) _ (by omega) (by omega)]
  decide

/-- Non-vacuity above `2^27`: `n = 2^30 - 3 = 1073741821` is odd, has two runs of ones, is not a
small faller, and its third Syracuse iterate `27·2^25 - 1 = 905969663` has three runs. -/
theorem nonvacuous_above_two_pow_27 :
    ∃ n, 2 ^ 27 < n ∧ n % 2 = 1 ∧ onesRuns n ≤ 2 ∧ n ∉ smallFallers ∧
      iterSyracuse 3 n = 905969663 ∧ onesRuns (iterSyracuse 3 n) = 3 := by
  obtain ⟨h3, hr⟩ := iterSyracuse_three_two_pow_sub_three 24
  refine ⟨2 ^ 30 - 3, by norm_num, by norm_num, ?_, by decide, ?_, hr⟩
  · have e : 2 ^ 30 - 3 = 2 * (2 * (2 ^ 28 * 0 + (2 ^ 28 - 1))) + 1 := by norm_num
    rw [e, onesRuns_two_mul_add_one, onesRuns_two_mul,
      onesRuns_append_ones_even 28 0 (by omega) (by omega)]
    decide
  · rw [h3]; norm_num

example : ∃ n, 2 ^ 27 < n ∧ n % 2 = 1 ∧ onesRuns n ≤ 2 ∧
    ∃ k, 1 ≤ k ∧ k ≤ 3 ∧ 3 ≤ onesRuns (iterSyracuse k n) := by
  obtain ⟨n, hgt, hodd, hr, hns, _, _⟩ := nonvacuous_above_two_pow_27
  rcases onesRuns_le_two_exit n hodd hr with h | h
  · exact absurd h hns
  · exact ⟨n, hgt, hodd, hr, h⟩

end CollatzAnalytic.BoundedOnesRunsCycle

#print axioms CollatzAnalytic.BoundedOnesRunsCycle.onesRuns_syracuseStep_of_onesRuns_eq_one
#print axioms CollatzAnalytic.BoundedOnesRunsCycle.no_nontrivial_syracuse_cycle_onesRuns_le_one
#print axioms CollatzAnalytic.BoundedOnesRunsCycle.first_step_exit_or_survivorFamily
#print axioms CollatzAnalytic.BoundedOnesRunsCycle.survivorFamily_exit
#print axioms CollatzAnalytic.BoundedOnesRunsCycle.onesRuns_le_two_exit
#print axioms CollatzAnalytic.BoundedOnesRunsCycle.no_nontrivial_syracuse_cycle_onesRuns_le_two
#print axioms CollatzAnalytic.BoundedOnesRunsCycle.minus_cycle_five_onesRuns_le_two
#print axioms CollatzAnalytic.BoundedOnesRunsCycle.nonvacuous_above_two_pow_27
