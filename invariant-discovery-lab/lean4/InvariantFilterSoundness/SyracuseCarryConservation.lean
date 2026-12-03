/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.Nat.PadicValNat

/-!
# Wave-2 Winner `W2-B`: Exact Syracuse Hamming-Carry Conservation & Halving Budget

Formalises the top Carry/Valuation survivors from the `rust_sieve v0.2` Wave-2 statistical
leaderboard:

1. **Universal Conservation Law (`syracuse_hamming_carry_run_conservation`, `W2-B1`):**
   For every odd integer `n = 2 * k + 1`,
   `popcount2 (syracuseOdd n) + padicValNat 2 (n + 1) + carries2 (2 * n) (n + 1) = 2 * popcount2 n + 1`.
2. **Exact `4y + 1` Decomposition & Valuation-Carry Domination (`carries_four_mul_add_one_decomposition`,
   `syracuse_valuation_le_carries_succ`, `W2-B2`):**
   Proves `∀ k : ℕ, padicValNat 2 (3 * (2 * k + 1) + 1) ≤ carries2 (2 * (2 * k + 1)) (2 * k + 2) + 1`,
   showing upward `2`-adic division jumps can exceed binary carries by at most `1`.
3. **Odd Cycle Halving Budget (`syracuse_odd_cycle_halving_budget`, `W2-B3`):**
   Telescoping along any periodic odd Syracuse orbit `orb` of period `m ≥ 1` forces both exact
   carry-run conservation and the cycle halving bound
   `∑ t ∈ Finset.range m, (padicValNat 2 (3 * orb t + 1) + padicValNat 2 (orb t + 1)) ≤ ∑ t ∈ Finset.range m, (popcount2 (orb t) + 2)`.
-/

namespace InvariantFilterSoundness

open scoped BigOperators

/-- Binary digit sum (Hamming weight `s₂(n)`). -/
def popcount2 (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else n % 2 + popcount2 (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- Exact binary carry count `carries₂(a, b) = s₂(a) + s₂(b) - s₂(a + b)`. -/
def carries2 (a b : ℕ) : ℕ :=
  popcount2 a + popcount2 b - popcount2 (a + b)

/-- Odd-to-odd Syracuse map `T_odd(n) = (3n + 1) / 2^{v₂(3n + 1)}`. -/
def syracuseOdd (n : ℕ) : ℕ :=
  (3 * n + 1) / 2 ^ padicValNat 2 (3 * n + 1)

@[simp] lemma popcount2_zero : popcount2 0 = 0 := by rw [popcount2]; simp

lemma popcount2_two_mul (k : ℕ) : popcount2 (2 * k) = popcount2 k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [popcount2]; simp [hk]

lemma popcount2_two_mul_add_one (k : ℕ) : popcount2 (2 * k + 1) = popcount2 k + 1 := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [popcount2]
  simp only [show 2 * k + 1 ≠ 0 by omega, ↓reduceDIte, hmod, hdiv]
  ring

private lemma padicValNat_two_odd (k : ℕ) : padicValNat 2 (2 * k + 1) = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd (by omega)

private lemma padicValNat_two_mul {k : ℕ} (hk : k ≠ 0) :
    padicValNat 2 (2 * k) = padicValNat 2 k + 1 := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  have h2ne0 : (2 : ℕ) ≠ 0 := by decide
  have h2ne1 : (2 : ℕ) ≠ 1 := by decide
  have hmul_ne : 2 * k ≠ 0 := Nat.mul_ne_zero h2ne0 hk
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have hge : multiplicity 2 k + 2 ≤ multiplicity 2 (2 * k) := by omega
    have hd : 2 ^ (multiplicity 2 k + 2) ∣ 2 * k :=
      (Nat.pow_dvd_iff_le_multiplicity h2ne1 hmul_ne).mpr hge
    rw [show multiplicity 2 k + 2 = 1 + (multiplicity 2 k + 1) by ring, pow_add, pow_one] at hd
    have hd' : 2 ^ (multiplicity 2 k + 1) ∣ k := (Nat.mul_dvd_mul_iff_left (by decide)).mp hd
    have hm := (Nat.pow_dvd_iff_le_multiplicity h2ne1 hk).mp hd'
    omega
  · have hd : 2 ^ (multiplicity 2 k + 1) ∣ 2 * k := by
      rw [add_comm, pow_add, pow_one]
      exact Nat.mul_dvd_mul_left 2 ((Nat.pow_dvd_iff_le_multiplicity h2ne1 hk).mpr le_rfl)
    exact (Nat.pow_dvd_iff_le_multiplicity h2ne1 hmul_ne).mp hd

/-- **Universal Trailing-Run Identity:**
`popcount2 (n + 1) + padicValNat 2 (n + 1) = popcount2 n + 1` for every `n : ℕ`. -/
theorem popcount2_succ_add_padicValNat (n : ℕ) :
    popcount2 (n + 1) + padicValNat 2 (n + 1) = popcount2 n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [popcount2_two_mul, popcount2_two_mul_add_one, padicValNat_two_odd, add_zero]
    · rcases eq_or_ne k 0 with rfl | hk
      · have h0 : popcount2 (2 * 0 + 1 + 1) = popcount2 1 := by
          rw [show 2 * 0 + 1 + 1 = 2 * 1 by decide, popcount2_two_mul]
        have h1 : padicValNat 2 (2 * 0 + 1 + 1) = 1 := by
          rw [show 2 * 0 + 1 + 1 = 2 * 1 by decide, padicValNat_two_mul (by decide),
            show (1 : ℕ) = 2 * 0 + 1 by decide, padicValNat_two_odd]
        have h2 : popcount2 (2 * 0 + 1) = 1 := by
          rw [popcount2_two_mul_add_one, popcount2_zero]
        have h3 : popcount2 1 = 1 := by
          rw [show (1 : ℕ) = 2 * 0 + 1 by decide, popcount2_two_mul_add_one, popcount2_zero]
        omega
      · have ihk := ih k (by omega)
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, popcount2_two_mul,
          padicValNat_two_mul (by omega), popcount2_two_mul_add_one]
        omega

/-- Binary weight subadditivity: `popcount2 (a + b) ≤ popcount2 a + popcount2 b`. -/
theorem popcount2_add_le (a b : ℕ) : popcount2 (a + b) ≤ popcount2 a + popcount2 b := by
  suffices h : ∀ s a b : ℕ, a + b ≤ s → popcount2 (a + b) ≤ popcount2 a + popcount2 b from
    h (a + b) a b le_rfl
  intro s
  induction s with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    simp [ha, hb]
  | succ s ih =>
    intro a b hab
    rcases Nat.even_or_odd' a with ⟨a', rfl | rfl⟩ <;> rcases Nat.even_or_odd' b with ⟨b', rfl | rfl⟩
    · rw [show 2 * a' + 2 * b' = 2 * (a' + b') by ring,
        popcount2_two_mul, popcount2_two_mul, popcount2_two_mul]
      exact ih a' b' (by omega)
    · rw [show 2 * a' + (2 * b' + 1) = 2 * (a' + b') + 1 by ring,
        popcount2_two_mul, popcount2_two_mul_add_one, popcount2_two_mul_add_one]
      have := ih a' b' (by omega)
      omega
    · rw [show (2 * a' + 1) + 2 * b' = 2 * (a' + b') + 1 by ring,
        popcount2_two_mul_add_one, popcount2_two_mul, popcount2_two_mul_add_one]
      have := ih a' b' (by omega)
      omega
    · rw [show (2 * a' + 1) + (2 * b' + 1) = 2 * (a' + b' + 1) by ring,
        popcount2_two_mul, popcount2_two_mul_add_one, popcount2_two_mul_add_one]
      have hsucc : popcount2 (a' + b' + 1) ≤ popcount2 (a' + b') + 1 := by
        have hv := popcount2_succ_add_padicValNat (a' + b')
        omega
      have := ih a' b' (by omega)
      omega

/-- Dividing out `2^{v₂(m)}` strips trailing zeros only and leaves Hamming weight invariant. -/
theorem popcount2_div_two_pow_padicValNat (m : ℕ) :
    popcount2 (m / 2 ^ padicValNat 2 m) = popcount2 m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · have hk : k ≠ 0 := by omega
        rw [padicValNat_two_mul hk, pow_succ', ← Nat.div_div_eq_div_mul,
          Nat.mul_div_right _ (by decide), popcount2_two_mul]
        exact ih k (by omega)
      · rw [padicValNat_two_odd, pow_zero, Nat.div_one]

/-- **`W2-B1` Exact Syracuse Hamming-Carry-Run Conservation Law:**
For every odd integer `n = 2 * k + 1`,
`s₂(T_odd(n)) + v₂(n + 1) + carries₂(2n, n + 1) = 2 * s₂(n) + 1`. -/
theorem syracuse_hamming_carry_run_conservation (k : ℕ) :
    popcount2 (syracuseOdd (2 * k + 1)) + padicValNat 2 (2 * k + 2) +
        carries2 (2 * (2 * k + 1)) (2 * k + 2) =
      2 * popcount2 (2 * k + 1) + 1 := by
  unfold syracuseOdd carries2
  rw [popcount2_div_two_pow_padicValNat]
  have h2n : popcount2 (2 * (2 * k + 1)) = popcount2 (2 * k + 1) :=
    popcount2_two_mul (2 * k + 1)
  have hadd : 2 * (2 * k + 1) + (2 * k + 2) = 3 * (2 * k + 1) + 1 := by ring
  have hle : popcount2 (3 * (2 * k + 1) + 1) ≤
      popcount2 (2 * (2 * k + 1)) + popcount2 (2 * k + 2) := by
    rw [← hadd]
    exact popcount2_add_le _ _
  have hsucc := popcount2_succ_add_padicValNat (2 * k + 1)
  rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring] at hsucc
  rw [h2n] at hle
  rw [hadd, h2n]
  omega

/-- Exact binary carry decomposition on `n = 4 * y + 1`:
`carries₂(2 * (4y + 1), 4y + 2) = carries₂(2y, y) + v₂(3y + 1) + 1`. -/
theorem carries_four_mul_add_one_decomposition (y : ℕ) :
    carries2 (2 * (4 * y + 1)) (4 * y + 2) =
      carries2 (2 * y) y + padicValNat 2 (3 * y + 1) + 1 := by
  unfold carries2
  have ha : popcount2 (2 * (4 * y + 1)) = popcount2 (2 * y) + 1 := by
    rw [popcount2_two_mul, show 4 * y + 1 = 2 * (2 * y) + 1 by ring, popcount2_two_mul_add_one]
  have hb : popcount2 (4 * y + 2) = popcount2 y + 1 := by
    rw [show 4 * y + 2 = 2 * (2 * y + 1) by ring, popcount2_two_mul, popcount2_two_mul_add_one]
  have hab : popcount2 (2 * (4 * y + 1) + (4 * y + 2)) = popcount2 (3 * y + 1) := by
    rw [show 2 * (4 * y + 1) + (4 * y + 2) = 2 * (2 * (3 * y + 1)) by ring,
      popcount2_two_mul, popcount2_two_mul]
  have hle4 := popcount2_add_le (2 * (4 * y + 1)) (4 * y + 2)
  rw [ha, hb, hab] at hle4
  have h2y : popcount2 (2 * y) = popcount2 y := popcount2_two_mul y
  have hsucc := popcount2_succ_add_padicValNat (3 * y)
  have h3y_le := popcount2_add_le (2 * y) y
  have h23 : 2 * y + y = 3 * y := by ring
  rw [h23] at h3y_le
  rw [ha, hb, hab, h23, h2y]
  rw [h2y] at hle4 h3y_le
  omega

/-- **`W2-B2` Universal Valuation-Carry Domination:**
For every odd integer `n = 2 * k + 1`, `v₂(3n + 1) ≤ carries₂(2n, n + 1) + 1`. -/
theorem syracuse_valuation_le_carries_succ (k : ℕ) :
    padicValNat 2 (3 * (2 * k + 1) + 1) ≤ carries2 (2 * (2 * k + 1)) (2 * k + 2) + 1 := by
  rcases Nat.even_or_odd' k with ⟨y, rfl | rfl⟩
  · have h3eq : 3 * (2 * (2 * y) + 1) + 1 = 2 * (2 * (3 * y + 1)) := by ring
    have hv : padicValNat 2 (3 * (2 * (2 * y) + 1) + 1) = padicValNat 2 (3 * y + 1) + 2 := by
      rw [h3eq, padicValNat_two_mul (by omega), padicValNat_two_mul (by omega)]
    have hdec := carries_four_mul_add_one_decomposition y
    rw [show 2 * (2 * y) + 1 = 4 * y + 1 by ring] at hv ⊢
    rw [show 2 * (2 * y) + 2 = 4 * y + 2 by ring]
    omega
  · have h3eq : 3 * (2 * (2 * y + 1) + 1) + 1 = 2 * (6 * y + 5) := by ring
    have hv : padicValNat 2 (3 * (2 * (2 * y + 1) + 1) + 1) = 1 := by
      rw [h3eq, padicValNat_two_mul (by omega), Nat.padicValNat_def,
        multiplicity_eq_zero_of_not_dvd (by omega), zero_add]
    omega

/-- **`W2-B3` Odd Syracuse Cycle Carry-Conservation & Halving Budget:**
Along any periodic odd Syracuse orbit `orb` of period `m ≥ 1` (`orb m = orb 0`),
the step carry-conservation identity telescopes to exact cycle balance and forces the halving budget
`∑ t < m, (v₂(3 * orb t + 1) + v₂(orb t + 1)) ≤ ∑ t < m, (s₂(orb t) + 2)`. -/
theorem syracuse_odd_cycle_halving_budget (orb : ℕ → ℕ) (m : ℕ)
    (hper : orb m = orb 0)
    (hstep : ∀ t, t < m → orb t % 2 = 1 ∧ orb (t + 1) = syracuseOdd (orb t)) :
    (∑ t ∈ Finset.range m,
        (padicValNat 2 (orb t + 1) + carries2 (2 * orb t) (orb t + 1)) =
      ∑ t ∈ Finset.range m, (popcount2 (orb t) + 1)) ∧
    (∑ t ∈ Finset.range m,
        (padicValNat 2 (3 * orb t + 1) + padicValNat 2 (orb t + 1)) ≤
      ∑ t ∈ Finset.range m, (popcount2 (orb t) + 2)) := by
  have hshift :
      ∑ t ∈ Finset.range m, popcount2 (orb (t + 1)) =
        ∑ t ∈ Finset.range m, popcount2 (orb t) := by
    have h1 := Finset.sum_range_succ' (fun t => popcount2 (orb t)) m
    have h2 := Finset.sum_range_succ (fun t => popcount2 (orb t)) m
    rw [hper] at h2
    omega
  have hpoint_eq : ∀ t ∈ Finset.range m,
      popcount2 (orb (t + 1)) + (padicValNat 2 (orb t + 1) + carries2 (2 * orb t) (orb t + 1)) =
        2 * popcount2 (orb t) + 1 := by
    intro t ht
    have hm := hstep t (Finset.mem_range.mp ht)
    have hodd : orb t = 2 * (orb t / 2) + 1 := by omega
    rw [hm.2, hodd, show 2 * (orb t / 2) + 1 + 1 = 2 * (orb t / 2) + 2 by ring]
    have hc := syracuse_hamming_carry_run_conservation (orb t / 2)
    omega
  have hsum_eq := Finset.sum_congr rfl hpoint_eq
  rw [Finset.sum_add_distrib, hshift] at hsum_eq
  have h2s : ∑ t ∈ Finset.range m, (2 * popcount2 (orb t) + 1) =
      (∑ t ∈ Finset.range m, popcount2 (orb t)) +
        ∑ t ∈ Finset.range m, (popcount2 (orb t) + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [h2s] at hsum_eq
  have hsum_add1 :
      ∑ t ∈ Finset.range m,
          (padicValNat 2 (orb t + 1) + carries2 (2 * orb t) (orb t + 1)) =
        ∑ t ∈ Finset.range m, (popcount2 (orb t) + 1) := by
    omega
  have hpoint_le : ∀ t ∈ Finset.range m,
      padicValNat 2 (3 * orb t + 1) + padicValNat 2 (orb t + 1) ≤
        (padicValNat 2 (orb t + 1) + carries2 (2 * orb t) (orb t + 1)) + 1 := by
    intro t ht
    have hm := hstep t (Finset.mem_range.mp ht)
    have hodd : orb t = 2 * (orb t / 2) + 1 := by omega
    rw [hodd, show 2 * (orb t / 2) + 1 + 1 = 2 * (orb t / 2) + 2 by ring]
    have hv := syracuse_valuation_le_carries_succ (orb t / 2)
    omega
  have hbud : ∑ t ∈ Finset.range m, (padicValNat 2 (3 * orb t + 1) + padicValNat 2 (orb t + 1)) ≤
      ∑ t ∈ Finset.range m, (popcount2 (orb t) + 2) := by
    calc ∑ t ∈ Finset.range m, (padicValNat 2 (3 * orb t + 1) + padicValNat 2 (orb t + 1))
        ≤ ∑ t ∈ Finset.range m, ((padicValNat 2 (orb t + 1) + carries2 (2 * orb t) (orb t + 1)) + 1) :=
          Finset.sum_le_sum hpoint_le
      _ = (∑ t ∈ Finset.range m, (padicValNat 2 (orb t + 1) + carries2 (2 * orb t) (orb t + 1))) +
            ∑ _t ∈ Finset.range m, 1 := Finset.sum_add_distrib
      _ = (∑ t ∈ Finset.range m, (popcount2 (orb t) + 1)) + ∑ _t ∈ Finset.range m, 1 := by
          rw [hsum_add1]
      _ = ∑ t ∈ Finset.range m, (popcount2 (orb t) + 2) := by
          rw [← Finset.sum_add_distrib]
  exact ⟨hsum_add1, hbud⟩

end InvariantFilterSoundness
