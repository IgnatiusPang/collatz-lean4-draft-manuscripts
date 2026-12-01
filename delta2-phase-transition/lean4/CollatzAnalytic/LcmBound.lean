import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Primorial
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.IntervalCases

/-!
# Phase 39A: `lcm(1, …, n) ≤ 4 ^ n`

* `lcmUpTo n` is the least common multiple of `1, …, n`.
* `lcmUpTo_dvd_mul_choose`: for `k ≤ N`,
  `lcm(1..N) ∣ lcm(1..max k (N - k)) * N.choose k`. A prime power in `(max k (N - k), N]` forces
  a carry when adding `k` and `N - k`, so by Kummer's theorem it divides the binomial.
* `lcmUpTo_le`: `lcmUpTo n ≤ 4 ^ n`, by halving.
-/

namespace CollatzAnalytic

/-- Least common multiple of `1, …, n`. -/
def lcmUpTo (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm id

theorem dvd_lcmUpTo {j n : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ n) : j ∣ lcmUpTo n :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨h1, h2⟩)

theorem lcmUpTo_pos (n : ℕ) : 0 < lcmUpTo n := by
  apply Nat.pos_of_ne_zero
  intro h
  unfold lcmUpTo at h
  rw [Finset.lcm_eq_zero_iff] at h
  simp at h

theorem prime_pow_dvd_lcm_mul_choose {p e N k : ℕ} (hp : p.Prime) (hk : k ≤ N) (hN : 1 ≤ N)
    (hpe : p ^ e ≤ N) : p ^ e ∣ lcmUpTo (max k (N - k)) * N.choose k := by
  obtain ⟨m, hm⟩ : ∃ m, m = max k (N - k) := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : 1 ≤ m := by omega
  have hpb : p ^ Nat.log p m ∣ lcmUpTo m :=
    dvd_lcmUpTo (Nat.pow_pos hp.pos) (Nat.pow_log_le_self p (by omega))
  rcases Nat.le_total e (Nat.log p m) with h | h
  · exact Dvd.dvd.mul_right (dvd_trans (pow_dvd_pow p h) hpb) _
  · have hfac : e - Nat.log p m ≤ (N.choose k).factorization p := by
      rw [Nat.factorization_choose hp hk (Nat.lt_succ_self (Nat.log p N))]
      have hsub : Finset.Ioc (Nat.log p m) e ⊆
          {i ∈ Finset.Ico 1 (Nat.log p N + 1) | p ^ i ≤ k % p ^ i + (N - k) % p ^ i} := by
        intro i hi
        rw [Finset.mem_Ioc] at hi
        rw [Finset.mem_filter, Finset.mem_Ico]
        have hpi : p ^ i ≤ N := le_trans (Nat.pow_le_pow_right hp.pos hi.2) hpe
        have hmi : m < p ^ i := Nat.lt_pow_of_log_lt hp.one_lt hi.1
        refine ⟨⟨by omega, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt hpi)⟩, ?_⟩
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      calc e - Nat.log p m = (Finset.Ioc (Nat.log p m) e).card := by simp
        _ ≤ _ := Finset.card_le_card hsub
    have hdiv : p ^ (e - Nat.log p m) ∣ N.choose k :=
      (hp.pow_dvd_iff_le_factorization (Nat.choose_pos hk).ne').mpr hfac
    have e1 : p ^ e = p ^ Nat.log p m * p ^ (e - Nat.log p m) := by
      rw [← pow_add]; congr 1; omega
    rw [e1]
    exact mul_dvd_mul hpb hdiv

/-- **Halving step.** `lcm(1..N)` divides `lcm(1..max k (N - k))` times a binomial. -/
theorem lcmUpTo_dvd_mul_choose {N k : ℕ} (hk : k ≤ N) :
    lcmUpTo N ∣ lcmUpTo (max k (N - k)) * N.choose k := by
  show (Finset.Icc 1 N).lcm id ∣ _
  apply Finset.lcm_dvd
  intro j hj
  rw [Finset.mem_Icc] at hj
  simp only [id]
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpe
  exact prime_pow_dvd_lcm_mul_choose hp hk (by omega)
    (le_trans (Nat.le_of_dvd (by omega) hpe) hj.2)

/-- **`lcm(1, …, n) ≤ 4 ^ n`.** -/
theorem lcmUpTo_le (n : ℕ) : lcmUpTo n ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp [lcmUpTo]
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hd := lcmUpTo_dvd_mul_choose (N := 2 * m) (k := m) (by omega)
        have e : max m (2 * m - m) = m := by omega
        rw [e] at hd
        have h1 := Nat.le_of_dvd (Nat.mul_pos (lcmUpTo_pos m) (Nat.choose_pos (by omega))) hd
        have h2 := ih m (by omega)
        have h3 : (2 * m).choose m ≤ 4 ^ m := Nat.centralBinom_le_four_pow m
        calc lcmUpTo (2 * m) ≤ lcmUpTo m * (2 * m).choose m := h1
          _ ≤ 4 ^ m * 4 ^ m := Nat.mul_le_mul h2 h3
          _ = 4 ^ (2 * m) := by rw [← pow_add]; congr 1; omega
      · have hd := lcmUpTo_dvd_mul_choose (N := 2 * m + 1) (k := m) (by omega)
        have e : max m (2 * m + 1 - m) = m + 1 := by omega
        rw [e] at hd
        have h1 := Nat.le_of_dvd (Nat.mul_pos (lcmUpTo_pos (m + 1)) (Nat.choose_pos (by omega))) hd
        have h2 := ih (m + 1) (by omega)
        have h3 : (2 * m + 1).choose m ≤ 4 ^ m := Nat.choose_middle_le_pow m
        calc lcmUpTo (2 * m + 1) ≤ lcmUpTo (m + 1) * (2 * m + 1).choose m := h1
          _ ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul h2 h3
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega

example : lcmUpTo 10 = 2520 := by decide

end CollatzAnalytic
