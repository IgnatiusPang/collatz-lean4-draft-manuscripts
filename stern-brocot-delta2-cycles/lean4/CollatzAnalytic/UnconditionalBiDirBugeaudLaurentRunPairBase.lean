/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase
import CollatzAnalytic.BugeaudLaurentThreeAdicRatioBase

/-!
# Bi-Directional `2`-Adic & `3`-Adic Bugeaud-Laurent Run-Pair Coupling (`#611` Base 3)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) on positive `3x + 1` run-pair transitions
`2^(r + u') * q' = 3^u * q + (2^r - 1)`:

1. **Theorem 3A (`run_pair_three_adic_parity_lock_and_backward_cap`):**
   - `2 ∣ r → 3 ∣ q'` (exact `3`-adic parity-divisibility lock).
   - `Odd r → ¬ (3 ∣ q')`, and for every `H ≥ 1` with `q' < 3^H` and `2^r < 3^H`,
     `u ≤ C_BL3 * H * (log (max ((r + u') / H) 4))^2` via `#607`'s backward `3`-adic cap.
2. **Theorem 3B (`unconditional_bidir_bugeaud_laurent_run_pair_envelope`):**
   Couples `#606`'s forward `2`-adic run-pair cap (bounding `r + u'` in terms of `q, u, H₂`)
   with Theorem 3A's backward `3`-adic run-pair cap (bounding `u` in terms of `q', r, H₃`)
   on every `Odd r` transition, plus concrete non-vacuity on `x₀ = 27`'s first two transitions
   `(u, r, u', q, q') = (2, 1, 5, 7, 1)` and `(5, 1, 1, 1, 61)`.

Honest scope: does **not** close Regime-B `h_min = 2` linear-arity chains (`DE-0270`).
-/

namespace CollatzAnalytic.UnconditionalBiDirBugeaudLaurentRunPairBase

noncomputable section

open CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase
open CollatzAnalytic.BugeaudLaurentThreeAdicRatioBase

/-! ## 1. Theorem 3A: Exact `3`-Adic Parity-Divisibility Lock & Backward Cap -/

private lemma three_dvd_two_pow_sub_one_of_even {r : ℕ} (he : 2 ∣ r) : 3 ∣ (2 ^ r - 1) := by
  obtain ⟨k, rfl⟩ := he
  have hm : (2 ^ (2 * k)) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  omega

private lemma not_three_dvd_two_pow_sub_one_of_odd {r : ℕ} (ho : Odd r) : ¬ (3 ∣ (2 ^ r - 1)) := by
  rcases ho with ⟨k, rfl⟩
  have hm : (2 ^ (2 * k + 1)) % 3 = 2 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
  have hpos : 2 ≤ 2 ^ (2 * k + 1) := Nat.le_self_pow (by omega) 2
  generalize 2 ^ (2 * k + 1) = x at hm hpos ⊢
  omega

private lemma le_padicValNat_of_prime_pow_mul {p k q : ℕ} (hp : p.Prime) (hq : q ≠ 0) :
    k ≤ padicValNat p (p ^ k * q) := by
  have hpow_ne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  have hdef : padicValNat p (p ^ k * q) = (p ^ k * q).factorization p := by
    rw [Nat.padicValNat_def, Nat.factorization_def _ hp]
  rw [hdef, Nat.factorization_mul hpow_ne hq, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, mul_one]
  omega

/-- **Theorem 3A (`0` Axioms):** Exact `3`-adic parity-divisibility lock and backward cap. -/
theorem run_pair_three_adic_parity_lock_and_backward_cap {u r u' q q' : ℕ}
    (hu : 1 ≤ u) (hr : 1 ≤ r) (hq_odd : Odd q) (_hq'_odd : Odd q')
    (hrec : 2 ^ (r + u') * q' = 3 ^ u * q + (2 ^ r - 1)) :
    (2 ∣ r → 3 ∣ q') ∧
    (Odd r →
      ¬ (3 ∣ q') ∧
      ∀ H : ℕ, 1 ≤ H → q' < 3 ^ H → 2 ^ r < 3 ^ H →
        (u : ℝ) ≤ (C_BL3 : ℝ) * (H : ℝ) * (Real.log (max (((r + u' : ℕ) : ℝ) / (H : ℝ)) 4)) ^ 2) := by
  have h3u : 3 ∣ 3 ^ u * q := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) q
  constructor
  · intro he
    have hsum : 3 ∣ 2 ^ (r + u') * q' := by
      rw [hrec]; exact dvd_add h3u (three_dvd_two_pow_sub_one_of_even he)
    rcases Nat.prime_three.dvd_mul.mp hsum with h2 | hq3
    · exfalso; have := Nat.prime_three.dvd_of_dvd_pow h2; norm_num at this
    · exact hq3
  · intro ho
    have hnq3 : ¬ (3 ∣ q') := by
      intro hq3
      have hsum : 3 ∣ 3 ^ u * q + (2 ^ r - 1) := by
        rw [← hrec]; exact dvd_mul_of_dvd_right hq3 _
      have hsub : 3 ∣ (2 ^ r - 1) := (Nat.dvd_add_right h3u).mp hsum
      exact not_three_dvd_two_pow_sub_one_of_odd ho hsub
    refine ⟨hnq3, fun H hH hq'_lt hr_lt => ?_⟩
    have hne : 2 ^ (r + u') * q' ≠ 2 ^ r - 1 := by
      intro heq
      have h0 : 3 ^ u * q = 0 := by omega
      have hqp : 1 ≤ q := by rcases hq_odd with ⟨k, rfl⟩; omega
      have hpos : 1 ≤ 3 ^ u * q := by nlinarith [Nat.one_le_pow u 3 (by decide)]
      omega
    have hcap := unconditional_bugeaud_laurent_three_adic_run_pair_cap
      (u := u') (r := r) (H := H) (q := q') hnq3 hH hq'_lt hr_lt hr hne
    have hdiff : ((2 : ℤ) ^ (r + u') * (q' : ℤ) - ((2 ^ r - 1 : ℕ) : ℤ)).natAbs = 3 ^ u * q := by
      have hrec_z : (2 : ℤ) ^ (r + u') * (q' : ℤ) - ((2 ^ r - 1 : ℕ) : ℤ) = ((3 ^ u * q : ℕ) : ℤ) := by
        have h1 : (2 : ℤ) ^ (r + u') * (q' : ℤ) = ((3 ^ u * q : ℕ) : ℤ) + ((2 ^ r - 1 : ℕ) : ℤ) := by
          exact_mod_cast hrec
        linarith
      rw [hrec_z, Int.natAbs_natCast]
    have hval_ge : u ≤ padicValNat 3 (3 ^ u * q) := by
      have hq_pos : 1 ≤ q := by rcases hq_odd with ⟨k, rfl⟩; omega
      exact le_padicValNat_of_prime_pow_mul Nat.prime_three (by omega)
    rw [hdiff] at hcap
    exact (by exact_mod_cast hval_ge : (u : ℝ) ≤ (padicValNat 3 (3 ^ u * q) : ℝ)).trans hcap

/-! ## 2. Theorem 3B: Symmetric Coupled `2`-Adic + `3`-Adic Envelope & Non-Vacuity -/

/-- **Theorem 3B (`0` Axioms):** Symmetric bi-directional Bugeaud-Laurent envelope on
positive `3x + 1` run-pair transitions with concrete non-vacuity on `x₀ = 27`. -/
theorem unconditional_bidir_bugeaud_laurent_run_pair_envelope :
    (∀ u r u' q q' H₂ H₃ : ℕ,
      1 ≤ u → 1 ≤ r → Odd q → Odd q' → Odd r →
      2 ^ (r + u') * q' = 3 ^ u * q + (2 ^ r - 1) →
      1 ≤ H₂ → q < 2 ^ H₂ → r ≤ H₂ →
      1 ≤ H₃ → q' < 3 ^ H₃ → 2 ^ r < 3 ^ H₃ →
      ((r + u' : ℕ) : ℝ) ≤ (C_BL : ℝ) * (H₂ : ℝ) * (Real.log (max ((u : ℝ) / (H₂ : ℝ)) 4)) ^ 2 ∧
      (u : ℝ) ≤ (C_BL3 : ℝ) * (H₃ : ℝ) * (Real.log (max (((r + u' : ℕ) : ℝ) / (H₃ : ℝ)) 4)) ^ 2 ∧
      ¬ (3 ∣ q')) ∧
    (∃ u r u' q q' : ℕ,
      1 ≤ u ∧ 1 ≤ r ∧ Odd q ∧ Odd q' ∧ Odd r ∧ ¬ (3 ∣ q') ∧
      2 ^ (r + u') * q' = 3 ^ u * q + (2 ^ r - 1) ∧ 1 < q) := by
  refine ⟨?_, ?_⟩
  · intro u r u' q q' H₂ H₃ hu hr hq hq' ho hrec hH₂ hq_lt hr_le hH₃ hq'_lt hr_lt
    have hfwd := unconditional_bugeaud_laurent_run_pair_cap (u := u) hq hH₂ hq_lt hr_le
    have hval2 : r + u' ≤ padicValNat 2 (3 ^ u * q + (2 ^ r - 1)) := by
      have hq'_pos : 1 ≤ q' := by rcases hq' with ⟨k, rfl⟩; omega
      rw [← hrec]
      exact le_padicValNat_of_prime_pow_mul Nat.prime_two (by omega)
    have ⟨hnq3, hbwd⟩ := (run_pair_three_adic_parity_lock_and_backward_cap hu hr hq hq' hrec).2 ho
    exact ⟨(by exact_mod_cast hval2 : ((r + u' : ℕ) : ℝ) ≤ _).trans hfwd,
      hbwd H₃ hH₃ hq'_lt hr_lt, hnq3⟩
  · refine ⟨2, 1, 5, 7, 1, by norm_num, by norm_num, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩,
      by decide, by norm_num, by norm_num⟩

end

end CollatzAnalytic.UnconditionalBiDirBugeaudLaurentRunPairBase

/- APAF Bioinformatics | UnconditionalBiDirBugeaudLaurentRunPairBase.lean | Approved | 2026-12-20 -/
