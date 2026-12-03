/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.Nat.Totient

/-!
# Wave-2 Winner `W2-C`: Dynamic Divisor-Coupled CRT vs Fixed-Prime-Set Euler-Totient Barrier

Formalises the CRT survival vs refutation dichotomy from `rust_sieve v0.2`:

1. **Side-B Universal Fixed-Modulus Euler-Totient Barrier (`fixed_coprime6_modulus_infinite_evader_barrier`):**
   Proves that for **every** modulus `M ≥ 2` coprime to `6` (in particular, any finite product
   of primes `q ≥ 5`), there exists an infinite sequence `(S_k, A, C_k)` satisfying
   `3^A < 2^(S_k)`, `M ∣ (2^(S_k) - 3^A)`, `M ∣ C_k`, and `0 < C_k < 2^(S_k) - 3^A` for all
   `k : ℕ`, showing why `0 / 5,671` fixed prime pairs in `W2_PRIME_CRT` can ever exclude all
   subcritical Collatz parameters.
2. **Side-A Dynamic Divisor-Coupled CRT Exclusion (`dynamic_pairwise_coprime_crt_exclusion`, `W2-C`):**
   Proves that combining any dynamically discovered finite set `P` of pairwise coprime divisors
   of `Q > 0` rules out `Q` whenever `Q < ∏ m ∈ P, m`.
-/

namespace InvariantFilterSoundness

open scoped BigOperators

private lemma two_pow_gt_succ_self (n : ℕ) (hn : 2 ≤ n) : n + 1 < 2 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) := by
      rw [show m + 1 + 2 = (m + 2) + 1 by ring, pow_succ']
    omega

/-- **Side-B Fixed-Prime-Set Euler-Totient Barrier:**
For EVERY modulus `M ≥ 2` with `Nat.Coprime 6 M` (e.g. any finite product of primes `≥ 5`),
the Euler-totient family `A = M.totient`, `S_k = (2 + M + k) * M.totient`, `C = M` satisfies:
`3^A < 2^(S k)`, `M ∣ 2^(S k) - 3^A`, `M ∣ C`, and `0 < C < 2^(S k) - 3^A` (`(2^(S k) - 3^A) ∤ C`)
for ALL `k : ℕ`. Hence no fixed finite set of primes can exclude all non-cyclic parameters. -/
theorem fixed_coprime6_modulus_infinite_evader_barrier (M : ℕ) (hM2 : 2 ≤ M)
    (hcop6 : Nat.Coprime 6 M) (k : ℕ) :
    let φ := M.totient
    let S := (2 + M + k) * φ
    let A := φ
    let C := M
    3 ^ A < 2 ^ S ∧
    M ∣ 2 ^ S - 3 ^ A ∧
    M ∣ C ∧
    0 < C ∧
    C < 2 ^ S - 3 ^ A ∧
    ¬ ((2 ^ S - 3 ^ A) ∣ C) := by
  dsimp only
  set φ := M.totient
  set S := (2 + M + k) * φ
  have hφ_pos : 0 < φ := Nat.totient_pos.mpr (by omega)
  have hcop2 : Nat.Coprime 2 M := hcop6.coprime_dvd_left (by decide)
  have hcop3 : Nat.Coprime 3 M := hcop6.coprime_dvd_left (by decide)
  have h2tot : 2 ^ φ ≡ 1 [MOD M] := Nat.ModEq.pow_totient hcop2
  have h3tot : 3 ^ φ ≡ 1 [MOD M] := Nat.ModEq.pow_totient hcop3
  have h2S : 2 ^ S ≡ 1 [MOD M] := by
    have hp : 2 ^ S = (2 ^ φ) ^ (2 + M + k) := by
      dsimp [S]
      rw [Nat.mul_comm, pow_mul]
    rw [hp]
    simpa [one_pow] using h2tot.pow (2 + M + k)
  have h3_lt_22 : 3 ^ φ < 2 ^ (2 * φ) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (by decide : 3 < 2 ^ 2) hφ_pos.ne'
  have h22_le_S : 2 ^ (2 * φ) ≤ 2 ^ S := by
    refine Nat.pow_le_pow_right (by decide) ?_
    dsimp [S]
    nlinarith
  have hlt : 3 ^ φ < 2 ^ S := lt_of_lt_of_le h3_lt_22 h22_le_S
  have hdvd : M ∣ 2 ^ S - 3 ^ φ := by
    have hmod_eq : 3 ^ φ ≡ 2 ^ S [MOD M] := h3tot.trans h2S.symm
    exact (Nat.modEq_iff_dvd' hlt.le).mp hmod_eq
  have hM_lt : M + 1 < 2 ^ M := two_pow_gt_succ_self M hM2
  have h2M_le : 2 ^ M ≤ 2 ^ (M * φ) := by
    refine Nat.pow_le_pow_right (by decide) ?_
    nlinarith
  have hgap : M < 2 ^ S - 3 ^ φ := by
    have hsplit : 2 ^ ((2 + M) * φ) = 2 ^ (2 * φ) * 2 ^ (M * φ) := by
      rw [Nat.add_mul, pow_add]
    have hle_S : 2 ^ ((2 + M) * φ) ≤ 2 ^ S := by
      refine Nat.pow_le_pow_right (by decide) ?_
      dsimp [S]
      nlinarith
    have hdiff_ge : 2 ^ (2 * φ) * (M + 1) < 2 ^ S := by
      refine lt_of_lt_of_le ?_ hle_S
      rw [hsplit]
      exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hM_lt h2M_le) (Nat.pow_pos (by decide))
    have h2phi_ge4 : 4 ≤ 2 ^ (2 * φ) := by
      have : 2 * 1 ≤ 2 * φ := by omega
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (2 * φ) := Nat.pow_le_pow_right (by decide) this
    have hadd_lt : M + 3 ^ φ < 2 ^ S := by
      have hmul_expand : 2 ^ (2 * φ) * (M + 1) = 2 ^ (2 * φ) * M + 2 ^ (2 * φ) := by ring
      nlinarith
    exact Nat.lt_sub_of_add_lt hadd_lt
  have hnot_dvd : ¬ ((2 ^ S - 3 ^ φ) ∣ M) := fun hd => by
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  exact ⟨hlt, hdvd, dvd_refl M, by omega, hgap, hnot_dvd⟩

private lemma prod_pairwise_coprime_dvd (P : Finset ℕ) (Q : ℕ)
    (hpair : (P : Set ℕ).Pairwise Nat.Coprime)
    (hdvd : ∀ m ∈ P, m ∣ Q) :
    (∏ m ∈ P, m) ∣ Q := by
  classical
  induction P using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hpair_s : (s : Set ℕ).Pairwise Nat.Coprime :=
      hpair.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hcop : Nat.Coprime a (∏ m ∈ s, m) := by
      refine Nat.Coprime.prod_right fun m hm => ?_
      have hne : a ≠ m := fun heq => ha (heq ▸ hm)
      exact hpair (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hm) hne
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop
      (hdvd a (Finset.mem_insert_self a s))
      (ih hpair_s fun m hm => hdvd m (Finset.mem_insert_of_mem hm))

/-- **`W2-C` Dynamic Pairwise-Coprime CRT Exclusion:**
Any dynamically extracted finite set `P` of pairwise coprime divisors of `Q > 0` whose product
exceeds `Q` (`Q < ∏ m ∈ P, m`) derives a contradiction (`False`). -/
theorem dynamic_pairwise_coprime_crt_exclusion (P : Finset ℕ) (Q : ℕ)
    (hQ : 0 < Q) (hpair : (P : Set ℕ).Pairwise Nat.Coprime)
    (hdvd : ∀ m ∈ P, m ∣ Q) (hlt : Q < ∏ m ∈ P, m) :
    False := by
  have hprod_dvd := prod_pairwise_coprime_dvd P Q hpair hdvd
  have hprod_le := Nat.le_of_dvd hQ hprod_dvd
  omega

end InvariantFilterSoundness
