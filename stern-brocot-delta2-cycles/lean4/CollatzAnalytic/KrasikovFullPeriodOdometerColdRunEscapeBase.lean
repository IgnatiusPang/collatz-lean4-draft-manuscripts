/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovMultiBranchNegMomentDecorrelationAMGMBase
import CollatzAnalytic.TwoPowOrderModThreePowLTEBase

/-!
# Hull-Dobell / LTE Full-Period `T_d` Odometer & `p^r`-Transversal Covering (`SB #707` Base)

Unconditional, non-closing Side-A foundations (`collatz_conjecture_closed = false`; zero
`sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; reusing
`CollatzAnalytic.KrasikovMultiBranchNegMomentDecorrelationAMGMBase` (`SB #706`) and
`CollatzAnalytic.TwoPowOrderModThreePowLTEBase` cleanly without duplicating helper lemmas):

1. **Affine odometer & exact iterate closed form:**
   - Reuses `SB #706`'s `affineShiftMod` directly as `odometerStep p M d`.
   - Proves the exact subtraction-free integer iterate identity
     `(odometerStepNat p d)^[j] 0 = (2 ^ (d * j) - 1) / p`, its modular projection
     `((odometerStep p M d)^[j] 0) = (((2 ^ (d * j) % p ^ (M + 1)) - 1) / p : ZMod (p ^ M))`,
     and the general affine iterate identity
     `(odometerStep p M d)^[j] v = (2 : ZMod (p ^ M)) ^ (d * j) * v + (odometerStep p M d)^[j] 0`.
2. **Odd-prime Lifting-the-Exponent & Hull-Dobell full period `p^M`:**
   - Proves `(1 + p * c) ^ (p ^ k) = 1 + c_k * p ^ (k + 1)` with `p ∤ c_k` for all odd primes
     `p`, `p ∤ c`, and `k : ℕ`, giving `padicValNat p (2 ^ (d * p ^ k) - 1) = k + 1` and
     `orderOf ((2 : ZMod (p ^ (M + 1))) ^ d) = p ^ M`.
   - Proves full-period bijectivity `Fin (p ^ M) → ZMod (p ^ M)` for `j ↦ (odometerStep p M d)^[j] v`
     and exact period closure `(odometerStep p M d)^[p ^ M] v = v` for all `M ≥ 1` and all
     non-Wieferich `(p, d)` (`p ∣ 2 ^ d - 1`, `¬ p ^ 2 ∣ 2 ^ d - 1`).
   - Certifies `p = 3, d = 2` (`T_2(v) = 4v + 1`, reusing
     `TwoPowOrderModThreePowLTEBase.padicValNat_three_two_pow_period` and
     `two_pow_two_mul_three_pow_sub_one_eq_mul_three_pow`) and `p = 5, d = 4` (`T_4(v) = 16v + 3`).
3. **Exact `p^r`-transversal covering & unit-to-all cold-run bound:**
   - Proves projection equivariance under `ZMod.castHom` and exact bijection
     `Fin (p ^ r) → ZMod (p ^ r)` on every length-`p ^ r` consecutive window (`1 ≤ r ≤ M`).
   - Derives exact `r = 1` counts (`1` non-unit and `p - 1` units per length-`p` block).
   - Proves the sharp unit-to-all cold-run bound `(p - 1) * J ≤ p * J_u + (p - 1)` and its
     ceiling consequence `J ≤ J_u + (J_u + p - 2) / (p - 1) + 1` for every starting point `v`
     and run length `J`.
-/

namespace CollatzAnalytic.KrasikovFullPeriodOdometerColdRunEscapeBase

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovMultiBranchNegMomentDecorrelationAMGMBase
open CollatzAnalytic.TwoPowOrderModThreePowLTEBase

/-! ## 1. Odometer Step & Exact Iterate Closed Form -/

/-- The `T_d` affine odometer on `ZMod (p ^ M)`, reusing `SB #706`'s `affineShiftMod` directly. -/
abbrev odometerStep (p M d : ℕ) (v : ZMod (p ^ M)) : ZMod (p ^ M) :=
  affineShiftMod p M d v

/-- Natural-number affine odometer step `v ↦ 2^d * v + (2^d - 1) / p`. -/
def odometerStepNat (p d v : ℕ) : ℕ :=
  2 ^ d * v + (2 ^ d - 1) / p

/-- Natural-number unit-step count along `J` consecutive `T_d`-steps starting from `v`. -/
def odometerUnitCount (p M d : ℕ) (v : ZMod (p ^ M)) (J : ℕ) : ℕ :=
  ((Finset.range J).filter fun j => ((odometerStep p M d)^[j] v).val % p ≠ 0).card

/-- Natural-number non-unit (`0 mod p`) count along `J` consecutive `T_d`-steps from `v`. -/
def odometerZeroCount (p M d : ℕ) (v : ZMod (p ^ M)) (J : ℕ) : ℕ :=
  ((Finset.range J).filter fun j => ((odometerStep p M d)^[j] v).val % p = 0).card

lemma odometerStep_bijective {p M d : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    Function.Bijective (odometerStep p M d) :=
  affineShiftMod_bijective hp hp_odd

lemma dvd_two_pow_mul_sub_one {p d : ℕ} (hΔ : p ∣ 2 ^ d - 1) (j : ℕ) :
    p ∣ 2 ^ (d * j) - 1 := by
  induction j with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ (d * k) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rcases ih with ⟨qk, hqk⟩
    rcases hΔ with ⟨c, hc⟩
    refine ⟨2 ^ d * qk + c, ?_⟩
    have hmul : 2 ^ (d * (k + 1)) = 2 ^ d * 2 ^ (d * k) := by
      rw [Nat.mul_succ, pow_add, mul_comm]
    have hdk : 2 ^ (d * k) = 1 + p * qk := by omega
    have hd : 2 ^ d = 1 + p * c := by omega
    rw [hmul, hdk]
    have hex : 2 ^ d * (1 + p * qk) = 1 + p * (2 ^ d * qk + c) := by
      calc 2 ^ d * (1 + p * qk) = 2 ^ d + p * (2 ^ d * qk) := by ring
        _ = (1 + p * c) + p * (2 ^ d * qk) := by rw [hd]
        _ = 1 + p * (2 ^ d * qk + c) := by ring
    omega

/-- Exact natural-number iterate closed form: `T_d^[j](0) = (2^(d * j) - 1) / p`. -/
theorem odometerStepNat_iterate_zero {p d : ℕ} (hp : 0 < p) (hΔ : p ∣ 2 ^ d - 1) (j : ℕ) :
    (odometerStepNat p d)^[j] 0 = (2 ^ (d * j) - 1) / p := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold odometerStepNat
    set qk : ℕ := (2 ^ (d * k) - 1) / p
    set c : ℕ := (2 ^ d - 1) / p
    have hqk_mul : p * qk = 2 ^ (d * k) - 1 := Nat.mul_div_cancel' (dvd_two_pow_mul_sub_one hΔ k)
    have hc_mul : p * c = 2 ^ d - 1 := Nat.mul_div_cancel' hΔ
    have h1 : 1 ≤ 2 ^ (d * k) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hmul : 2 ^ (d * (k + 1)) - 1 = p * (2 ^ d * qk + c) := by
      have hex : 2 ^ (d * (k + 1)) = 1 + p * (2 ^ d * qk + c) := by
        calc 2 ^ (d * (k + 1)) = 2 ^ d * 2 ^ (d * k) := by rw [Nat.mul_succ, pow_add, mul_comm]
          _ = 2 ^ d * (1 + p * qk) := by congr 1; omega
          _ = 2 ^ d + p * (2 ^ d * qk) := by ring
          _ = (1 + p * c) + p * (2 ^ d * qk) := by rw [show 2 ^ d = 1 + p * c by omega]
          _ = 1 + p * (2 ^ d * qk + c) := by ring
      omega
    rw [hmul, Nat.mul_div_cancel_left _ hp]

lemma odometerStep_natCast_eq (p M d n : ℕ) :
    odometerStep p M d (n : ZMod (p ^ M)) = ((odometerStepNat p d n : ℕ) : ZMod (p ^ M)) := by
  unfold odometerStep affineShiftMod odometerStepNat
  simp [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]

/-- Exact `ZMod (p ^ M)` iterate closed form from `0`:
`T_d^[j](0) = ((2^(d * j) - 1) / p : ZMod (p ^ M))`. -/
theorem odometerStep_iterate_zero {p M d : ℕ} (hp : 0 < p) (hΔ : p ∣ 2 ^ d - 1) (j : ℕ) :
    (odometerStep p M d)^[j] 0 = (((2 ^ (d * j) - 1) / p : ℕ) : ZMod (p ^ M)) := by
  rw [← odometerStepNat_iterate_zero hp hΔ j]
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, odometerStep_natCast_eq]

/-- Exact Wave L27 closed form via `mod p^(M + 1)`:
`T_d^[j](0) = ((2^(d * j) % p^(M + 1) - 1) / p : ZMod (p ^ M))`. -/
theorem odometerStep_iterate_zero_mod_succ {p M d : ℕ} (hp : 1 < p) (hΔ : p ∣ 2 ^ d - 1) (j : ℕ) :
    (odometerStep p M d)^[j] 0 =
      ((((2 ^ (d * j) % p ^ (M + 1)) - 1) / p : ℕ) : ZMod (p ^ M)) := by
  rw [odometerStep_iterate_zero (by omega : 0 < p) hΔ j]
  set q : ℕ := (2 ^ (d * j) - 1) / p
  have hq_mul : p * q = 2 ^ (d * j) - 1 := Nat.mul_div_cancel' (dvd_two_pow_mul_sub_one hΔ j)
  have h1 : 1 ≤ 2 ^ (d * j) := Nat.one_le_two_pow
  have hpow_eq : 2 ^ (d * j) = 1 + p * q := by omega
  have hpM_pos : 0 < p ^ M := pow_pos (by omega) M
  have hmod_lt : q % p ^ M < p ^ M := Nat.mod_lt q hpM_pos
  have hdecomp : 2 ^ (d * j) = (1 + p * (q % p ^ M)) + (q / p ^ M) * p ^ (M + 1) := by
    have hdm := Nat.div_add_mod q (p ^ M)
    rw [hpow_eq, pow_succ']
    calc 1 + p * q = 1 + p * (p ^ M * (q / p ^ M) + q % p ^ M) := by rw [hdm]
      _ = (1 + p * (q % p ^ M)) + (q / p ^ M) * (p * p ^ M) := by ring
  have hlt : 1 + p * (q % p ^ M) < p ^ (M + 1) := by rw [pow_succ']; nlinarith
  have hmod : 2 ^ (d * j) % p ^ (M + 1) = 1 + p * (q % p ^ M) := by
    rw [hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  rw [hmod, show 1 + p * (q % p ^ M) - 1 = p * (q % p ^ M) by omega,
      Nat.mul_div_cancel_left _ (by omega : 0 < p), ZMod.natCast_mod]

/-- General affine iterate formula from an arbitrary starting point `v : ZMod (p ^ M)`. -/
theorem odometerStep_iterate_eq (p M d j : ℕ) (v : ZMod (p ^ M)) :
    (odometerStep p M d)^[j] v =
      (2 : ZMod (p ^ M)) ^ (d * j) * v + (odometerStep p M d)^[j] 0 := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    unfold odometerStep affineShiftMod
    rw [Nat.mul_succ, pow_add]
    ring

/-- Projection equivariance of `odometerStep` iterates under `ZMod.castHom`. -/
theorem odometerStep_iterate_castHom {p r M : ℕ} (hrM : r ≤ M) (d j : ℕ) (v : ZMod (p ^ M)) :
    ZMod.castHom (Nat.pow_dvd_pow p hrM) (ZMod (p ^ r)) ((odometerStep p M d)^[j] v) =
      (odometerStep p r d)^[j] (ZMod.castHom (Nat.pow_dvd_pow p hrM) (ZMod (p ^ r)) v) := by
  set red : ZMod (p ^ M) →+* ZMod (p ^ r) := ZMod.castHom (Nat.pow_dvd_pow p hrM) (ZMod (p ^ r))
  induction j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    unfold odometerStep affineShiftMod
    rw [map_add, map_mul, map_pow, map_ofNat, map_natCast]

/-! ## 2. General Odd-Prime LTE & Hull-Dobell Full Period `p^M` -/

/-- Odd-prime binomial lifting step: for `p` odd prime, `m ≥ 1`, and `p ∤ c`,
`(1 + c * p^m)^p = 1 + c' * p^(m+1)` for some `c'` with `p ∤ c'`. -/
private lemma odd_prime_lift_one_step {p m c : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 1 ≤ m) (hc : ¬ p ∣ c) :
    ∃ c' : ℕ, (1 + c * p ^ m) ^ p = 1 + c' * p ^ (m + 1) ∧ ¬ p ∣ c' := by
  have hp2 : 2 ≤ p := hp.two_le
  have hbin : (1 + c * p ^ m) ^ p =
      ∑ j ∈ Finset.range (p + 1), (c * p ^ m) ^ j * Nat.choose p j := by
    simpa [add_comm] using add_pow (c * p ^ m) 1 p
  have hsplit : ∑ j ∈ Finset.range (p + 1), (c * p ^ m) ^ j * Nat.choose p j =
      1 + c * p ^ (m + 1) +
        ∑ j ∈ Finset.Ico 2 (p + 1), (c * p ^ m) ^ j * Nat.choose p j := by
    have hu : Finset.range 2 ∪ Finset.Ico 2 (p + 1) = Finset.range (p + 1) := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hd : Disjoint (Finset.range 2) (Finset.Ico 2 (p + 1)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [← hu, Finset.sum_union hd, show Finset.range 2 = {0, 1} by decide,
        Finset.sum_pair (by decide)]
    simp only [pow_zero, Nat.choose_zero_right, mul_one, Nat.choose_one_right, pow_succ]
    ring
  have hdvd_tail : p ^ (m + 2) ∣
      ∑ j ∈ Finset.Ico 2 (p + 1), (c * p ^ m) ^ j * Nat.choose p j := by
    refine Finset.dvd_sum fun j hj => ?_
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    by_cases hjeq : j = 2
    · subst hjeq
      have hch : 2 * Nat.choose p 2 = p * (p - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (dvd_mul_of_dvd_right
          (even_iff_two_dvd.mp (Nat.even_iff.mpr (by omega))) p)
      have hcop : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.le_of_dvd (by decide) hd; omega
      rcases hcop.dvd_of_dvd_mul_left ⟨p - 1, hch⟩ with ⟨t, ht⟩
      refine ⟨c ^ 2 * p ^ (m - 1) * t, ?_⟩
      have hexp : m * 2 + 1 = (m + 2) + (m - 1) := by omega
      calc (c * p ^ m) ^ 2 * Nat.choose p 2
          = c ^ 2 * (p ^ m) ^ 2 * (p * t) := by rw [ht]; ring
        _ = c ^ 2 * p ^ (m * 2 + 1) * t := by rw [← pow_mul]; ring
        _ = p ^ (m + 2) * (c ^ 2 * p ^ (m - 1) * t) := by rw [hexp, pow_add]; ring
    · have hj3 : 3 ≤ j := by omega
      have hexp : m + 2 ≤ m * j := by nlinarith
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.pow_dvd_pow p hexp) _) _
  rcases hdvd_tail with ⟨t, ht⟩
  refine ⟨c + p * t, ?_, ?_⟩
  · rw [hbin, hsplit, ht]
    rw [show p ^ (m + 2) = p * p ^ (m + 1) by rw [pow_succ']]
    ring
  · intro ⟨s, hs⟩
    exact hc ⟨s - t, by
      have : p * t ≤ c + p * t := Nat.le_add_left _ _
      have : p * t ≤ p * s := by omega
      have hts : t ≤ s := Nat.le_of_mul_le_mul_left this hp.pos
      calc c = p * s - p * t := by omega
        _ = p * (s - t) := (Nat.mul_sub_left_distrib p s t).symm⟩

/-- General odd-prime LTE lifting for all `k : ℕ`:
for `p` odd prime, `p ∣ 2 ^ d - 1`, and `¬ p ^ 2 ∣ 2 ^ d - 1`,
`2 ^ (d * p ^ k) = 1 + c_k * p ^ (k + 1)` with `¬ p ∣ c_k`. -/
theorem odd_prime_lte_two_pow_mul_pow {p d k : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hΔ : p ∣ 2 ^ d - 1) (hnW : ¬ p ^ 2 ∣ 2 ^ d - 1) :
    ∃ c_k : ℕ, 2 ^ (d * p ^ k) = 1 + c_k * p ^ (k + 1) ∧ ¬ p ∣ c_k := by
  induction k with
  | zero =>
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    refine ⟨(2 ^ d - 1) / p, ?_, ?_⟩
    · have hm := Nat.mul_div_cancel' hΔ; rw [mul_comm] at hm
      rw [show (1 : ℕ) + ((2 ^ d - 1) / p) * (p ^ (0 + 1)) = 1 + (2 ^ d - 1) / p * p by simp, hm]
      simp only [pow_zero, mul_one]; omega
    · intro ⟨t, ht⟩; apply hnW; refine ⟨t, ?_⟩
      have hm := Nat.mul_div_cancel' hΔ; rw [ht] at hm
      rw [← hm]; ring
  | succ m ih =>
    rcases ih with ⟨c_m, heq, hndvd⟩
    rcases odd_prime_lift_one_step hp hp_odd (by omega : 1 ≤ m + 1) hndvd with ⟨c', heq', hndvd'⟩
    refine ⟨c', ?_, hndvd'⟩
    calc 2 ^ (d * p ^ (m + 1)) = (2 ^ (d * p ^ m)) ^ p := by
          rw [pow_succ, ← mul_assoc, pow_mul]
      _ = (1 + c_m * p ^ (m + 1)) ^ p := by rw [heq]
      _ = 1 + c' * p ^ (m + 2) := heq'

/-- Exact `p`-adic valuation via LTE for every non-Wieferich `(p, d)` and every `k : ℕ`:
`padicValNat p (2 ^ (d * p ^ k) - 1) = k + 1`. -/
theorem odd_prime_padicValNat_two_pow_mul_pow {p d k : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hΔ : p ∣ 2 ^ d - 1) (hnW : ¬ p ^ 2 ∣ 2 ^ d - 1) :
    padicValNat p (2 ^ (d * p ^ k) - 1) = k + 1 := by
  rcases odd_prime_lte_two_pow_mul_pow (k := k) hp hp_odd hΔ hnW with ⟨c_k, heq, hndvd⟩
  have hsub : 2 ^ (d * p ^ k) - 1 = c_k * p ^ (k + 1) := by omega
  have hc0 : c_k ≠ 0 := fun hz => hndvd (hz ▸ dvd_zero p)
  have hpk0 : p ^ (k + 1) ≠ 0 := (pow_pos hp.pos (k + 1)).ne'
  have : Fact p.Prime := ⟨hp⟩
  rw [hsub, Nat.padicValNat_def, ← Nat.factorization_def _ hp, Nat.factorization_mul hc0 hpk0,
      Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add,
      Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]

/-- Exact multiplicative order `orderOf ((2 : ZMod (p ^ (M + 1))) ^ d) = p ^ M` for every
odd prime `p`, every `M ≥ 1`, and every non-Wieferich `d` (`p ∣ 2^d - 1`, `¬ p^2 ∣ 2^d - 1`). -/
theorem orderOf_two_pow_d_mod_prime_pow_succ {p M d : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M)
    (hΔ : p ∣ 2 ^ d - 1) (hnW : ¬ p ^ 2 ∣ 2 ^ d - 1) :
    orderOf ((2 : ZMod (p ^ (M + 1))) ^ d) = p ^ M := by
  have h1_pow : ((2 : ZMod (p ^ (M + 1))) ^ d) ^ (p ^ M) = 1 := by
    rcases odd_prime_lte_two_pow_mul_pow (k := M) hp hp_odd hΔ hnW with ⟨c_M, heq, _⟩
    rw [← pow_mul]
    have hcast := congrArg (fun n : ℕ => (n : ZMod (p ^ (M + 1)))) heq
    simpa [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using hcast
  have hdvd : orderOf ((2 : ZMod (p ^ (M + 1))) ^ d) ∣ p ^ M :=
    orderOf_dvd_iff_pow_eq_one.mpr h1_pow
  rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨j, hjM, hjeq⟩
  by_cases hj : j = M
  · simpa [hj] using hjeq
  · exfalso
    have hj_le : j ≤ M - 1 := by omega
    have hdiv_pred : orderOf ((2 : ZMod (p ^ (M + 1))) ^ d) ∣ p ^ (M - 1) := by
      rw [hjeq]; exact Nat.pow_dvd_pow p hj_le
    have hpred_one : ((2 : ZMod (p ^ (M + 1))) ^ d) ^ (p ^ (M - 1)) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hdiv_pred
    rw [← pow_mul] at hpred_one
    rcases odd_prime_lte_two_pow_mul_pow (k := M - 1) hp hp_odd hΔ hnW with ⟨c, heq, hndvd⟩
    have hsub_eq : M - 1 + 1 = M := by omega
    rw [hsub_eq] at heq
    have hcast : (1 + c * p ^ M : ℕ) ≡ 1 [MOD p ^ (M + 1)] := by
      rw [← heq]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa [Nat.cast_pow, Nat.cast_ofNat] using hpred_one)
    rcases Nat.modEq_iff_dvd.mp hcast.symm with ⟨t, ht⟩
    have hdt : p ^ (M + 1) ∣ c * p ^ M := by
      exact Int.natCast_dvd_natCast.mp ⟨t, by push_cast at ht ⊢; linarith⟩
    rcases hdt with ⟨s, hs⟩
    apply hndvd
    refine ⟨s, mul_right_cancel₀ (pow_pos hp.pos M).ne' ?_⟩
    rw [pow_succ'] at hs
    linarith

/-- **Part A (Hull-Dobell / LTE Full Period `p^M`):**
For every odd prime `p`, every `M ≥ 1`, every non-Wieferich `d` (`p ∣ 2^d - 1`, `¬ p^2 ∣ 2^d - 1`),
and every starting point `v : ZMod (p ^ M)`, the map `j ↦ T_d^[j](v)` is a bijection
`Fin (p ^ M) → ZMod (p ^ M)` and satisfies exact period closure `T_d^[p ^ M](v) = v`. -/
theorem odometerStep_full_period_bijective {p M d : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M)
    (hΔ : p ∣ 2 ^ d - 1) (hnW : ¬ p ^ 2 ∣ 2 ^ d - 1) (v : ZMod (p ^ M)) :
    Function.Bijective (fun j : Fin (p ^ M) => (odometerStep p M d)^[j.1] v) ∧
      (odometerStep p M d)^[p ^ M] v = v := by
  have : NeZero (p ^ M) := ⟨(pow_pos hp.pos M).ne'⟩
  have hord := orderOf_two_pow_d_mod_prime_pow_succ hp hp_odd hM hΔ hnW
  have hord_dvd_succ := hord
  have hcop : Nat.Coprime 2 (p ^ (M + 1)) := Nat.Coprime.pow_right (M + 1)
    (hp.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega).symm
  have hpow_period : (2 : ZMod (p ^ M)) ^ (d * p ^ M) = 1 := by
    have h1 : ((2 : ZMod (p ^ (M + 1))) ^ d) ^ (p ^ M) = 1 := hord_dvd_succ ▸ pow_orderOf_eq_one _
    rw [← pow_mul] at h1
    let red : ZMod (p ^ (M + 1)) →+* ZMod (p ^ M) :=
      ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ M)) (ZMod (p ^ M))
    simpa [map_pow, map_ofNat] using congrArg red h1
  have hzero_period : (odometerStep p M d)^[p ^ M] 0 = 0 := by
    rw [odometerStep_iterate_zero hp.pos hΔ (p ^ M)]
    rcases odd_prime_lte_two_pow_mul_pow (k := M) hp hp_odd hΔ hnW with ⟨c_M, heq, _⟩
    have hsub : (2 ^ (d * p ^ M) - 1) / p = c_M * p ^ M := by
      have h1 : 2 ^ (d * p ^ M) - 1 = p * (c_M * p ^ M) := by
        rw [heq, Nat.add_sub_cancel_left, pow_succ']; ring
      rw [h1, Nat.mul_div_cancel_left _ hp.pos]
    rw [hsub, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have hperiod : (odometerStep p M d)^[p ^ M] v = v := by
    rw [odometerStep_iterate_eq, hpow_period, hzero_period, one_mul, add_zero]
  -- Injectivity from `0` implies injectivity from any `v` via period-shift bijectivity.
  have hzero_inj : Function.Injective (fun j : Fin (p ^ M) => (odometerStep p M d)^[j.1] 0) := by
    have hord_le : ∀ i j : ℕ, i ≤ j → j < p ^ M →
        (odometerStep p M d)^[i] 0 = (odometerStep p M d)^[j] 0 → i = j := by
      intro i j hij hj heq
      rw [odometerStep_iterate_zero hp.pos hΔ i, odometerStep_iterate_zero hp.pos hΔ j] at heq
      have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp heq
      set qi := (2 ^ (d * i) - 1) / p
      set qj := (2 ^ (d * j) - 1) / p
      have hqi : p * qi = 2 ^ (d * i) - 1 := Nat.mul_div_cancel' (dvd_two_pow_mul_sub_one hΔ i)
      have hqj : p * qj = 2 ^ (d * j) - 1 := Nat.mul_div_cancel' (dvd_two_pow_mul_sub_one hΔ j)
      have h1i : 1 ≤ 2 ^ (d * i) := Nat.one_le_two_pow
      have h1j : 1 ≤ 2 ^ (d * j) := Nat.one_le_two_pow
      rcases Nat.modEq_iff_dvd.mp hmod with ⟨t, ht⟩
      have hdiff_eq : (2 ^ (d * j) : ℤ) - (2 ^ (d * i) : ℤ) = (p ^ (M + 1) : ℤ) * t := by
        have hp_mul : (p : ℤ) * ((qj : ℤ) - (qi : ℤ)) = (p : ℤ) * ((p : ℤ) ^ M * t) := by
          rw [ht]; push_cast; ring
        have hqiZ : (p : ℤ) * (qi : ℤ) = (2 ^ (d * i) : ℤ) - 1 := by
          have : p * qi + 1 = 2 ^ (d * i) := by omega
          have hz : ((p * qi + 1 : ℕ) : ℤ) = ((2 ^ (d * i) : ℕ) : ℤ) := congrArg Nat.cast this
          push_cast at hz; linarith
        have hqjZ : (p : ℤ) * (qj : ℤ) = (2 ^ (d * j) : ℤ) - 1 := by
          have : p * qj + 1 = 2 ^ (d * j) := by omega
          have hz : ((p * qj + 1 : ℕ) : ℤ) = ((2 ^ (d * j) : ℕ) : ℤ) := congrArg Nat.cast this
          push_cast at hz; linarith
        rw [pow_succ']; linarith
      have hfactor : 2 ^ (d * i) * (2 ^ (d * (j - i)) - 1) ≡ 0 [MOD p ^ (M + 1)] := by
        rw [Nat.modEq_iff_dvd]
        refine ⟨-t, ?_⟩
        have hge : 1 ≤ 2 ^ (d * (j - i)) := Nat.one_le_two_pow
        have hadd : d * i + d * (j - i) = d * j := by rw [← Nat.mul_add, Nat.add_sub_of_le hij]
        have hcast : (2 ^ (d * i) * (2 ^ (d * (j - i)) - 1) : ℕ) =
            2 ^ (d * j) - 2 ^ (d * i) := by
          rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, hadd]
        have hpow_le : 2 ^ (d * i) ≤ 2 ^ (d * j) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left d hij)
        rw [hcast, Nat.cast_sub hpow_le]; push_cast; linarith
      have hpdvd : p ^ (M + 1) ∣ 2 ^ (d * i) * (2 ^ (d * (j - i)) - 1) :=
        Int.natCast_dvd_natCast.mp (by
          rcases Nat.modEq_iff_dvd.mp hfactor.symm with ⟨s, hs⟩
          exact ⟨s, by push_cast at hs ⊢; linarith⟩)
      have hcop_pow : Nat.Coprime (p ^ (M + 1)) (2 ^ (d * i)) :=
        (hcop.pow_left (d * i)).symm
      have hdvd_sub : p ^ (M + 1) ∣ 2 ^ (d * (j - i)) - 1 :=
        hcop_pow.dvd_of_dvd_mul_left hpdvd
      have hpow_one : ((2 : ZMod (p ^ (M + 1))) ^ d) ^ (j - i) = 1 := by
        rw [← pow_mul]
        rcases hdvd_sub with ⟨s, hs⟩
        have hge : 1 ≤ 2 ^ (d * (j - i)) := Nat.one_le_two_pow
        have heq_nat : 2 ^ (d * (j - i)) = 1 + p ^ (M + 1) * s := by omega
        have hc := congrArg (fun n : ℕ => (n : ZMod (p ^ (M + 1)))) heq_nat
        simpa [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using hc
      have hdiv_ji : p ^ M ∣ j - i := hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hpow_one
      by_cases hji : j - i = 0
      · omega
      · exfalso
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hji) hdiv_ji
        omega
    intro i j heq
    apply Fin.ext
    rcases le_total i.1 j.1 with hle | hle
    · exact hord_le i.1 j.1 hle j.2 heq
    · exact (hord_le j.1 i.1 hle i.2 heq.symm).symm
  have hzero_bij : Function.Bijective (fun j : Fin (p ^ M) => (odometerStep p M d)^[j.1] 0) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hzero_inj, by simp [Fintype.card_fin, ZMod.card]⟩
  obtain ⟨j₀, hj₀⟩ := hzero_bij.surjective v
  have hshift_inj : Function.Injective (fun j : Fin (p ^ M) => (odometerStep p M d)^[j.1] v) := by
    intro a b hab
    have hmod_eq : ∀ k : ℕ, (odometerStep p M d)^[k] 0 = (odometerStep p M d)^[k % p ^ M] 0 := by
      intro k; conv_lhs => rw [← Nat.div_add_mod k (p ^ M), add_comm]
      rw [Function.iterate_add_apply]
      have hper_k : ∀ q : ℕ, (odometerStep p M d)^[p ^ M * q] 0 = 0 := fun q => by
        induction q with
        | zero => simp
        | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, hzero_period, ih]
      rw [hper_k]
    have ha : (odometerStep p M d)^[a.1] v = (odometerStep p M d)^[(a.1 + j₀.1) % p ^ M] 0 := by
      rw [← hj₀, ← Function.iterate_add_apply, hmod_eq]
    have hb : (odometerStep p M d)^[b.1] v = (odometerStep p M d)^[(b.1 + j₀.1) % p ^ M] 0 := by
      rw [← hj₀, ← Function.iterate_add_apply, hmod_eq]
    have hfin := hzero_inj (show (odometerStep p M d)^[(⟨(a.1 + j₀.1) % p ^ M,
        Nat.mod_lt _ (pow_pos hp.pos M)⟩ : Fin (p ^ M)).1] 0 =
        (odometerStep p M d)^[(⟨(b.1 + j₀.1) % p ^ M,
        Nat.mod_lt _ (pow_pos hp.pos M)⟩ : Fin (p ^ M)).1] 0 from ha.symm.trans (hab.trans hb))
    have hm : (a.1 + j₀.1) % p ^ M = (b.1 + j₀.1) % p ^ M := congrArg Fin.val hfin
    apply Fin.ext
    simpa [Nat.ModEq, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] using
      Nat.ModEq.add_right_cancel' j₀.1 (show a.1 + j₀.1 ≡ b.1 + j₀.1 [MOD p ^ M] from hm)
  exact ⟨(Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hshift_inj, by simp [Fintype.card_fin, ZMod.card]⟩, hperiod⟩

/-- Unconditional certification of `p = 3, d = 2` (`T_2(v) = 4v + 1`) full period `3^M`
for every `M ≥ 1`, reusing `TwoPowOrderModThreePowLTEBase` directly. -/
theorem certified_p3_d2_full_period {M : ℕ} (hM : 1 ≤ M) (v : ZMod (3 ^ M)) :
    padicValNat 3 (2 ^ (2 * 3 ^ (M - 1)) - 1) = M ∧
      orderOf ((2 : ZMod (3 ^ (M + 1))) ^ 2) = 3 ^ M ∧
      Function.Bijective (fun j : Fin (3 ^ M) => (odometerStep 3 M 2)^[j.1] v) ∧
      (odometerStep 3 M 2)^[3 ^ M] v = v := by
  have hval := padicValNat_three_two_pow_period hM
  have hord := orderOf_two_pow_d_mod_prime_pow_succ (p := 3) (M := M) (d := 2) (by decide) (by decide) hM (by decide) (by decide)
  have hfull := odometerStep_full_period_bijective (p := 3) (M := M) (d := 2) (by decide) (by decide) hM (by decide) (by decide) v
  exact ⟨hval, hord, hfull.1, hfull.2⟩

/-- Unconditional certification of `p = 5, d = 4` (`T_4(v) = 16v + 3`) full period `5^M`
for every `M ≥ 1`. -/
theorem certified_p5_d4_full_period {M : ℕ} (hM : 1 ≤ M) (v : ZMod (5 ^ M)) :
    padicValNat 5 (2 ^ (4 * 5 ^ (M - 1)) - 1) = M ∧
      orderOf ((2 : ZMod (5 ^ (M + 1))) ^ 4) = 5 ^ M ∧
      Function.Bijective (fun j : Fin (5 ^ M) => (odometerStep 5 M 4)^[j.1] v) ∧
      (odometerStep 5 M 4)^[5 ^ M] v = v := by
  have hval := odd_prime_padicValNat_two_pow_mul_pow (p := 5) (d := 4) (k := M - 1) (by decide) (by decide) (by decide) (by decide)
  rw [Nat.sub_add_cancel hM] at hval
  have hord := orderOf_two_pow_d_mod_prime_pow_succ (p := 5) (M := M) (d := 4) (by decide) (by decide) hM (by decide) (by decide)
  have hfull := odometerStep_full_period_bijective (p := 5) (M := M) (d := 4) (by decide) (by decide) hM (by decide) (by decide) v
  exact ⟨hval, hord, hfull.1, hfull.2⟩

/-! ## 3. Exact `p^r`-Transversal Equidistribution & Unit-to-All Cold-Run Bound -/

/-- **Exact `p^r`-transversal covering:** for every `1 ≤ r ≤ M` and every starting point
`v : ZMod (p ^ M)`, the length-`p^r` window `{T_d^[j](v) | j < p^r}` hits every residue class
modulo `p^r` exact once. -/
theorem odometerStep_pr_transversal_bijective {p r M d : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hr : 1 ≤ r) (hrM : r ≤ M)
    (hΔ : p ∣ 2 ^ d - 1) (hnW : ¬ p ^ 2 ∣ 2 ^ d - 1) (v : ZMod (p ^ M)) :
    Function.Bijective (fun j : Fin (p ^ r) =>
      ZMod.castHom (Nat.pow_dvd_pow p hrM) (ZMod (p ^ r)) ((odometerStep p M d)^[j.1] v)) := by
  have hrew : (fun j : Fin (p ^ r) =>
      ZMod.castHom (Nat.pow_dvd_pow p hrM) (ZMod (p ^ r)) ((odometerStep p M d)^[j.1] v)) =
      (fun j : Fin (p ^ r) =>
        (odometerStep p r d)^[j.1] (ZMod.castHom (Nat.pow_dvd_pow p hrM) (ZMod (p ^ r)) v)) :=
    funext fun j => odometerStep_iterate_castHom hrM d j.1 v
  rw [hrew]
  exact (odometerStep_full_period_bijective hp hp_odd hr hΔ hnW _).1

/-- Exact `r = 1` block counts: every consecutive length-`p` window along any `T_d`-orbit hits
`0 mod p` exact once and hits units (`val % p ≠ 0`) exact `p - 1` times. -/
theorem odometerStep_block_p_counts {p M d : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M)
    (hΔ : p ∣ 2 ^ d - 1) (hnW : ¬ p ^ 2 ∣ 2 ^ d - 1) (v : ZMod (p ^ M)) :
    odometerZeroCount p M d v p = 1 ∧ odometerUnitCount p M d v p = p - 1 := by
  have : NeZero (p ^ M) := ⟨(pow_pos hp.pos M).ne'⟩
  have hbij : Function.Bijective (fun j : Fin p =>
      ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p) ((odometerStep p M d)^[j.1] v)) := by
    have h := odometerStep_pr_transversal_bijective hp hp_odd (r := 1) le_rfl hM hΔ hnW v
    let e₁ : Fin p ≃ Fin (p ^ 1) := finCongr (pow_one p).symm
    let e₂ : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
    have hcomp : (fun j : Fin p =>
        ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p) ((odometerStep p M d)^[j.1] v)) =
        e₂ ∘ (fun j : Fin (p ^ 1) =>
          ZMod.castHom (Nat.pow_dvd_pow p hM) (ZMod (p ^ 1)) ((odometerStep p M d)^[j.1] v)) ∘ e₁ :=
      funext fun j => by
        simp only [Function.comp_def, e₁, e₂, finCongr_apply, Fin.val_cast]
        have heq_hom : (ZMod.ringEquivCongr (pow_one p)).toRingHom.comp
            (ZMod.castHom (Nat.pow_dvd_pow p hM) (ZMod (p ^ 1))) =
            ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p) :=
          Subsingleton.elim _ _
        exact (congrArg (fun f : ZMod (p ^ M) →+* ZMod p => f ((odometerStep p M d)^[j.1] v)) heq_hom).symm
    rw [hcomp]
    exact e₂.bijective.comp (h.comp e₁.bijective)
  have hzero_iff : ∀ j : ℕ, ((odometerStep p M d)^[j] v).val % p = 0 ↔
      ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p) ((odometerStep p M d)^[j] v) = 0 := by
    intro j
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  have hzero_eq : odometerZeroCount p M d v p = 1 := by
    obtain ⟨j₀, hj₀⟩ := hbij.surjective 0
    have hfilt : (Finset.range p).filter (fun j => ((odometerStep p M d)^[j] v).val % p = 0) =
        {j₀.1} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hz⟩
        have h1 := (hzero_iff j).mp hz
        exact congrArg Fin.val (hbij.injective (a₁ := ⟨j, hj⟩) (a₂ := j₀) (h1.trans hj₀.symm))
      · rintro rfl
        exact ⟨j₀.2, (hzero_iff j₀.1).mpr hj₀⟩
    unfold odometerZeroCount; rw [hfilt, Finset.card_singleton]
  have hpart : odometerZeroCount p M d v p + odometerUnitCount p M d v p = p := by
    unfold odometerZeroCount odometerUnitCount
    have := Finset.card_filter_add_card_filter_not
      (s := Finset.range p) (p := fun j => ((odometerStep p M d)^[j] v).val % p = 0)
    simpa [Finset.card_range] using this
  exact ⟨hzero_eq, by omega⟩

private lemma odometerZeroCount_add {p M d : ℕ} (v : ZMod (p ^ M)) (a b : ℕ) :
    odometerZeroCount p M d v (a + b) =
      odometerZeroCount p M d v a + odometerZeroCount p M d ((odometerStep p M d)^[a] v) b := by
  unfold odometerZeroCount
  have hu : Finset.range (a + b) = Finset.range a ∪ (Finset.range b).image (fun j => a + j) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hx
      by_cases hxa : x < a
      · exact Or.inl hxa
      · exact Or.inr ⟨x - a, by omega, by omega⟩
    · rintro (h | ⟨j, hj, rfl⟩) <;> omega
  rw [hu, Finset.filter_union, Finset.card_union_of_disjoint]
  · congr 1
    rw [Finset.filter_image, Finset.card_image_of_injective _ (add_right_injective a)]
    congr 1; ext j
    simp only [Finset.mem_filter, ← Function.iterate_add_apply, add_comm a j]
  · rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at h1 h2
    rcases h2.1 with ⟨k, _, rfl⟩; omega

private lemma odometerZeroCount_mul_p {p M d : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M)
    (hΔ : p ∣ 2 ^ d - 1) (hnW : ¬ p ^ 2 ∣ 2 ^ d - 1) (v : ZMod (p ^ M)) (q : ℕ) :
    odometerZeroCount p M d v (q * p) = q := by
  induction q with
  | zero => simp [odometerZeroCount]
  | succ k ih =>
    rw [Nat.succ_mul, odometerZeroCount_add, ih,
        (odometerStep_block_p_counts hp hp_odd hM hΔ hnW _).1]

private lemma odometerZeroCount_mono {p M d : ℕ} (v : ZMod (p ^ M)) {a b : ℕ} (hab : a ≤ b) :
    odometerZeroCount p M d v a ≤ odometerZeroCount p M d v b :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))

/-- **Exact unit-to-all cold-run bound:**
Along any consecutive length-`J` segment of any `T_d`-orbit starting at `v : ZMod (p ^ M)`,
if at most `J_u` steps are units in `(ℤ / p^M ℤ)^×`, then
`(p - 1) * J ≤ p * J_u + (p - 1)`, and hence
`J ≤ J_u + (J_u + p - 2) / (p - 1) + 1` (matching Wave L27's `J_u + ceil(J_u / (p - 1)) + 1`). -/
theorem odometerStep_unit_to_all_cold_run_bound {p M d : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M)
    (hΔ : p ∣ 2 ^ d - 1) (hnW : ¬ p ^ 2 ∣ 2 ^ d - 1)
    (v : ZMod (p ^ M)) {J J_u : ℕ} (hJu : odometerUnitCount p M d v J ≤ J_u) :
    (p - 1) * J ≤ p * J_u + (p - 1) ∧
      J ≤ J_u + (J_u + p - 2) / (p - 1) + 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpart : odometerZeroCount p M d v J + odometerUnitCount p M d v J = J := by
    unfold odometerZeroCount odometerUnitCount
    have := Finset.card_filter_add_card_filter_not
      (s := Finset.range J) (p := fun j => ((odometerStep p M d)^[j] v).val % p = 0)
    simpa [Finset.card_range] using this
  set q : ℕ := J / p
  set s : ℕ := J % p
  have hs_lt : s < p := Nat.mod_lt J hp.pos
  have hJ_eq : J = q * p + s := by dsimp [q, s]; linarith [Nat.div_add_mod J p]
  have hlin : (p - 1) * J ≤ p * J_u + (p - 1) := by
    by_cases hs0 : s = 0
    · have hJqp : J = q * p := by omega
      have hz : odometerZeroCount p M d v J = q := by
        rw [hJqp, odometerZeroCount_mul_p hp hp_odd hM hΔ hnW]
      have hu : q * (p - 1) ≤ J_u := by
        have : odometerUnitCount p M d v J = q * (p - 1) := by
          have hqp : q ≤ q * p := Nat.le_mul_of_pos_right q hp.pos
          have hsub : q * p - q = q * (p - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
          have : q + odometerUnitCount p M d v J = q * p := by
            linarith [hpart, hz, hJqp]
          omega
        omega
      calc (p - 1) * J = (p - 1) * (q * p) := by rw [hJqp]
        _ = p * (q * (p - 1)) := by ring
        _ ≤ p * J_u := Nat.mul_le_mul_left p hu
        _ ≤ p * J_u + (p - 1) := Nat.le_add_right _ _
    · have hz_le : odometerZeroCount p M d v J ≤ q + 1 := by
        have hle1 : odometerZeroCount p M d v J ≤ odometerZeroCount p M d v ((q + 1) * p) :=
          odometerZeroCount_mono v (by rw [hJ_eq, Nat.succ_mul]; omega)
        rwa [odometerZeroCount_mul_p hp hp_odd hM hΔ hnW] at hle1
      have hJ_le : J ≤ J_u + q + 1 := by omega
      have hcalc : (p - 1) * J ≤ p * J_u + (p - 1) := by
        have hu_ge : q * (p - 1) + (s - 1) ≤ J_u := by
          have : q * p + s ≤ J_u + q + 1 := by omega
          have hqp : q ≤ q * p := Nat.le_mul_of_pos_right q hp.pos
          have hsub : q * p - q = q * (p - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
          omega
        have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
        have hl : (p - 1) * J = p * (q * (p - 1)) + (p - 1) * s := by
          rw [hJ_eq]; ring
        have hr : p * (q * (p - 1) + (s - 1)) + (p - 1) =
            p * (q * (p - 1)) + (p - 1) * s + (s - 1) := by
          have hp1 : 1 ≤ p := by omega
          zify [hp1, hs1]; ring
        nlinarith [Nat.mul_le_mul_left p hu_ge]
      exact hcalc
  have hceil : J ≤ J_u + (J_u + p - 2) / (p - 1) + 1 := by
    have hpm1_pos : 0 < p - 1 := by omega
    have hdiv_ge : J_u ≤ ((J_u + p - 2) / (p - 1)) * (p - 1) := by
      have hdm := Nat.div_add_mod (J_u + p - 2) (p - 1)
      have hmod := Nat.mod_lt (J_u + p - 2) hpm1_pos
      have hmul_comm : (p - 1) * ((J_u + p - 2) / (p - 1)) =
          ((J_u + p - 2) / (p - 1)) * (p - 1) := mul_comm _ _
      omega
    have hmul : (p - 1) * J ≤ (p - 1) * (J_u + (J_u + p - 2) / (p - 1) + 1) := by
      have hpJu : p * J_u = (p - 1) * J_u + J_u := by
        calc p * J_u = ((p - 1) + 1) * J_u := by congr 1; omega
          _ = (p - 1) * J_u + J_u := by rw [Nat.add_mul, one_mul]
      calc (p - 1) * J ≤ p * J_u + (p - 1) := hlin
        _ = (p - 1) * J_u + J_u + (p - 1) := by rw [hpJu]
        _ ≤ (p - 1) * J_u + ((J_u + p - 2) / (p - 1)) * (p - 1) + (p - 1) := by omega
        _ = (p - 1) * (J_u + (J_u + p - 2) / (p - 1) + 1) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hpm1_pos
  exact ⟨hlin, hceil⟩

end CollatzAnalytic.KrasikovFullPeriodOdometerColdRunEscapeBase

-- APAF Bioinformatics | KrasikovFullPeriodOdometerColdRunEscapeBase.lean | Approved | 2026-12-27
