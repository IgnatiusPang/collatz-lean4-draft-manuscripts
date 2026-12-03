/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import CollatzAnalytic.TwoLogMeasureSharp

/-!
# Track `R2.1`: `p`-Adic Prime Growth of `2^S - 3^A` via Dyadic Towers & Effective Padé `κ = 14`

Targets Wall 1 (`P^+(2^S - 3^A) → ∞` as `S → ∞`):

1. **Unconditional `{2, 3}`-Coprimality (`two_pow_sub_three_pow_coprime_six`,
   `padicValNat_two_pow_sub_three_pow_zero`):**
   Every `2^S - 3^A` (`1 ≤ S`, `1 ≤ A`, `3^A < 2^S`) is coprime to `2` and `3`, with zero
   `2`-adic and `3`-adic valuation, so every prime divisor satisfies `5 ≤ p`.
2. **Modular Order Constraints (`prime_dvd_two_pow_sub_three_pow_zmod`,
   `prime_dvd_two_pow_sub_three_pow_diff`):**
   Any prime `p ≥ 5` dividing `2^S - 3^A` forces `(2 : ZMod p)^S = (3 : ZMod p)^A`, and two hits
   collapse to `(2 : ZMod p)^(S₁ - S₂) = (3 : ZMod p)^(A₁ - A₂)`.
3. **Unconditional Dyadic-Tower Unbounded Primes (`dyadic_tower_distinct_primes_ge`,
   `unconditional_unbounded_prime_divisors`):**
   Algebraic splits `2^(2k) - 3^(2m) = (2^k - 3^m)(2^k + 3^m)` yield coprime factors (`+` factor
   odd `≥ 5`), proving `(2^(2^r * k) - 3^(2^r * m)).primeFactors.card ≥ r` unconditionally for
   all `r` (`∀ B, ∃ S A q, q.Prime ∧ B < q ∧ q ∣ 2^S - 3^A`).
4. **Effective Bugeaud–Laurent + Padé `κ = 14` Bridge (`bugeaud_laurent_pade14_gpf_tendsto_atTop`):**
   Under any polylog `p`-adic linear-forms bound `HasPadicTwoLogBound B C` (`v_p(2^S - 3^A) ≤ C * (log S)^2`
   for `5 ≤ p ≤ B`), `TwoLogMeasureSharp.linear_form_kappa14_tight_small` forces `∃ S₀, ∀ S ≥ S₀, ∀ A ≥ 1,
   3^A < 2^S → ∃ q > B, q.Prime ∧ q ∣ 2^S - 3^A`.
-/

namespace CollatzAnalytic.PadicPrimeGrowth

open scoped BigOperators Classical
open Real
open CollatzAnalytic

/-! ## 1. Unconditional `{2, 3}`-Coprimality & Modular Order Lattice -/

private lemma three_pow_mod_two (a : ℕ) : 3 ^ a % 2 = 1 := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma two_pow_sub_three_pow_odd {S A : ℕ} (hS : 1 ≤ S) (hlt : 3 ^ A < 2 ^ S) :
    (2 ^ S - 3 ^ A) % 2 = 1 := by
  have h2even : 2 ^ S % 2 = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hS
    simp [pow_succ]
  have h3odd := three_pow_mod_two A
  omega

private lemma two_pow_sub_three_pow_mod3_ne {S A : ℕ} (hA : 1 ≤ A) (hlt : 3 ^ A < 2 ^ S) :
    (2 ^ S - 3 ^ A) % 3 ≠ 0 := by
  have h3div : 3 ^ A % 3 = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hA
    simp [pow_succ]
  have h2ndiv : 2 ^ S % 3 ≠ 0 := by
    intro hd
    have h3dvd : 3 ∣ 2 ^ S := Nat.dvd_of_mod_eq_zero hd
    have hp : Nat.Prime 3 := by decide
    have := hp.dvd_of_dvd_pow h3dvd
    omega
  omega

/-- Every denominator `2^S - 3^A` (`1 ≤ S`, `1 ≤ A`, `3^A < 2^S`) is coprime to both `2` and `3`. -/
theorem two_pow_sub_three_pow_coprime_six (S A : ℕ) (hS : 1 ≤ S) (hA : 1 ≤ A)
    (hlt : 3 ^ A < 2 ^ S) :
    Nat.Coprime (2 ^ S - 3 ^ A) 2 ∧ Nat.Coprime (2 ^ S - 3 ^ A) 3 := by
  have hodd := two_pow_sub_three_pow_odd hS hlt
  have hmod3 := two_pow_sub_three_pow_mod3_ne hA hlt
  have hc2 : Nat.Coprime (2 ^ S - 3 ^ A) 2 := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (by omega)
  have hc3 : Nat.Coprime (2 ^ S - 3 ^ A) 3 := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by omega)
  exact ⟨hc2, hc3⟩

/-- Every prime divisor of `2^S - 3^A` satisfies `5 ≤ p`. -/
theorem prime_ge_five_of_dvd_two_pow_sub_three_pow {S A p : ℕ}
    (hS : 1 ≤ S) (hA : 1 ≤ A) (hlt : 3 ^ A < 2 ^ S) (hp : p.Prime)
    (hdvd : p ∣ (2 ^ S - 3 ^ A)) : 5 ≤ p := by
  have hc := two_pow_sub_three_pow_coprime_six S A hS hA hlt
  have hne2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.Prime.coprime_iff_not_dvd hp).mp hc.1.symm hdvd
  have hne3 : p ≠ 3 := by
    rintro rfl
    exact (Nat.Prime.coprime_iff_not_dvd hp).mp hc.2.symm hdvd
  have hge2 := hp.two_le
  have hne4 : p ≠ 4 := by intro h; rw [h] at hp; exact absurd hp (by decide)
  omega

/-- Both `padicValNat 2 (2^S - 3^A)` and `padicValNat 3 (2^S - 3^A)` vanish identically. -/
theorem padicValNat_two_pow_sub_three_pow_zero (S A : ℕ) (hS : 1 ≤ S) (hA : 1 ≤ A)
    (hlt : 3 ^ A < 2 ^ S) :
    padicValNat 2 (2 ^ S - 3 ^ A) = 0 ∧ padicValNat 3 (2 ^ S - 3 ^ A) = 0 := by
  have hc := two_pow_sub_three_pow_coprime_six S A hS hA hlt
  have h2 : ¬ (2 ∣ 2 ^ S - 3 ^ A) := (Nat.Prime.coprime_iff_not_dvd (by decide)).mp hc.1.symm
  have h3 : ¬ (3 ∣ 2 ^ S - 3 ^ A) := (Nat.Prime.coprime_iff_not_dvd (by decide)).mp hc.2.symm
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  exact ⟨multiplicity_eq_zero_of_not_dvd h2, multiplicity_eq_zero_of_not_dvd h3⟩

/-- Prime divisibility `p ∣ 2^S - 3^A` gives `(2 : ZMod p)^S = (3 : ZMod p)^A`. -/
theorem prime_dvd_two_pow_sub_three_pow_zmod {p S A : ℕ} (hlt : 3 ^ A < 2 ^ S)
    (hdvd : p ∣ (2 ^ S - 3 ^ A)) : (2 : ZMod p) ^ S = (3 : ZMod p) ^ A := by
  have hz : ((2 ^ S - 3 ^ A : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [Nat.cast_sub hlt.le, Nat.cast_pow, Nat.cast_pow] at hz
  push_cast at hz
  exact sub_eq_zero.mp hz

/-- Any two divisors `p ∣ 2^S₁ - 3^A₁` and `p ∣ 2^S₂ - 3^A₂` with `p ≥ 5` force
`(2 : ZMod p)^(S₁ - S₂) = (3 : ZMod p)^(A₁ - A₂)`. -/
theorem prime_dvd_two_pow_sub_three_pow_diff {p S₁ A₁ S₂ A₂ : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) (hS : S₂ ≤ S₁) (hA : A₂ ≤ A₁)
    (hlt1 : 3 ^ A₁ < 2 ^ S₁) (hlt2 : 3 ^ A₂ < 2 ^ S₂)
    (h1 : p ∣ (2 ^ S₁ - 3 ^ A₁)) (h2 : p ∣ (2 ^ S₂ - 3 ^ A₂)) :
    (2 : ZMod p) ^ (S₁ - S₂) = (3 : ZMod p) ^ (A₁ - A₂) := by
  have hz1 := prime_dvd_two_pow_sub_three_pow_zmod hlt1 h1
  have hz2 := prime_dvd_two_pow_sub_three_pow_zmod hlt2 h2
  have h5_ne : (5 : ℕ) ≤ p := h5
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro hzero
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hzero)
    exact absurd (Nat.le_of_dvd (by decide) this) (by omega)
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro hzero
    have := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using hzero)
    exact absurd (Nat.le_of_dvd (by decide) this) (by omega)
  have hsplit2 : (2 : ZMod p) ^ S₁ = (2 : ZMod p) ^ (S₁ - S₂) * (2 : ZMod p) ^ S₂ := by
    rw [← pow_add, Nat.sub_add_cancel hS]
  have hsplit3 : (3 : ZMod p) ^ A₁ = (3 : ZMod p) ^ (A₁ - A₂) * (3 : ZMod p) ^ A₂ := by
    rw [← pow_add, Nat.sub_add_cancel hA]
  rw [hsplit2, hsplit3, hz2] at hz1
  exact mul_right_cancel₀ (pow_ne_zero A₂ h3ne) hz1

/-! ## 2. Unconditional Dyadic-Tower Unbounded Prime Growth -/

/-- `2^k - 3^m` and `2^k + 3^m` are unconditionally coprime whenever `1 ≤ k` and `3^m < 2^k`. -/
theorem coprime_two_pow_sub_add_three_pow (k m : ℕ) (hk : 1 ≤ k) (hlt : 3 ^ m < 2 ^ k) :
    Nat.Coprime (2 ^ k - 3 ^ m) (2 ^ k + 3 ^ m) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd (2 ^ k - 3 ^ m) (2 ^ k + 3 ^ m)
  have hg1 : g ∣ 2 ^ k - 3 ^ m := Nat.gcd_dvd_left _ _
  have hg2 : g ∣ 2 ^ k + 3 ^ m := Nat.gcd_dvd_right _ _
  have hsum : g ∣ (2 ^ k - 3 ^ m) + (2 ^ k + 3 ^ m) := Nat.dvd_add hg1 hg2
  have heq : (2 ^ k - 3 ^ m) + (2 ^ k + 3 ^ m) = 2 ^ (k + 1) := by
    rw [pow_succ']; omega
  rw [heq] at hsum
  have hodd := two_pow_sub_three_pow_odd hk hlt
  have hcop2 : Nat.Coprime g 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide)]
    intro h2g
    have h2sub : 2 ∣ 2 ^ k - 3 ^ m := dvd_trans h2g hg1
    omega
  exact Nat.eq_one_of_dvd_one (Nat.Coprime.dvd_of_dvd_mul_left (hcop2.pow_right (k + 1)) (by
    simpa [mul_one] using hsum))

private lemma two_pow_add_three_pow_ge_five (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    5 ≤ 2 ^ k + 3 ^ m := by
  have h2 : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
  have h3 : 3 ≤ 3 ^ m := Nat.le_self_pow (by omega) 3
  omega

/-- **Unconditional Dyadic-Tower Distinct Prime Growth:**
Along `S = 2^r * k`, `A = 2^r * m` (`1 ≤ k, m`, `3^m < 2^k`), `2^S - 3^A` has at least `r`
distinct prime factors (`r + 1` whenever `1 < 2^k - 3^m`). -/
theorem dyadic_tower_distinct_primes_ge (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hlt : 3 ^ m < 2 ^ k) :
    ∀ r : ℕ, 3 ^ (2 ^ r * m) < 2 ^ (2 ^ r * k) ∧
      r ≤ (2 ^ (2 ^ r * k) - 3 ^ (2 ^ r * m)).primeFactors.card := by
  intro r
  induction r with
  | zero =>
    exact ⟨by simpa using hlt, Nat.zero_le _⟩
  | succ r ih =>
    set k_r := 2 ^ r * k
    set m_r := 2 ^ r * m
    have hkr_pos : 1 ≤ k_r := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hk
    have hmr_pos : 1 ≤ m_r := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hm
    have hpow2 : 2 ^ (2 ^ (r + 1) * k) = (2 ^ k_r) ^ 2 := by
      rw [show 2 ^ (r + 1) * k = k_r * 2 by ring, pow_mul]
    have hpow3 : 3 ^ (2 ^ (r + 1) * m) = (3 ^ m_r) ^ 2 := by
      rw [show 2 ^ (r + 1) * m = m_r * 2 by ring, pow_mul]
    have hlt_succ : 3 ^ (2 ^ (r + 1) * m) < 2 ^ (2 ^ (r + 1) * k) := by
      rw [hpow2, hpow3]
      exact Nat.pow_lt_pow_left ih.1 (by decide)
    have hmul_split : 2 ^ (2 ^ (r + 1) * k) - 3 ^ (2 ^ (r + 1) * m) =
        (2 ^ k_r - 3 ^ m_r) * (2 ^ k_r + 3 ^ m_r) := by
      rw [hpow2, hpow3]
      have hsq : (3 ^ m_r) ^ 2 < (2 ^ k_r) ^ 2 := Nat.pow_lt_pow_left ih.1 (by decide)
      zify [hsq.le, ih.1.le]
      ring
    have hcop' := coprime_two_pow_sub_add_three_pow k_r m_r hkr_pos ih.1
    have hsub_pos : 2 ^ k_r - 3 ^ m_r ≠ 0 := by have := ih.1; omega
    have hadd_ge : 5 ≤ 2 ^ k_r + 3 ^ m_r := two_pow_add_three_pow_ge_five k_r m_r hkr_pos hmr_pos
    have hadd_pos : 2 ^ k_r + 3 ^ m_r ≠ 0 := by omega
    have hpf_union :
        (2 ^ (2 ^ (r + 1) * k) - 3 ^ (2 ^ (r + 1) * m)).primeFactors =
          (2 ^ k_r - 3 ^ m_r).primeFactors ∪ (2 ^ k_r + 3 ^ m_r).primeFactors := by
      rw [hmul_split]
      exact Nat.primeFactors_mul hsub_pos hadd_pos
    have hdisj : Disjoint (2 ^ k_r - 3 ^ m_r).primeFactors (2 ^ k_r + 3 ^ m_r).primeFactors :=
      hcop'.disjoint_primeFactors
    have hadd_nonempty : 1 ≤ (2 ^ k_r + 3 ^ m_r).primeFactors.card := by
      rw [Finset.one_le_card]
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : 2 ^ k_r + 3 ^ m_r ≠ 1)
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, hadd_pos⟩⟩
    rw [hpf_union, Finset.card_union_of_disjoint hdisj]
    exact ⟨hlt_succ, by omega⟩

/-- **Unconditional Infinite Prime Divisors:** for every cutoff `B`, there exists an explicit
`(S, A)` (`3^A < 2^S`) divisible by a prime `q > B`. -/
theorem unconditional_unbounded_prime_divisors (B : ℕ) :
    ∃ S A : ℕ, 1 ≤ S ∧ 1 ≤ A ∧ 3 ^ A < 2 ^ S ∧
      ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (2 ^ S - 3 ^ A) := by
  have h53 : 3 ^ 3 < 2 ^ 5 := by decide
  have ht := dyadic_tower_distinct_primes_ge 5 3 (by decide) (by decide) h53 (B + 2)
  set S := 2 ^ (B + 2) * 5
  set A := 2 ^ (B + 2) * 3
  have hS : 1 ≤ S := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (by decide)
  have hA : 1 ≤ A := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (by decide)
  refine ⟨S, A, hS, hA, ht.1, ?_⟩
  by_contra hnone
  push Not at hnone
  have hsub : (2 ^ S - 3 ^ A).primeFactors ⊆ Finset.range (B + 1) := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    by_contra hltq
    push Not at hltq
    exact hnone q hq.1 hltq hq.2.1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have hge := ht.2
  omega

/-! ## 3. Effective Bugeaud–Laurent + Padé `κ = 14` Smooth-Denominator Bridge -/

/-- Effective `p`-adic linear-form ceiling (`Bugeaud–Laurent` hypothesis): for all primes `5 ≤ p ≤ B`,
`v_p(2^S - 3^A) ≤ C * (log S)^2`. Stated explicitly with zero `axiom` declarations. -/
def HasPadicTwoLogBound (B : ℕ) (C : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ B →
    ∀ S A : ℕ, 2 ≤ S → 1 ≤ A → 3 ^ A < 2 ^ S →
      (padicValNat p (2 ^ S - 3 ^ A) : ℝ) ≤ C * (Real.log S) ^ 2

private lemma two_pow_sub_three_pow_le_prod_primeFactors {S A B : ℕ} {C : ℝ}
    (hS : 2 ≤ S) (hA : 1 ≤ A) (hlt : 3 ^ A < 2 ^ S) (hC : 0 ≤ C)
    (hbl : HasPadicTwoLogBound B C)
    (hall_le : ∀ q ∈ (2 ^ S - 3 ^ A).primeFactors, q ≤ B) :
    ((2 ^ S - 3 ^ A : ℕ) : ℝ) ≤
      Real.exp ((∑ p ∈ (Finset.Icc 5 B).filter Nat.Prime, C * Real.log (p : ℝ)) * (Real.log S) ^ 2) := by
  set n := 2 ^ S - 3 ^ A
  have hn_pos : 0 < n := by omega
  have hn_ne : n ≠ 0 := hn_pos.ne'
  set P : Finset ℕ := (Finset.Icc 5 B).filter Nat.Prime
  have hpf_sub : n.primeFactors ⊆ P := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    have h5 := prime_ge_five_of_dvd_two_pow_sub_three_pow (by omega) hA hlt hp.1 hp.2.1
    have hB := hall_le p (Nat.mem_primeFactors.mpr hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h5, hB⟩, hp.1⟩
  have hprod_eq : (∏ p ∈ n.primeFactors, p ^ padicValNat p n) = n := by
    calc (∏ p ∈ n.primeFactors, p ^ padicValNat p n)
        = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [Nat.padicValNat_def, Nat.factorization_def n (Nat.mem_primeFactors.mp hp).1]
      _ = ∏ p ∈ n.factorization.support, p ^ n.factorization p := by
          rw [Nat.support_factorization]
      _ = n := Nat.prod_factorization_pow_eq_self hn_ne
  have hlog_sub : Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, (padicValNat p n : ℝ) * Real.log (p : ℝ) := by
    calc Real.log (n : ℝ)
        = Real.log (∏ p ∈ n.primeFactors, (p : ℝ) ^ padicValNat p n) := by
          congr 1; exact_mod_cast hprod_eq.symm
      _ = ∑ p ∈ n.primeFactors, Real.log ((p : ℝ) ^ padicValNat p n) := by
          refine Real.log_prod fun p hp => ?_
          have hp_gt1 := (Nat.mem_primeFactors.mp hp).1.one_lt
          positivity
      _ = ∑ p ∈ n.primeFactors, (padicValNat p n : ℝ) * Real.log (p : ℝ) := by
          refine Finset.sum_congr rfl fun p _ => Real.log_pow _ _
  have hterm_le : ∀ p ∈ n.primeFactors,
      (padicValNat p n : ℝ) * Real.log (p : ℝ) ≤
        (C * Real.log (p : ℝ)) * (Real.log S) ^ 2 := by
    intro p hp
    have hpP := hpf_sub hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hpP
    have hp_pos : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.2.one_lt
    have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_pos.le
    have hvp := hbl p hpP.2 hpP.1.1 hpP.1.2 S A hS hA hlt
    calc (padicValNat p n : ℝ) * Real.log (p : ℝ)
        ≤ (C * (Real.log S) ^ 2) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right hvp hlogp_nonneg
      _ = (C * Real.log (p : ℝ)) * (Real.log S) ^ 2 := by ring
  have hsum_le : Real.log (n : ℝ) ≤
      (∑ p ∈ P, C * Real.log (p : ℝ)) * (Real.log S) ^ 2 := by
    rw [hlog_sub, Finset.sum_mul]
    calc (∑ p ∈ n.primeFactors, (padicValNat p n : ℝ) * Real.log (p : ℝ))
        ≤ ∑ p ∈ n.primeFactors, (C * Real.log (p : ℝ)) * (Real.log S) ^ 2 :=
          Finset.sum_le_sum hterm_le
      _ ≤ ∑ p ∈ P, (C * Real.log (p : ℝ)) * (Real.log S) ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hpf_sub ?_
          intro p hp _
          rw [Finset.mem_filter, Finset.mem_Icc] at hp
          have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
          exact mul_nonneg (mul_nonneg hC hlogp_nonneg) (sq_nonneg _)
  calc (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log (by exact_mod_cast hn_pos)).symm
    _ ≤ Real.exp ((∑ p ∈ P, C * Real.log (p : ℝ)) * (Real.log S) ^ 2) := Real.exp_le_exp.mpr hsum_le

/-- **Effective Bugeaud–Laurent + Padé `κ = 14` Theorem (`bugeaud_laurent_pade14_gpf_tendsto_atTop`):**
Combining `TwoLogMeasureSharp.linear_form_kappa14_tight_small` (`D ≥ 2^S / (30 * 10^55 * S^14)`) with
any effective `p`-adic linear-forms bound `HasPadicTwoLogBound B C` forces a prime divisor `q > B`
to divide `2^S - 3^A` for all sufficiently large `S ≥ S₀` and all `A ≥ 1` with `3^A < 2^S`. -/
theorem bugeaud_laurent_pade14_gpf_tendsto_atTop (B : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbl : HasPadicTwoLogBound B C) :
    ∃ S₀ : ℕ, ∀ S A : ℕ, S₀ ≤ S → 1 ≤ A → 3 ^ A < 2 ^ S →
      ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (2 ^ S - 3 ^ A) := by
  set K_B : ℝ := ∑ p ∈ (Finset.Icc 5 B).filter Nat.Prime, C * Real.log (p : ℝ)
  set C₁₄ : ℝ := (30 * 10 ^ 55 : ℝ)
  have hlog1 : Filter.Tendsto (fun S : ℕ => Real.log (S : ℝ) / (S : ℝ)) Filter.atTop (nhds 0) := by
    have h0 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
      refine h0.congr' (Filter.Eventually.of_forall fun x => by rw [Real.rpow_one])
    exact h1.comp tendsto_natCast_atTop_atTop
  have hlog2 : Filter.Tendsto (fun S : ℕ => (Real.log (S : ℝ)) ^ 2 / (S : ℝ)) Filter.atTop (nhds 0) := by
    have hq := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 / 2 : ℝ) by norm_num)
    have hsq : Filter.Tendsto
        (fun x : ℝ => (Real.log x / x ^ (1 / 2 : ℝ)) * (Real.log x / x ^ (1 / 2 : ℝ)))
        Filter.atTop (nhds (0 * 0)) := hq.tendsto_div_nhds_zero.mul hq.tendsto_div_nhds_zero
    rw [mul_zero] at hsq
    have hcongr : ∀ᶠ x : ℝ in Filter.atTop,
        (Real.log x / x ^ (1 / 2 : ℝ)) * (Real.log x / x ^ (1 / 2 : ℝ)) = (Real.log x) ^ 2 / x := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
      have hr : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
        rw [← Real.rpow_add hx_pos]
        norm_num
      rw [div_mul_div_comm, ← sq, hr]
    exact (hsq.congr' hcongr).comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun S : ℕ => Real.log C₁₄ / (S : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcomb : Filter.Tendsto
      (fun S : ℕ => (Real.log C₁₄) / (S : ℝ) + 14 * (Real.log (S : ℝ) / (S : ℝ)) +
        K_B * ((Real.log (S : ℝ)) ^ 2 / (S : ℝ)))
      Filter.atTop (nhds (0 + 14 * 0 + K_B * 0)) :=
    (hinv.add (tendsto_const_nhds.mul hlog1)).add (tendsto_const_nhds.mul hlog2)
  rw [mul_zero, mul_zero, add_zero, add_zero] at hcomb
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev := hcomb.eventually (gt_mem_nhds hlog2_pos)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨S₁, hS₁⟩
  refine ⟨max 2 S₁, fun S A hS hA hlt => ?_⟩
  have hS2 : 2 ≤ S := le_trans (le_max_left _ _) hS
  have hSS1 : S₁ ≤ S := le_trans (le_max_right _ _) hS
  have hS_pos_nat : 1 ≤ S := by omega
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos_nat
  have hAS : A ≤ S := by
    by_contra hnot
    have hgt : S < A := Nat.lt_of_not_le hnot
    have h2le3 : 2 ^ A ≤ 3 ^ A := Nat.pow_le_pow_left (by decide) A
    have hSltA : 2 ^ S < 2 ^ A := Nat.pow_lt_pow_right (by decide) hgt
    omega
  have hlin := linear_form_kappa14_tight_small S A hS_pos_nat hAS
  have hC14_pos : 0 < C₁₄ := by dsimp [C₁₄]; positivity
  have hden_pos : 0 < (2 : ℝ) ^ S - (3 : ℝ) ^ A := by
    have : (3 : ℝ) ^ A < (2 : ℝ) ^ S := by exact_mod_cast hlt
    linarith
  have hmvt : ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) ≤
      ((2 : ℝ) ^ S - (3 : ℝ) ^ A) / (3 : ℝ) ^ A := by
    have heq : (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 =
        Real.log ((2 : ℝ) ^ S / (3 : ℝ) ^ A) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    rw [heq]
    calc Real.log ((2 : ℝ) ^ S / (3 : ℝ) ^ A)
        ≤ (2 : ℝ) ^ S / (3 : ℝ) ^ A - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = ((2 : ℝ) ^ S - (3 : ℝ) ^ A) / (3 : ℝ) ^ A := by
          field_simp
  have hlin_pos : 0 < (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 := by
    have : Real.log ((3 : ℝ) ^ A) < Real.log ((2 : ℝ) ^ S) :=
      Real.log_lt_log (by positivity) (by exact_mod_cast hlt)
    rw [Real.log_pow, Real.log_pow] at this
    linarith
  rw [abs_of_pos hlin_pos] at hlin
  have hlow_prod : (2 : ℝ) ^ S / (C₁₄ * (S : ℝ) ^ 14) ≤ ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
    have hDcast : ((2 ^ S - 3 ^ A : ℕ) : ℝ) = (2 : ℝ) ^ S - (3 : ℝ) ^ A := by
      rw [Nat.cast_sub hlt.le]; push_cast; rfl
    rw [hDcast]
    by_cases hhalf : (2 : ℝ) ^ S / 2 ≤ (3 : ℝ) ^ A
    · have hmvt2 : (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 ≤
          ((2 : ℝ) ^ S - (3 : ℝ) ^ A) / ((2 : ℝ) ^ S / 2) :=
        le_trans hmvt (div_le_div_of_nonneg_left hden_pos.le (by positivity) hhalf)
      have hdiv_ge : (1 : ℝ) / ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) ≤
          (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 :=
        (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hlin)
      have hcomb_den := le_trans hdiv_ge hmvt2
      calc (2 : ℝ) ^ S / (C₁₄ * (S : ℝ) ^ 14)
          = (1 / ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14)) * ((2 : ℝ) ^ S / 2) := by
            dsimp [C₁₄]; ring
        _ ≤ (((2 : ℝ) ^ S - (3 : ℝ) ^ A) / ((2 : ℝ) ^ S / 2)) * ((2 : ℝ) ^ S / 2) :=
            mul_le_mul_of_nonneg_right hcomb_den (by positivity)
        _ = (2 : ℝ) ^ S - (3 : ℝ) ^ A := by
            have hne : (2 : ℝ) ^ S / 2 ≠ 0 := by positivity
            field_simp [hne]
    · push Not at hhalf
      have hden_half : (2 : ℝ) ^ S / 2 ≤ (2 : ℝ) ^ S - (3 : ℝ) ^ A := by linarith
      have hS14_ge : (1 : ℝ) ≤ (15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14 := by
        have h1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_pos_nat
        have h14 : (1 : ℝ) ≤ (S : ℝ) ^ 14 := one_le_pow₀ h1
        nlinarith
      calc (2 : ℝ) ^ S / (C₁₄ * (S : ℝ) ^ 14)
          = ((2 : ℝ) ^ S / 2) * (1 / ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14)) := by
            dsimp [C₁₄]; ring
        _ ≤ ((2 : ℝ) ^ S / 2) * 1 := by
            refine mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hS14_ge) (by positivity)
        _ ≤ (2 : ℝ) ^ S - (3 : ℝ) ^ A := by linarith
  by_contra hnone
  push Not at hnone
  have hall_le : ∀ q ∈ (2 ^ S - 3 ^ A).primeFactors, q ≤ B := fun q hq => by
    by_contra hgt
    push Not at hgt
    exact hnone q (Nat.mem_primeFactors.mp hq).1 hgt (Nat.mem_primeFactors.mp hq).2.1
  have hup := two_pow_sub_three_pow_le_prod_primeFactors hS2 hA hlt hC hbl hall_le
  have hchain : (2 : ℝ) ^ S ≤ C₁₄ * (S : ℝ) ^ 14 * Real.exp (K_B * (Real.log S) ^ 2) := by
    have h1 := le_trans hlow_prod hup
    have h2 := (div_le_iff₀ (by positivity : 0 < C₁₄ * (S : ℝ) ^ 14)).mp h1
    simpa [K_B, mul_comm, mul_assoc, mul_left_comm] using h2
  have hlog_ineq : Real.log ((2 : ℝ) ^ S) ≤
      Real.log (C₁₄ * (S : ℝ) ^ 14 * Real.exp (K_B * (Real.log S) ^ 2)) :=
    Real.log_le_log (by positivity) hchain
  rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul hC14_pos.ne' (pow_ne_zero 14 hS_pos.ne'), Real.log_pow, Real.log_exp] at hlog_ineq
  have hdiv_ineq := div_le_div_of_nonneg_right hlog_ineq hS_pos.le
  have hlhs_eq : (S : ℝ) * Real.log 2 / (S : ℝ) = Real.log 2 := by
    field_simp [hS_pos.ne']
  have hrhs_eq : (Real.log C₁₄ + (14 : ℕ) * Real.log (S : ℝ) + K_B * (Real.log (S : ℝ)) ^ 2) / (S : ℝ) =
      Real.log C₁₄ / (S : ℝ) + 14 * (Real.log (S : ℝ) / (S : ℝ)) + K_B * ((Real.log (S : ℝ)) ^ 2 / (S : ℝ)) := by
    push_cast; ring
  rw [hlhs_eq, hrhs_eq] at hdiv_ineq
  have hstrict := hS₁ S hSS1
  linarith

end CollatzAnalytic.PadicPrimeGrowth
