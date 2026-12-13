/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.RatFunc.Basic
import CollatzAnalytic.PadicTwoLogParamBound

/-!
# `3`-Adic Lifting-the-Exponent & Asymmetric `[0, L₁] × [0, L₂]` Bivariate Zero Estimate (`Campaign 50`, Track 50A)

Establishes the unconditional arithmetic and algebraic-geometric foundation for the linear-in-height
`3`-adic two-logarithm theorem over `[0, L₁] × [0, L₂]`:

1. **`lte_three_adic_two_pow_sub_one` & `lte_three_adic_two_pow_add_one`:**
   Exact `3`-adic Lifting-The-Exponent upper bounds `v₃(2^N - 1) ≤ 1 + v₃(N)` and
   `v₃(2^N + 1) ≤ 1 + v₃(N)` for all `N ≥ 1`.
2. **`coprime_gcd_strip_and_two_pow_locus_v3_bound`:**
   Strips `g = gcd(|q|, |ξ|)` cleanly, eliminates `3 | u ∨ 3 | v`, and bounds the multiplicatively
   dependent pure-`2`-power locus `u = 2^a, v = 2^b` by `O(log M + log log u)`.
3. **`yPt_rat_sq_inj`, `xPt_injOn_rect`, `gridZeroSetRect_card_le`:**
   Odd-prime (`p ≥ 5`) injectivity for `4^i * (v^2 / u^2)^j`, rectangular abscissa injectivity for
   `L₁ < M`, and the asymmetric rectangle bivariate zero estimate `zeroBoundRect L₁ L₂ k r`.
-/

namespace CollatzAnalytic.ThreeAdicLTEAndAsymmetricZeroGridBase

open scoped BigOperators Classical
open Polynomial Matrix
open CollatzAnalytic.PadicTwoLogUnconditional

/-! ## 1. `3`-Adic Lifting-the-Exponent & Multiplicatively Dependent Pure-`2`-Power Locus -/

private lemma val3_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat 3 (a * b) = padicValNat 3 a + padicValNat 3 b := by
  have hp3 : Nat.Prime 3 := by decide
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def,
    ← Nat.factorization_def _ hp3, ← Nat.factorization_def _ hp3, ← Nat.factorization_def _ hp3,
    Nat.factorization_mul ha hb, Finsupp.coe_add, Pi.add_apply]

private lemma val3_eq_zero_of_not_dvd {a : ℕ} (ha : ¬ (3 ∣ a)) : padicValNat 3 a = 0 := by
  have hp3 : Nat.Prime 3 := by decide
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp3, Nat.factorization_eq_zero_of_not_dvd ha]

private lemma val3_self : padicValNat 3 3 = 1 := by
  have hp3 : Nat.Prime 3 := by decide
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp3, hp3.factorization_self]

lemma lte_three_adic_two_pow_sub_one {N : ℕ} (hN : 1 ≤ N) :
    padicValNat 3 (2 ^ N - 1) ≤ 1 + padicValNat 3 N := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm_ne : m ≠ 0 := by omega
    have hN_eq : N = 2 * m := by omega
    have h4m : 2 ^ N - 1 = 4 ^ m - 1 ^ m := by
      rw [hN_eq, pow_mul, one_pow, show 2 ^ 2 = 4 by norm_num]
    have hmult := Nat.multiplicity_pow_sub_pow (by decide : Odd 3) (by decide : (1 : ℕ) < 4)
      (by decide : 3 ∣ 4 - 1) (by decide : ¬ (3 ∣ 4)) hm_ne
    have hmult3 : multiplicity 3 (4 - 1) = 1 := by
      change multiplicity 3 3 = 1
      rw [← Nat.padicValNat_def]; exact val3_self
    have hmultN : multiplicity 3 N = multiplicity 3 m := by
      rw [← Nat.padicValNat_def, ← Nat.padicValNat_def, hN_eq, val3_mul (by decide) hm_ne,
        val3_eq_zero_of_not_dvd (by decide), zero_add]
    rw [Nat.padicValNat_def, Nat.padicValNat_def, h4m, hmult, hmult3, hmultN]
  · have hmod : 2 ^ N % 3 = 2 := by
      rw [hm, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    have hnd : ¬ (3 ∣ 2 ^ N - 1) := by
      have h1 : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by decide)
      omega
    rw [val3_eq_zero_of_not_dvd hnd]
    exact Nat.zero_le _

lemma lte_three_adic_two_pow_add_one {N : ℕ} (hN : 1 ≤ N) :
    padicValNat 3 (2 ^ N + 1) ≤ 1 + padicValNat 3 N := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hmod : 2 ^ N % 3 = 1 := by
      rw [hm, show m + m = 2 * m by omega, pow_mul, Nat.pow_mod]; norm_num
    have hnd : ¬ (3 ∣ 2 ^ N + 1) := by omega
    rw [val3_eq_zero_of_not_dvd hnd]
    exact Nat.zero_le _
  · have hprod : (2 ^ N - 1) * (2 ^ N + 1) = 2 ^ (2 * N) - 1 := by
      have h1 : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by decide)
      have hsq : (2 ^ N) * (2 ^ N) = 2 ^ (2 * N) := by rw [← pow_add, two_mul]
      zify [h1, Nat.one_le_pow (2 * N) 2 (by decide)]
      nlinarith [hsq]
    have hmod_sub : (2 ^ N - 1) % 3 ≠ 0 := by
      have hmod : 2 ^ N % 3 = 2 := by
        rw [hm, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
      have h1 : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by decide)
      omega
    have hnd_sub : ¬ (3 ∣ 2 ^ N - 1) := Nat.dvd_iff_mod_eq_zero.not.mpr hmod_sub
    have hsub_ne : 2 ^ N - 1 ≠ 0 := by
      have h2 : 2 ≤ 2 ^ N := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hN)
      omega
    have hval_sub : padicValNat 3 (2 ^ N - 1) = 0 := val3_eq_zero_of_not_dvd hnd_sub
    have hval_prod : padicValNat 3 (2 ^ N - 1) + padicValNat 3 (2 ^ N + 1) =
        padicValNat 3 (2 ^ (2 * N) - 1) := by
      rw [← hprod, val3_mul hsub_ne (by positivity)]
    have hlte := lte_three_adic_two_pow_sub_one (N := 2 * N) (by omega)
    have hval2N : padicValNat 3 (2 * N) = padicValNat 3 N := by
      rw [val3_mul (by decide) (by omega), val3_eq_zero_of_not_dvd (by decide), zero_add]
    omega

private lemma natAbs_two_pow_mul_add_ne_zero {M : ℕ} {q xi_z : ℤ}
    (hq : q ≠ 0) (hxi : xi_z.natAbs < 2 ^ M) : (2 : ℤ) ^ M * q + xi_z ≠ 0 := by
  have h1 : (2 : ℤ) ^ M ≤ |(2 : ℤ) ^ M * q| := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hq1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hq
    nlinarith [show (0 : ℤ) ≤ (2 : ℤ) ^ M by positivity]
  have h2 : |xi_z| < (2 : ℤ) ^ M := by rw [Int.abs_eq_natAbs]; exact_mod_cast hxi
  intro hzero
  have heq : (2 : ℤ) ^ M * q = -xi_z := by linarith
  have habs : |(2 : ℤ) ^ M * q| = |xi_z| := by rw [heq, abs_neg]
  linarith

lemma pow_two_add_or_sub_one_v3_le {N : ℕ} (hN : 1 ≤ N) :
    padicValNat 3 (2 ^ N - 1) ≤ Nat.log 3 N + 1 ∧ padicValNat 3 (2 ^ N + 1) ≤ Nat.log 3 N + 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hlog : padicValNat 3 N ≤ Nat.log 3 N := by
    have hdvd : 3 ^ padicValNat 3 N ∣ N := by
      rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 N
    exact Nat.le_log_of_pow_le (by decide) (Nat.le_of_dvd hN hdvd)
  exact ⟨(lte_three_adic_two_pow_sub_one hN).trans (by omega),
    (lte_three_adic_two_pow_add_one hN).trans (by omega)⟩

private lemma two_pow_sum_v3_locus {A B : ℕ} {x y : ℤ}
    (hx : x.natAbs = 2 ^ A) (hy : y.natAbs = 2 ^ B) (hBA : B < A) :
    padicValNat 3 (x + y).natAbs ≤ Nat.log 3 (A - B) + 1 := by
  have hN : 1 ≤ A - B := by omega
  have hsplit : 2 ^ A = 2 ^ B * 2 ^ (A - B) := by rw [← pow_add, Nat.add_sub_cancel' hBA.le]
  have hpow_ge1 : (1 : ℤ) ≤ (2 ^ (A - B) : ℕ) := by exact_mod_cast Nat.one_le_pow (A - B) 2 (by decide)
  have hxy : (x + y).natAbs = 2 ^ B * (2 ^ (A - B) - 1) ∨
      (x + y).natAbs = 2 ^ B * (2 ^ (A - B) + 1) := by
    rcases Int.natAbs_eq x with hx1 | hx2 <;> rcases Int.natAbs_eq y with hy1 | hy2
    · right; rw [hx1, hy1, hx, hy, hsplit]
      have hz : ((2 ^ B * 2 ^ (A - B) : ℕ) : ℤ) + ((2 ^ B : ℕ) : ℤ) =
          (((2 ^ B * (2 ^ (A - B) + 1) : ℕ) : ℤ)) := by push_cast; ring
      rw [hz, Int.natAbs_natCast]
    · left; rw [hx1, hy2, hx, hy, hsplit]
      have hz : ((2 ^ B * 2 ^ (A - B) : ℕ) : ℤ) + -((2 ^ B : ℕ) : ℤ) =
          (((2 ^ B * (2 ^ (A - B) - 1) : ℕ) : ℤ)) := by
        zify [Nat.one_le_pow (A - B) 2 (by decide)]; ring
      rw [hz, Int.natAbs_natCast]
    · left; rw [hx2, hy1, hx, hy, hsplit]
      have hz : -((2 ^ B * 2 ^ (A - B) : ℕ) : ℤ) + ((2 ^ B : ℕ) : ℤ) =
          -(((2 ^ B * (2 ^ (A - B) - 1) : ℕ) : ℤ)) := by
        zify [Nat.one_le_pow (A - B) 2 (by decide)]; ring
      rw [hz, Int.natAbs_neg, Int.natAbs_natCast]
    · right; rw [hx2, hy2, hx, hy, hsplit]
      have hz : -((2 ^ B * 2 ^ (A - B) : ℕ) : ℤ) + -((2 ^ B : ℕ) : ℤ) =
          -(((2 ^ B * (2 ^ (A - B) + 1) : ℕ) : ℤ)) := by push_cast; ring
      rw [hz, Int.natAbs_neg, Int.natAbs_natCast]
  have h2nd : padicValNat 3 (2 ^ B) = 0 :=
    val3_eq_zero_of_not_dvd fun hd => by
      have h32 := (by decide : Nat.Prime 3).dvd_of_dvd_pow hd; omega
  have h2AB_ge2 : 2 ≤ 2 ^ (A - B) :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hN)
  rcases hxy with hsub | hadd
  · rw [hsub, val3_mul (by positivity) (by omega), h2nd, zero_add]
    exact (pow_two_add_or_sub_one_v3_le hN).1
  · rw [hadd, val3_mul (by positivity) (by positivity), h2nd, zero_add]
    exact (pow_two_add_or_sub_one_v3_le hN).2

/-- **Exact GCD Stripping & Multiplicatively Dependent Pure-`2`-Power Locus Bound (`Track 50A`):** -/
theorem coprime_gcd_strip_and_two_pow_locus_v3_bound
    {q xi_z : ℤ} {M : ℕ} (hq : q ≠ 0) (hxi : xi_z ≠ 0) (_hM : 2 ≤ M)
    (hxi_lt : xi_z.natAbs < 2 ^ M) :
    let g := Nat.gcd q.natAbs xi_z.natAbs
    let q' := q / (g : ℤ)
    let xi' := xi_z / (g : ℤ)
    let u := q'.natAbs
    let v := xi'.natAbs
    1 ≤ g ∧ 1 ≤ u ∧ 1 ≤ v ∧ Nat.Coprime u v ∧ v < 2 ^ M ∧
    (2 : ℤ) ^ M * q + xi_z ≠ 0 ∧ (2 : ℤ) ^ M * q' + xi' ≠ 0 ∧
    padicValNat 3 ((2 : ℤ) ^ M * q + xi_z).natAbs =
      padicValNat 3 g + padicValNat 3 ((2 : ℤ) ^ M * q' + xi').natAbs ∧
    padicValNat 3 g ≤ Nat.log 3 (max q.natAbs xi_z.natAbs) + 1 ∧
    ((u % 3 = 0 ∨ v % 3 = 0) → padicValNat 3 ((2 : ℤ) ^ M * q' + xi').natAbs = 0) ∧
    ((∃ a b : ℕ, u = 2 ^ a ∧ v = 2 ^ b) →
      padicValNat 3 ((2 : ℤ) ^ M * q' + xi').natAbs ≤ Nat.log 3 (M + Nat.log 2 u + 1) + 2) := by
  intro g q' xi' u v
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hq_pos : 0 < q.natAbs := Int.natAbs_pos.mpr hq
  have hxi_pos : 0 < xi_z.natAbs := Int.natAbs_pos.mpr hxi
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left xi_z.natAbs hq_pos
  have hg_dvd_q : (g : ℤ) ∣ q := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hg_dvd_xi : (g : ℤ) ∣ xi_z := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hq_eq : (g : ℤ) * q' = q := Int.mul_ediv_cancel' hg_dvd_q
  have hxi_eq : (g : ℤ) * xi' = xi_z := Int.mul_ediv_cancel' hg_dvd_xi
  have hu_eq : u = q.natAbs / g := Nat.eq_div_of_mul_eq_right (by omega)
    (by have := congrArg Int.natAbs hq_eq; rwa [Int.natAbs_mul, Int.natAbs_natCast] at this)
  have hv_eq : v = xi_z.natAbs / g := Nat.eq_div_of_mul_eq_right (by omega)
    (by have := congrArg Int.natAbs hxi_eq; rwa [Int.natAbs_mul, Int.natAbs_natCast] at this)
  have hu1 : 1 ≤ u := by rw [hu_eq]; exact Nat.div_pos (Nat.gcd_le_left _ hq_pos) hg1
  have hv1 : 1 ≤ v := by rw [hv_eq]; exact Nat.div_pos (Nat.gcd_le_right _ hxi_pos) hg1
  have hcop : Nat.Coprime u v := by rw [hu_eq, hv_eq]; exact Nat.coprime_div_gcd_div_gcd hg1
  have hv_lt : v < 2 ^ M := lt_of_le_of_lt (by rw [hv_eq]; exact Nat.div_le_self _ _) hxi_lt
  have hq'0 : q' ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hne1 := natAbs_two_pow_mul_add_ne_zero hq hxi_lt
  have hne2 := natAbs_two_pow_mul_add_ne_zero hq'0 hv_lt
  have hfac : (2 : ℤ) ^ M * q + xi_z = (g : ℤ) * ((2 : ℤ) ^ M * q' + xi') := calc
    (2 : ℤ) ^ M * q + xi_z = (2 : ℤ) ^ M * ((g : ℤ) * q') + (g : ℤ) * xi' := by rw [hq_eq, hxi_eq]
    _ = (g : ℤ) * ((2 : ℤ) ^ M * q' + xi') := by ring
  have hval_eq : padicValNat 3 ((2 : ℤ) ^ M * q + xi_z).natAbs =
      padicValNat 3 g + padicValNat 3 ((2 : ℤ) ^ M * q' + xi').natAbs := by
    rw [hfac, Int.natAbs_mul, Int.natAbs_natCast]
    exact val3_mul (by omega) (Int.natAbs_ne_zero.mpr hne2)
  have hg_log : padicValNat 3 g ≤ Nat.log 3 (max q.natAbs xi_z.natAbs) + 1 := by
    have hpow : 3 ^ padicValNat 3 g ∣ g := by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 g
    have hle : 3 ^ padicValNat 3 g ≤ max q.natAbs xi_z.natAbs :=
      le_trans (Nat.le_of_dvd hg1 hpow) (le_trans (Nat.gcd_le_left _ hq_pos) (le_max_left _ _))
    exact le_trans (Nat.le_log_of_pow_le (by decide) hle) (Nat.le_succ _)
  have hmod3_zero : (u % 3 = 0 ∨ v % 3 = 0) → padicValNat 3 ((2 : ℤ) ^ M * q' + xi').natAbs = 0 := by
    intro hdiv
    have hnd3 : ¬ (3 ∣ ((2 : ℤ) ^ M * q' + xi').natAbs) := by
      intro hd3
      have h3z : (3 : ℤ) ∣ (2 : ℤ) ^ M * q' + xi' := Int.natCast_dvd.mpr hd3
      rcases hdiv with hu3 | hv3
      · have h3q' : (3 : ℤ) ∣ q' := Int.natCast_dvd.mpr (Nat.dvd_of_mod_eq_zero hu3)
        have h3xi' : (3 : ℤ) ∣ xi' := (dvd_add_right (dvd_mul_of_dvd_right h3q' _)).mp h3z
        have h3g : 3 ∣ Nat.gcd u v := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hu3) (Int.natCast_dvd.mp h3xi')
        rw [hcop] at h3g; omega
      · have h3xi' : (3 : ℤ) ∣ xi' := Int.natCast_dvd.mpr (Nat.dvd_of_mod_eq_zero hv3)
        have h3mul : (3 : ℤ) ∣ (2 : ℤ) ^ M * q' := (dvd_add_left h3xi').mp h3z
        have h3p : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
        have h3q' : (3 : ℤ) ∣ q' := by
          rcases h3p.dvd_or_dvd h3mul with h2m | hq''
          · have h3n : 3 ∣ 2 ^ M := by exact_mod_cast Int.natAbs_dvd.mpr h2m
            have h32 : 3 ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3n
            omega
          · exact hq''
        have h3g : 3 ∣ Nat.gcd u v := Nat.dvd_gcd (Int.natCast_dvd.mp h3q') (Nat.dvd_of_mod_eq_zero hv3)
        rw [hcop] at h3g; omega
    exact val3_eq_zero_of_not_dvd hnd3
  have hlocus : (∃ a b : ℕ, u = 2 ^ a ∧ v = 2 ^ b) →
      padicValNat 3 ((2 : ℤ) ^ M * q' + xi').natAbs ≤ Nat.log 3 (M + Nat.log 2 u + 1) + 2 := by
    rintro ⟨a, b, hua, hvb⟩
    have hlog2u : a = Nat.log 2 u := by rw [hua, Nat.log_pow (by decide)]
    have hmul_abs : ((2 : ℤ) ^ M * q').natAbs = 2 ^ (M + a) := by
      rw [Int.natAbs_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl, show q'.natAbs = u by rfl, hua, pow_add]
    have hb_lt_Ma : b < M + a := by
      have : 2 ^ b < 2 ^ (M + a) := calc 2 ^ b = v := hvb.symm
        _ < 2 ^ M := hv_lt
        _ ≤ 2 ^ (M + a) := Nat.pow_le_pow_right (by decide) (by omega)
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this
    have hbound := two_pow_sum_v3_locus hmul_abs hvb hb_lt_Ma
    have hlog_mono : Nat.log 3 (M + a - b) ≤ Nat.log 3 (M + Nat.log 2 u + 1) := Nat.log_mono_right (by omega)
    omega
  exact ⟨hg1, hu1, hv1, hcop, hv_lt, hne1, hne2, hval_eq, hg_log, hmod3_zero, hlocus⟩

/-! ## 2. Odd-Prime Factor Injectivity & Asymmetric `[0, L₁] × [0, L₂]` Zero Estimate -/

private lemma exists_odd_prime_ge5_div_one_of_not_two_pow {u v : ℕ}
    (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (hcop : Nat.Coprime u v) (hu3 : u % 3 ≠ 0) (hv3 : v % 3 ≠ 0)
    (hn2p : ¬ (∃ a b : ℕ, u = 2 ^ a ∧ v = 2 ^ b)) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ ((p ∣ u ∧ ¬ p ∣ v) ∨ (p ∣ v ∧ ¬ p ∣ u)) := by
  have hpow2_or_prime : ∀ n : ℕ, 1 ≤ n → n % 3 ≠ 0 →
      (∃ k : ℕ, n = 2 ^ k) ∨ (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n) := by
    intro n hn1 hn3
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases Nat.eq_or_lt_of_le hn1 with rfl | hn2
      · left; exact ⟨0, rfl⟩
      · set q := n.minFac
        have hq_pr : q.Prime := Nat.minFac_prime (by omega)
        have hq_dvd : q ∣ n := Nat.minFac_dvd n
        have hq_ne3 : q ≠ 3 := fun hq3 => hn3 (Nat.dvd_iff_mod_eq_zero.mp (hq3 ▸ hq_dvd))
        rcases eq_or_ne q 2 with hq2 | hq_ne2
        · obtain ⟨m, hm⟩ := (hq2 ▸ hq_dvd : 2 ∣ n)
          have hm3 : m % 3 ≠ 0 := fun hm0 => by rw [hm] at hn3; omega
          rcases ih m (by omega) (by omega) hm3 with ⟨k, rfl⟩ | ⟨p, hp_pr, hp5, hpm⟩
          · left; exact ⟨k + 1, by rw [hm, pow_succ']⟩
          · right; exact ⟨p, hp_pr, hp5, dvd_trans hpm ⟨2, by linarith⟩⟩
        · right
          have hq_two : 2 ≤ q := hq_pr.two_le
          have hq_odd : q % 2 = 1 := hq_pr.eq_two_or_odd.resolve_left hq_ne2
          exact ⟨q, hq_pr, by omega, hq_dvd⟩
  rcases hpow2_or_prime u hu1 hu3 with ⟨a, ha⟩ | ⟨p, hp_pr, hp5, hpu⟩
  · rcases hpow2_or_prime v hv1 hv3 with ⟨b, hb⟩ | ⟨p, hp_pr, hp5, hpv⟩
    · exact False.elim (hn2p ⟨a, b, ha, hb⟩)
    · refine ⟨p, hp_pr, hp5, Or.inr ⟨hpv, fun hpu => ?_⟩⟩
      have hpd : p ∣ Nat.gcd u v := Nat.dvd_gcd hpu hpv
      rw [hcop] at hpd; exact Nat.not_le.mpr hp_pr.two_le (Nat.le_of_dvd (by decide) hpd)
  · refine ⟨p, hp_pr, hp5, Or.inl ⟨hpu, fun hpv => ?_⟩⟩
    have hpd : p ∣ Nat.gcd u v := Nat.dvd_gcd hpu hpv
    rw [hcop] at hpd; exact Nat.not_le.mpr hp_pr.two_le (Nat.le_of_dvd (by decide) hpd)

lemma yPt_rat_sq_inj {u v : ℕ} (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (hcop : Nat.Coprime u v)
    (hu3 : u % 3 ≠ 0) (hv3 : v % 3 ≠ 0) (hn2p : ¬ (∃ a b : ℕ, u = 2 ^ a ∧ v = 2 ^ b)) :
    Function.Injective (fun ij : ℕ × ℕ =>
      ((4 : ℚ) ^ ij.1 * (((v ^ 2 : ℕ) : ℚ) / ((u ^ 2 : ℕ) : ℚ)) ^ ij.2)) := by
  obtain ⟨p, hp_pr, _, hp_br⟩ :=
    exists_odd_prime_ge5_div_one_of_not_two_pow hu1 hv1 hcop hu3 hv3 hn2p
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  have hu2_ne : ((u ^ 2 : ℕ) : ℚ) ≠ 0 := by positivity
  have heqQ : (4 : ℚ) ^ i₁ * ((v ^ 2 : ℕ) : ℚ) ^ j₁ * ((u ^ 2 : ℕ) : ℚ) ^ j₂ =
      (4 : ℚ) ^ i₂ * ((v ^ 2 : ℕ) : ℚ) ^ j₂ * ((u ^ 2 : ℕ) : ℚ) ^ j₁ := by
    dsimp only at heq
    rw [div_pow, div_pow] at heq
    have h1 := pow_ne_zero j₁ hu2_ne; have h2 := pow_ne_zero j₂ hu2_ne
    field_simp [h1, h2] at heq; linarith only [heq]
  have heqN : 4 ^ i₁ * (v ^ 2) ^ j₁ * (u ^ 2) ^ j₂ = 4 ^ i₂ * (v ^ 2) ^ j₂ * (u ^ 2) ^ j₁ := by
    exact_mod_cast heqQ
  have hfac4 : ∀ k : ℕ, (4 ^ k).factorization p = 0 := fun k => by
    exact Nat.factorization_eq_zero_of_not_dvd fun hd => by
      have hp2 : p ∣ 2 := hp_pr.dvd_of_dvd_pow (by rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul] at hd; exact hd)
      have := Nat.le_of_dvd (by decide) hp2; omega
  have hval_p := congrArg (fun n : ℕ => n.factorization p) heqN
  have hfp_mul : ∀ a b c : ℕ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      (a * b * c).factorization p = a.factorization p + b.factorization p + c.factorization p := by
    intro a b c ha hb hc
    rw [Nat.factorization_mul (mul_ne_zero ha hb) hc, Finsupp.add_apply,
      Nat.factorization_mul ha hb, Finsupp.add_apply]
  rw [hfp_mul _ _ _ (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by positivity)) (pow_ne_zero _ (by positivity)),
    hfp_mul _ _ _ (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by positivity)) (pow_ne_zero _ (by positivity)),
    hfac4, hfac4, zero_add, zero_add,
    ← pow_mul v 2 j₁, ← pow_mul u 2 j₂, ← pow_mul v 2 j₂, ← pow_mul u 2 j₁,
    Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hval_p
  have hj_eq : j₁ = j₂ := by
    rcases hp_br with ⟨hpu, hnpv⟩ | ⟨hpv, hnpu⟩
    · have hvp0 : v.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnpv
      have hup1 : 1 ≤ u.factorization p := hp_pr.factorization_pos_of_dvd (by omega) hpu
      rw [hvp0, mul_zero, zero_add] at hval_p; zify at hval_p; nlinarith
    · have hup0 : u.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnpu
      have hvp1 : 1 ≤ v.factorization p := hp_pr.factorization_pos_of_dvd (by omega) hpv
      rw [hup0, mul_zero, add_zero] at hval_p; zify at hval_p; nlinarith
  subst hj_eq
  have h4eq : 4 ^ i₁ = 4 ^ i₂ := by
    have heqN' : 4 ^ i₁ * ((v ^ 2) ^ j₁ * (u ^ 2) ^ j₁) = 4 ^ i₂ * ((v ^ 2) ^ j₁ * (u ^ 2) ^ j₁) := by
      simpa only [mul_assoc] using heqN
    exact Nat.eq_of_mul_eq_mul_right (mul_pos (pow_pos (by positivity) _) (pow_pos (by positivity) _)) heqN'
  exact Prod.ext ((Nat.pow_right_injective (by decide : 1 < 4)) h4eq) rfl

lemma xPt_injOn_rect {L₁ L₂ M : ℕ} (hLM : L₁ < M) :
    Set.InjOn (fun ij : ℕ × ℕ => ((ij.1 + ij.2 * M : ℕ) : ℚ))
      ↑((Finset.range (L₁ + 1)) ×ˢ (Finset.range (L₂ + 1))) := by
  intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at h1 h2
  have heqN : i₁ + j₁ * M = i₂ + j₂ * M := Nat.cast_injective (R := ℚ) heq
  have hi_eq : i₁ = i₂ := by
    have hm1 : (i₁ + j₁ * M) % M = i₁ := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hm2 : (i₂ + j₂ * M) % M = i₂ := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [← hm1, heqN, hm2]
  subst hi_eq
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right (by omega : 0 < M) (Nat.add_left_cancel heqN))

noncomputable def gridZeroSetRect (L₁ L₂ M : ℕ) (u₁ u₂ : ℚ) (P : BivPoly) : Finset (ℕ × ℕ) :=
  ((Finset.range (L₁ + 1)) ×ˢ (Finset.range (L₂ + 1))).filter fun ij =>
    evalXY P ((ij.1 + ij.2 * M : ℕ) : ℚ) (u₁ ^ ij.1 * u₂ ^ ij.2) = 0

def zeroBoundRect (L₁ L₂ k r : ℕ) : ℕ :=
  k + r + Nat.sqrt (8 * (L₁ + 1) * (L₂ + 1) * k * r)

lemma zeroBoundRect_add_le (L₁ L₂ k₁ k₂ r₁ r₂ : ℕ) :
    zeroBoundRect L₁ L₂ k₁ r₁ + zeroBoundRect L₁ L₂ k₂ r₂ ≤
      zeroBoundRect L₁ L₂ (k₁ + k₂) (r₁ + r₂) := by
  dsimp only [zeroBoundRect]
  have hsqrt : Nat.sqrt (8 * (L₁ + 1) * (L₂ + 1) * k₁ * r₁) +
      Nat.sqrt (8 * (L₁ + 1) * (L₂ + 1) * k₂ * r₂) ≤
      Nat.sqrt (8 * (L₁ + 1) * (L₂ + 1) * (k₁ + k₂) * (r₁ + r₂)) := by
    refine Nat.le_sqrt.mpr ?_
    set A := 8 * (L₁ + 1) * (L₂ + 1); set s₁ := Nat.sqrt (A * k₁ * r₁); set s₂ := Nat.sqrt (A * k₂ * r₂)
    have hcross : (2 * s₁ * s₂) ^ 2 ≤ (A * (k₁ * r₂ + k₂ * r₁)) ^ 2 := calc
      (2 * s₁ * s₂) ^ 2 = 4 * s₁ ^ 2 * s₂ ^ 2 := by ring
      _ ≤ 4 * (A * k₁ * r₁) * (A * k₂ * r₂) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.sqrt_le' _)) (Nat.sqrt_le' _)
      _ = A ^ 2 * (4 * (k₁ * r₂) * (k₂ * r₁)) := by ring
      _ ≤ A ^ 2 * (k₁ * r₂ + k₂ * r₁) ^ 2 := by
          refine Nat.mul_le_mul_left _ ?_; zify; nlinarith [sq_nonneg ((k₁ : ℤ) * r₂ - k₂ * r₁)]
      _ = (A * (k₁ * r₂ + k₂ * r₁)) ^ 2 := by ring
    have hcross' := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hcross
    calc (s₁ + s₂) * (s₁ + s₂) = s₁ * s₁ + s₂ * s₂ + 2 * s₁ * s₂ := by ring
      _ ≤ A * k₁ * r₁ + A * k₂ * r₂ + A * (k₁ * r₂ + k₂ * r₁) := by
          have hs1 : s₁ * s₁ ≤ A * k₁ * r₁ := by simpa [sq] using Nat.sqrt_le' (A * k₁ * r₁)
          have hs2 : s₂ * s₂ ≤ A * k₂ * r₂ := by simpa [sq] using Nat.sqrt_le' (A * k₂ * r₂)
          omega
      _ = A * (k₁ + k₂) * (r₁ + r₂) := by ring
  omega

private lemma card_gridZeroSetRect_of_xRoot {L₁ L₂ M : ℕ} (hLM : L₁ < M) {g : ℚ[X]} (hg : g ≠ 0) :
    (((Finset.range (L₁ + 1)) ×ˢ (Finset.range (L₂ + 1))).filter fun ij =>
      g.eval ((ij.1 + ij.2 * M : ℕ) : ℚ) = 0).card ≤ g.natDegree := by
  set S := ((Finset.range (L₁ + 1)) ×ˢ (Finset.range (L₂ + 1))).filter fun ij =>
    g.eval ((ij.1 + ij.2 * M : ℕ) : ℚ) = 0
  let f : ℕ × ℕ → ℚ := fun ij => ((ij.1 + ij.2 * M : ℕ) : ℚ)
  have hinj : Set.InjOn f ↑S := (xPt_injOn_rect hLM).mono fun ij hij => (Finset.mem_filter.mp hij).1
  have hsub : Finset.image f S ⊆ g.roots.toFinset := fun x hx => by
    rw [Finset.mem_image] at hx; rcases hx with ⟨ij, hij, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hg, IsRoot.def]; exact (Finset.mem_filter.mp hij).2
  have h1 : S.card = (Finset.image f S).card := (Finset.card_image_of_injOn hinj).symm
  have h2 := Finset.card_le_card hsub
  have h3 := Multiset.toFinset_card_le g.roots; have h4 := Polynomial.card_roots' g
  omega

/-- Asymmetric bivariate zero-set bound on `[0, L₁] × [0, L₂]` (`L₁ < M`). -/
lemma gridZeroSetRect_card_le {L₁ L₂ M : ℕ} {u₁ u₂ : ℚ} (hLM : L₁ < M)
    (hu1_pos : 0 < u₁) (hu2_pos : 0 < u₂)
    (hy_inj : Function.Injective (fun ij : ℕ × ℕ => u₁ ^ ij.1 * u₂ ^ ij.2)) :
    ∀ n : ℕ, ∀ P : BivPoly, P ≠ 0 → degX P + P.natDegree ≤ n →
      (gridZeroSetRect L₁ L₂ M u₁ u₂ P).card ≤ zeroBoundRect L₁ L₂ (degX P) P.natDegree := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hP_ne hdeg_sum
    by_cases hr0 : P.natDegree = 0
    · obtain ⟨g, hg⟩ := natDegree_eq_zero.mp hr0
      have hg_ne : g ≠ 0 := fun h => hP_ne (by rw [← hg, h, C_0])
      have hset : gridZeroSetRect L₁ L₂ M u₁ u₂ P =
          ((Finset.range (L₁ + 1)) ×ˢ (Finset.range (L₂ + 1))).filter fun ij =>
            g.eval ((ij.1 + ij.2 * M : ℕ) : ℚ) = 0 := by
        ext ij; simp [gridZeroSetRect, ← hg, evalXY_C]
      rw [hset, ← hg, degX_C, natDegree_C]
      have hle := card_gridZeroSetRect_of_xRoot hLM hg_ne (L₁ := L₁) (L₂ := L₂)
      dsimp only [zeroBoundRect]; omega
    · by_cases hk0 : degX P = 0
      · let Q : ℚ[X] := P.map (evalRingHom 0)
        have hQ_ne : Q ≠ 0 := fun hQ0 => by
          apply hP_ne; ext m
          obtain ⟨q, hq⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero (hk0 ▸ coeff_natDegree_le_degX P m))
          have hqm : Q.coeff m = 0 := by rw [hQ0, coeff_zero]
          simp only [Q, coeff_map, coe_evalRingHom] at hqm
          rw [← hq] at hqm ⊢; simp at hqm; simp [hqm]
        have hsub : (gridZeroSetRect L₁ L₂ M u₁ u₂ P).image (fun ij => u₁ ^ ij.1 * u₂ ^ ij.2) ⊆
            Q.roots.toFinset := fun y hy => by
          rw [Finset.mem_image] at hy; rcases hy with ⟨ij, hij, rfl⟩
          rw [Multiset.mem_toFinset, mem_roots hQ_ne, IsRoot.def]
          have hev := (Finset.mem_filter.mp hij).2; rwa [evalXY_degX_zero hk0] at hev
        have hc1 : (gridZeroSetRect L₁ L₂ M u₁ u₂ P).card =
            ((gridZeroSetRect L₁ L₂ M u₁ u₂ P).image (fun ij => u₁ ^ ij.1 * u₂ ^ ij.2)).card :=
          (Finset.card_image_of_injOn fun a _ b _ h => hy_inj h).symm
        have hc2 := Finset.card_le_card hsub; have hc3 := Multiset.toFinset_card_le Q.roots
        have hc4 := Polynomial.card_roots' Q; have hQd : Q.natDegree ≤ P.natDegree := natDegree_map_le
        rw [hk0]; dsimp only [zeroBoundRect]; simp only [mul_zero, zero_mul, Nat.sqrt_zero, add_zero]
        omega
      · have hk_pos : 1 ≤ degX P := Nat.pos_of_ne_zero hk0
        have hr_pos : 1 ≤ P.natDegree := Nat.pos_of_ne_zero hr0
        by_cases hP0 : P.coeff 0 = 0
        · obtain ⟨P', hP'⟩ := X_dvd_iff.mpr hP0
          have hP'_ne : P' ≠ 0 := fun h => hP_ne (by rw [hP', h, mul_zero])
          have hP'_degY : P.natDegree = P'.natDegree + 1 := by rw [hP', natDegree_X_mul hP'_ne]
          have hP'_degX : degX P = degX P' := by rw [hP', degX_X_mul]
          have hsub : gridZeroSetRect L₁ L₂ M u₁ u₂ P ⊆ gridZeroSetRect L₁ L₂ M u₁ u₂ P' := by
            intro ij hij; rw [gridZeroSetRect, Finset.mem_filter] at hij ⊢
            refine ⟨hij.1, ?_⟩
            have hm := hij.2; rw [hP', evalXY_mul, evalXY_X] at hm
            exact (mul_eq_zero.mp hm).resolve_left (by positivity)
          have hih := ih (degX P' + P'.natDegree) (by omega) P' hP'_ne le_rfl
          have hle_zb : zeroBoundRect L₁ L₂ (degX P') P'.natDegree ≤ zeroBoundRect L₁ L₂ (degX P) P.natDegree := by
            rw [hP'_degX, hP'_degY]; dsimp only [zeroBoundRect]
            exact Nat.add_le_add (by omega)
              (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left (8 * (L₁ + 1) * (L₂ + 1) * degX P') (Nat.le_succ P'.natDegree)))
          exact le_trans (Finset.card_le_card hsub) (le_trans hih hle_zb)
        · by_cases hcont_deg : 0 < P.content.natDegree
          · have hc_ne : P.content ≠ 0 := content_eq_zero_iff.not.mpr hP_ne
            have hpp_ne : P.primPart ≠ 0 := P.primPart_ne_zero
            have hdecomp := P.eq_C_content_mul_primPart
            have hP_degY : P.natDegree = P.primPart.natDegree := P.natDegree_primPart.symm
            have hP_degX : degX P = P.content.natDegree + degX P.primPart := by
              conv_lhs => rw [hdecomp]
              rw [degX_mul (C_ne_zero.mpr hc_ne) hpp_ne, degX_C]
            have hsub : gridZeroSetRect L₁ L₂ M u₁ u₂ P ⊆
                (((Finset.range (L₁ + 1)) ×ˢ (Finset.range (L₂ + 1))).filter fun ij =>
                  P.content.eval ((ij.1 + ij.2 * M : ℕ) : ℚ) = 0) ∪
                  gridZeroSetRect L₁ L₂ M u₁ u₂ P.primPart := by
              intro ij hij; rw [gridZeroSetRect, Finset.mem_filter] at hij
              rw [Finset.mem_union, Finset.mem_filter, gridZeroSetRect, Finset.mem_filter]
              have hm := hij.2; conv_lhs at hm => rw [hdecomp]
              rw [evalXY_mul, evalXY_C] at hm
              rcases mul_eq_zero.mp hm with h1 | h2
              · exact Or.inl ⟨hij.1, h1⟩
              · exact Or.inr ⟨hij.1, h2⟩
            have hc1 := card_gridZeroSetRect_of_xRoot hLM hc_ne (L₁ := L₁) (L₂ := L₂)
            have hih := ih (degX P.primPart + P.primPart.natDegree) (by omega) P.primPart hpp_ne le_rfl
            have hle_zb : P.content.natDegree + zeroBoundRect L₁ L₂ (degX P.primPart) P.primPart.natDegree ≤
                zeroBoundRect L₁ L₂ (degX P) P.natDegree := by
              rw [hP_degX, hP_degY]; dsimp only [zeroBoundRect]
              have hsq := Nat.sqrt_le_sqrt (Nat.mul_le_mul_right P.primPart.natDegree
                (Nat.mul_le_mul_left (8 * (L₁ + 1) * (L₂ + 1)) (Nat.le_add_left (degX P.primPart) P.content.natDegree)))
              omega
            exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add hc1 hih) hle_zb))
          · have hP_prim : P.IsPrimitive := by
              have hc_ne : P.content ≠ 0 := content_eq_zero_iff.not.mpr hP_ne
              obtain ⟨q, hq⟩ := natDegree_eq_zero.mp (by omega : P.content.natDegree = 0)
              have hq_ne : q ≠ 0 := fun h => hc_ne (by rw [← hq, h, C_0])
              have hu : IsUnit P.content := by rw [← hq]; exact isUnit_C.mpr hq_ne.isUnit
              rw [isPrimitive_iff_isUnit_of_C_dvd]; intro r hr
              exact isUnit_of_dvd_unit ((dvd_content_iff_C_dvd).mpr hr) hu
            let P_rat : Polynomial (RatFunc ℚ) := P.map (algebraMap ℚ[X] (RatFunc ℚ))
            by_cases hIrr : Irreducible P_rat
            · set Z := gridZeroSetRect L₁ L₂ M u₁ u₂ P
              by_contra hbig; push Not at hbig
              set N_z := 8 * (L₁ + 1) * (L₂ + 1) * degX P * P.natDegree
              have hZ_ge : Nat.sqrt N_z + 2 ≤ Z.card := by
                change degX P + P.natDegree + Nat.sqrt N_z < Z.card at hbig; omega
              have hZ_prod_gt : N_z < Z.card * (Z.card - 1) := by
                have hsq_lt : N_z < (Nat.sqrt N_z + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N_z
                have h1 : Nat.sqrt N_z + 1 ≤ Z.card - 1 := by omega
                have h2 : Nat.sqrt N_z + 1 ≤ Z.card := by omega
                nlinarith
              let shifts : Finset (ℤ × ℤ) :=
                (Finset.Icc (-(L₁ : ℤ)) L₁ ×ˢ Finset.Icc (-(L₂ : ℤ)) L₂).erase (0, 0)
              let diffMap : (ℕ × ℕ) × (ℕ × ℕ) → ℤ × ℤ :=
                fun pp => ((pp.2.1 : ℤ) - pp.1.1, (pp.2.2 : ℤ) - pp.1.2)
              have hmaps : ∀ pp ∈ Z.offDiag, diffMap pp ∈ shifts := by
                intro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hpp; rw [Finset.mem_offDiag] at hpp; dsimp only at hpp
                have hp1 := Finset.mem_product.mp (Finset.mem_filter.mp hpp.1).1
                have hp2 := Finset.mem_product.mp (Finset.mem_filter.mp hpp.2.1).1
                simp only [Finset.mem_range] at hp1 hp2
                rw [Finset.mem_erase]; dsimp only [diffMap]
                refine ⟨fun heq => hpp.2.2 (Prod.ext (by have h1 := (Prod.mk.inj heq).1; omega)
                  (by have h2 := (Prod.mk.inj heq).2; omega)), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                  Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
              have hshifts_card : shifts.card ≤ 4 * (L₁ + 1) * (L₂ + 1) := by
                have hle := Finset.card_le_card (Finset.erase_subset (0, 0)
                  (Finset.Icc (-(L₁ : ℤ)) L₁ ×ˢ Finset.Icc (-(L₂ : ℤ)) L₂))
                rw [Finset.card_product, Int.card_Icc, Int.card_Icc] at hle
                have hc1 : ((L₁ : ℤ) + 1 - -(L₁ : ℤ)).toNat = 2 * L₁ + 1 := by omega
                have hc2 : ((L₂ : ℤ) + 1 - -(L₂ : ℤ)).toNat = 2 * L₂ + 1 := by omega
                rw [hc1, hc2] at hle
                have hm1 := Nat.mul_le_mul (by omega : 2 * L₁ + 1 ≤ 2 * (L₁ + 1)) (by omega : 2 * L₂ + 1 ≤ 2 * (L₂ + 1))
                nlinarith
              have hfiber_bound : ∀ ab ∈ shifts,
                  (Z.offDiag.filter fun pp => diffMap pp = ab).card ≤ 2 * degX P * P.natDegree := by
                intro ab hab
                have hab_ne : ab ≠ (0, 0) := (Finset.mem_erase.mp hab).1
                let Δ : ℚ := (ab.1 : ℚ) + (ab.2 : ℚ) * M; let lam : ℚ := u₁ ^ ab.1 * u₂ ^ ab.2
                have hlam_pos : 0 < lam := by positivity
                have hlam_ne : lam ≠ 1 := fun hlam1 => by
                  have hzpow : ∀ (u : ℚ) (z : ℤ), 0 < u →
                      u ^ z = u ^ (z.toNat : ℤ) * (u ^ ((-z).toNat : ℤ))⁻¹ := fun u z _ => by
                    rcases le_or_gt 0 z with h | h
                    · rw [show ((-z).toNat : ℤ) = 0 by omega, zpow_zero, inv_one, mul_one, Int.toNat_of_nonneg h]
                    · rw [show (z.toNat : ℤ) = 0 by omega, zpow_zero, one_mul,
                        show ((-z).toNat : ℤ) = -z by omega, _root_.zpow_neg, inv_inv]
                  have heq_pos : u₁ ^ ab.1.toNat * u₂ ^ ab.2.toNat = u₁ ^ (-ab.1).toNat * u₂ ^ (-ab.2).toNat := by
                    dsimp [lam] at hlam1; rw [hzpow u₁ ab.1 hu1_pos, hzpow u₂ ab.2 hu2_pos] at hlam1
                    have hu1p : u₁ ^ (-ab.1).toNat ≠ 0 := by positivity
                    have hu2p : u₂ ^ (-ab.2).toNat ≠ 0 := by positivity
                    rw [zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast] at hlam1
                    field_simp [hu1p, hu2p] at hlam1; exact hlam1
                  have hinj := hy_inj (a₁ := (ab.1.toNat, ab.2.toNat)) (a₂ := ((-ab.1).toNat, (-ab.2).toNat)) heq_pos
                  exact hab_ne (Prod.ext (by have := (Prod.mk.inj hinj).1; omega) (by have := (Prod.mk.inj hinj).2; omega))
                let Q := P_shift P Δ lam
                let Q_rat : Polynomial (RatFunc ℚ) := Q.map (algebraMap ℚ[X] (RatFunc ℚ))
                have hnot_dvd_rat : ¬ (P_rat ∣ Q_rat) := by
                  rw [← IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map (RatFunc ℚ) hP_prim]
                  exact not_dvd_P_shift P hr_pos hP0 Δ lam hlam_pos hlam_ne
                have hres_rat_ne := Polynomial.resultant_ne_zero P_rat Q_rat (hIrr.coprime_iff_not_dvd.mpr hnot_dvd_rat)
                have hres_ne : Polynomial.resultant P Q ≠ 0 := fun h0 => hres_rat_ne <| by
                  have hinj_alg := FaithfulSMul.algebraMap_injective ℚ[X] (RatFunc ℚ)
                  change Polynomial.resultant P_rat Q_rat P_rat.natDegree Q_rat.natDegree = 0
                  rw [natDegree_map_eq_of_injective hinj_alg P, natDegree_map_eq_of_injective hinj_alg Q]
                  dsimp [P_rat, Q_rat]; rw [Polynomial.resultant_map_map, h0, map_zero]
                have hres_deg : (Polynomial.resultant P Q).natDegree ≤ 2 * degX P * P.natDegree := by
                  have hd := resultant_natDegree_le P Q
                  rw [max_eq_left (degX_P_shift_le P Δ lam)] at hd
                  have hP_shift_deg : Q.natDegree ≤ P.natDegree := P_shift_natDegree_le P Δ lam
                  exact le_trans hd (le_trans (Nat.mul_le_mul_right _ (by omega : P.natDegree + Q.natDegree ≤ 2 * P.natDegree))
                    (by rw [Nat.mul_right_comm]))
                let fib := Z.offDiag.filter fun pp => diffMap pp = ab
                have hinj_fib : Set.InjOn (fun pp : (ℕ × ℕ) × (ℕ × ℕ) => pp.1) ↑fib := by
                  intro ⟨p₁, p₂⟩ h1 ⟨q₁, q₂⟩ h2 hpq
                  dsimp at hpq; subst hpq
                  have h1m := Finset.mem_filter.mp h1; have h2m := Finset.mem_filter.mp h2
                  have heq_d : ((p₂.1 : ℤ) - p₁.1, (p₂.2 : ℤ) - p₁.2) =
                      ((q₂.1 : ℤ) - p₁.1, (q₂.2 : ℤ) - p₁.2) := h1m.2.trans h2m.2.symm
                  have h1e : (p₂.1 : ℤ) = q₂.1 := by linarith [(Prod.mk.inj heq_d).1]
                  have h2e : (p₂.2 : ℤ) = q₂.2 := by linarith [(Prod.mk.inj heq_d).2]
                  exact Prod.ext rfl (Prod.ext (by exact_mod_cast h1e) (by exact_mod_cast h2e))
                have hfib_sub : fib.image (fun pp => pp.1) ⊆
                    ((Finset.range (L₁ + 1)) ×ˢ (Finset.range (L₂ + 1))).filter fun ij =>
                      (Polynomial.resultant P Q).eval ((ij.1 + ij.2 * M : ℕ) : ℚ) = 0 := by
                  intro p₁ hp₁; rw [Finset.mem_image] at hp₁; rcases hp₁ with ⟨⟨p₁', p₂'⟩, hmem, rfl⟩
                  have hmem' := Finset.mem_filter.mp hmem
                  have hp1_Z := Finset.mem_filter.mp (Finset.mem_offDiag.mp hmem'.1).1
                  have hp2_Z := Finset.mem_filter.mp (Finset.mem_offDiag.mp hmem'.1).2.1
                  rw [Finset.mem_filter]; refine ⟨hp1_Z.1, ?_⟩
                  obtain ⟨Ares, Bres, _, _, hres_eq⟩ :=
                    Polynomial.exists_mul_add_mul_eq_C_resultant P Q le_rfl le_rfl (Or.inl (by omega))
                  have hx_shift : ((p₁'.1 + p₁'.2 * M : ℕ) : ℚ) + Δ = ((p₂'.1 + p₂'.2 * M : ℕ) : ℚ) := by
                    dsimp [Δ, diffMap] at *
                    have h1e : ((ab.1 : ℚ)) = (p₂'.1 : ℚ) - (p₁'.1 : ℚ) := by
                      have := (Prod.mk.inj hmem'.2).1; exact_mod_cast this.symm
                    have h2e : ((ab.2 : ℚ)) = (p₂'.2 : ℚ) - (p₁'.2 : ℚ) := by
                      have := (Prod.mk.inj hmem'.2).2; exact_mod_cast this.symm
                    push_cast; rw [h1e, h2e]; ring
                  have hy_shift : lam * (u₁ ^ p₁'.1 * u₂ ^ p₁'.2) = u₁ ^ p₂'.1 * u₂ ^ p₂'.2 := by
                    dsimp [lam]; rw [(Prod.mk.inj hmem'.2).1.symm, (Prod.mk.inj hmem'.2).2.symm,
                      ← zpow_natCast u₁ p₁'.1, ← zpow_natCast u₂ p₁'.2, ← zpow_natCast u₁ p₂'.1, ← zpow_natCast u₂ p₂'.2]
                    calc (u₁ ^ ((p₂'.1 : ℤ) - p₁'.1) * u₂ ^ ((p₂'.2 : ℤ) - p₁'.2)) * (u₁ ^ (p₁'.1 : ℤ) * u₂ ^ (p₁'.2 : ℤ))
                        = (u₁ ^ ((p₂'.1 : ℤ) - p₁'.1) * u₁ ^ (p₁'.1 : ℤ)) * (u₂ ^ ((p₂'.2 : ℤ) - p₁'.2) * u₂ ^ (p₁'.2 : ℤ)) := by ring
                      _ = u₁ ^ (p₂'.1 : ℤ) * u₂ ^ (p₂'.2 : ℤ) := by rw [← zpow_add₀ hu1_pos.ne', ← zpow_add₀ hu2_pos.ne']; ring_nf
                  have hev := congrArg (fun F => evalXY F ((p₁'.1 + p₁'.2 * M : ℕ) : ℚ) (u₁ ^ p₁'.1 * u₂ ^ p₁'.2)) hres_eq
                  rw [evalXY_add, evalXY_mul, evalXY_mul, evalXY_C, hp1_Z.2,
                    show evalXY Q ((p₁'.1 + p₁'.2 * M : ℕ) : ℚ) (u₁ ^ p₁'.1 * u₂ ^ p₁'.2) = 0 from
                      by dsimp [Q]; rw [evalXY_P_shift, hx_shift, hy_shift]; exact hp2_Z.2,
                    zero_mul, zero_mul, add_zero] at hev
                  exact hev.symm
                exact le_trans ((Finset.card_image_of_injOn hinj_fib).symm ▸ Finset.card_le_card hfib_sub)
                  (le_trans (card_gridZeroSetRect_of_xRoot hLM hres_ne (L₁ := L₁) (L₂ := L₂)) hres_deg)
              have hcard_off : Z.offDiag.card = Z.card * (Z.card - 1) := by
                rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
              have hsum_eq : Z.offDiag.card = ∑ ab ∈ shifts, (Z.offDiag.filter fun pp => diffMap pp = ab).card := by
                rw [← Finset.card_biUnion]
                · congr 1; ext pp; simp only [Finset.mem_biUnion, Finset.mem_filter]
                  exact ⟨fun h => ⟨diffMap pp, hmaps pp h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
                · intro _ _ _ _ hne; exact Finset.disjoint_left.mpr fun _ h1 h2 =>
                    hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
              have hfin : Z.card * (Z.card - 1) ≤ N_z := calc
                Z.card * (Z.card - 1) = Z.offDiag.card := hcard_off.symm
                _ ≤ shifts.card * (2 * degX P * P.natDegree) := by
                    rw [hsum_eq]; calc _ ≤ ∑ _ab ∈ shifts, (2 * degX P * P.natDegree) := Finset.sum_le_sum hfiber_bound
                      _ = _ := by simp [smul_eq_mul]
                _ ≤ (4 * (L₁ + 1) * (L₂ + 1)) * (2 * degX P * P.natDegree) := Nat.mul_le_mul_right _ hshifts_card
                _ = N_z := by dsimp [N_z]; ring
              omega
            · have hnot_irr : ¬ Irreducible P := by
                rwa [IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ) hP_prim]
              have hnot_unit : ¬ IsUnit P := fun ⟨u, hu⟩ => by
                have hd := congrArg natDegree u.mul_inv
                rw [natDegree_mul u.ne_zero u⁻¹.ne_zero, natDegree_one, hu] at hd; omega
              have hdecomp : ∃ A B : BivPoly, P = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
                by_contra hnone; push Not at hnone
                exact hnot_irr ⟨hnot_unit, fun a b hab => by
                  by_contra hboth; rw [not_or] at hboth; exact hboth.2 (hnone a b hab hboth.1)⟩
              rcases hdecomp with ⟨A, B, hAB, hAnu, hBnu⟩
              have hA_ne : A ≠ 0 := fun h => hP_ne (by rw [hAB, h, zero_mul])
              have hB_ne : B ≠ 0 := fun h => hP_ne (by rw [hAB, h, mul_zero])
              have hA_prim := isPrimitive_of_dvd hP_prim ⟨B, hAB⟩
              have hB_prim := isPrimitive_of_dvd hP_prim ⟨A, by rw [hAB, mul_comm]⟩
              have hdeg1 : ∀ C0 : BivPoly, C0.IsPrimitive → ¬ IsUnit C0 → 1 ≤ C0.natDegree := fun C0 hCp hCnu => by
                by_contra h0; obtain ⟨g, hg⟩ := natDegree_eq_zero.mp (by omega : C0.natDegree = 0)
                exact hCnu (by rw [← hg]; exact IsUnit.map C (isPrimitive_iff_isUnit_of_C_dvd.mp (hg ▸ hCp) g dvd_rfl))
              have hA_degY := hdeg1 A hA_prim hAnu; have hB_degY := hdeg1 B hB_prim hBnu
              have hdegY_add : P.natDegree = A.natDegree + B.natDegree := by rw [hAB, natDegree_mul hA_ne hB_ne]
              have hdegX_add : degX P = degX A + degX B := by rw [hAB, degX_mul hA_ne hB_ne]
              have hsub : gridZeroSetRect L₁ L₂ M u₁ u₂ P ⊆
                  gridZeroSetRect L₁ L₂ M u₁ u₂ A ∪ gridZeroSetRect L₁ L₂ M u₁ u₂ B := by
                intro ij hij; rw [gridZeroSetRect, Finset.mem_filter] at hij
                rw [Finset.mem_union, gridZeroSetRect, Finset.mem_filter, gridZeroSetRect, Finset.mem_filter]
                have hm := hij.2; rw [hAB, evalXY_mul] at hm
                rcases mul_eq_zero.mp hm with h1 | h2
                · exact Or.inl ⟨hij.1, h1⟩
                · exact Or.inr ⟨hij.1, h2⟩
              have ihA := ih (degX A + A.natDegree) (by omega) A hA_ne le_rfl
              have ihB := ih (degX B + B.natDegree) (by omega) B hB_ne le_rfl
              have hzb := zeroBoundRect_add_le L₁ L₂ (degX A) (degX B) A.natDegree B.natDegree
              rw [← hdegX_add, ← hdegY_add] at hzb
              exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add ihA ihB) hzb))

end CollatzAnalytic.ThreeAdicLTEAndAsymmetricZeroGridBase

-- APAF Bioinformatics | ThreeAdicLTEAndAsymmetricZeroGridBase.lean | Approved | 2026-12-13
