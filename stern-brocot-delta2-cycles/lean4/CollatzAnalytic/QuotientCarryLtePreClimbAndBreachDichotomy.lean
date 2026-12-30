/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.OneOneOneFreeSuperBlockBoundedAscentBase
import CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase

/-!
# Quotient-Carry 2-Adic LTE, Pre-Climb Budgets & Breach Dichotomy (`SB #746` File 1)

Standalone pure-Mathlib, zero-axiom formalisation of `W93-C1a` (zero legacy
`#613`/`#614`/`#689` hub imports, zero `MeasureTheory`, zero `Mathlib.NumberTheory.Padics`,
zero `maxHeartbeats` or `maxRecDepth` overrides, zero `sorryAx`, zero `Lean.ofReduceBool`;
`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`):

1. **Exact 2-adic Mersenne LTE & sign asymmetry:** for every `u ≥ 1`,
   `v_2(3^u - 1) = 1` (`u` odd) and `v_2(3^u - 1) = 2 + v_2(u) = 3 + v_2(u / 2)` (`u` even,
   reconciling Caveat 1), forcing strict 1-pair ascent `x_{j+1} > x_j` at `q_j = 1` for
   `u ∈ {3, 5, 6, 7}` and all `u ≥ 9`, contrasted against `v_2(3^u + 1) ∈ {1, 2}` (`3x - 1@5`).
2. **General odd quotient locks:** congruence `q_j ≡ 3^{-u_j} [MOD 2^{r_j}]` forcing
   `q_j ≥ (3^{-u_j} mod 2^{r_j}) ≥ 1`, mod-8 lock `(q_j % 8 = 5 ∨ q_j % 8 = 7) → r_j ∈ {1, 2}`
   for all `u_j ≥ 1`, and ultrametric lock
   `v_2(3^{u_j} - 1) < r_j → v_2(q_j - 1) = v_2(3^{u_j} - 1)`.
3. **Pure-integer pre-climb contraction & cycle budgets:**
   `3 * 2^{u_i} * (x_{i+1} + 1) ≤ 2 * 3^{u_i} * (x_i + 1)`, yielding
   `3^{u_j + k} * 2^U * q_j ≤ 2^k * 3^U * (x_0 + 1)` and `3^{u_j + k} * q_j < 2^{R + k} * (x_0 + 1)`
   (plus `k`-free corollaries `3^{u_j} * 2^U * q_j ≤ 3^U * (x_0 + 1)` and
   `3^{u_j} * q_j < 2^R * (x_0 + 1)`).
4. **Post-`358,872,302` breach dichotomy:** reuses `OneOneOneFreeSuperBlockBoundedAscentBase`
   to prove either `u_max ≤ 358,872,302` (`gammaAsc u_max < gammaBi`) or `u_max ≥ 358,872,303`,
   forcing `x_max ≥ 2^{358,872,303} - 1`, `y_max ≥ 3^{358,872,303} - 1`, `U ≥ 358,872,303`,
   `R ≥ 209,926,840`, `S ≥ 568,799,143`, and Wu-eliminated (`κ = 9` directly on `x_0`,
   Caveat 1) asymptotic ratio brackets (`α / (α - 1) ≈ 2.709511`, `α ≈ 1.584963`,
   `α^2 / (α - 1) ≈ 4.294474`).
-/

namespace CollatzAnalytic.QuotientCarryLtePreClimbAndBreachDichotomy

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.BidirectionalTwoLogAltitudeContractionBase
open CollatzAnalytic.OneOneOneFreeSuperBlockBoundedAscentBase
open CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase

/-! ## 1. Internal 2-Adic Valuation Utilities (`0` `Padic` Imports) -/

private lemma qcl_val2_eq_fact (n : ℕ) : padicValNat 2 n = n.factorization 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.padicValNat_def, Nat.factorization_def n Nat.prime_two]

private lemma qcl_val2_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    padicValNat 2 (m * n) = padicValNat 2 m + padicValNat 2 n := by
  simp only [qcl_val2_eq_fact, Nat.factorization_mul hm hn, Finsupp.add_apply]

private lemma qcl_val2_pow (k : ℕ) : padicValNat 2 (2 ^ k) = k := by
  rw [qcl_val2_eq_fact, Nat.Prime.factorization_pow Nat.prime_two]; simp

private lemma qcl_val2_odd {n : ℕ} (h : n % 2 = 1) : padicValNat 2 n = 0 := by
  rw [qcl_val2_eq_fact]; exact Nat.factorization_eq_zero_of_not_dvd (by omega)

private lemma qcl_val2_one_of_mod4_eq_two {n : ℕ} (h : n % 4 = 2) : padicValNat 2 n = 1 := by
  rw [show n = 2 * (n / 2) by omega, qcl_val2_mul (by decide) (by omega),
    show padicValNat 2 2 = 1 by simpa using qcl_val2_pow 1, qcl_val2_odd (by omega), add_zero]

private lemma qcl_pow_dvd_iff {k n : ℕ} (hn : n ≠ 0) : 2 ^ k ∣ n ↔ k ≤ padicValNat 2 n := by
  rw [qcl_val2_eq_fact]; exact Nat.prime_two.pow_dvd_iff_le_factorization hn

private lemma qcl_three_pow_mod4_even {k : ℕ} (hk : Even k) : 3 ^ k % 4 = 1 := by
  obtain ⟨t, rfl⟩ := hk
  induction t with
  | zero => norm_num
  | succ t ih => rw [show t + 1 + (t + 1) = (t + t) + 2 by omega, pow_add]; omega

private lemma qcl_three_pow_mod8 (k : ℕ) : 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
  induction k with
  | zero => left; norm_num
  | succ k ih => rw [pow_succ]; rcases ih with h | h <;> [right; left] <;> omega

private lemma qcl_odd_sum_geom_odd {a m : ℕ} (ha : a % 2 = 1) (hm : Odd m) :
    (∑ i ∈ Finset.range m, a ^ i) % 2 = 1 := by
  have hterm : ∀ i : ℕ, a ^ i % 2 = 1 := fun i => by
    induction i with
    | zero => norm_num
    | succ i ih => rw [pow_succ, Nat.mul_mod, ih, ha]
  have hsum : ∀ n : ℕ, (∑ i ∈ Finset.range n, a ^ i) % 2 = n % 2 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Nat.add_mod, ih, hterm n]; omega
  have hms := hsum m; obtain ⟨t, rfl⟩ := hm; omega

private lemma qcl_val2_pow_sub_one_odd {a m : ℕ} (ha_ge : 2 ≤ a) (ha_odd : a % 2 = 1)
    (hm : Odd m) : padicValNat 2 (a ^ m - 1) = padicValNat 2 (a - 1) := by
  have hfacZ : (a : ℤ) ^ m - 1 = ((a : ℤ) - 1) * ∑ i ∈ Finset.range m, (a : ℤ) ^ i := by
    simpa [NonCovariantSlopePinchingAndCyclotomicBase.cyclotomicQuot] using
      NonCovariantSlopePinchingAndCyclotomicBase.pow_sub_pow_eq_mul_cyclotomicQuot (a : ℤ) 1 m
  have hfac : a ^ m - 1 = (a - 1) * ∑ i ∈ Finset.range m, a ^ i := by
    have hc : ((a ^ m - 1 : ℕ) : ℤ) = (((a - 1) * ∑ i ∈ Finset.range m, a ^ i : ℕ) : ℤ) := by
      rw [Nat.cast_sub (one_le_pow₀ (by omega : 1 ≤ a)), Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_sum]
      simpa only [Nat.cast_pow, Nat.cast_one] using hfacZ
    exact_mod_cast hc
  have hsum_odd := qcl_odd_sum_geom_odd ha_odd hm
  rw [hfac, qcl_val2_mul (by omega) (by omega), qcl_val2_odd hsum_odd, add_zero]

private lemma qcl_val2_pow_add_one_odd {a m : ℕ} (ha_odd : a % 2 = 1) (hm : Odd m) :
    padicValNat 2 (a ^ m + 1) = padicValNat 2 (a + 1) := by
  have hfacZ : (a : ℤ) ^ m + 1 =
      ((a : ℤ) + 1) * ∑ i ∈ Finset.range m, (a : ℤ) ^ i * (-1 : ℤ) ^ (m - 1 - i) := by
    have h := NonCovariantSlopePinchingAndCyclotomicBase.pow_sub_pow_eq_mul_cyclotomicQuot
      (a : ℤ) (-1) m
    rw [hm.neg_one_pow] at h
    simpa [NonCovariantSlopePinchingAndCyclotomicBase.cyclotomicQuot, sub_neg_eq_add] using h
  set S : ℤ := ∑ i ∈ Finset.range m, (a : ℤ) ^ i * (-1 : ℤ) ^ (m - 1 - i)
  have hS_nn : 0 ≤ S := by
    by_contra hneg; push Not at hneg
    nlinarith [show (0 : ℤ) < (a : ℤ) ^ m + 1 by positivity, show (0 : ℤ) < (a : ℤ) + 1 by omega]
  set Q : ℕ := S.toNat
  have hQ_eqZ : (Q : ℤ) = S := Int.toNat_of_nonneg hS_nn
  have hfac : a ^ m + 1 = (a + 1) * Q := by
    exact_mod_cast (by push_cast; rw [hQ_eqZ]; exact hfacZ :
      ((a ^ m + 1 : ℕ) : ℤ) = (((a + 1) * Q : ℕ) : ℤ))
  have hQ_mod2 : (Q : ℤ) % 2 = 1 := by
    rw [hQ_eqZ]
    have hterm : ∀ i : ℕ, ((a : ℤ) ^ i * (-1 : ℤ) ^ (m - 1 - i)) % 2 = 1 := fun i => by
      have ha_p : ∀ k : ℕ, (a : ℤ) ^ k % 2 = 1 := fun k => by
        induction k with | zero => norm_num | succ k ih => rw [pow_succ, Int.mul_emod, ih]; omega
      have hn_p : ∀ k : ℕ, (-1 : ℤ) ^ k % 2 = 1 := fun k => by
        induction k with | zero => norm_num | succ k ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
      rw [Int.mul_emod, ha_p i, hn_p (m - 1 - i)]; norm_num
    have hsum_mod : ∀ n : ℕ,
        (∑ i ∈ Finset.range n, (a : ℤ) ^ i * (-1 : ℤ) ^ (m - 1 - i)) % 2 = (n : ℤ) % 2 := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, Int.add_emod, ih, hterm n]; omega
    have hms := hsum_mod m; obtain ⟨t, rfl⟩ := hm; omega
  have hQ_odd : Q % 2 = 1 := by omega
  have hQ_ne : Q ≠ 0 := by omega
  rw [hfac, qcl_val2_mul (by omega) hQ_ne, qcl_val2_odd hQ_odd, add_zero]

private lemma qcl_val2_three_pow_two_pow_sub_one :
    ∀ k : ℕ, 1 ≤ k → padicValNat 2 (3 ^ (2 ^ k) - 1) = k + 2
  | 0, hk => by omega
  | 1, _ => by
      show padicValNat 2 8 = 3
      simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using qcl_val2_pow 3
  | k + 2, _ => by
      have ih := qcl_val2_three_pow_two_pow_sub_one (k + 1) (by omega)
      set x : ℕ := 3 ^ (2 ^ (k + 1))
      have hx_ge : 2 ≤ x := (by decide : 2 ≤ 3 ^ 1).trans
        (Nat.pow_le_pow_right (by decide : 1 ≤ 3) (Nat.one_le_pow _ _ (by decide)))
      have hx_mod4 : x % 4 = 1 := qcl_three_pow_mod4_even ⟨2 ^ k, by rw [pow_succ]; ring⟩
      have hfac : 3 ^ (2 ^ (k + 2)) - 1 = (x - 1) * (x + 1) := by
        have hsq : 3 ^ (2 ^ (k + 2)) = x * x := by
          dsimp [x]; rw [← pow_add, ← two_mul, ← pow_succ']
        rw [hsq]; zify [show 1 ≤ x * x by nlinarith, show 1 ≤ x by omega]; ring
      rw [hfac, qcl_val2_mul (by omega) (by omega), ih,
        qcl_val2_one_of_mod4_eq_two (by omega : (x + 1) % 4 = 2)]

private lemma qcl_four_mul_pow2_lt_pow3 :
    ∀ u : ℕ, 10 ≤ u → 4 * u * 2 ^ u < 3 ^ u
  | 10, _ => by norm_num
  | u + 1, hu => by
      by_cases h10 : u = 9
      · subst h10; norm_num
      · have ih := qcl_four_mul_pow2_lt_pow3 u (by omega)
        calc 4 * (u + 1) * 2 ^ (u + 1) = 8 * (u + 1) * 2 ^ u := by rw [pow_succ]; ring
          _ ≤ 12 * u * 2 ^ u := by nlinarith [Nat.pow_pos (by decide : 0 < 2) (n := u)]
          _ = 3 * (4 * u * 2 ^ u) := by ring
          _ < 3 * 3 ^ u := by omega
          _ = 3 ^ (u + 1) := by rw [pow_succ']

private lemma qcl_pow2_succ_lt_pow3 :
    ∀ u : ℕ, 2 ≤ u → 2 ^ (u + 1) < 3 ^ u
  | 2, _ => by norm_num
  | u + 1, hu => by
      by_cases h2 : u = 1
      · subst h2; norm_num
      · have ih := qcl_pow2_succ_lt_pow3 u (by omega)
        have hpos : 0 < 2 ^ (u + 1) := Nat.pow_pos (by decide)
        calc 2 ^ (u + 1 + 1) = 2 * 2 ^ (u + 1) := by rw [pow_succ']
          _ < 3 * 3 ^ u := by omega
          _ = 3 ^ (u + 1) := by rw [pow_succ']

/-! ## 2. Exact Pure-Mersenne LTE, Sign Asymmetry & Strict 1-Pair Ascent (`W93-C1a`) -/

/-- **Exact 2-adic Mersenne LTE, strict 1-pair ascent, and sign-asymmetry separation (`W93-C1a`):**
Reconciles Caveat 1: for even `u ≥ 2`, `v_2(3^u - 1) = 2 + v_2(u) = 3 + v_2(u / 2)`
(`u = 2` gives `v_2(8) = 3 = 2 + v_2(2) = 3 + v_2(1)`). -/
theorem pure_mersenne_valley_drop_lte_and_sign_asymmetry {u : ℕ} (hu : 1 ≤ u) :
    let rPos := padicValNat 2 (3 ^ u - 1)
    let rNeg := padicValNat 2 (3 ^ u + 1)
    let x0 := 2 ^ u - 1
    let x1 := (3 ^ u - 1) / 2 ^ rPos
    (Odd u → rPos = 1 ∧ rNeg = 2) ∧
    (Even u → rPos = 2 + padicValNat 2 u ∧ rPos = 3 + padicValNat 2 (u / 2) ∧ rNeg = 1) ∧
    (rNeg = 1 ∨ rNeg = 2) ∧
    ((u = 3 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ 9 ≤ u) → x0 < x1) := by
  intro rPos rNeg x0 x1
  have hodd_branch : Odd u → rPos = 1 ∧ rNeg = 2 := fun hodd => by
    refine ⟨?_, ?_⟩
    · simpa [show padicValNat 2 2 = 1 by simpa using qcl_val2_pow 1] using
        qcl_val2_pow_sub_one_odd (a := 3) (by decide) (by decide) hodd
    · simpa [show padicValNat 2 4 = 2 by
        simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using qcl_val2_pow 2] using
        qcl_val2_pow_add_one_odd (a := 3) (by decide) hodd
  have heven_branch : Even u →
      rPos = 2 + padicValNat 2 u ∧ rPos = 3 + padicValNat 2 (u / 2) ∧ rNeg = 1 := fun hev => by
    set k : ℕ := padicValNat 2 u
    have hk_dvd : 2 ^ k ∣ u := by
      dsimp [k]; rw [qcl_val2_eq_fact]; exact Nat.ordProj_dvd u 2
    set m : ℕ := u / 2 ^ k
    have hm_eq : 2 ^ k * m = u := Nat.mul_div_cancel' hk_dvd
    have hm_odd : Odd m := Nat.odd_iff.mpr <| by
      by_contra hne
      have hle : k + 1 ≤ k := (qcl_pow_dvd_iff (by omega : u ≠ 0)).mp
        (by rw [pow_succ, ← hm_eq]; exact Nat.mul_dvd_mul_left _ (by omega : 2 ∣ m))
      omega
    have hk_ge1 : 1 ≤ k := (qcl_pow_dvd_iff (by omega : u ≠ 0)).mp
      (by obtain ⟨t, rfl⟩ := hev; exact ⟨t, by ring⟩)
    set a : ℕ := 3 ^ (2 ^ k)
    have ha_ge : 2 ≤ a := (by decide : 2 ≤ 3 ^ 1).trans
      (Nat.pow_le_pow_right (by decide : 1 ≤ 3) (Nat.one_le_pow _ _ (by decide)))
    have ha_odd : a % 2 = 1 := by
      have hm4 := qcl_three_pow_mod4_even (k := 2 ^ k) ⟨2 ^ (k - 1), by
        calc 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk_ge1]
          _ = 2 ^ (k - 1) + 2 ^ (k - 1) := two_mul _⟩
      dsimp [a]; omega
    have hrPos_eq : rPos = k + 2 := by
      dsimp [rPos]; rw [← hm_eq, pow_mul, qcl_val2_pow_sub_one_odd ha_ge ha_odd hm_odd]
      exact qcl_val2_three_pow_two_pow_sub_one k hk_ge1
    have hhalf_val : padicValNat 2 u = padicValNat 2 (u / 2) + 1 := by
      obtain ⟨t, rfl⟩ := hev
      rw [show (t + t) / 2 = t by omega, show t + t = 2 * t by ring,
        qcl_val2_mul (by decide) (by omega),
        show padicValNat 2 2 = 1 by simpa using qcl_val2_pow 1, add_comm]
    have hrNeg_eq : rNeg = 1 :=
      qcl_val2_one_of_mod4_eq_two (by have := qcl_three_pow_mod4_even hev; omega)
    exact ⟨by omega, by omega, hrNeg_eq⟩
  have hrNeg_in : rNeg = 1 ∨ rNeg = 2 := by
    rcases Nat.even_or_odd u with hev | hod
    · exact Or.inl (heven_branch hev).2.2
    · exact Or.inr (hodd_branch hod).2
  have hascent : (u = 3 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ 9 ≤ u) → x0 < x1 := fun hcase => by
    have hdiv : 2 ^ rPos ∣ 3 ^ u - 1 := by
      dsimp [rPos]; rw [qcl_val2_eq_fact]; exact Nat.ordProj_dvd (3 ^ u - 1) 2
    have hmul_eq : 2 ^ rPos * x1 = 3 ^ u - 1 := Nat.mul_div_cancel' hdiv
    have hlt_goal : 2 ^ rPos * x0 < 3 ^ u - 1 → x0 < x1 := fun hlt => by
      nlinarith [Nat.pow_pos (by decide : 0 < 2) (n := rPos)]
    rcases hcase with rfl | rfl | rfl | rfl | hge9
    · exact hlt_goal (by rw [(hodd_branch (by decide)).1]; dsimp [x0]; norm_num)
    · exact hlt_goal (by rw [(hodd_branch (by decide)).1]; dsimp [x0]; norm_num)
    · have hr : rPos = 3 := by
        have h := (heven_branch (by decide)).1
        have hv : padicValNat 2 6 = 1 := qcl_val2_one_of_mod4_eq_two (by decide)
        omega
      exact hlt_goal (by rw [hr]; dsimp [x0]; norm_num)
    · exact hlt_goal (by rw [(hodd_branch (by decide)).1]; dsimp [x0]; norm_num)
    · rcases Nat.even_or_odd u with hev | hod
      · have hge10 : 10 ≤ u := by obtain ⟨t, rfl⟩ := hev; omega
        have hr := (heven_branch hev).1
        have h2v_le : 2 ^ padicValNat 2 u ≤ u :=
          Nat.le_of_dvd (by omega) (by rw [qcl_val2_eq_fact]; exact Nat.ordProj_dvd u 2)
        have h2r_le : 2 ^ rPos ≤ 4 * u := by
          rw [hr, pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]; exact Nat.mul_le_mul_left 4 h2v_le
        have h1 : 2 ^ rPos * 2 ^ u ≤ 4 * u * 2 ^ u := Nat.mul_le_mul_right _ h2r_le
        have h2 : 2 ^ rPos * x0 < 2 ^ rPos * 2 ^ u :=
          Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))
            (Nat.pow_pos (by decide))
        exact hlt_goal (by have := qcl_four_mul_pow2_lt_pow3 u hge10; omega)
      · have hr : rPos = 1 := (hodd_branch hod).1
        have h2 : 2 ^ rPos * x0 < 2 ^ (u + 1) := by
          rw [hr, show 2 ^ (u + 1) = 2 * 2 ^ u by rw [pow_succ']]
          exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)) (by decide)
        exact hlt_goal (by have := qcl_pow2_succ_lt_pow3 u (by omega); omega)
  exact ⟨hodd_branch, heven_branch, hrNeg_in, hascent⟩

/-! ## 3. General Odd Quotient Floor, Mod-8 & Ultrametric Locks (`W93-C1a`) -/

/-- **General odd quotient `q_j` congruence, mod-8 lock, and ultrametric lock (`W93-C1a`).** -/
theorem quotient_carry_2adic_floor_mod8_and_ultrametric_lock
    {u r q : ℕ} (hu : 1 ≤ u) (hr : 1 ≤ r) (hq_odd : Odd q)
    (hdvd : 2 ^ r ∣ 3 ^ u * q - 1) :
    (∃ ρ : ℕ, 1 ≤ ρ ∧ ρ < 2 ^ r ∧ 3 ^ u * ρ ≡ 1 [MOD 2 ^ r] ∧
      (∀ ρ' : ℕ, ρ' < 2 ^ r → 3 ^ u * ρ' ≡ 1 [MOD 2 ^ r] → ρ' = ρ) ∧
      q % 2 ^ r = ρ ∧ ρ ≤ q) ∧
    ((q % 8 = 5 ∨ q % 8 = 7) → r = 1 ∨ r = 2) ∧
    (padicValNat 2 (3 ^ u - 1) < r → q ≠ 1 ∧ padicValNat 2 (q - 1) = padicValNat 2 (3 ^ u - 1)) := by
  have hpos_3u : 1 ≤ 3 ^ u := Nat.one_le_pow _ _ (by decide)
  have hq_pos : 1 ≤ q := by obtain ⟨t, rfl⟩ := hq_odd; omega
  have h3uq_ge : 1 ≤ 3 ^ u * q := Nat.mul_pos hpos_3u hq_pos
  have hcong_q : 3 ^ u * q ≡ 1 [MOD 2 ^ r] := by
    obtain ⟨t, ht⟩ := hdvd
    change (3 ^ u * q) % 2 ^ r = 1 % 2 ^ r
    rw [show 3 ^ u * q = 1 + 2 ^ r * t by omega, Nat.add_mul_mod_self_left]
  have hcop : Nat.Coprime (3 ^ u) (2 ^ r) := (show Nat.Coprime 3 2 by decide).pow u r
  have hmod_inv : ∃ ρ : ℕ, 1 ≤ ρ ∧ ρ < 2 ^ r ∧ 3 ^ u * ρ ≡ 1 [MOD 2 ^ r] ∧
      (∀ ρ' : ℕ, ρ' < 2 ^ r → 3 ^ u * ρ' ≡ 1 [MOD 2 ^ r] → ρ' = ρ) ∧
      q % 2 ^ r = ρ ∧ ρ ≤ q := by
    set ρ := q % 2 ^ r
    have hρ_lt : ρ < 2 ^ r := Nat.mod_lt q (Nat.pow_pos (by decide))
    have hρ_cong : 3 ^ u * ρ ≡ 1 [MOD 2 ^ r] :=
      (Nat.ModEq.mul_left (3 ^ u) (Nat.mod_modEq q (2 ^ r))).trans hcong_q
    have hρ_ge1 : 1 ≤ ρ := by
      by_contra h0
      have hρ0 : ρ = 0 := by omega
      rw [hρ0, mul_zero] at hρ_cong
      have hmod0 : 1 % 2 ^ r = 0 := by
        simpa [Nat.ModEq] using hρ_cong.symm
      have h2r_ge2 : 2 ≤ 2 ^ r := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr
      rw [Nat.mod_eq_of_lt (by omega)] at hmod0; omega
    have huniq : ∀ ρ' : ℕ, ρ' < 2 ^ r → 3 ^ u * ρ' ≡ 1 [MOD 2 ^ r] → ρ' = ρ := fun ρ' hlt hc' => by
      have hc := Nat.ModEq.cancel_left_of_coprime hcop.symm (hc'.trans hρ_cong.symm)
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hρ_lt] at hc
    exact ⟨ρ, hρ_ge1, hρ_lt, hρ_cong, huniq, rfl, Nat.mod_le q (2 ^ r)⟩
  have hmod8 : (q % 8 = 5 ∨ q % 8 = 7) → r = 1 ∨ r = 2 := fun hq8 => by
    by_contra hge
    have h8_dvd : 8 ∣ 3 ^ u * q - 1 :=
      dvd_trans ((by norm_num : 8 = 2 ^ 3) ▸ pow_dvd_pow 2 (by omega : 3 ≤ r)) hdvd
    have h3q_m : (3 ^ u * q) % 8 = 1 := by omega
    rw [Nat.mul_mod] at h3q_m
    rcases qcl_three_pow_mod8 u with h3 | h3 <;> rcases hq8 with hq5 | hq7
    · rw [h3, hq5] at h3q_m; omega
    · rw [h3, hq7] at h3q_m; omega
    · rw [h3, hq5] at h3q_m; omega
    · rw [h3, hq7] at h3q_m; omega
  have hultra : padicValNat 2 (3 ^ u - 1) < r →
      q ≠ 1 ∧ padicValNat 2 (q - 1) = padicValNat 2 (3 ^ u - 1) := fun hlt => by
    set v0 := padicValNat 2 (3 ^ u - 1)
    have h3u_sub_pos : 1 ≤ 3 ^ u - 1 := by
      have : 3 ≤ 3 ^ u := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hu
      omega
    have hq_ne1 : q ≠ 1 := fun h1 => by
      subst h1; rw [mul_one] at hdvd
      have := (qcl_pow_dvd_iff (by omega : 3 ^ u - 1 ≠ 0)).mp hdvd; omega
    have hdecomp : 3 ^ u * q - 1 = 3 ^ u * (q - 1) + (3 ^ u - 1) := by
      zify [h3uq_ge, hq_pos, hpos_3u]; ring
    have h2v_dvd_sum : 2 ^ (v0 + 1) ∣ 3 ^ u * q - 1 :=
      dvd_trans (pow_dvd_pow 2 (by omega : v0 + 1 ≤ r)) hdvd
    have h2v0_dvd_B : 2 ^ v0 ∣ 3 ^ u - 1 := by
      dsimp [v0]; rw [qcl_val2_eq_fact]; exact Nat.ordProj_dvd (3 ^ u - 1) 2
    have h2v0_nd_B : ¬ (2 ^ (v0 + 1) ∣ 3 ^ u - 1) := fun h => by
      have := (qcl_pow_dvd_iff (by omega : 3 ^ u - 1 ≠ 0)).mp h; omega
    have h2v0_dvd_A : 2 ^ v0 ∣ 3 ^ u * (q - 1) := by
      have hd1 := dvd_trans (pow_dvd_pow 2 (Nat.le_succ v0)) h2v_dvd_sum
      rw [hdecomp] at hd1; exact (Nat.dvd_add_left h2v0_dvd_B).mp hd1
    have h2v0_nd_A : ¬ (2 ^ (v0 + 1) ∣ 3 ^ u * (q - 1)) := fun h => by
      rw [hdecomp] at h2v_dvd_sum; exact h2v0_nd_B ((Nat.dvd_add_right h).mp h2v_dvd_sum)
    have hA_ne : 3 ^ u * (q - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have hvA : padicValNat 2 (3 ^ u * (q - 1)) = v0 := by
      have hge := (qcl_pow_dvd_iff hA_ne).mp h2v0_dvd_A
      have hlt' : padicValNat 2 (3 ^ u * (q - 1)) < v0 + 1 := by
        by_contra hc; push Not at hc; exact h2v0_nd_A ((qcl_pow_dvd_iff hA_ne).mpr hc)
      omega
    have h3u_odd : 3 ^ u % 2 = 1 := by have := qcl_three_pow_mod8 u; omega
    rw [qcl_val2_mul (by omega) (by omega), qcl_val2_odd h3u_odd, zero_add] at hvA
    exact ⟨hq_ne1, hvA⟩
  exact ⟨hmod_inv, hmod8, hultra⟩

/-! ## 4. Pure-Integer Run-Pair Pre-Climb Contraction & Cycle Budgets (`W93-C1a`) -/

/-- Single run-pair pre-climb contraction (`3 * 2^u * (xNext + 1) ≤ 2 * 3^u * (x + 1)`). -/
theorem run_pair_single_step_preclimb_contraction
    {u r q x xNext : ℕ} (hu : 1 ≤ u) (hr : 1 ≤ r) (hq : 1 ≤ q)
    (hx : x + 1 = 2 ^ u * q) (hnext : 2 ^ r * xNext = 3 ^ u * q - 1) :
    3 * 2 ^ u * (xNext + 1) ≤ 2 * 3 ^ u * (x + 1) := by
  have h2r_ge2 : 2 ≤ 2 ^ r := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr
  have h3u_ge3 : 3 ≤ 3 ^ u := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hu
  have h2x : 2 * xNext ≤ 3 ^ u * q - 1 := (Nat.mul_le_mul_right xNext h2r_ge2).trans (by omega)
  have h3uq_ge3 : 3 ≤ 3 ^ u * q := by nlinarith
  have h2x1 : 2 * (xNext + 1) ≤ 3 ^ u * q + 1 := by omega
  have hmul := Nat.mul_le_mul_left (3 * 2 ^ u) h2x1
  have hstep : 3 * 2 ^ u * (3 ^ u * q + 1) ≤ 4 * 3 ^ u * (2 ^ u * q) := by
    nlinarith [h3uq_ge3, Nat.pow_pos (by decide : 0 < 2) (n := u)]
  rw [hx]
  have hcomb : 2 * (3 * 2 ^ u * (xNext + 1)) ≤ 2 * (2 * 3 ^ u * (2 ^ u * q)) := by
    calc 2 * (3 * 2 ^ u * (xNext + 1)) = 3 * 2 ^ u * (2 * (xNext + 1)) := by ring
      _ ≤ 3 * 2 ^ u * (3 ^ u * q + 1) := hmul
      _ ≤ 4 * 3 ^ u * (2 ^ u * q) := hstep
      _ = 2 * (2 * 3 ^ u * (2 ^ u * q)) := by ring
  exact le_of_mul_le_mul_left hcomb (by decide)

/-- **Exact `k`-pair pre-climb contraction & cycle budgets (`W93-C1a`).** -/
theorem run_pair_preclimb_pure_int_contraction_and_cycle_budget
    {k : ℕ} (us rs qs xs : ℕ → ℕ) {U R S uj qj : ℕ}
    (hstep_u : ∀ i < k, 1 ≤ us i) (hstep_r : ∀ i < k, 1 ≤ rs i) (hstep_q : ∀ i < k, 1 ≤ qs i)
    (hx_eq : ∀ i < k, xs i + 1 = 2 ^ (us i) * qs i)
    (hnext_eq : ∀ i < k, 2 ^ (rs i) * xs (i + 1) = 3 ^ (us i) * qs i - 1)
    (hxj : xs k + 1 = 2 ^ uj * qj)
    (hU_cover : (∑ i ∈ Finset.range k, us i) + uj ≤ U)
    (hS : S = U + R) (hcyc : 3 ^ U < 2 ^ S) :
    3 ^ (uj + k) * 2 ^ U * qj ≤ 2 ^ k * 3 ^ U * (xs 0 + 1) ∧
    3 ^ (uj + k) * qj < 2 ^ (R + k) * (xs 0 + 1) ∧
    3 ^ uj * 2 ^ U * qj ≤ 3 ^ U * (xs 0 + 1) ∧
    3 ^ uj * qj < 2 ^ R * (xs 0 + 1) := by
  have hiter : ∀ m : ℕ, m ≤ k →
      3 ^ m * 2 ^ (∑ i ∈ Finset.range m, us i) * (xs m + 1) ≤
        2 ^ m * 3 ^ (∑ i ∈ Finset.range m, us i) * (xs 0 + 1) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        have hih := ih (by omega)
        have hs := run_pair_single_step_preclimb_contraction
          (hstep_u m (by omega)) (hstep_r m (by omega)) (hstep_q m (by omega))
          (hx_eq m (by omega)) (hnext_eq m (by omega))
        rw [Finset.sum_range_succ, pow_succ' 3 m, pow_succ' 2 m, pow_add 2, pow_add 3]
        set Um := ∑ i ∈ Finset.range m, us i
        calc 3 * 3 ^ m * (2 ^ Um * 2 ^ us m) * (xs (m + 1) + 1)
            = (3 ^ m * 2 ^ Um) * (3 * 2 ^ us m * (xs (m + 1) + 1)) := by ring
          _ ≤ (3 ^ m * 2 ^ Um) * (2 * 3 ^ us m * (xs m + 1)) := Nat.mul_le_mul_left _ hs
          _ = (2 * 3 ^ us m) * (3 ^ m * 2 ^ Um * (xs m + 1)) := by ring
          _ ≤ (2 * 3 ^ us m) * (2 ^ m * 3 ^ Um * (xs 0 + 1)) := Nat.mul_le_mul_left _ hih
          _ = 2 * 2 ^ m * (3 ^ Um * 3 ^ us m) * (xs 0 + 1) := by ring
  set Uk := ∑ i ∈ Finset.range k, us i
  have hfull := hiter k le_rfl; rw [hxj] at hfull
  have hgap : 2 ^ (U - (Uk + uj)) ≤ 3 ^ (U - (Uk + uj)) := Nat.pow_le_pow_left (by decide) _
  have hUeq : (U - (Uk + uj)) + (Uk + uj) = U := Nat.sub_add_cancel hU_cover
  have hb1 : 3 ^ (uj + k) * 2 ^ U * qj ≤ 2 ^ k * 3 ^ U * (xs 0 + 1) := by
    have hmul_3uj : 3 ^ (uj + k) * 2 ^ (Uk + uj) * qj ≤ 2 ^ k * 3 ^ (Uk + uj) * (xs 0 + 1) := by
      have h1 := Nat.mul_le_mul_left (3 ^ uj) hfull
      have hL : 3 ^ uj * (3 ^ k * 2 ^ Uk * (2 ^ uj * qj)) = 3 ^ (uj + k) * 2 ^ (Uk + uj) * qj := by
        rw [pow_add, pow_add]; ring
      have hR : 3 ^ uj * (2 ^ k * 3 ^ Uk * (xs 0 + 1)) = 2 ^ k * 3 ^ (Uk + uj) * (xs 0 + 1) := by
        rw [pow_add]; ring
      rwa [hL, hR] at h1
    have h2U : 2 ^ U = 2 ^ (U - (Uk + uj)) * 2 ^ (Uk + uj) := by rw [← pow_add, hUeq]
    have h3U : 3 ^ U = 3 ^ (U - (Uk + uj)) * 3 ^ (Uk + uj) := by rw [← pow_add, hUeq]
    calc 3 ^ (uj + k) * 2 ^ U * qj
        = 2 ^ (U - (Uk + uj)) * (3 ^ (uj + k) * 2 ^ (Uk + uj) * qj) := by rw [h2U]; ring
      _ ≤ 3 ^ (U - (Uk + uj)) * (2 ^ k * 3 ^ (Uk + uj) * (xs 0 + 1)) := Nat.mul_le_mul hgap hmul_3uj
      _ = 2 ^ k * 3 ^ U * (xs 0 + 1) := by rw [h3U]; ring
  have hb2 : 3 ^ (uj + k) * qj < 2 ^ (R + k) * (xs 0 + 1) :=
    lt_of_mul_lt_mul_left (a := 2 ^ U) (by
      calc 2 ^ U * (3 ^ (uj + k) * qj) = 3 ^ (uj + k) * 2 ^ U * qj := by ring
        _ ≤ 2 ^ k * 3 ^ U * (xs 0 + 1) := hb1
        _ < 2 ^ k * 2 ^ S * (xs 0 + 1) := Nat.mul_lt_mul_of_pos_right
            (Nat.mul_lt_mul_of_pos_left hcyc (Nat.pow_pos (by decide))) (Nat.succ_pos _)
        _ = 2 ^ U * (2 ^ (R + k) * (xs 0 + 1)) := by rw [hS, pow_add, pow_add]; ring) (Nat.zero_le _)
  have hb3 : 3 ^ uj * 2 ^ U * qj ≤ 3 ^ U * (xs 0 + 1) :=
    le_of_mul_le_mul_left (a := 2 ^ k) (by
      calc 2 ^ k * (3 ^ uj * 2 ^ U * qj)
          ≤ 3 ^ k * (3 ^ uj * 2 ^ U * qj) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) k)
        _ = 3 ^ (uj + k) * 2 ^ U * qj := by rw [pow_add]; ring
        _ ≤ 2 ^ k * 3 ^ U * (xs 0 + 1) := hb1
        _ = 2 ^ k * (3 ^ U * (xs 0 + 1)) := by ring) (Nat.pow_pos (by decide))
  have hb4 : 3 ^ uj * qj < 2 ^ R * (xs 0 + 1) :=
    lt_of_mul_lt_mul_left (a := 2 ^ U) (by
      calc 2 ^ U * (3 ^ uj * qj) = 3 ^ uj * 2 ^ U * qj := by ring
        _ ≤ 3 ^ U * (xs 0 + 1) := hb3
        _ < 2 ^ S * (xs 0 + 1) := Nat.mul_lt_mul_of_pos_right hcyc (Nat.succ_pos _)
        _ = 2 ^ U * (2 ^ R * (xs 0 + 1)) := by rw [hS, pow_add]; ring) (Nat.zero_le _)
  exact ⟨hb1, hb2, hb3, hb4⟩

/-! ## 5. Post-`358,872,302` Breach Dichotomy & Asymptotic Ratio Brackets (`W93-C1a`) -/

/-- Exact rational brackets for the Wu-eliminated pre-climb asymptotic ratios
`α / (α - 1) ≈ 2.709511`, `α ≈ 1.584963`, and `α^2 / (α - 1) ≈ 4.294474`. -/
theorem preclimb_asymptotic_ratio_brackets :
    let α : ℝ := Real.log 3 / Real.log 2
    ((2709511 / 1000000 : ℝ) < α / (α - 1) ∧ α / (α - 1) < (2709512 / 1000000 : ℝ)) ∧
    ((1584962 / 1000000 : ℝ) < α ∧ α < (1584963 / 1000000 : ℝ)) ∧
    ((4294473 / 1000000 : ℝ) < α ^ 2 / (α - 1) ∧ α ^ 2 / (α - 1) < (4294475 / 1000000 : ℝ)) := by
  have ⟨hα_lo, hα_hi⟩ := log2_3_high_precision_bounds
  intro α
  exact ⟨⟨by rw [lt_div_iff₀ (by linarith)]; linarith, by rw [div_lt_iff₀ (by linarith)]; linarith⟩,
    ⟨by linarith, by linarith⟩,
    ⟨by rw [lt_div_iff₀ (by linarith)]; nlinarith, by rw [div_lt_iff₀ (by linarith)]; nlinarith⟩⟩

/-- **Post-`358,872,302` Breach Height & Period Dichotomy (`W93-C1a`, `0` Axioms):**
Reuses `bounded_ascent_staircase_growth_base_lt_gammaBi_le_358872302` and applies
Wu's `κ = 9` measure directly on `x_0` (Caveat 1: `x_0 ≤ (C_9 / 3) * S^{10}`). -/
theorem post_w92_umax_358872302_breach_height_and_period_dichotomy
    {C₉ : ℝ} (hmeas : HasTwoLogMeasure 9 C₉)
    {uMax U R S : ℕ} {x0 xMax yMax : ℤ}
    (hu : 1 ≤ uMax) (hx0 : 1 ≤ x0) (huU : uMax ≤ U) (hS : S = U + R)
    (hcyc : (3 : ℤ) ^ U < (2 : ℤ) ^ S)
    (hupper : (2 : ℤ) ^ S * x0 ^ U ≤ (3 * x0 + 1) ^ U)
    (hxMax : (2 : ℤ) ^ uMax - 1 ≤ xMax) (hyMax : (3 : ℤ) ^ uMax - 1 ≤ yMax)
    (hbudget : (3 : ℤ) ^ uMax * (2 : ℤ) ^ U ≤ (3 : ℤ) ^ U * (x0 + 1)) :
    (uMax ≤ 358872302 ∧ gammaAsc uMax < gammaBi) ∨
    (358872303 ≤ uMax ∧ gammaBi < gammaAsc uMax ∧
      (2 : ℤ) ^ 358872303 - 1 ≤ xMax ∧ (3 : ℤ) ^ 358872303 - 1 ≤ yMax ∧
      358872303 ≤ U ∧ 209926840 ≤ R ∧ 568799143 ≤ S ∧
      (x0 : ℝ) ≤ (C₉ / 3) * (S : ℝ) ^ (10 : ℕ) ∧
      (let α : ℝ := Real.log 3 / Real.log 2
       let wuLog : ℝ := (Real.log (C₉ / 3 + 1) + 10 * Real.log (S : ℝ)) / Real.log 2
       (α / (α - 1)) * (uMax : ℝ) - wuLog / (α - 1) ≤ (U : ℝ) ∧
       α * (uMax : ℝ) - wuLog ≤ (R : ℝ) ∧
       (α ^ 2 / (α - 1)) * (uMax : ℝ) - (α / (α - 1)) * wuLog ≤ (S : ℝ))) := by
  have hcut := bounded_ascent_staircase_growth_base_lt_gammaBi_le_358872302
  by_cases hle : uMax ≤ 358872302
  · exact Or.inl ⟨hle, (hcut.2.2.1 uMax hu).mpr hle⟩
  · right
    have hu_ge : 358872303 ≤ uMax := by omega
    have hgam : gammaBi < gammaAsc uMax := hcut.2.2.2.2.trans_le (hcut.1 358872303 uMax hu_ge)
    have hU_ge : 358872303 ≤ U := hu_ge.trans huU
    have ⟨hα_lo, _⟩ := log2_3_high_precision_bounds
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set α : ℝ := Real.log 3 / Real.log 2
    have hα_gt1 : 1 < α := by linarith
    have hU_lt_S : U ≤ S := by omega
    have hU_pos : 1 ≤ U := by omega
    have hlog_cyc : α * (U : ℝ) < (S : ℝ) := by
      have h := Real.log_lt_log (by positivity) (by exact_mod_cast hcyc : (3 : ℝ) ^ U < (2 : ℝ) ^ S)
      rw [Real.log_pow, Real.log_pow] at h
      dsimp [α]; rw [div_mul_eq_mul_div, div_lt_iff₀ hl2]; linarith
    have hSR : (S : ℝ) = (U : ℝ) + (R : ℝ) := by exact_mod_cast hS
    have hR_ge : 209926840 ≤ R := by
      have hU_R : (358872303 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU_ge
      have hR_gt : (209926839 : ℝ) < (R : ℝ) := by nlinarith only [hα_lo, hlog_cyc, hSR, hU_R]
      have hz : 209926839 < R := by exact_mod_cast hR_gt
      omega
    have hS_ge : 568799143 ≤ S := by omega
    have hwu_fl := reduced_ray_wu_kappa9_period_floor hmeas le_rfl hx0 (by decide : 1 ≤ 1)
      hU_pos hU_lt_S hcyc hupper
    have hx0_wu : (x0 : ℝ) ≤ (C₉ / 3) * (S : ℝ) ^ (10 : ℕ) := by
      simpa only [Int.cast_one, mul_one] using hwu_fl.2.1
    have hC9_pos : 0 < C₉ := hmeas.2.1
    have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
    have hS10_ge1 : (1 : ℝ) ≤ (S : ℝ) ^ (10 : ℕ) :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ S))
    set wuLog : ℝ := (Real.log (C₉ / 3 + 1) + 10 * Real.log (S : ℝ)) / Real.log 2
    have hx01_pos : (0 : ℝ) < (x0 : ℝ) + 1 := by exact_mod_cast (by omega : 0 < x0 + 1)
    have hlog_x01 : Real.log ((x0 : ℝ) + 1) / Real.log 2 ≤ wuLog := by
      have hle' : (x0 : ℝ) + 1 ≤ (C₉ / 3 + 1) * (S : ℝ) ^ (10 : ℕ) := by
        nlinarith only [hx0_wu, hS10_ge1]
      have hl := Real.log_le_log hx01_pos hle'
      rw [Real.log_mul (by positivity) (pow_ne_zero 10 hS_pos.ne'), Real.log_pow] at hl
      have hd := div_le_div_of_nonneg_right hl hl2.le
      dsimp [wuLog]; push_cast at hd; exact hd
    have hlog_b : α * (uMax : ℝ) + (U : ℝ) ≤ α * (U : ℝ) + wuLog := by
      have hl := Real.log_le_log (by positivity)
        (by exact_mod_cast hbudget : (3 : ℝ) ^ uMax * (2 : ℝ) ^ U ≤ (3 : ℝ) ^ U * ((x0 : ℝ) + 1))
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) hx01_pos.ne',
        Real.log_pow, Real.log_pow, Real.log_pow] at hl
      have hd := div_le_div_of_nonneg_right hl hl2.le
      have hsimp : α * (uMax : ℝ) + (U : ℝ) ≤
          α * (U : ℝ) + Real.log ((x0 : ℝ) + 1) / Real.log 2 := by
        dsimp [α]; field_simp [hl2.ne'] at hd ⊢; linarith
      linarith [hsimp, hlog_x01]
    have hU_asym : (α / (α - 1)) * (uMax : ℝ) - wuLog / (α - 1) ≤ (U : ℝ) := by
      have hd := div_le_div_of_nonneg_right (by linarith : α * (uMax : ℝ) - wuLog ≤ (α - 1) * (U : ℝ))
        (by linarith : (0 : ℝ) ≤ α - 1)
      have heq : (α * (uMax : ℝ) - wuLog) / (α - 1) =
          (α / (α - 1)) * (uMax : ℝ) - wuLog / (α - 1) := by ring
      rwa [heq, mul_div_cancel_left₀ _ (by linarith : α - 1 ≠ 0)] at hd
    have hR_asym : α * (uMax : ℝ) - wuLog ≤ (R : ℝ) := by linarith [hlog_cyc, hlog_b, hSR]
    have hS_asym : (α ^ 2 / (α - 1)) * (uMax : ℝ) - (α / (α - 1)) * wuLog ≤ (S : ℝ) := by
      have hc1 : α / (α - 1) + α = α ^ 2 / (α - 1) := by
        field_simp [show α - 1 ≠ 0 by linarith]; ring
      have hc2 : 1 / (α - 1) + 1 = α / (α - 1) := by
        field_simp [show α - 1 ≠ 0 by linarith]; ring
      have hsum : (α / (α - 1)) * (uMax : ℝ) - wuLog / (α - 1) +
          (α * (uMax : ℝ) - wuLog) =
          (α ^ 2 / (α - 1)) * (uMax : ℝ) - (α / (α - 1)) * wuLog := by
        linear_combination (uMax : ℝ) * hc1 - wuLog * hc2
      linarith [hU_asym, hR_asym, hSR, hsum]
    have hx_ge : (2 : ℤ) ^ 358872303 - 1 ≤ xMax :=
      (sub_le_sub_right (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hu_ge) 1).trans hxMax
    have hy_ge : (3 : ℤ) ^ 358872303 - 1 ≤ yMax :=
      (sub_le_sub_right (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) hu_ge) 1).trans hyMax
    exact ⟨hu_ge, hgam, hx_ge, hy_ge, hU_ge, hR_ge, hS_ge, hx0_wu, hU_asym, hR_asym, hS_asym⟩

/-! ## 6. Non-Vacuity & Multi-Foil Witnesses (`W93-C1a`) -/

/-- Exact non-vacuity and multi-foil witnesses for `W93-C1a` (`3x + 1@1`, `3x - 1@5`,
Mersenne `u = 2, 3, 6`, mod-8 lock `q ∈ {5, 7}`, and ultrametric lock `u = 2, q = 9, r = 4`). -/
theorem w93_c1a_nonvacuity_and_foil_witnesses :
    (padicValNat 2 (3 ^ 2 - 1) = 3 ∧ padicValNat 2 (3 ^ 2 - 1) = 2 + padicValNat 2 2 ∧
      padicValNat 2 (3 ^ 2 - 1) = 3 + padicValNat 2 1 ∧
      padicValNat 2 (3 ^ 3 - 1) = 1 ∧ (3 ^ 3 - 1) / 2 > 2 ^ 3 - 1 ∧
      padicValNat 2 (3 ^ 6 - 1) = 3 ∧ (3 ^ 6 - 1) / 8 > 2 ^ 6 - 1) ∧
    (padicValNat 2 (3 ^ 2 + 1) = 1 ∧ 3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧
      padicValNat 2 (3 ^ 1 + 1) = 2 ∧ padicValNat 2 (3 ^ 3 + 1) = 2) ∧
    (3 * 2 ^ 1 * (1 + 1) = 2 * 3 ^ 1 * (1 + 1)) ∧
    ((3 ^ 2 * 9 - 1 = 80) ∧ (2 ^ 4 ∣ (3 ^ 2 * 9 - 1)) ∧
      padicValNat 2 (9 - 1) = padicValNat 2 (3 ^ 2 - 1)) ∧
    (∀ u : ℕ, 1 ≤ u → ∀ r : ℕ, 1 ≤ r →
      (2 ^ r ∣ 3 ^ u * 5 - 1 ∨ 2 ^ r ∣ 3 ^ u * 7 - 1) → r = 1 ∨ r = 2) := by
  have hv2 : padicValNat 2 (3 ^ 2 - 1) = 3 := by
    show padicValNat 2 8 = 3; simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using qcl_val2_pow 3
  have hv6 : padicValNat 2 (3 ^ 6 - 1) = 3 := by
    have h := (pure_mersenne_valley_drop_lte_and_sign_asymmetry (u := 6) (by decide)).2.1 (by decide)
    rw [h.1, qcl_val2_one_of_mod4_eq_two (n := 6) (by decide)]
  have h2 := pure_mersenne_valley_drop_lte_and_sign_asymmetry (u := 2) (by decide)
  have h3 := pure_mersenne_valley_drop_lte_and_sign_asymmetry (u := 3) (by decide)
  have h1 := pure_mersenne_valley_drop_lte_and_sign_asymmetry (u := 1) (by decide)
  have hu2 := quotient_carry_2adic_floor_mod8_and_ultrametric_lock (u := 2) (r := 4) (q := 9)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨hv2, (h2.2.1 (by decide)).1, (h2.2.1 (by decide)).2.1,
      (h3.1 (by decide)).1, by decide, hv6, by decide⟩,
    ⟨(h2.2.1 (by decide)).2.2, by decide, by decide, (h1.1 (by decide)).2, (h3.1 (by decide)).2⟩,
    by decide,
    ⟨by decide, by decide, (hu2.2.2 (by rw [hv2]; omega)).2⟩,
    fun u hu r hr hd => ?_⟩
  rcases hd with h5 | h7
  · exact (quotient_carry_2adic_floor_mod8_and_ultrametric_lock hu hr (by decide) h5).2.1 (Or.inl rfl)
  · exact (quotient_carry_2adic_floor_mod8_and_ultrametric_lock hu hr (by decide) h7).2.1 (Or.inr rfl)

end

end CollatzAnalytic.QuotientCarryLtePreClimbAndBreachDichotomy

/- APAF Bioinformatics | QuotientCarryLtePreClimbAndBreachDichotomy.lean | Approved | 2026-12-30 -/
