/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import InvariantFilterSoundness.InjectiveHammingCarryPinch
import InvariantFilterSoundness.MultiRootSpectralRigidity

/-!
# Newman `{0, 1}[X]` Quotient Rigidity, Universal Ghost Pole Elimination & Cycle Exclusion (`NewmanQuotientCycleRigidity`)

Advances the `{0, 1}[X]` Frey–carry polynomial programme (`FreyCarryPolynomialCurve.lean`,
`MultiRootSpectralRigidity.lean`) past the `F7` rational Mahler continuation barrier by fusing
Newman `{0, 1}[X]` coefficient stiffness, unit-circle `X = 1` pole obstructions, discrete
Parseval/Cauchy–Schwarz bounds, twin top-bit degree gaps, and residual-carry rigidity:

Formalises `9` universal (`∀`) principal theorems with zero `sorryAx` and zero `Lean.ofReduceBool`:
1. `newman_poly_canonical_uniqueness`: exact characterisation `isNewmanPoly P ↔ ∃ n, P = binPoly n`
   and `X = 2` canonical injectivity on `{0, 1}[X]`.
2. `mahler_unit_circle_pole_eliminates_all_f1_f3_f7_ghosts`: universal `X = 1` pole law
   `M(1) = (2^m - 1) * R(1) ≥ 2^m - 1 ≥ 1` ruling out *every* periodic `F1` negative integer
   tail and `F3`/`F7` $2$-adic rational Mahler continuation `(N(X)/(1 - X^p), M(X)/(1 - X^p))`.
3. `newman_quotient_iff_syracuse_cycle`: two-way equivalence between `{0, 1}[X]` polynomial
   divisibility `((X + 1)^m - X^S) * Φ + B_Ω = (2 - X) * Q` and genuine positive odd Syracuse
   cycles, with unique recovery `Φ = binPoly (x 0)` and `Q = Q_Ω`.
4. `characteristic_roots_inner_radius_and_open_annulus`: sharp complex-root spectral annulus
   `1/2 < η_{S,m} ≤ ‖z‖` and exact inner-boundary equality `‖z‖ = η ↔ 2 ∣ S ∧ z = -η`.
5. `parseval_characteristic_poly_and_newman_cauchy_schwarz`: Chu–Vandermonde Parseval energy
   `E_2(X^S - (X + 1)^m) = 1 + C(2m, m)` and discrete Parseval/Cauchy–Schwarz lower bound on
   `((2^m - 1) * s_2(x_0))^2`.
6. `top_carry_twin_bit_and_degree_dichotomy`: exact twin top-carry coefficients
   `coeff_{L-1}(Q_n) = coeff_L(Q_n) = topCarry n - 1` (`0` above `L`), ruling out degree `L - 1`.
7. `cycle_carry_top_telescoping_and_coeff_S_pred_recovery`: exact top-degree carry telescoping
   showing `coeff_{S-1}(Q_Ω) ≤ x_0`, with exact equality `coeff_{S-1}(Q_Ω) = x_0` whenever `x_0 < 2^(S-m)`.
8. `residual_carry_fibbinary_and_paired_run_rigidity`: complete characterisation of residual carry
   `R_n := syracuseCarryInt n / 2^{v_2(3n+1)}`: `R_n = 0 ↔ adjOnes2 n = 0`, `R_n(1) ≠ 1`, and
   `adjOnes2 n + 1 ≤ R_n(1)` whenever `adjOnes2 n ≥ 1`.
9. `cycle_residual_carry_exclusion_and_spectral_pinch`: grand synthesis — exact cycle residual
   conservation, unconditional exclusion of non-trivial fibbinary cycles across arbitrary `1`-runs,
   minimal-cycle Hamming–residual divergence, and convergent spectral-gap bit-length pinch.
-/

namespace InvariantFilterSoundness

open scoped BigOperators
open Polynomial

/-- A polynomial `P ∈ ℤ[X]` is a Newman polynomial iff all its coefficients lie in `{0, 1}`. -/
def isNewmanPoly (P : Polynomial ℤ) : Prop :=
  ∀ i : ℕ, P.coeff i = 0 ∨ P.coeff i = 1

/-- Residual carry integer after stripping the trailing `v₂(3n + 1)` ones of `syracuseCarryInt n`. -/
def syracuseResidualCarryInt (n : ℕ) : ℕ :=
  syracuseCarryInt n / 2 ^ padicValNat 2 (3 * n + 1)

/-- Residual carry `{0, 1}[X]` polynomial `R_n(X) = binPoly (syracuseResidualCarryInt n)`. -/
noncomputable def syracuseResidualCarryPoly (n : ℕ) : Polynomial ℤ :=
  binPoly (syracuseResidualCarryInt n)

private lemma sum_poly_coeff {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial ℤ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma sum_poly_eval {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial ℤ) (z : ℤ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma newman_bounded_eq_binPoly :
    ∀ (N : ℕ) (P : Polynomial ℤ),
      isNewmanPoly P → (∀ i ≥ N, P.coeff i = 0) → ∃ n : ℕ, P = binPoly n
  | 0, P, _, hzero => by
    refine ⟨0, ?_⟩
    rw [binPoly_zero]
    ext i
    simp [hzero i (Nat.zero_le i)]
  | N + 1, P, hnew, hzero => by
    let P1 : Polynomial ℤ :=
      ∑ j ∈ Finset.range N, Polynomial.C (P.coeff (j + 1)) * Polynomial.X ^ j
    have hP1_coeff : ∀ j : ℕ, P1.coeff j = if j < N then P.coeff (j + 1) else 0 := by
      intro j
      dsimp [P1]
      rw [sum_poly_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      simp [Finset.mem_range]
    have hP1_new : isNewmanPoly P1 := by
      intro j
      rw [hP1_coeff j]
      split_ifs
      · exact hnew (j + 1)
      · exact Or.inl rfl
    have hP1_zero : ∀ j ≥ N, P1.coeff j = 0 := by
      intro j hj
      rw [hP1_coeff j]
      have hnot : ¬ (j < N) := by omega
      simp [hnot]
    obtain ⟨m, hm⟩ := newman_bounded_eq_binPoly N P1 hP1_new hP1_zero
    have hP_eq : P = Polynomial.C (P.coeff 0) + Polynomial.X * P1 := by
      ext i
      cases i with
      | zero => simp
      | succ j =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, zero_add]
        rw [hP1_coeff j]
        split_ifs with hj
        · rfl
        · exact hzero (j + 1) (by omega)
    rcases hnew 0 with h0 | h1
    · refine ⟨2 * m, ?_⟩
      rw [binPoly_two_mul, ← hm, hP_eq, h0]
      simp
    · refine ⟨2 * m + 1, ?_⟩
      rw [binPoly_two_mul_add_one, ← hm, hP_eq, h1]
      simp

private lemma popcount2_pos_of_ne_zero {n : ℕ} (hn : n ≠ 0) : 1 ≤ popcount2 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk : k ≠ 0 := by omega
      have hk_lt : k < 2 * k := by omega
      have ihk := ih k hk_lt hk
      rw [popcount2_two_mul]
      exact ihk
    · rw [popcount2_two_mul_add_one]
      omega

private lemma coeff_binPoly_lt_two_pow {n i : ℕ} (hn : n < 2 ^ i) :
    (binPoly n).coeff i = 0 := by
  induction i generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp at hn; exact hn
    subst hn0
    simp
  | succ i ih =>
    rw [binPoly_step_decomp n]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, zero_add]
    apply ih
    rw [pow_succ'] at hn
    omega

private lemma coeff_binPoly_dyadic_shell {n i : ℕ} (hlo : 2 ^ i ≤ n) (hhi : n < 2 ^ (i + 1)) :
    (binPoly n).coeff i = 1 := by
  induction i generalizing n with
  | zero =>
    have hn1 : n = 1 := by norm_num at hlo hhi; omega
    subst hn1
    have hb1 : binPoly 1 = 1 := by simpa using binPoly_two_mul_add_one 0
    simp [hb1]
  | succ i ih =>
    rw [binPoly_step_decomp n]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, zero_add]
    apply ih
    · rw [pow_succ'] at hlo; omega
    · rw [show 2 ^ (i + 1 + 1) = 2 * 2 ^ (i + 1) by rw [pow_succ']] at hhi
      omega

/-- **Theorem 1 (Canonical Newman `{0, 1}[X]` Characterisation & `X = 2` Uniqueness):**
A polynomial `P ∈ ℤ[X]` has all coefficients in `{0, 1}` **if and only if** `P = binPoly n` for
some `n : ℕ`; consequently `0 ≤ P.eval 2` and evaluating at `X = 2` is injective on Newman
polynomials. -/
theorem newman_poly_canonical_uniqueness (P Q : Polynomial ℤ) :
    (isNewmanPoly P ↔ ∃ n : ℕ, P = binPoly n) ∧
    (isNewmanPoly P → 0 ≤ P.eval 2) ∧
    (isNewmanPoly P → isNewmanPoly Q → P.eval 2 = Q.eval 2 → P = Q) := by
  have hiff : isNewmanPoly P ↔ ∃ n : ℕ, P = binPoly n := by
    constructor
    · intro hP
      refine newman_bounded_eq_binPoly (P.natDegree + 1) P hP ?_
      intro i hi
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rintro ⟨n, rfl⟩
      exact (binPoly_coeff_zero_or_one_and_evals n).1
  have hnonneg : isNewmanPoly P → 0 ≤ P.eval 2 := by
    intro hP
    rcases hiff.mp hP with ⟨n, rfl⟩
    rw [(binPoly_coeff_zero_or_one_and_evals n).2.1]
    exact Int.natCast_nonneg n
  have hinj : isNewmanPoly P → isNewmanPoly Q → P.eval 2 = Q.eval 2 → P = Q := by
    intro hP hQ hev
    rcases hiff.mp hP with ⟨n, rfl⟩
    have hQiff : isNewmanPoly Q ↔ ∃ m : ℕ, Q = binPoly m := by
      constructor
      · intro hQq
        refine newman_bounded_eq_binPoly (Q.natDegree + 1) Q hQq ?_
        intro i hi
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · rintro ⟨m, rfl⟩
        exact (binPoly_coeff_zero_or_one_and_evals m).1
    rcases hQiff.mp hQ with ⟨m, rfl⟩
    rw [(binPoly_coeff_zero_or_one_and_evals n).2.1,
      (binPoly_coeff_zero_or_one_and_evals m).2.1] at hev
    have hnm : n = m := by exact_mod_cast hev
    subst hnm
    rfl
  exact ⟨hiff, hnonneg, hinj⟩

private lemma geomPoly_eval_two (p : ℕ) : (geomPoly p).eval 2 = (2 : ℤ) ^ p - 1 := by
  induction p with
  | zero => simp [geomPoly]
  | succ p ih =>
    simp only [geomPoly, eval_add, eval_one, eval_mul, eval_X, ih, pow_succ']
    ring

/-- **Theorem 2 (Universal Unit-Circle Pole Elimination of All `F1`, `F3` & `F7` Mahler Ghosts):**
For every `m ≥ 1`, `p ≥ 1`, periodic tail `R ∈ {0, 1}[X]` (`isNewmanPoly R`), and polynomial
decomposition `N = (1 - X^p) * A + X^r * R`: whenever `R ≠ 0`, clearing the denominator in
`((X+1)^m - X^S) * N + (1 - X^p) * B = (2 - X) * M` forces `M(1) = (2^m - 1) * R(1) ≥ 2^m - 1 ≥ 1`,
exhibiting an unavoidable `X = 1` unit-circle pole (`(1 - X) ∤ M` and `(1 - X^p) ∤ M`). -/
theorem mahler_unit_circle_pole_eliminates_all_f1_f3_f7_ghosts
    (m S r p : ℕ) (hm : 1 ≤ m) (_hp : 1 ≤ p)
    (A R B M : Polynomial ℤ) (_hA : isNewmanPoly A) (hR : isNewmanPoly R) :
    let N := (1 - Polynomial.X ^ p) * A + Polynomial.X ^ r * R
    (R = 0 ↔ N = (1 - Polynomial.X ^ p) * A) ∧
    (R ≠ 0 → 1 ≤ R.eval 1 ∧ N.eval 1 = R.eval 1) ∧
    (R ≠ 0 → ((Polynomial.X + 1) ^ m - Polynomial.X ^ S) * N + (1 - Polynomial.X ^ p) * B =
        (2 - Polynomial.X) * M →
      M.eval 1 = ((2 : ℤ) ^ m - 1) * R.eval 1 ∧
      (2 : ℤ) ^ m - 1 ≤ M.eval 1 ∧
      1 ≤ M.eval 1 ∧
      (¬ ∃ Q : Polynomial ℤ, (1 - Polynomial.X) * Q = M) ∧
      (¬ ∃ Q : Polynomial ℤ, (1 - Polynomial.X ^ p) * Q = M)) ∧
    (∀ a : ℕ, A = binPoly a → a < 2 ^ r → R = geomPoly p →
      N.eval 2 = (1 - (2 : ℤ) ^ p) * ((a : ℤ) - (2 : ℤ) ^ r) ∧ (a : ℤ) - (2 : ℤ) ^ r < 0) := by
  intro N
  have hzero_iff : R = 0 ↔ N = (1 - Polynomial.X ^ p) * A := by
    constructor
    · intro hR0
      dsimp [N]
      rw [hR0, mul_zero, add_zero]
    · intro hNeq
      have hXrR : Polynomial.X ^ r * R = 0 := by
        dsimp [N] at hNeq
        linear_combination hNeq
      have hXr_ne : (Polynomial.X ^ r : Polynomial ℤ) ≠ 0 := pow_ne_zero r Polynomial.X_ne_zero
      exact (mul_eq_zero.mp hXrR).resolve_left hXr_ne
  have hR_pos : R ≠ 0 → 1 ≤ R.eval 1 ∧ N.eval 1 = R.eval 1 := by
    intro hRne
    rcases ((newman_poly_canonical_uniqueness R R).1).mp hR with ⟨k, rfl⟩
    have hk_ne : k ≠ 0 := by
      rintro rfl
      exact hRne binPoly_zero
    have hpop : 1 ≤ popcount2 k := popcount2_pos_of_ne_zero hk_ne
    have hReval1 : (binPoly k).eval 1 = (popcount2 k : ℤ) :=
      (binPoly_coeff_zero_or_one_and_evals k).2.2.1
    have hR1 : 1 ≤ (binPoly k).eval 1 := by
      rw [hReval1]
      exact_mod_cast hpop
    have hN1 : N.eval 1 = (binPoly k).eval 1 := by
      dsimp [N]
      simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, one_pow, sub_self,
        zero_mul, one_mul, zero_add]
    exact ⟨hR1, hN1⟩
  have hM_pole : R ≠ 0 → ((Polynomial.X + 1) ^ m - Polynomial.X ^ S) * N + (1 - Polynomial.X ^ p) * B =
      (2 - Polynomial.X) * M →
      M.eval 1 = ((2 : ℤ) ^ m - 1) * R.eval 1 ∧
      (2 : ℤ) ^ m - 1 ≤ M.eval 1 ∧
      1 ≤ M.eval 1 ∧
      (¬ ∃ Q : Polynomial ℤ, (1 - Polynomial.X) * Q = M) ∧
      (¬ ∃ Q : Polynomial ℤ, (1 - Polynomial.X ^ p) * Q = M) := by
    intro hRne hid
    obtain ⟨hR1, hN1⟩ := hR_pos hRne
    have hev1 := congrArg (Polynomial.eval 1) hid
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_ofNat, one_pow] at hev1
    have h2m_ge : (1 : ℤ) ≤ (2 : ℤ) ^ m - 1 := by
      have hp2 : 2 ≤ 2 ^ m := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hm
      have hp2Z : (2 : ℤ) ≤ (2 : ℤ) ^ m := by exact_mod_cast hp2
      linarith
    have hM1 : M.eval 1 = ((2 : ℤ) ^ m - 1) * R.eval 1 := by
      rw [hN1] at hev1
      norm_num at hev1
      linarith
    have hM_ge : (2 : ℤ) ^ m - 1 ≤ M.eval 1 := by
      rw [hM1]
      nlinarith
    have hM_ge1 : 1 ≤ M.eval 1 := le_trans h2m_ge hM_ge
    have hno1 : ¬ ∃ Q : Polynomial ℤ, (1 - Polynomial.X) * Q = M := by
      rintro ⟨Q, hQ⟩
      have hq := congrArg (Polynomial.eval 1) hQ
      simp only [eval_mul, eval_sub, eval_one, eval_X] at hq
      linarith
    have hnop : ¬ ∃ Q : Polynomial ℤ, (1 - Polynomial.X ^ p) * Q = M := by
      rintro ⟨Q, hQ⟩
      have hq := congrArg (Polynomial.eval 1) hQ
      simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, one_pow] at hq
      linarith
    exact ⟨hM1, hM_ge, hM_ge1, hno1, hnop⟩
  have hf1 : ∀ a : ℕ, A = binPoly a → a < 2 ^ r → R = geomPoly p →
      N.eval 2 = (1 - (2 : ℤ) ^ p) * ((a : ℤ) - (2 : ℤ) ^ r) ∧ (a : ℤ) - (2 : ℤ) ^ r < 0 := by
    intro a hAa ha_lt hRg
    have hA2 : A.eval 2 = (a : ℤ) := by
      rw [hAa]
      exact (binPoly_coeff_zero_or_one_and_evals a).2.1
    have hR2 : R.eval 2 = (2 : ℤ) ^ p - 1 := by
      rw [hRg]
      exact geomPoly_eval_two p
    have hN2 : N.eval 2 = (1 - (2 : ℤ) ^ p) * ((a : ℤ) - (2 : ℤ) ^ r) := by
      dsimp [N]
      simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
      rw [hA2, hR2]
      ring
    have hneg : (a : ℤ) - (2 : ℤ) ^ r < 0 := by
      have haZ : (a : ℤ) < (2 : ℤ) ^ r := by exact_mod_cast ha_lt
      linarith
    exact ⟨hN2, hneg⟩
  exact ⟨hzero_iff, hR_pos, hM_pole, hf1⟩

/-- **Theorem 3 (Two-Way Newman `{0, 1}[X]` Quotient Equivalence for Syracuse Cycles):**
For any halving word `k : ℕ → ℕ` (`1 ≤ k t`, `3^m < 2^S`), there exist a non-zero Newman polynomial
`Φ` and integer quotient `Q ∈ ℤ[X]` solving `((X + 1)^m - X^S) * Φ + B_Ω(X) = (2 - X) * Q`
**if and only if** there exists a positive odd `m`-step Syracuse cycle `x` with halvings `k t`;
and moreover any such pair `(Φ, Q)` uniquely equals `(binPoly (x 0), cycleCarryPoly)`. -/
theorem newman_quotient_iff_syracuse_cycle (m : ℕ) (hm : 1 ≤ m) (k : ℕ → ℕ)
    (hk : ∀ t < m, 1 ≤ k t) (hgt : 3 ^ m < 2 ^ (∑ j ∈ Finset.range m, k j)) :
    let P := fun t => ∑ j ∈ Finset.range t, k j
    let S := P m
    let B_poly : Polynomial ℤ :=
      ∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t
    (∃ Φ Q : Polynomial ℤ, isNewmanPoly Φ ∧ Φ ≠ 0 ∧
      ((Polynomial.X + 1) ^ m - Polynomial.X ^ S) * Φ + B_poly = (2 - Polynomial.X) * Q) ↔
    (∃ x : ℕ → ℕ,
      (∀ t, x t % 2 = 1) ∧
      (∀ t, 0 < x t) ∧
      (∀ t, x (t + 1) = syracuseOdd (x t)) ∧
      (∀ t < m, padicValNat 2 (3 * x t + 1) = k t) ∧
      x m = x 0 ∧
      (∀ Φ Q : Polynomial ℤ, isNewmanPoly Φ →
        ((Polynomial.X + 1) ^ m - Polynomial.X ^ S) * Φ + B_poly = (2 - Polynomial.X) * Q →
        Φ = binPoly (x 0) ∧
        Q = ∑ t ∈ Finset.range m,
          (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t * syracuseCarryPoly (x t))) := by
  intro P S B_poly
  have hB2_eq : B_poly.eval 2 = ∑ t ∈ Finset.range m, (3 : ℤ) ^ (m - 1 - t) * (2 : ℤ) ^ P t := by
    dsimp [B_poly]
    rw [sum_poly_eval]
    refine Finset.sum_congr rfl ?_
    intro t _
    simp only [eval_mul, eval_pow, eval_add, eval_X, eval_one]
    norm_num
  have hBS := bohm_sontacchi_iff_syracuse_cycle m hm k hk hgt
  dsimp at hBS
  constructor
  · rintro ⟨Φ, Q, hΦ_new, hΦ_ne, hid⟩
    have hev2 := congrArg (Polynomial.eval 2) hid
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_ofNat] at hev2
    have hD_dvd : ((2 : ℤ) ^ S - (3 : ℤ) ^ m) ∣
        ∑ t ∈ Finset.range m, (3 : ℤ) ^ (m - 1 - t) * (2 : ℤ) ^ P t := by
      refine ⟨Φ.eval 2, ?_⟩
      rw [← hB2_eq]
      norm_num at hev2
      linarith
    obtain ⟨x, hodd, hpos, hstep, hvals, hper, hx0B⟩ := hBS.mp hD_dvd
    refine ⟨x, hodd, hpos, hstep, hvals, hper, ?_⟩
    intro Φ' Q' hΦ'_new hid'
    have hD_pos : (0 : ℤ) < (2 : ℤ) ^ S - (3 : ℤ) ^ m := by
      have hZ : ((3 ^ m : ℕ) : ℤ) < ((2 ^ S : ℕ) : ℤ) := by exact_mod_cast hgt
      push_cast at hZ
      linarith
    have hev2' := congrArg (Polynomial.eval 2) hid'
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_ofNat] at hev2'
    have hΦ'_mul : (Φ'.eval 2) * ((2 : ℤ) ^ S - (3 : ℤ) ^ m) = B_poly.eval 2 := by
      norm_num at hev2'
      linarith
    have hx0_eval : Φ'.eval 2 = (binPoly (x 0)).eval 2 := by
      rw [(binPoly_coeff_zero_or_one_and_evals (x 0)).2.1]
      have heq_mul : (Φ'.eval 2) * ((2 : ℤ) ^ S - (3 : ℤ) ^ m) =
          (x 0 : ℤ) * ((2 : ℤ) ^ S - (3 : ℤ) ^ m) := by
        rw [hΦ'_mul, hB2_eq, hx0B]
      exact mul_right_cancel₀ (ne_of_gt hD_pos) heq_mul
    have hΦ'_eq : Φ' = binPoly (x 0) :=
      ((newman_poly_canonical_uniqueness Φ' (binPoly (x 0))).2.2) hΦ'_new
        ((binPoly_coeff_zero_or_one_and_evals (x 0)).1) hx0_eval
    obtain ⟨hcyc, _⟩ := syracuse_cycle_curve_and_zariski_jet_divisibility m hm x hodd hstep hper
    have hP_eq : ∀ t ≤ m, (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)) = P t := by
      intro t ht
      refine Finset.sum_congr rfl ?_
      intro j hj
      exact hvals j (lt_of_lt_of_le (Finset.mem_range.mp hj) ht)
    have hS_eq : (∑ j ∈ Finset.range m, padicValNat 2 (3 * x j + 1)) = S := hP_eq m le_rfl
    have hB_congr :
        (∑ t ∈ Finset.range m,
          (Polynomial.X + 1) ^ (m - 1 - t) *
            Polynomial.X ^ (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1))) = B_poly := by
      refine Finset.sum_congr rfl ?_
      intro t ht
      rw [hP_eq t (le_of_lt (Finset.mem_range.mp ht))]
    have hQ_congr :
        (∑ t ∈ Finset.range m,
          (Polynomial.X + 1) ^ (m - 1 - t) *
            Polynomial.X ^ (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)) *
            syracuseCarryPoly (x t)) =
        (∑ t ∈ Finset.range m,
          (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t * syracuseCarryPoly (x t)) := by
      refine Finset.sum_congr rfl ?_
      intro t ht
      rw [hP_eq t (le_of_lt (Finset.mem_range.mp ht))]
    dsimp only at hcyc
    rw [hS_eq, hB_congr, hQ_congr] at hcyc
    rw [hΦ'_eq] at hid'
    rw [hid'] at hcyc
    have h2X_ne : (2 - Polynomial.X : Polynomial ℤ) ≠ 0 := by
      intro h0
      have hz := congrArg (Polynomial.eval 0) h0
      simp at hz
    have hQ_eq := mul_left_cancel₀ h2X_ne hcyc.symm
    exact ⟨hΦ'_eq, hQ_eq.symm⟩
  · rintro ⟨x, hodd, hpos, hstep, hvals, hper, _⟩
    obtain ⟨hcyc, _⟩ := syracuse_cycle_curve_and_zariski_jet_divisibility m hm x hodd hstep hper
    have hP_eq : ∀ t ≤ m, (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)) = P t := by
      intro t ht
      refine Finset.sum_congr rfl ?_
      intro j hj
      exact hvals j (lt_of_lt_of_le (Finset.mem_range.mp hj) ht)
    have hS_eq : (∑ j ∈ Finset.range m, padicValNat 2 (3 * x j + 1)) = S := hP_eq m le_rfl
    have hB_congr :
        (∑ t ∈ Finset.range m,
          (Polynomial.X + 1) ^ (m - 1 - t) *
            Polynomial.X ^ (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1))) = B_poly := by
      refine Finset.sum_congr rfl ?_
      intro t ht
      rw [hP_eq t (le_of_lt (Finset.mem_range.mp ht))]
    dsimp only at hcyc
    rw [hS_eq, hB_congr] at hcyc
    have hfx0_ne : binPoly (x 0) ≠ 0 := by
      intro h0
      have hev := congrArg (Polynomial.eval 2) h0
      rw [(binPoly_coeff_zero_or_one_and_evals (x 0)).2.1, eval_zero] at hev
      have hx0_pos := hpos 0
      omega
    exact ⟨binPoly (x 0), _, (binPoly_coeff_zero_or_one_and_evals (x 0)).1, hfx0_ne, hcyc⟩

private lemma inner_root_strict_mono {S m : ℕ} (hm : 1 ≤ m) (hmS : m < S)
    {x y : ℝ} (hx0 : 0 < x) (hxy : x < y) (hy1 : y ≤ 1) :
    x ^ S - (1 - x) ^ m < y ^ S - (1 - y) ^ m := by
  have h1 : x ^ S < y ^ S := pow_lt_pow_left₀ hxy (le_of_lt hx0) (by omega)
  have h2 : (1 - y) ^ m ≤ (1 - x) ^ m :=
    pow_le_pow_left₀ (by linarith) (by linarith) m
  linarith

/-- **Theorem 4 (Inner Characteristic Radius & Complex Root Spectral Annulus):**
For all `1 ≤ m < S`, `η^S = (1 - η)^m` has a unique root `η ∈ (0, 1)`, satisfying `1/2 < η < 1`.
Every complex root `z ∈ ℂ` of `z^S = (z + 1)^m` obeys `η ≤ ‖z‖`, with equality `‖z‖ = η`
**if and only if** `2 ∣ S` and `z = -η` (so `‖z‖ > η > 1/2` strictly whenever `S` is odd). -/
theorem characteristic_roots_inner_radius_and_open_annulus {S m : ℕ} (hm : 1 ≤ m) (hmS : m < S) :
    (∃! η : ℝ, 0 < η ∧ η < 1 ∧ η ^ S = (1 - η) ^ m) ∧
    (∃ η : ℝ, 1 / 2 < η ∧ η < 1 ∧ η ^ S = (1 - η) ^ m) ∧
    (∀ η : ℝ, 0 < η → η < 1 → η ^ S = (1 - η) ^ m →
      ∀ z : ℂ, z ^ S = (z + 1) ^ m →
        η ≤ ‖z‖ ∧ 1 / 2 < ‖z‖ ∧ (‖z‖ = η ↔ (S % 2 = 0 ∧ z = -(η : ℂ)))) := by
  let h : ℝ → ℝ := fun x => x ^ S - (1 - x) ^ m
  have hh_cont : ContinuousOn h (Set.Icc (1 / 2 : ℝ) 1) :=
    ((continuous_pow S).sub ((continuous_const.sub continuous_id).pow m)).continuousOn
  have hh_half : h (1 / 2) < 0 := by
    dsimp [h]
    have h1m : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [h1m]
    have hp : (1 / 2 : ℝ) ^ S < (1 / 2 : ℝ) ^ m := by
      have := pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) hmS
      exact this
    linarith
  have hh_one : 0 < h 1 := by
    dsimp [h]
    have hm0 : m ≠ 0 := by omega
    simp [hm0]
  obtain ⟨η, hη_mem, hη_eq⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) hh_cont
    ⟨le_of_lt hh_half, le_of_lt hh_one⟩
  have hη_sol : η ^ S = (1 - η) ^ m := by dsimp [h] at hη_eq; linarith
  have hη_ne_half : η ≠ 1 / 2 := by rintro rfl; linarith
  have hη_ne_one : η ≠ 1 := by rintro rfl; linarith
  have hη_gt_half : 1 / 2 < η := lt_of_le_of_ne hη_mem.1 hη_ne_half.symm
  have hη_lt_one : η < 1 := lt_of_le_of_ne hη_mem.2 hη_ne_one
  have huniq : ∀ x : ℝ, 0 < x → x < 1 → x ^ S = (1 - x) ^ m → x = η := by
    intro x hx0 hx1 hxeq
    rcases lt_trichotomy x η with hlt | heq | hgt'
    · have hm_lt := inner_root_strict_mono hm hmS hx0 hlt (le_of_lt hη_lt_one)
      linarith
    · exact heq
    · have hm_lt := inner_root_strict_mono hm hmS (by linarith : 0 < η) hgt' (le_of_lt hx1)
      linarith
  have hex_uniq : ∃! η₀ : ℝ, 0 < η₀ ∧ η₀ < 1 ∧ η₀ ^ S = (1 - η₀) ^ m :=
    ⟨η, ⟨by linarith, hη_lt_one, hη_sol⟩, fun x ⟨hx0, hx1, hxe⟩ => huniq x hx0 hx1 hxe⟩
  have hex_half : ∃ η₀ : ℝ, 1 / 2 < η₀ ∧ η₀ < 1 ∧ η₀ ^ S = (1 - η₀) ^ m :=
    ⟨η, hη_gt_half, hη_lt_one, hη_sol⟩
  refine ⟨hex_uniq, hex_half, ?_⟩
  intro η₀ hη0 hη1 hηeq z hz
  have hη_eq_η : η₀ = η := huniq η₀ hη0 hη1 hηeq
  have hη_half : 1 / 2 < η₀ := by linarith
  have hnorm_ge : η₀ ≤ ‖z‖ := by
    by_contra hlt
    have hz_lt : ‖z‖ < η₀ := lt_of_not_ge hlt
    have htri : 1 ≤ ‖z + 1‖ + ‖z‖ := by
      have h1 : (1 : ℂ) = (z + 1) - z := by ring
      have hnorm1 : ‖(1 : ℂ)‖ = 1 := norm_one
      calc (1 : ℝ) = ‖(z + 1) - z‖ := by rw [← h1, hnorm1]
        _ ≤ ‖z + 1‖ + ‖z‖ := norm_sub_le (z + 1) z
    have h1η_lt : 1 - η₀ < ‖z + 1‖ := by linarith
    have hp1 : (1 - η₀) ^ m < ‖z + 1‖ ^ m :=
      pow_lt_pow_left₀ h1η_lt (by linarith : 0 ≤ 1 - η₀) (by omega)
    have hmod_eq : ‖z‖ ^ S = ‖z + 1‖ ^ m := by
      calc ‖z‖ ^ S = ‖z ^ S‖ := (norm_pow z S).symm
        _ = ‖(z + 1) ^ m‖ := by rw [hz]
        _ = ‖z + 1‖ ^ m := norm_pow (z + 1) m
    have hp2 : ‖z‖ ^ S ≤ η₀ ^ S :=
      pow_le_pow_left₀ (norm_nonneg z) (le_of_lt hz_lt) S
    linarith
  have hhalf_lt : 1 / 2 < ‖z‖ := lt_of_lt_of_le hη_half hnorm_ge
  refine ⟨hnorm_ge, hhalf_lt, ?_⟩
  constructor
  · intro heq
    have hmod_eq : ‖z + 1‖ ^ m = (1 - η₀) ^ m := by
      calc ‖z + 1‖ ^ m = ‖(z + 1) ^ m‖ := (norm_pow _ _).symm
        _ = ‖z ^ S‖ := by rw [hz]
        _ = ‖z‖ ^ S := norm_pow _ _
        _ = η₀ ^ S := by rw [heq]
        _ = (1 - η₀) ^ m := hηeq
    have hz1_norm : ‖z + 1‖ = 1 - η₀ := by
      rcases lt_trichotomy ‖z + 1‖ (1 - η₀) with hlt | he | hgt'
      · have hp := pow_lt_pow_left₀ hlt (norm_nonneg _) (by omega : m ≠ 0)
        linarith
      · exact he
      · have hp := pow_lt_pow_left₀ hgt' (by linarith : 0 ≤ 1 - η₀) (by omega : m ≠ 0)
        linarith
    have hns1 : z.re ^ 2 + z.im ^ 2 = η₀ ^ 2 := by
      have hsq := complex_norm_sq_eq z
      rw [heq] at hsq
      exact hsq.symm
    have hns2 : (z.re + 1) ^ 2 + z.im ^ 2 = (1 - η₀) ^ 2 := by
      have hre : (z + 1).re = z.re + 1 := by simp
      have him : (z + 1).im = z.im := by simp
      have hsq := complex_norm_sq_eq (z + 1)
      rw [hre, him, hz1_norm] at hsq
      exact hsq.symm
    have hre_eq : z.re = -η₀ := by linarith
    have him_sq : z.im ^ 2 = 0 := by nlinarith
    have him_eq : z.im = 0 := by nlinarith
    have hz_eq : z = -(η₀ : ℂ) := by
      apply Complex.ext
      · simpa using hre_eq
      · simpa using him_eq
    have hS_pow : (-η₀) ^ S = η₀ ^ S := by
      have hzC : (-(η₀ : ℂ)) ^ S = (1 - (η₀ : ℂ)) ^ m := by
        have h1 : -(η₀ : ℂ) + 1 = 1 - (η₀ : ℂ) := by ring
        simpa [hz_eq, h1] using hz
      have hCeq : ((((-η₀) ^ S : ℝ) : ℂ)) = (((1 - η₀) ^ m : ℝ) : ℂ) := by
        simpa [Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_sub] using hzC
      have hReq : (-η₀) ^ S = (1 - η₀) ^ m := Complex.ofReal_injective hCeq
      linarith
    have hS_even : S % 2 = 0 := by
      by_contra hodd
      have hS_split : S = 2 * (S / 2) + 1 := by omega
      have hneg : (-η₀) ^ S = -(η₀ ^ S) := by
        rw [hS_split, pow_add, pow_mul, neg_sq, ← pow_mul]
        ring
      have hηS_pos : 0 < η₀ ^ S := pow_pos hη0 S
      linarith
    exact ⟨hS_even, hz_eq⟩
  · rintro ⟨_, rfl⟩
    rw [norm_neg, Complex.norm_of_nonneg (le_of_lt hη0)]

private lemma coeff_X_add_one_pow (m i : ℕ) :
    ((Polynomial.X + 1 : Polynomial ℤ) ^ m).coeff i = (m.choose i : ℤ) := by
  induction m generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i => simp [Polynomial.coeff_one]
  | succ m ih =>
    rw [pow_succ, mul_add, mul_one]
    cases i with
    | zero => simp [ih 0]
    | succ i =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_mul_X, ih i, ih (i + 1),
        Nat.choose_succ_succ]
      push_cast
      ring

private lemma discrete_cauchy_schwarz_int (f : ℕ → ℤ) (D : ℕ) :
    (∑ i ∈ Finset.range D, f i) ^ 2 ≤ (D : ℤ) * ∑ i ∈ Finset.range D, (f i) ^ 2 := by
  let S1 := ∑ i ∈ Finset.range D, f i
  let S2 := ∑ i ∈ Finset.range D, (f i) ^ 2
  have hnonneg : 0 ≤ ∑ i ∈ Finset.range D, ∑ j ∈ Finset.range D, (f i - f j) ^ 2 := by
    refine Finset.sum_nonneg ?_
    intro i _
    refine Finset.sum_nonneg ?_
    intro j _
    exact sq_nonneg _
  have hexp : ∑ i ∈ Finset.range D, ∑ j ∈ Finset.range D, (f i - f j) ^ 2 =
      2 * ((D : ℤ) * S2 - S1 ^ 2) := by
    have hpt : ∀ i ∈ Finset.range D,
        (∑ j ∈ Finset.range D, (f i - f j) ^ 2) =
          (D : ℤ) * (f i) ^ 2 - 2 * f i * S1 + S2 := by
      intro i _
      have hid : ∀ j ∈ Finset.range D, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := by
        intro j _; ring
      rw [Finset.sum_congr rfl hid, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    have hmid : (∑ i ∈ Finset.range D, 2 * f i * S1) = 2 * S1 * S1 := by
      have hcon : ∀ i ∈ Finset.range D, 2 * f i * S1 = (2 * S1) * f i := fun i _ => by ring
      rw [Finset.sum_congr rfl hcon, ← Finset.mul_sum]
    rw [hmid]
    ring
  linarith

private lemma binPoly_coeff_eq_zero_of_bitLength2_le {n i : ℕ} (hi : bitLength2 n ≤ i) :
    (binPoly n).coeff i = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · obtain ⟨_, hhi⟩ := bitLength2_bounds (Nat.pos_of_ne_zero hn0)
    have hpow : 2 ^ bitLength2 n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
    exact coeff_binPoly_lt_two_pow (lt_of_lt_of_le hhi hpow)

/-- **Theorem 5 (Chu–Vandermonde Parseval Energy & Discrete Newman Cauchy–Schwarz):**
1. For all `m < S`, `polyEnergy2 (X^S - (X + 1)^m) = 1 + C(2m, m)`.
2. For any `H ∈ ℤ[X]` supported strictly below `D`, `H(1)^2 ≤ D * polyEnergy2 H`.
3. Along any `m`-step odd Syracuse cycle (`1 ≤ m`),
   `((2^m - 1) * s_2(x_0))^2 ≤ (S + L_2(x_0)) * polyEnergy2 ((2 - X) * Q_Ω - B_Ω)`. -/
theorem parseval_characteristic_poly_and_newman_cauchy_schwarz :
    (∀ S m : ℕ, m < S →
      polyEnergy2 (Polynomial.X ^ S - (Polynomial.X + 1) ^ m) = 1 + ((2 * m).choose m : ℤ)) ∧
    (∀ (H : Polynomial ℤ) (D : ℕ), (∀ i ∈ H.support, i < D) →
      (H.eval 1) ^ 2 ≤ (D : ℤ) * polyEnergy2 H) ∧
    (∀ (m : ℕ) (_hm : 1 ≤ m) (x : ℕ → ℕ) (_hodd : ∀ t, x t % 2 = 1)
      (_hstep : ∀ t, x (t + 1) = syracuseOdd (x t)) (_hper : x m = x 0),
      let partHalving := fun t => ∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)
      let S := partHalving m
      let cycleBohmPoly :=
        ∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ partHalving t
      let cycleCarryPoly :=
        ∑ t ∈ Finset.range m,
          (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ partHalving t * syracuseCarryPoly (x t)
      (((2 : ℤ) ^ m - 1) * (popcount2 (x 0) : ℤ)) ^ 2 ≤
        ((S + bitLength2 (x 0) : ℕ) : ℤ) *
          polyEnergy2 ((2 - Polynomial.X) * cycleCarryPoly - cycleBohmPoly)) := by
  have hE2 : ∀ S m : ℕ, m < S →
      polyEnergy2 (Polynomial.X ^ S - (Polynomial.X + 1) ^ m) = 1 + ((2 * m).choose m : ℤ) := by
    intro S m hmS
    let P : Polynomial ℤ := Polynomial.X ^ S - (Polynomial.X + 1) ^ m
    have hcoeff : ∀ i : ℕ, P.coeff i =
        (if i = S then 1 else 0) - if i ≤ m then (m.choose i : ℤ) else 0 := by
      intro i
      change (Polynomial.X ^ S - (Polynomial.X + 1 : Polynomial ℤ) ^ m).coeff i =
        (if i = S then 1 else 0) - if i ≤ m then (m.choose i : ℤ) else 0
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, coeff_X_add_one_pow m i]
      by_cases hi : i ≤ m
      · simp [hi]
      · have hm_lt : m < i := by omega
        have hch : m.choose i = 0 := Nat.choose_eq_zero_of_lt hm_lt
        simp [hi, hch]
    have hsupp : ∀ i ∈ P.support, i < S + 1 := by
      intro i hi
      by_contra hge
      have hiS : S < i := by omega
      have hci : P.coeff i = 0 := by
        rw [hcoeff i]
        have hne : i ≠ S := by omega
        have hnle : ¬ (i ≤ m) := by omega
        simp [hne, hnle]
      exact (Polynomial.mem_support_iff.mp hi) hci
    have heq_range : polyEnergy2 P = ∑ i ∈ Finset.range (S + 1), (P.coeff i) ^ 2 := by
      unfold polyEnergy2
      refine Finset.sum_subset ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (hsupp i hi)
      · intro i _ hinot
        have hc : P.coeff i = 0 := by simpa [Polynomial.mem_support_iff] using hinot
        simp [hc]
    rw [heq_range, Finset.sum_range_succ]
    have hPS : (P.coeff S) ^ 2 = 1 := by
      rw [hcoeff S]
      have hnle : ¬ (S ≤ m) := by omega
      simp [hnle]
    have hsplit : ∑ i ∈ Finset.range S, (P.coeff i) ^ 2 =
        ∑ i ∈ Finset.range (m + 1), (P.coeff i) ^ 2 := by
      have hm1_le : m + 1 ≤ S := by omega
      symm
      refine Finset.sum_subset (Finset.range_mono hm1_le) ?_
      intro i hiS him
      have hi_ge : m + 1 ≤ i := by
        by_contra hlt
        exact him (Finset.mem_range.mpr (by omega))
      have hi_ltS : i < S := Finset.mem_range.mp hiS
      rw [hcoeff i]
      have hne : i ≠ S := by omega
      have hnle : ¬ (i ≤ m) := by omega
      simp [hne, hnle]
    have hm_sq : ∑ i ∈ Finset.range (m + 1), (P.coeff i) ^ 2 =
        ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℤ)) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hne : i ≠ S := by omega
      rw [hcoeff i]
      simp [hne, him]
    have hchu : ∑ i ∈ Finset.range (m + 1), (m.choose i) ^ 2 = (2 * m).choose m := by
      rw [show 2 * m = m + m by ring, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Nat.choose_symm him, sq]
    have hchuZ : ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℤ)) ^ 2 = ((2 * m).choose m : ℤ) := by
      exact_mod_cast hchu
    rw [hPS, hsplit, hm_sq, hchuZ]
    ring
  have hCS : ∀ (H : Polynomial ℤ) (D : ℕ), (∀ i ∈ H.support, i < D) →
      (H.eval 1) ^ 2 ≤ (D : ℤ) * polyEnergy2 H := by
    intro H D hsupp
    rcases eq_or_ne D 0 with rfl | hD0
    · have hH0 : H = 0 := by
        ext i
        by_contra hne
        exact absurd (hsupp i (Polynomial.mem_support_iff.mpr hne)) (by omega)
      subst hH0
      simp [polyEnergy2]
    · have hdeg : H.natDegree < D := by
        have hle : H.natDegree ≤ D - 1 := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro N hN
          by_contra hne
          exact absurd (hsupp N (Polynomial.mem_support_iff.mpr hne)) (by omega)
        omega
      have hev1 : H.eval 1 = ∑ i ∈ Finset.range D, H.coeff i := by
        rw [Polynomial.eval_eq_sum_range' hdeg]
        refine Finset.sum_congr rfl ?_
        intro i _; simp
      have hE2_eq : polyEnergy2 H = ∑ i ∈ Finset.range D, (H.coeff i) ^ 2 := by
        unfold polyEnergy2
        refine Finset.sum_subset ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (hsupp i hi)
        · intro i _ hinot
          have hc : H.coeff i = 0 := by simpa [Polynomial.mem_support_iff] using hinot
          simp [hc]
      rw [hev1, hE2_eq]
      exact discrete_cauchy_schwarz_int H.coeff D
  refine ⟨hE2, hCS, ?_⟩
  intro m hm x hodd hstep hper partHalving S cycleBohmPoly cycleCarryPoly
  obtain ⟨hcyc, _⟩ := syracuse_cycle_curve_and_zariski_jet_divisibility m hm x hodd hstep hper
  let H : Polynomial ℤ := ((Polynomial.X + 1) ^ m - Polynomial.X ^ S) * binPoly (x 0)
  have hH_eq : H = (2 - Polynomial.X) * cycleCarryPoly - cycleBohmPoly := by
    dsimp [H, S, partHalving, cycleBohmPoly, cycleCarryPoly]
    linear_combination hcyc
  have hsupp_H : ∀ i ∈ H.support, i < S + bitLength2 (x 0) := by
    intro i hi
    by_contra hge
    have hi_ge : S + bitLength2 (x 0) ≤ i := by omega
    have hSm_le : m ≤ S := by
      have hpt : ∀ j ∈ Finset.range m, 1 ≤ padicValNat 2 (3 * x j + 1) := by
        intro j _
        have hjodd := hodd j
        have hdvd : 2 ^ 1 ∣ 3 * x j + 1 := by omega
        rw [Nat.padicValNat_def]
        exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp hdvd
      have hsum := Finset.sum_le_sum hpt
      simpa [S, partHalving] using hsum
    have hc_prod : H.coeff i = 0 := by
      dsimp [H]
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero ?_
      intro pq hpq
      rcases Finset.mem_antidiagonal.mp hpq with hpq_sum
      by_cases hp : S < pq.1
      · have hzero1 : (((Polynomial.X + 1 : Polynomial ℤ) ^ m - Polynomial.X ^ S)).coeff pq.1 = 0 := by
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, coeff_X_add_one_pow]
          have hchoose : m.choose pq.1 = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have hne : pq.1 ≠ S := by omega
          simp [hne, hchoose]
        rw [hzero1, zero_mul]
      · have hq : bitLength2 (x 0) ≤ pq.2 := by omega
        rw [binPoly_coeff_eq_zero_of_bitLength2_le hq, mul_zero]
    exact (Polynomial.mem_support_iff.mp hi) hc_prod
  have hcs := hCS H (S + bitLength2 (x 0)) hsupp_H
  have hHeval1 : H.eval 1 = ((2 : ℤ) ^ m - 1) * (popcount2 (x 0) : ℤ) := by
    dsimp [H]
    simp only [eval_mul, eval_sub, eval_pow, eval_add, eval_X, eval_one, one_pow]
    rw [(binPoly_coeff_zero_or_one_and_evals (x 0)).2.2.1]
    ring
  rw [hHeval1, hH_eq] at hcs
  exact hcs

private lemma coeff_Q_zero_above_L {n : ℕ} (hodd : n % 2 = 1) :
    ∀ k : ℕ, bitLength2 n + 1 ≤ k → (syracuseCarryPoly n).coeff k = 0 := by
  let L := bitLength2 n
  have hn_pos : 0 < n := by omega
  obtain ⟨_, hn_lt⟩ := bitLength2_bounds hn_pos
  obtain ⟨hid, _, _⟩ := syracuse_frey_carry_curve_identity_and_unique hodd
  have h3n_eq : 2 ^ padicValNat 2 (3 * n + 1) * syracuseOdd n = 3 * n + 1 := by
    unfold syracuseOdd
    refine Nat.mul_div_cancel' ?_
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr le_rfl
  have hid2 : (Polynomial.X + 1) * binPoly n + 1 - binPoly (3 * n + 1) =
      (2 - Polynomial.X) * syracuseCarryPoly n := by
    rw [← h3n_eq, binPoly_two_pow_mul]
    exact hid
  have hrecur : ∀ i : ℕ, L + 2 ≤ i →
      2 * (syracuseCarryPoly n).coeff i = (syracuseCarryPoly n).coeff (i - 1) := by
    intro i hi
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff i) hid2
    have hL1 : 1 ≤ L := bitLength2_pos_of_ne_zero (by omega)
    have hfn_i : (binPoly n).coeff i = 0 :=
      coeff_binPoly_lt_two_pow (lt_of_lt_of_le hn_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    have hfn_im1 : (binPoly n).coeff (i - 1) = 0 :=
      coeff_binPoly_lt_two_pow (lt_of_lt_of_le hn_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    have h3n_lt : 3 * n + 1 < 2 ^ i := by
      have h4 : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
      have hn_ltL : n < 2 ^ L := hn_lt
      have h3n_lt4 : 3 * n + 1 < 2 ^ (L + 2) := by rw [h4]; omega
      have hpow : 2 ^ (L + 2) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
      omega
    have hf3n_i : (binPoly (3 * n + 1)).coeff i = 0 := coeff_binPoly_lt_two_pow h3n_lt
    have hlhs : ((Polynomial.X + 1) * binPoly n + 1 - binPoly (3 * n + 1)).coeff i = 0 := by
      have hi1 : (i - 1) + 1 = i := by omega
      have hne0 : i ≠ 0 := by omega
      have h1_z : (1 : Polynomial ℤ).coeff i = 0 := by simp [Polynomial.coeff_one, hne0]
      have hid_mul : (Polynomial.X + 1) * binPoly n = Polynomial.X * binPoly n + binPoly n := by ring
      rw [hid_mul, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add,
        h1_z, add_zero, ← hi1, Polynomial.coeff_X_mul]
      have hfn_i' : (binPoly n).coeff ((i - 1) + 1) = 0 := by rw [hi1]; exact hfn_i
      have hf3n_i' : (binPoly (3 * n + 1)).coeff ((i - 1) + 1) = 0 := by rw [hi1]; exact hf3n_i
      rw [hfn_im1, hfn_i', hf3n_i']
      norm_num
    have hrhs : ((2 - Polynomial.X) * syracuseCarryPoly n).coeff i =
        2 * (syracuseCarryPoly n).coeff i - (syracuseCarryPoly n).coeff (i - 1) := by
      have hi1 : (i - 1) + 1 = i := by omega
      have hr_mul : (2 - Polynomial.X) * syracuseCarryPoly n =
          2 * syracuseCarryPoly n - Polynomial.X * syracuseCarryPoly n := by ring
      rw [hr_mul, Polynomial.coeff_sub, ← hi1, Polynomial.coeff_X_mul, Polynomial.coeff_ofNat_mul]
      rw [hi1]
    rw [hlhs, hrhs] at hc
    linarith
  let N := (syracuseCarryPoly n).natDegree + L + 3
  have hdown : ∀ d : ℕ, ∀ k : ℕ, L + 1 ≤ k → k + d = N → (syracuseCarryPoly n).coeff k = 0 := by
    intro d
    induction d with
    | zero =>
      intro k hk hsum
      have hk_gt : (syracuseCarryPoly n).natDegree < k := by omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt
    | succ d ih =>
      intro k hk hsum
      have hk1_zero : (syracuseCarryPoly n).coeff (k + 1) = 0 :=
        ih (k + 1) (by omega) (by omega)
      have hrec := hrecur (k + 1) (by omega)
      rw [hk1_zero, mul_zero] at hrec
      simpa using hrec.symm
  intro k hk
  by_cases hkn : k ≤ N
  · exact hdown (N - k) k hk (by omega)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- **Theorem 6 (Twin Top-Carry Coefficient Law & Forbidden `L - 1` Degree Dichotomy):**
For every odd integer `n` (`L := bitLength2 n`):
1. `coeff_{L-1}(Q_n) = coeff_L(Q_n) = (topCarry n : ℤ) - 1`;
2. `coeff_i(Q_n) = 0` for all `i > L`;
forcing `Q_n` to never have degree `L - 1`: either `topCarry n = 2` (twin `1`s at `L - 1, L`) or
`topCarry n = 1` (all coefficients `≥ L - 1` vanish). -/
theorem top_carry_twin_bit_and_degree_dichotomy {n : ℕ} (hodd : n % 2 = 1) :
    let L := bitLength2 n
    (syracuseCarryPoly n).coeff (L - 1) = (topCarry n : ℤ) - 1 ∧
    (syracuseCarryPoly n).coeff L = (topCarry n : ℤ) - 1 ∧
    (∀ i > L, (syracuseCarryPoly n).coeff i = 0) ∧
    (syracuseCarryPoly n).coeff (L - 1) = (syracuseCarryPoly n).coeff L := by
  intro L
  have hn_pos : 0 < n := by omega
  have hL1 : 1 ≤ L := bitLength2_pos_of_ne_zero (by omega)
  obtain ⟨hn_lo, hn_hi⟩ := bitLength2_bounds hn_pos
  have h3n_pos : 0 < 3 * n + 1 := by omega
  obtain ⟨h3n_lo, h3n_hi⟩ := bitLength2_bounds h3n_pos
  have hn_loL : 2 ^ (L - 1) ≤ n := hn_lo
  have hn_hiL : n < 2 ^ L := hn_hi
  have htc : topCarry n = 1 ∨ topCarry n = 2 := by
    have hL_eq : (L - 1) + 1 = L := by omega
    have hpL : 2 ^ L ≤ 3 * n + 1 := by
      have hp_pow : 2 ^ L = 2 * 2 ^ (L - 1) := by
        calc 2 ^ L = 2 ^ ((L - 1) + 1) := congrArg (2 ^ ·) hL_eq.symm
          _ = 2 * 2 ^ (L - 1) := by rw [pow_succ']
      omega
    have hpL2 : 3 * n + 1 < 2 ^ (L + 2) := by
      have h4 : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
      omega
    have hL3_ge : L + 1 ≤ bitLength2 (3 * n + 1) := by
      by_contra hlt
      have hle : bitLength2 (3 * n + 1) ≤ L := by omega
      have hp : 2 ^ bitLength2 (3 * n + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hle
      omega
    have hL3_le : bitLength2 (3 * n + 1) ≤ L + 2 := by
      by_contra hlt
      have hge : L + 2 ≤ bitLength2 (3 * n + 1) - 1 := by omega
      have hp : 2 ^ (L + 2) ≤ 2 ^ (bitLength2 (3 * n + 1) - 1) := Nat.pow_le_pow_right (by decide) hge
      omega
    unfold topCarry
    omega
  obtain ⟨hid, _, _⟩ := syracuse_frey_carry_curve_identity_and_unique hodd
  have h3n_eq : 2 ^ padicValNat 2 (3 * n + 1) * syracuseOdd n = 3 * n + 1 := by
    unfold syracuseOdd
    refine Nat.mul_div_cancel' ?_
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr le_rfl
  have hid2 : (Polynomial.X + 1) * binPoly n + 1 - binPoly (3 * n + 1) =
      (2 - Polynomial.X) * syracuseCarryPoly n := by
    rw [← h3n_eq, binPoly_two_pow_mul]
    exact hid
  have hQ_zero_above : ∀ i > L, (syracuseCarryPoly n).coeff i = 0 :=
    fun i hi => coeff_Q_zero_above_L hodd i hi
  have hQ_Lp1 : (syracuseCarryPoly n).coeff (L + 1) = 0 := hQ_zero_above (L + 1) (by omega)
  have hc_Lp1 := congrArg (fun p : Polynomial ℤ => p.coeff (L + 1)) hid2
  have hfn_L : (binPoly n).coeff L = 0 := coeff_binPoly_lt_two_pow hn_hi
  have hfn_Lp1 : (binPoly n).coeff (L + 1) = 0 :=
    coeff_binPoly_lt_two_pow (lt_of_lt_of_le hn_hi (Nat.pow_le_pow_right (by decide) (by omega)))
  have hlhs_Lp1 : ((Polynomial.X + 1) * binPoly n + 1 - binPoly (3 * n + 1)).coeff (L + 1) =
      -(binPoly (3 * n + 1)).coeff (L + 1) := by
    have hid_mul : (Polynomial.X + 1) * binPoly n = Polynomial.X * binPoly n + binPoly n := by ring
    have hLp1_ne0 : L + 1 ≠ 0 := by omega
    rw [hid_mul, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_X_mul, Polynomial.coeff_one]
    simp only [hLp1_ne0, ↓reduceIte, add_zero, hfn_L, hfn_Lp1]
    ring
  have hrhs_Lp1 : ((2 - Polynomial.X) * syracuseCarryPoly n).coeff (L + 1) =
      -(syracuseCarryPoly n).coeff L := by
    have hr_mul : (2 - Polynomial.X) * syracuseCarryPoly n =
        2 * syracuseCarryPoly n - Polynomial.X * syracuseCarryPoly n := by ring
    rw [hr_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_ofNat_mul, hQ_Lp1]
    ring
  rw [hlhs_Lp1, hrhs_Lp1] at hc_Lp1
  have hQ_L_eq : (syracuseCarryPoly n).coeff L = (binPoly (3 * n + 1)).coeff (L + 1) := by linarith
  have hc_L := congrArg (fun p : Polynomial ℤ => p.coeff L) hid2
  have hfn_Lm1 : (binPoly n).coeff (L - 1) = 1 := by
    apply coeff_binPoly_dyadic_shell hn_lo
    rw [show L - 1 + 1 = L by omega]
    exact hn_hi
  have hlhs_L : ((Polynomial.X + 1) * binPoly n + 1 - binPoly (3 * n + 1)).coeff L =
      1 - (binPoly (3 * n + 1)).coeff L := by
    have hL_succ : (L - 1) + 1 = L := by omega
    have hL_ne0 : L ≠ 0 := by omega
    have h1_z : (1 : Polynomial ℤ).coeff L = 0 := by simp [Polynomial.coeff_one, hL_ne0]
    have hid_mul : (Polynomial.X + 1) * binPoly n = Polynomial.X * binPoly n + binPoly n := by ring
    rw [hid_mul, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add,
      h1_z, add_zero, ← hL_succ, Polynomial.coeff_X_mul]
    rw [hfn_Lm1, hL_succ, hfn_L]
    ring
  have hrhs_L : ((2 - Polynomial.X) * syracuseCarryPoly n).coeff L =
      2 * (syracuseCarryPoly n).coeff L - (syracuseCarryPoly n).coeff (L - 1) := by
    have hL_succ : (L - 1) + 1 = L := by omega
    have hr_mul : (2 - Polynomial.X) * syracuseCarryPoly n =
        2 * syracuseCarryPoly n - Polynomial.X * syracuseCarryPoly n := by ring
    rw [hr_mul, Polynomial.coeff_sub, ← hL_succ, Polynomial.coeff_X_mul, Polynomial.coeff_ofNat_mul, hL_succ]
  rw [hlhs_L, hrhs_L] at hc_L
  rcases htc with htc1 | htc2
  · have hL3 : bitLength2 (3 * n + 1) = L + 1 := by
      unfold topCarry at htc1; omega
    have h3n_lt : 3 * n + 1 < 2 ^ (L + 1) := by rw [← hL3]; exact h3n_hi
    have h3n_ge : 2 ^ L ≤ 3 * n + 1 := by
      have hexp : bitLength2 (3 * n + 1) - 1 = L := by rw [hL3]; omega
      rw [hexp] at h3n_lo
      exact h3n_lo
    have hbit_Lp1 : (binPoly (3 * n + 1)).coeff (L + 1) = 0 := coeff_binPoly_lt_two_pow h3n_lt
    have hbit_L : (binPoly (3 * n + 1)).coeff L = 1 := coeff_binPoly_dyadic_shell h3n_ge h3n_lt
    have hQL : (syracuseCarryPoly n).coeff L = 0 := by linarith
    have hQLm1 : (syracuseCarryPoly n).coeff (L - 1) = 0 := by linarith
    refine ⟨?_, ?_, hQ_zero_above, ?_⟩
    · rw [hQLm1, htc1]; norm_num
    · rw [hQL, htc1]; norm_num
    · rw [hQLm1, hQL]
  · have hL3 : bitLength2 (3 * n + 1) = L + 2 := by
      unfold topCarry at htc2; omega
    have h3n_ge : 2 ^ (L + 1) ≤ 3 * n + 1 := by
      have hexp : bitLength2 (3 * n + 1) - 1 = L + 1 := by rw [hL3]; omega
      rw [hexp] at h3n_lo
      exact h3n_lo
    have h3n_lt : 3 * n + 1 < 2 ^ (L + 2) := by rw [← hL3]; exact h3n_hi
    have hbit_Lp1 : (binPoly (3 * n + 1)).coeff (L + 1) = 1 :=
      coeff_binPoly_dyadic_shell h3n_ge h3n_lt
    have hbit_L : (binPoly (3 * n + 1)).coeff L = 0 := by
      let q := (3 * n + 1) - 2 ^ (L + 1)
      have hq_lt : q < 2 ^ L := by
        have hp1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ']
        have h4 : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
        dsimp [q]; omega
      have hdec : 3 * n + 1 = 2 ^ (L + 1) * 1 + q := by dsimp [q]; omega
      have hrec_split : ∀ (m a b : ℕ), b < 2 ^ m → binPoly (2 ^ m * a + b) =
          Polynomial.X ^ m * binPoly a + binPoly b := by
        intro m
        induction m with
        | zero =>
          intro a b hb
          have hb0 : b = 0 := by simp at hb; exact hb
          subst hb0; simp
        | succ m ihm =>
          intro a b hb
          rw [binPoly_step_decomp (2 ^ (m + 1) * a + b)]
          have hm_ev : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
          have hmod : (2 ^ (m + 1) * a + b) % 2 = b % 2 := by
            rw [hm_ev, mul_assoc]
            generalize 2 ^ m * a = x
            omega
          have hdiv : (2 ^ (m + 1) * a + b) / 2 = 2 ^ m * a + b / 2 := by
            rw [hm_ev, mul_assoc]
            generalize 2 ^ m * a = x
            omega
          have hblt : b / 2 < 2 ^ m := by rw [pow_succ'] at hb; omega
          rw [hmod, hdiv, ihm a (b / 2) hblt, binPoly_step_decomp b]
          rw [pow_succ']
          ring
      have hpoly_eq : binPoly (3 * n + 1) = Polynomial.X ^ (L + 1) * binPoly 1 + binPoly q := by
        rw [hdec]
        exact hrec_split (L + 1) 1 q (by rw [pow_succ']; omega)
      rw [hpoly_eq, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
      have hnle : ¬ (L + 1 ≤ L) := by omega
      simp [hnle, coeff_binPoly_lt_two_pow hq_lt]
    have hQL : (syracuseCarryPoly n).coeff L = 1 := by linarith
    have hQLm1 : (syracuseCarryPoly n).coeff (L - 1) = 1 := by linarith
    refine ⟨?_, ?_, hQ_zero_above, ?_⟩
    · rw [hQLm1, htc2]; norm_num
    · rw [hQL, htc2]; norm_num
    · rw [hQLm1, hQL]

private lemma prod_X_add_one_binPoly_coeff_zero_of_ge {n m M i : ℕ}
    (hn : n < 2 ^ M) (hi : m + M ≤ i) :
    ((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly n).coeff i = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero ?_
  intro pq hpq
  rcases Finset.mem_antidiagonal.mp hpq with hpq_sum
  by_cases hp : m < pq.1
  · rw [coeff_X_add_one_pow, Nat.choose_eq_zero_of_lt hp, Int.natCast_zero, zero_mul]
  · have hq : M ≤ pq.2 := by omega
    have hpow : 2 ^ M ≤ 2 ^ pq.2 := Nat.pow_le_pow_right (by decide) hq
    rw [coeff_binPoly_lt_two_pow (lt_of_lt_of_le hn hpow), mul_zero]

/-- **Theorem 7 (Cycle Top-Degree Carry Telescoping & Exact `x_0` Coefficient Recovery):**
Around any `m`-step odd Syracuse cycle (`1 ≤ m`, `x m = x 0`, `S := ∑_{j<m} v_2(3 x_j + 1)`):
1. `coeff_{S-1}(Q_Ω) + ∑_{d < m + L_2(x_0)} 2^d * coeff_{S + d}((X + 1)^m * f_{x_0}) = x_0`,
   hence `coeff_{S-1}(Q_Ω) ≤ x_0` unconditionally.
2. Whenever `x_0 < 2^{S - m}` (`m ≤ S`), exact equality `coeff_{S-1}(Q_Ω) = x_0` holds! -/
theorem cycle_carry_top_telescoping_and_coeff_S_pred_recovery (m : ℕ) (hm : 1 ≤ m)
    (x : ℕ → ℕ) (hodd : ∀ t, x t % 2 = 1)
    (hstep : ∀ t, x (t + 1) = syracuseOdd (x t)) (hper : x m = x 0) :
    let partHalving := fun t => ∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)
    let S := partHalving m
    let cycleCarryPoly :=
      ∑ t ∈ Finset.range m,
        (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ partHalving t * syracuseCarryPoly (x t)
    (cycleCarryPoly.coeff (S - 1) +
        ∑ d ∈ Finset.range (m + bitLength2 (x 0)),
          (2 : ℤ) ^ d * (((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly (x 0)).coeff (S + d)) =
      (x 0 : ℤ)) ∧
    (cycleCarryPoly.coeff (S - 1) ≤ (x 0 : ℤ)) ∧
    (m ≤ S → x 0 < 2 ^ (S - m) → cycleCarryPoly.coeff (S - 1) = (x 0 : ℤ)) := by
  intro partHalving S cycleCarryPoly
  have hk_pos : ∀ j, 1 ≤ padicValNat 2 (3 * x j + 1) := by
    intro j
    have hj := hodd j
    have hdvd : 2 ^ 1 ∣ 3 * x j + 1 := by omega
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp hdvd
  have hS_ge_m : m ≤ S := by
    have hpt : ∀ j ∈ Finset.range m, 1 ≤ padicValNat 2 (3 * x j + 1) := fun j _ => hk_pos j
    have hsum := Finset.sum_le_sum hpt
    simpa [S, partHalving] using hsum
  have hS_pos : 1 ≤ S := le_trans hm hS_ge_m
  let cycleBohmPoly : Polynomial ℤ :=
    ∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ partHalving t
  have hB_deg : ∀ i : ℕ, S ≤ i → cycleBohmPoly.coeff i = 0 := by
    intro i hi
    dsimp [cycleBohmPoly]
    rw [sum_poly_coeff]
    refine Finset.sum_eq_zero ?_
    intro t ht
    have ht_lt : t < m := Finset.mem_range.mp ht
    have htail_ge : m - t ≤ ∑ j ∈ Finset.Ico t m, padicValNat 2 (3 * x j + 1) := by
      have hpt : ∀ j ∈ Finset.Ico t m, 1 ≤ padicValNat 2 (3 * x j + 1) := fun j _ => hk_pos j
      have hsum := Finset.sum_le_sum hpt
      simpa using hsum
    have hsplit : partHalving t + ∑ j ∈ Finset.Ico t m, padicValNat 2 (3 * x j + 1) = S := by
      dsimp [S, partHalving]
      rw [← Finset.sum_range_add_sum_Ico _ (le_of_lt ht_lt)]
    have hpt_bound : m - 1 - t + partHalving t < S := by omega
    rw [mul_comm, Polynomial.coeff_X_pow_mul']
    split_ifs with hp
    · rw [coeff_X_add_one_pow, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    · rfl
  obtain ⟨hcyc, _⟩ := syracuse_cycle_curve_and_zariski_jet_divisibility m hm x hodd hstep hper
  dsimp only at hcyc
  let K := max (m + bitLength2 (x 0)) (cycleCarryPoly.natDegree + 2)
  have hx0_lt : x 0 < 2 ^ bitLength2 (x 0) :=
    (bitLength2_bounds (by have := hodd 0; omega)).2
  have hsum_id : ∀ d ∈ Finset.range K,
      ((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly (x 0)).coeff (S + d) -
        (binPoly (x 0)).coeff d =
      2 * cycleCarryPoly.coeff (S + d) - cycleCarryPoly.coeff (S + d - 1) := by
    intro d _
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff (S + d)) hcyc
    have hB0 : cycleBohmPoly.coeff (S + d) = 0 := hB_deg (S + d) (by omega)
    have hlhs :
        (((Polynomial.X + 1) ^ m - Polynomial.X ^ S) * binPoly (x 0) + cycleBohmPoly).coeff (S + d) =
          ((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly (x 0)).coeff (S + d) -
            (binPoly (x 0)).coeff d := by
      have hrew : ((Polynomial.X + 1) ^ m - Polynomial.X ^ S) * binPoly (x 0) =
          (Polynomial.X + 1) ^ m * binPoly (x 0) - Polynomial.X ^ S * binPoly (x 0) := by ring
      rw [Polynomial.coeff_add, hB0, add_zero, hrew, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
      have hSle : S ≤ S + d := Nat.le_add_right S d
      simp [hSle]
    have hrhs : ((2 - Polynomial.X) * cycleCarryPoly).coeff (S + d) =
        2 * cycleCarryPoly.coeff (S + d) - cycleCarryPoly.coeff (S + d - 1) := by
      have hSd1 : (S + d - 1) + 1 = S + d := by omega
      have hrew : (2 - Polynomial.X) * cycleCarryPoly =
          2 * cycleCarryPoly - Polynomial.X * cycleCarryPoly := by ring
      rw [hrew, Polynomial.coeff_sub, ← hSd1, Polynomial.coeff_X_mul, Polynomial.coeff_ofNat_mul, hSd1]
    rw [hlhs, hrhs] at hc
    exact hc
  have hsum_wt :
      (∑ d ∈ Finset.range K, (2 : ℤ) ^ d *
          ((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly (x 0)).coeff (S + d)) -
        (∑ d ∈ Finset.range K, (2 : ℤ) ^ d * (binPoly (x 0)).coeff d) =
      ∑ d ∈ Finset.range K,
        ((2 : ℤ) ^ (d + 1) * cycleCarryPoly.coeff (S + d) -
          (2 : ℤ) ^ d * cycleCarryPoly.coeff (S + d - 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro d hd
    have hpt := hsum_id d hd
    have hp1 : (2 : ℤ) ^ (d + 1) = 2 * (2 : ℤ) ^ d := by rw [pow_succ']
    calc (2 : ℤ) ^ d * ((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly (x 0)).coeff (S + d) -
            (2 : ℤ) ^ d * (binPoly (x 0)).coeff d
        = (2 : ℤ) ^ d * (((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly (x 0)).coeff (S + d) -
            (binPoly (x 0)).coeff d) := by ring
      _ = (2 : ℤ) ^ d * (2 * cycleCarryPoly.coeff (S + d) - cycleCarryPoly.coeff (S + d - 1)) := by rw [hpt]
      _ = (2 : ℤ) ^ (d + 1) * cycleCarryPoly.coeff (S + d) -
            (2 : ℤ) ^ d * cycleCarryPoly.coeff (S + d - 1) := by rw [hp1]; ring
  have htel :
      (∑ d ∈ Finset.range K,
        ((2 : ℤ) ^ (d + 1) * cycleCarryPoly.coeff (S + d) -
          (2 : ℤ) ^ d * cycleCarryPoly.coeff (S + d - 1))) =
        (2 : ℤ) ^ K * cycleCarryPoly.coeff (S + K - 1) - cycleCarryPoly.coeff (S - 1) := by
    have hg : ∀ d : ℕ,
        (2 : ℤ) ^ (d + 1) * cycleCarryPoly.coeff (S + d) -
          (2 : ℤ) ^ d * cycleCarryPoly.coeff (S + d - 1) =
        ((2 : ℤ) ^ (d + 1) * cycleCarryPoly.coeff (S + (d + 1) - 1)) -
          ((2 : ℤ) ^ d * cycleCarryPoly.coeff (S + d - 1)) := by
      intro d
      rw [show S + (d + 1) - 1 = S + d by omega]
    rw [Finset.sum_congr rfl (fun d _ => hg d), Finset.sum_range_sub (fun d => (2 : ℤ) ^ d * cycleCarryPoly.coeff (S + d - 1)) K]
    simp
  have hC_top_zero : cycleCarryPoly.coeff (S + K - 1) = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    omega
  have hx0_eval2 : ∑ d ∈ Finset.range K, (2 : ℤ) ^ d * (binPoly (x 0)).coeff d = (x 0 : ℤ) := by
    have hK_pos : 1 ≤ K := by omega
    have hdeg_x0 : (binPoly (x 0)).natDegree < K := by
      have hle : (binPoly (x 0)).natDegree ≤ K - 1 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        exact binPoly_coeff_eq_zero_of_bitLength2_le (by omega)
      omega
    rw [← (binPoly_coeff_zero_or_one_and_evals (x 0)).2.1, Polynomial.eval_eq_sum_range' hdeg_x0]
    refine Finset.sum_congr rfl ?_
    intro d _
    ring
  have hLHS_trunc :
      (∑ d ∈ Finset.range K, (2 : ℤ) ^ d *
          ((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly (x 0)).coeff (S + d)) =
        ∑ d ∈ Finset.range (m + bitLength2 (x 0)), (2 : ℤ) ^ d *
          ((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly (x 0)).coeff (S + d) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro d hdK hdM
    have hd_ge : m + bitLength2 (x 0) ≤ d := by
      by_contra hlt
      exact hdM (Finset.mem_range.mpr (by omega))
    rw [prod_X_add_one_binPoly_coeff_zero_of_ge hx0_lt (by omega), mul_zero]
  rw [htel, hC_top_zero, mul_zero, zero_sub, hx0_eval2, hLHS_trunc] at hsum_wt
  have hid_final :
      cycleCarryPoly.coeff (S - 1) +
          (∑ d ∈ Finset.range (m + bitLength2 (x 0)),
            (2 : ℤ) ^ d * ((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly (x 0)).coeff (S + d)) =
        (x 0 : ℤ) := by
    linarith
  have hnonneg_sum : 0 ≤ ∑ d ∈ Finset.range (m + bitLength2 (x 0)),
      (2 : ℤ) ^ d * ((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly (x 0)).coeff (S + d) := by
    refine Finset.sum_nonneg ?_
    intro d _
    apply mul_nonneg (by positivity)
    rw [Polynomial.coeff_mul]
    refine Finset.sum_nonneg ?_
    intro pq _
    apply mul_nonneg
    · rw [coeff_X_add_one_pow]; exact Int.natCast_nonneg _
    · rcases (binPoly_coeff_zero_or_one_and_evals (x 0)).1 pq.2 with h0 | h1 <;> omega
  have hle : cycleCarryPoly.coeff (S - 1) ≤ (x 0 : ℤ) := by linarith
  have heq_of_lt : m ≤ S → x 0 < 2 ^ (S - m) → cycleCarryPoly.coeff (S - 1) = (x 0 : ℤ) := by
    intro hmS hx0_sm
    have hsum0 : ∑ d ∈ Finset.range (m + bitLength2 (x 0)),
        (2 : ℤ) ^ d * ((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly (x 0)).coeff (S + d) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro d _
      rw [prod_X_add_one_binPoly_coeff_zero_of_ge hx0_sm (by omega), mul_zero]
    linarith
  exact ⟨hid_final, hle, heq_of_lt⟩

private lemma rippleCarryBits_step_false {a b : ℕ} (h : ¬(a = 0 ∧ b = 0)) :
    rippleCarryBits a b false =
      (if 2 ≤ a % 2 + b % 2 then 1 else 0) +
        2 * rippleCarryBits (a / 2) (b / 2) (decide (2 ≤ a % 2 + b % 2)) := by
  have hs := rippleCarryBits_step h false
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, decide_eq_true_eq] at hs ⊢
  exact hs

private lemma rippleCarryBits_step_true {a b : ℕ} (h : ¬(a = 0 ∧ b = 0)) :
    rippleCarryBits a b true =
      (if 1 ≤ a % 2 + b % 2 then 1 else 0) +
        2 * rippleCarryBits (a / 2) (b / 2) (decide (1 ≤ a % 2 + b % 2)) := by
  have hs := rippleCarryBits_step h true
  have hiff : decide (2 ≤ a % 2 + b % 2 + 1) = decide (1 ≤ a % 2 + b % 2) := by
    apply Bool.eq_iff_iff.mpr
    simp [Nat.succ_le_succ_iff]
  simp only [↓reduceIte, hiff, decide_eq_true_eq] at hs ⊢
  exact hs

private lemma rippleCarryBits_two_mul_left_false (k : ℕ) :
    rippleCarryBits (2 * (2 * k)) (2 * k) false = 2 * rippleCarryBits (2 * k) k false := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [rippleCarryBits_step_false (by omega)]
    have hm1 : (2 * (2 * k)) % 2 + (2 * k) % 2 = 0 := by omega
    have hnot : ¬ (2 ≤ (2 * (2 * k)) % 2 + (2 * k) % 2) := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), decide_eq_false hnot, zero_add,
      show 2 * (2 * k) / 2 = 2 * k by omega, show 2 * k / 2 = k by omega]

private lemma rippleCarryBits_4q1_false (q : ℕ) :
    rippleCarryBits (2 * (4 * q + 1)) (4 * q + 1) false = 4 * rippleCarryBits (2 * q) q false := by
  rw [rippleCarryBits_step_false (by omega)]
  have hnot1 : ¬ (2 ≤ (2 * (4 * q + 1)) % 2 + (4 * q + 1) % 2) := by
    have h1 : (2 * (4 * q + 1)) % 2 = 0 := by omega
    have h2 : (4 * q + 1) % 2 = 1 := by omega
    omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hnot1), decide_eq_false hnot1, zero_add,
    show 2 * (4 * q + 1) / 2 = 4 * q + 1 by omega, show (4 * q + 1) / 2 = 2 * q by omega]
  rw [rippleCarryBits_step_false (by omega)]
  have hnot2 : ¬ (2 ≤ (4 * q + 1) % 2 + (2 * q) % 2) := by
    have h1 : (4 * q + 1) % 2 = 1 := by omega
    have h2 : (2 * q) % 2 = 0 := by omega
    omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hnot2), decide_eq_false hnot2, zero_add,
    show (4 * q + 1) / 2 = 2 * q by omega, show 2 * q / 2 = q by omega]
  ring

private lemma rippleCarryBits_4q3_false (q : ℕ) :
    rippleCarryBits (2 * (4 * q + 3)) (4 * q + 3) false = 2 * syracuseCarryInt (2 * q + 1) := by
  rw [rippleCarryBits_step_false (by omega)]
  have hnot1 : ¬ (2 ≤ (2 * (4 * q + 3)) % 2 + (4 * q + 3) % 2) := by
    have h1 : (2 * (4 * q + 3)) % 2 = 0 := by omega
    have h2 : (4 * q + 3) % 2 = 1 := by omega
    omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hnot1), decide_eq_false hnot1, zero_add,
    show 2 * (4 * q + 3) / 2 = 4 * q + 3 by omega, show (4 * q + 3) / 2 = 2 * q + 1 by omega]
  rw [rippleCarryBits_step_false (by omega)]
  have hle2 : 2 ≤ (4 * q + 3) % 2 + (2 * q + 1) % 2 := by
    have h1 : (4 * q + 3) % 2 = 1 := by omega
    have h2 : (2 * q + 1) % 2 = 1 := by omega
    omega
  rw [ite_eq_left_iff.mpr (fun h => absurd hle2 h), decide_eq_true hle2,
    show (4 * q + 3) / 2 = 2 * q + 1 by omega, show (2 * q + 1) / 2 = q by omega]
  conv_rhs =>
    unfold syracuseCarryInt
    rw [rippleCarryBits_step_true (by omega)]
  have hle3 : 1 ≤ (2 * (2 * q + 1)) % 2 + (2 * q + 1) % 2 := by
    have h1 : (2 * (2 * q + 1)) % 2 = 0 := by omega
    have h2 : (2 * q + 1) % 2 = 1 := by omega
    omega
  rw [ite_eq_left_iff.mpr (fun h => absurd hle3 h), decide_eq_true hle3,
    show 2 * (2 * q + 1) / 2 = 2 * q + 1 by omega, show (2 * q + 1) / 2 = q by omega]

private lemma padicValNat_two_four : padicValNat 2 4 = 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.padicValNat_def]
  have hp0 : (2 ^ 2 : ℕ) ≠ 0 := by decide
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have hge : 3 ≤ multiplicity 2 (2 ^ 2) := by omega
    have hd := (Nat.pow_dvd_iff_le_multiplicity (by decide) hp0).mpr hge
    norm_num at hd
  · exact (Nat.pow_dvd_iff_le_multiplicity (by decide) hp0).mp dvd_rfl

private lemma syracuseCarryInt_4m1_rec (m : ℕ) (hm : m % 2 = 1) :
    syracuseCarryInt (4 * m + 1) = 3 + 4 * syracuseCarryInt m ∧
    padicValNat 2 (3 * (4 * m + 1) + 1) = padicValNat 2 (3 * m + 1) + 2 ∧
    syracuseResidualCarryInt (4 * m + 1) = syracuseResidualCarryInt m := by
  have hm_eq : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
  rcases hm_eq with ⟨q, rfl⟩
  have h3m_eq : 3 * (4 * (2 * q + 1) + 1) + 1 = 4 * (3 * (2 * q + 1) + 1) := by ring
  have hmul2 : ∀ z : ℕ, z ≠ 0 → padicValNat 2 (2 * z) = padicValNat 2 z + 1 := by
    intro z hz
    rw [Nat.padicValNat_def, Nat.padicValNat_def]
    have h2ne1 : (2 : ℕ) ≠ 1 := by decide
    have hmul_ne : 2 * z ≠ 0 := Nat.mul_ne_zero (by decide) hz
    refine le_antisymm ?_ ?_
    · by_contra hgt
      have hge : multiplicity 2 z + 2 ≤ multiplicity 2 (2 * z) := by omega
      have hd : 2 ^ (multiplicity 2 z + 2) ∣ 2 * z :=
        (Nat.pow_dvd_iff_le_multiplicity h2ne1 hmul_ne).mpr hge
      rw [show multiplicity 2 z + 2 = 1 + (multiplicity 2 z + 1) by ring, pow_add, pow_one] at hd
      have hd' : 2 ^ (multiplicity 2 z + 1) ∣ z := (Nat.mul_dvd_mul_iff_left (by decide)).mp hd
      have hmm := (Nat.pow_dvd_iff_le_multiplicity h2ne1 hz).mp hd'
      omega
    · have hd : 2 ^ (multiplicity 2 z + 1) ∣ 2 * z := by
        rw [add_comm, pow_add, pow_one]
        exact Nat.mul_dvd_mul_left 2 ((Nat.pow_dvd_iff_le_multiplicity h2ne1 hz).mpr le_rfl)
      exact (Nat.pow_dvd_iff_le_multiplicity h2ne1 hmul_ne).mp hd
  have hv2 : padicValNat 2 (3 * (4 * (2 * q + 1) + 1) + 1) = padicValNat 2 (3 * (2 * q + 1) + 1) + 2 := by
    rw [h3m_eq, show 4 * (3 * (2 * q + 1) + 1) = 2 * (2 * (3 * (2 * q + 1) + 1)) by ring,
      hmul2 _ (by omega), hmul2 _ (by omega)]
  have hc : syracuseCarryInt (4 * (2 * q + 1) + 1) = 3 + 4 * syracuseCarryInt (2 * q + 1) := by
    unfold syracuseCarryInt
    rw [rippleCarryBits_step_true (by omega)]
    have hle1 : 1 ≤ (2 * (4 * (2 * q + 1) + 1)) % 2 + (4 * (2 * q + 1) + 1) % 2 := by
      have h1 : (2 * (4 * (2 * q + 1) + 1)) % 2 = 0 := by omega
      have h2 : (4 * (2 * q + 1) + 1) % 2 = 1 := by omega
      omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hle1 h), decide_eq_true hle1,
      show 2 * (4 * (2 * q + 1) + 1) / 2 = 4 * (2 * q + 1) + 1 by omega,
      show (4 * (2 * q + 1) + 1) / 2 = 2 * (2 * q + 1) by omega]
    rw [rippleCarryBits_step_true (by omega)]
    have hle2 : 1 ≤ (4 * (2 * q + 1) + 1) % 2 + (2 * (2 * q + 1)) % 2 := by
      have h1 : (4 * (2 * q + 1) + 1) % 2 = 1 := by omega
      have h2 : (2 * (2 * q + 1)) % 2 = 0 := by omega
      omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hle2 h), decide_eq_true hle2,
      show (4 * (2 * q + 1) + 1) / 2 = 2 * (2 * q + 1) by omega,
      show 2 * (2 * q + 1) / 2 = 2 * q + 1 by omega]
    ring
  have hres : syracuseResidualCarryInt (4 * (2 * q + 1) + 1) = syracuseResidualCarryInt (2 * q + 1) := by
    unfold syracuseResidualCarryInt
    rw [hc, hv2, pow_add]
    have hp2 : 2 ^ 2 = 4 := by decide
    rw [hp2, show 3 + 4 * syracuseCarryInt (2 * q + 1) = 4 * syracuseCarryInt (2 * q + 1) + 3 by ring,
      mul_comm (2 ^ padicValNat 2 (3 * (2 * q + 1) + 1)) 4, ← Nat.div_div_eq_div_mul]
    have h4 : (4 * syracuseCarryInt (2 * q + 1) + 3) / 4 = syracuseCarryInt (2 * q + 1) := by omega
    rw [h4]
  exact ⟨hc, hv2, hres⟩

private lemma syracuseResidualCarryInt_8u1 (u : ℕ) :
    syracuseResidualCarryInt (8 * u + 1) = 2 * rippleCarryBits (2 * u) u false := by
  have h3n : 3 * (8 * u + 1) + 1 = 4 * (6 * u + 1) := by ring
  have hv2 : padicValNat 2 (3 * (8 * u + 1) + 1) = 2 := by
    rw [h3n, show 4 * (6 * u + 1) = 2 ^ 2 * (6 * u + 1) by ring, Nat.padicValNat_def]
    have hp0 : 2 ^ 2 * (6 * u + 1) ≠ 0 := by omega
    refine le_antisymm ?_ ?_
    · by_contra hgt
      have hge : 3 ≤ multiplicity 2 (2 ^ 2 * (6 * u + 1)) := by omega
      have hd : 2 ^ 3 ∣ 2 ^ 2 * (6 * u + 1) := (Nat.pow_dvd_iff_le_multiplicity (by decide) hp0).mpr hge
      rw [show (2 ^ 3 : ℕ) = 2 ^ 2 * 2 by decide] at hd
      have h2dvd : 2 ∣ 6 * u + 1 := (Nat.mul_dvd_mul_iff_left (by decide)).mp hd
      omega
    · exact (Nat.pow_dvd_iff_le_multiplicity (by decide) hp0).mp (dvd_mul_right _ _)
  have hc : syracuseCarryInt (8 * u + 1) = 3 + 8 * rippleCarryBits (2 * u) u false := by
    unfold syracuseCarryInt
    rw [rippleCarryBits_step_true (by omega)]
    have hle1 : 1 ≤ (2 * (8 * u + 1)) % 2 + (8 * u + 1) % 2 := by
      have h1 : (2 * (8 * u + 1)) % 2 = 0 := by omega
      have h2 : (8 * u + 1) % 2 = 1 := by omega
      omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hle1 h), decide_eq_true hle1,
      show 2 * (8 * u + 1) / 2 = 8 * u + 1 by omega, show (8 * u + 1) / 2 = 4 * u by omega]
    rw [rippleCarryBits_step_true (by omega)]
    have hle2 : 1 ≤ (8 * u + 1) % 2 + (4 * u) % 2 := by
      have h1 : (8 * u + 1) % 2 = 1 := by omega
      have h2 : (4 * u) % 2 = 0 := by omega
      omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hle2 h), decide_eq_true hle2,
      show (8 * u + 1) / 2 = 4 * u by omega, show 4 * u / 2 = 2 * u by omega]
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · rw [rippleCarryBits_step_true (by omega)]
      have hnot3 : ¬ (1 ≤ (4 * u) % 2 + (2 * u) % 2) := by
        have h1 : (4 * u) % 2 = 0 := by omega
        have h2 : (2 * u) % 2 = 0 := by omega
        omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnot3), decide_eq_false hnot3, zero_add,
        show 4 * u / 2 = 2 * u by omega, show 2 * u / 2 = u by omega]
      ring
  unfold syracuseResidualCarryInt
  rw [hc, hv2]
  omega

private lemma syracuseResidualCarryInt_4q3 (q : ℕ) :
    syracuseResidualCarryInt (4 * q + 3) = syracuseCarryInt (2 * q + 1) := by
  have h3n : 3 * (4 * q + 3) + 1 = 2 * (6 * q + 5) := by ring
  have hv2 : padicValNat 2 (3 * (4 * q + 3) + 1) = 1 := by
    rw [h3n, show (2 * (6 * q + 5)) = 2 ^ 1 * (6 * q + 5) by ring, Nat.padicValNat_def]
    have hp0 : 2 ^ 1 * (6 * q + 5) ≠ 0 := by omega
    refine le_antisymm ?_ ?_
    · by_contra hgt
      have hge : 2 ≤ multiplicity 2 (2 ^ 1 * (6 * q + 5)) := by omega
      have hd : 2 ^ 2 ∣ 2 ^ 1 * (6 * q + 5) := (Nat.pow_dvd_iff_le_multiplicity (by decide) hp0).mpr hge
      rw [show (2 ^ 2 : ℕ) = 2 ^ 1 * 2 by decide] at hd
      have h2dvd : 2 ∣ 6 * q + 5 := (Nat.mul_dvd_mul_iff_left (by decide)).mp hd
      omega
    · exact (Nat.pow_dvd_iff_le_multiplicity (by decide) hp0).mp (dvd_mul_right _ _)
  have hc : syracuseCarryInt (4 * q + 3) = 1 + 2 * syracuseCarryInt (2 * q + 1) := by
    unfold syracuseCarryInt
    rw [rippleCarryBits_step_true (by omega)]
    have hle1 : 1 ≤ (2 * (4 * q + 3)) % 2 + (4 * q + 3) % 2 := by
      have h1 : (2 * (4 * q + 3)) % 2 = 0 := by omega
      have h2 : (4 * q + 3) % 2 = 1 := by omega
      omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hle1 h), decide_eq_true hle1,
      show 2 * (4 * q + 3) / 2 = 4 * q + 3 by omega, show (4 * q + 3) / 2 = 2 * q + 1 by omega]
    rw [rippleCarryBits_step_true (by omega)]
    have hle2 : 1 ≤ (4 * q + 3) % 2 + (2 * q + 1) % 2 := by
      have h1 : (4 * q + 3) % 2 = 1 := by omega
      have h2 : (2 * q + 1) % 2 = 1 := by omega
      omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hle2 h), decide_eq_true hle2,
      show (4 * q + 3) / 2 = 2 * q + 1 by omega, show (2 * q + 1) / 2 = q by omega]
    conv_rhs =>
      rw [rippleCarryBits_step_true (by omega)]
    have hle3 : 1 ≤ (2 * (2 * q + 1)) % 2 + (2 * q + 1) % 2 := by
      have h1 : (2 * (2 * q + 1)) % 2 = 0 := by omega
      have h2 : (2 * q + 1) % 2 = 1 := by omega
      omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hle3 h), decide_eq_true hle3,
      show 2 * (2 * q + 1) / 2 = 2 * q + 1 by omega, show (2 * q + 1) / 2 = q by omega]
  unfold syracuseResidualCarryInt
  rw [hc, hv2]
  omega

private lemma adjOnes2_two_mul (k : ℕ) : adjOnes2 (2 * k) = adjOnes2 k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [adjOnes2_step (by omega)]
    have h4 : (2 * k) % 4 ≠ 3 := by omega
    simp [h4, show 2 * k / 2 = k by omega]

private lemma adjOnes2_4q1 (q : ℕ) : adjOnes2 (4 * q + 1) = adjOnes2 q := by
  rw [adjOnes2_step (by omega)]
  have h4a : (4 * q + 1) % 4 ≠ 3 := by omega
  simp only [h4a, ↓reduceIte, zero_add, show (4 * q + 1) / 2 = 2 * q by omega]
  exact adjOnes2_two_mul q

private lemma adjOnes2_4q3 (q : ℕ) : adjOnes2 (4 * q + 3) = 1 + adjOnes2 (2 * q + 1) := by
  rw [adjOnes2_step (by omega)]
  have h4a : (4 * q + 3) % 4 = 3 := by omega
  simp [h4a, show (4 * q + 3) / 2 = 2 * q + 1 by omega]

private lemma syracuseCarryInt_one : syracuseCarryInt 1 = 3 := by
  unfold syracuseCarryInt
  rw [rippleCarryBits_step_true (by omega)]
  norm_num
  rw [rippleCarryBits_step_true (by omega)]
  norm_num

private lemma syracuseOdd_one : syracuseOdd 1 = 1 := by
  unfold syracuseOdd
  rw [show 3 * 1 + 1 = 4 by decide, padicValNat_two_four]
  decide
private lemma popcount2_syracuseCarryInt_eq_val_add_residual {n : ℕ} (hodd : n % 2 = 1) :
    popcount2 (syracuseCarryInt n) =
      padicValNat 2 (3 * n + 1) + popcount2 (syracuseResidualCarryInt n) := by
  let k := padicValNat 2 (3 * n + 1)
  have hpref := (syracuse_carry_cyclotomic_prefix_decomp hodd).1
  have hdvd : 2 ^ k ∣ syracuseCarryInt n + 1 := (syracuse_carry_cyclotomic_prefix_decomp hodd).2.1
  have hge : 2 ^ k - 1 ≤ syracuseCarryInt n := (syracuse_carry_cyclotomic_prefix_decomp hodd).2.2
  have hsplit := Nat.div_add_mod (syracuseCarryInt n) (2 ^ k)
  have hmod : syracuseCarryInt n % 2 ^ k = 2 ^ k - 1 := by
    rcases hdvd with ⟨t, ht⟩
    have ht1 : 1 ≤ t := by
      by_contra h0
      have : t = 0 := by omega
      rw [this, mul_zero] at ht
      omega
    have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hsy : syracuseCarryInt n = 2 ^ k * (t - 1) + (2 ^ k - 1) := by
      have : 2 ^ k * t = 2 ^ k * (t - 1) + 2 ^ k := by
        calc 2 ^ k * t = 2 ^ k * ((t - 1) + 1) := congrArg (2 ^ k * ·) (by omega)
          _ = 2 ^ k * (t - 1) + 2 ^ k := by ring
      omega
    rw [hsy, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hpop_eq : syracuseCarryInt n = 2 ^ k * syracuseResidualCarryInt n + (2 ^ k - 1) := by
    unfold syracuseResidualCarryInt
    linarith
  have hpop_pow_sub : ∀ j : ℕ, popcount2 (2 ^ j - 1) = j := by
    intro j
    induction j with
    | zero => simp [popcount2_zero]
    | succ j ih =>
      have hp1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
      have hexp : 2 ^ (j + 1) - 1 = 2 * (2 ^ j - 1) + 1 := by rw [pow_succ']; omega
      rw [hexp, popcount2_two_mul_add_one, ih]
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  rw [hpop_eq, popcount2_shift_add_of_lt_two_pow k (syracuseResidualCarryInt n) (2 ^ k - 1) (by omega),
    hpop_pow_sub k]
  ring

private lemma residual_carry_and_rc0_rigidity_aux :
    ∀ u : ℕ,
      ((rippleCarryBits (2 * u) u false = 0 ↔ adjOnes2 u = 0) ∧
        (1 ≤ adjOnes2 u → adjOnes2 u + 1 ≤ popcount2 (rippleCarryBits (2 * u) u false))) ∧
      (u % 2 = 1 →
        (syracuseResidualCarryInt u = 0 ↔ adjOnes2 u = 0) ∧
        (1 ≤ adjOnes2 u → adjOnes2 u + 1 ≤ popcount2 (syracuseResidualCarryInt u)) ∧
        adjOnes2 u + 2 ≤ popcount2 (syracuseCarryInt u)) := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    have hrc0 : (rippleCarryBits (2 * u) u false = 0 ↔ adjOnes2 u = 0) ∧
        (1 ≤ adjOnes2 u → adjOnes2 u + 1 ≤ popcount2 (rippleCarryBits (2 * u) u false)) := by
      rcases eq_or_ne u 0 with rfl | hu0
      · simp
      · rcases Nat.even_or_odd' u with ⟨k, rfl | rfl⟩
        · have hk_lt : k < 2 * k := by omega
          obtain ⟨⟨ih_z, ih_lb⟩, _⟩ := ih k hk_lt
          rw [rippleCarryBits_two_mul_left_false, popcount2_two_mul, adjOnes2_two_mul]
          refine ⟨?_, ih_lb⟩
          constructor <;> intro h
          · exact ih_z.mp (by omega)
          · rw [ih_z.mpr h]
        · rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
          · have hq_lt : q < 2 * (2 * q) + 1 := by omega
            obtain ⟨⟨ih_z, ih_lb⟩, _⟩ := ih q hq_lt
            rw [show 2 * (2 * q) + 1 = 4 * q + 1 by ring,
              rippleCarryBits_4q1_false, adjOnes2_4q1,
              show 4 * rippleCarryBits (2 * q) q false = 2 * (2 * rippleCarryBits (2 * q) q false) by ring,
              popcount2_two_mul, popcount2_two_mul]
            refine ⟨?_, ih_lb⟩
            constructor <;> intro h
            · exact ih_z.mp (by omega)
            · rw [ih_z.mpr h]
          · have hm_lt : 2 * q + 1 < 2 * (2 * q + 1) + 1 := by omega
            obtain ⟨_, ih_m⟩ := ih (2 * q + 1) hm_lt
            obtain ⟨_, _, hsc_m⟩ := ih_m (by omega)
            have heq : 2 * (2 * q + 1) + 1 = 4 * q + 3 := by ring
            rw [heq, rippleCarryBits_4q3_false, popcount2_two_mul, adjOnes2_4q3]
            constructor
            · constructor
              · intro hz
                exfalso
                have hp0 : popcount2 (syracuseCarryInt (2 * q + 1)) = 0 := by
                  have hsc0 : syracuseCarryInt (2 * q + 1) = 0 := by omega
                  rw [hsc0, popcount2_zero]
                omega
              · intro hadj
                exfalso
                omega
            · intro _
              omega
    refine ⟨hrc0, ?_⟩
    intro hu_odd
    rcases Nat.even_or_odd' (u / 2) with ⟨j, hj | hj⟩
    · have hu_eq : u = 4 * j + 1 := by omega
      rcases eq_or_ne j 0 with rfl | hj0
      · have hu1 : u = 1 := by omega
        subst hu1
        have hadj1 : adjOnes2 1 = 0 := by rw [adjOnes2_step (by omega)]; simp
        have hsc1 : syracuseCarryInt 1 = 3 := syracuseCarryInt_one
        have hp3 : popcount2 3 = 2 := by
          rw [show (3 : ℕ) = 2 * 1 + 1 by decide, popcount2_two_mul_add_one,
            show (1 : ℕ) = 2 * 0 + 1 by decide, popcount2_two_mul_add_one, popcount2_zero]
        have hv1 : padicValNat 2 4 = 2 := padicValNat_two_four
        have hres1 : syracuseResidualCarryInt 1 = 0 := by
          unfold syracuseResidualCarryInt
          rw [hsc1, show 3 * 1 + 1 = 4 by decide, hv1]
          decide
        refine ⟨by simp [hres1, hadj1], ?_, ?_⟩
        · intro hadj; rw [hadj1] at hadj; omega
        · rw [hadj1, hsc1, hp3]
      · rcases Nat.even_or_odd' j with ⟨w, rfl | rfl⟩
        · -- u = 8 * w + 1
          have hw_lt : w < u := by omega
          obtain ⟨⟨ih_z, ih_lb⟩, _⟩ := ih w hw_lt
          have hu8 : u = 8 * w + 1 := by omega
          have hadj_eq : adjOnes2 u = adjOnes2 w := by
            rw [hu8, show 8 * w + 1 = 4 * (2 * w) + 1 by ring, adjOnes2_4q1, adjOnes2_two_mul]
          have hres_eq : syracuseResidualCarryInt u = 2 * rippleCarryBits (2 * w) w false := by
            rw [hu8, syracuseResidualCarryInt_8u1]
          have hpop_sc := popcount2_syracuseCarryInt_eq_val_add_residual hu_odd
          have hv_ge2 : padicValNat 2 (3 * u + 1) = 2 := by
            rw [hu8, show 3 * (8 * w + 1) + 1 = 2 ^ 2 * (6 * w + 1) by ring]
            rw [Nat.padicValNat_def]
            have hp0 : 2 ^ 2 * (6 * w + 1) ≠ 0 := by omega
            refine le_antisymm ?_ ?_
            · by_contra hgt
              have hge : 3 ≤ multiplicity 2 (2 ^ 2 * (6 * w + 1)) := by omega
              have hd := (Nat.pow_dvd_iff_le_multiplicity (by decide) hp0).mpr hge
              rw [show (2 ^ 3 : ℕ) = 2 ^ 2 * 2 by decide] at hd
              have h2d := (Nat.mul_dvd_mul_iff_left (by decide)).mp hd
              omega
            · exact (Nat.pow_dvd_iff_le_multiplicity (by decide) hp0).mp (dvd_mul_right _ _)
          rw [hres_eq, hadj_eq, popcount2_two_mul] at *
          refine ⟨?_, ih_lb, ?_⟩
          · constructor <;> intro h
            · exact ih_z.mp (by omega)
            · exact congrArg (2 * ·) (ih_z.mpr h)
          · by_cases hw0 : adjOnes2 w = 0
            · rw [hw0]; omega
            · have := ih_lb (by omega); omega
        · -- u = 4 * (2*w + 1) + 1
          have hm_lt : 2 * w + 1 < u := by omega
          obtain ⟨_, ih_m⟩ := ih (2 * w + 1) hm_lt
          obtain ⟨hres_m, hlb_m, hsc_m⟩ := ih_m (by omega)
          have hu4 : u = 4 * (2 * w + 1) + 1 := by omega
          have hrec := syracuseCarryInt_4m1_rec (2 * w + 1) (by omega)
          have hadj_eq : adjOnes2 u = adjOnes2 (2 * w + 1) := by rw [hu4, adjOnes2_4q1]
          have hres_eq : syracuseResidualCarryInt u = syracuseResidualCarryInt (2 * w + 1) := by
            rw [hu4]; exact hrec.2.2
          have hpop_sc := popcount2_syracuseCarryInt_eq_val_add_residual hu_odd
          have hpop_m := popcount2_syracuseCarryInt_eq_val_add_residual (n := 2 * w + 1) (by omega)
          rw [hu4, hrec.2.1, hrec.2.2] at hpop_sc
          rw [← hu4] at hpop_sc
          rw [hres_eq, hadj_eq]
          refine ⟨hres_m, hlb_m, ?_⟩
          omega
    · -- u = 4 * j + 3 (since u / 2 = 2 * j + 1 and u % 2 = 1)
      have hu_eq : u = 4 * j + 3 := by omega
      have hm_lt : 2 * j + 1 < u := by omega
      obtain ⟨_, ih_m⟩ := ih (2 * j + 1) hm_lt
      obtain ⟨_, _, hsc_m⟩ := ih_m (by omega)
      have hres_eq : syracuseResidualCarryInt u = syracuseCarryInt (2 * j + 1) := by
        rw [hu_eq, syracuseResidualCarryInt_4q3]
      have hadj_eq : adjOnes2 u = 1 + adjOnes2 (2 * j + 1) := by
        rw [hu_eq, adjOnes2_4q3]
      have hpop_sc := popcount2_syracuseCarryInt_eq_val_add_residual hu_odd
      have hv_ge1 : 1 ≤ padicValNat 2 (3 * u + 1) := by
        have hdvd : 2 ^ 1 ∣ 3 * u + 1 := by omega
        rw [Nat.padicValNat_def]
        exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp hdvd
      rw [hres_eq, hadj_eq] at *
      refine ⟨?_, ?_, by omega⟩
      · constructor
        · intro hz
          exfalso
          have hp0 : popcount2 (syracuseCarryInt (2 * j + 1)) = 0 := by rw [hz, popcount2_zero]
          omega
        · intro h
          exfalso
          omega
      · intro _
        omega

/-- **Theorem 8 (Residual Carry Fibbinary & Paired-Run Rigidity):**
For every odd integer `n`:
1. `syracuseResidualCarryPoly n = 0 ↔ syracuseResidualCarryInt n = 0 ↔ adjOnes2 n = 0`;
2. `(syracuseResidualCarryPoly n).eval 1 ≠ 1` (impossible isolated bit);
3. Whenever `1 ≤ adjOnes2 n`, `(adjOnes2 n : ℤ) + 1 ≤ (syracuseResidualCarryPoly n).eval 1`. -/
theorem residual_carry_fibbinary_and_paired_run_rigidity {n : ℕ} (hodd : n % 2 = 1) :
    (syracuseResidualCarryPoly n = 0 ↔ adjOnes2 n = 0) ∧
    (syracuseResidualCarryInt n = 0 ↔ adjOnes2 n = 0) ∧
    ((syracuseResidualCarryPoly n).eval 1 ≠ 1) ∧
    (1 ≤ adjOnes2 n → (adjOnes2 n : ℤ) + 1 ≤ (syracuseResidualCarryPoly n).eval 1) := by
  obtain ⟨_, hmain⟩ := residual_carry_and_rc0_rigidity_aux n
  obtain ⟨hzero, hlb⟩ := hmain hodd
  have hev1 : (syracuseResidualCarryPoly n).eval 1 = (popcount2 (syracuseResidualCarryInt n) : ℤ) := by
    unfold syracuseResidualCarryPoly
    exact (binPoly_coeff_zero_or_one_and_evals (syracuseResidualCarryInt n)).2.2.1
  have hpoly_zero : syracuseResidualCarryPoly n = 0 ↔ syracuseResidualCarryInt n = 0 := by
    unfold syracuseResidualCarryPoly
    constructor
    · intro h0
      have h2 := congrArg (Polynomial.eval 2) h0
      rw [(binPoly_coeff_zero_or_one_and_evals (syracuseResidualCarryInt n)).2.1, eval_zero] at h2
      exact Nat.cast_eq_zero.mp h2
    · intro h0
      rw [h0, binPoly_zero]
  have hne : (syracuseResidualCarryPoly n).eval 1 ≠ 1 := by
    rw [hev1]
    by_cases ha : adjOnes2 n = 0
    · have hr0 : syracuseResidualCarryInt n = 0 := hzero.mpr ha
      rw [hr0, popcount2_zero]
      norm_num
    · have hge := hlb.1 (by omega)
      have hgeZ : (2 : ℤ) ≤ (popcount2 (syracuseResidualCarryInt n) : ℤ) := by
        exact_mod_cast (by omega : 2 ≤ popcount2 (syracuseResidualCarryInt n))
      linarith
  have hlbZ : 1 ≤ adjOnes2 n → (adjOnes2 n : ℤ) + 1 ≤ (syracuseResidualCarryPoly n).eval 1 := by
    intro ha
    rw [hev1]
    have hge := hlb.1 ha
    exact_mod_cast hge
  exact ⟨hpoly_zero.trans hzero, hzero, hne, hlbZ⟩

private lemma two_pow_partHalving_mul_orbit_lt_of_ge_three (x : ℕ → ℕ)
    (hge3 : ∀ t, 3 ≤ x t) (hstep : ∀ t, x (t + 1) = syracuseOdd (x t)) :
    ∀ t : ℕ, 1 ≤ t →
      2 ^ (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)) * x t < 4 ^ t * x 0 := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    have hstep_eq : 2 ^ padicValNat 2 (3 * x t + 1) * x (t + 1) = 3 * x t + 1 := by
      rw [hstep t]
      unfold syracuseOdd
      refine Nat.mul_div_cancel' ?_
      rw [Nat.padicValNat_def]
      exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr le_rfl
    have hxt3 : 3 ≤ x t := hge3 t
    have hstep_lt : 2 ^ padicValNat 2 (3 * x t + 1) * x (t + 1) < 4 * x t := by omega
    rw [Finset.sum_range_succ, pow_add, mul_assoc, hstep_eq]
    rcases eq_or_ne t 0 with rfl | ht0
    · simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul]
      rw [pow_one, ← hstep_eq]
      exact hstep_lt
    · have ih' := ih (by omega)
      have hpow_pos : 1 ≤ 2 ^ (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)) :=
        Nat.one_le_pow _ _ (by decide)
      calc 2 ^ (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)) * (3 * x t + 1)
          = 2 ^ (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)) *
              (2 ^ padicValNat 2 (3 * x t + 1) * x (t + 1)) := by rw [hstep_eq]
        _ < 2 ^ (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)) * (4 * x t) :=
            Nat.mul_lt_mul_of_pos_left hstep_lt hpow_pos
        _ = 4 * (2 ^ (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)) * x t) := by ring
        _ < 4 * (4 ^ t * x 0) := Nat.mul_lt_mul_of_pos_left ih' (by decide)
        _ = 4 ^ (t + 1) * x 0 := by rw [pow_succ']; ring

/-- **Theorem 9 (Cycle Residual-Carry Exclusion & Convergent Spectral Pinch):**
Along any `m`-step odd Syracuse cycle (`1 ≤ m`, `x m = x 0`, `S := ∑_{j<m} v_2(3 x_j + 1)`):
1. **Exact Cycle Residual Conservation:** `∑_{t<m} s_2(x_t) + m = S + ∑_{t<m} s_2(R_{x_t})`.
2. **Unconditional Non-Trivial Fibbinary & Sub-Unit Residual Cycle Exclusion (`1 < x 0`):**
   Every state satisfies `3 ≤ x_t`, `S < 2 * m`, `m + 1 ≤ ∑_{t<m} s_2(R_{x_t})`, and
   `¬ (∀ t < m, adjOnes2 (x_t) = 0)`.
3. **Minimal-Cycle Hamming–Residual Divergence (`Set.InjOn x (range m)`, `L_2(x_t) ≤ L`, `1 < x 0`):**
   `(K + 1) * (m - ∑_{j≤K} C(L, j)) ≤ (S - m) + ∑_{t<m} s_2(R_{x_t})`.
4. **Universal Spectral–Diophantine Convergent Bit-Length Pinch (`3^m < 2^S`, `ρ^S = (ρ+1)^m`):**
   `∃ t < m, (S - m) * (ρ - 1) * ρ^{S-1} ≤ (2^S - 3^m) * (ρ^{L_2(3 x_t + 1)} - 1)`. -/
theorem cycle_residual_carry_exclusion_and_spectral_pinch (m : ℕ) (hm : 1 ≤ m)
    (x : ℕ → ℕ) (hodd : ∀ t, x t % 2 = 1)
    (hstep : ∀ t, x (t + 1) = syracuseOdd (x t)) (hper : x m = x 0) :
    let S := ∑ j ∈ Finset.range m, padicValNat 2 (3 * x j + 1)
    (∑ t ∈ Finset.range m, popcount2 (x t) + m =
      S + ∑ t ∈ Finset.range m, popcount2 (syracuseResidualCarryInt (x t))) ∧
    (1 < x 0 →
      (∀ t < m, 3 ≤ x t) ∧
      S < 2 * m ∧
      m + 1 ≤ ∑ t ∈ Finset.range m, popcount2 (syracuseResidualCarryInt (x t)) ∧
      ¬ (∀ t < m, adjOnes2 (x t) = 0)) ∧
    (∀ L K : ℕ, Set.InjOn x (Finset.range m) → (∀ t < m, bitLength2 (x t) ≤ L) →
      (K + 1) * (m - ∑ j ∈ Finset.range (K + 1), L.choose j) ≤
        (S - m) + ∑ t ∈ Finset.range m, popcount2 (syracuseResidualCarryInt (x t))) ∧
    (∀ ρ : ℝ, 3 ^ m < 2 ^ S → 1 < ρ → ρ < 2 → ρ ^ S = (ρ + 1) ^ m →
      ∃ t ∈ Finset.range m,
        ((S - m : ℕ) : ℝ) * (ρ - 1) * ρ ^ (S - 1) ≤
          ((2 : ℝ) ^ S - (3 : ℝ) ^ m) * (ρ ^ bitLength2 (3 * x t + 1) - 1)) := by
  intro S
  have hstep_pt : ∀ t : ℕ,
      2 * popcount2 (x t) + 1 =
        popcount2 (x (t + 1)) + padicValNat 2 (3 * x t + 1) + popcount2 (syracuseResidualCarryInt (x t)) := by
    intro t
    obtain ⟨hid, _, _⟩ := syracuse_frey_carry_curve_identity_and_unique (hodd t)
    have hev1 := congrArg (Polynomial.eval 1) hid
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat, one_pow] at hev1
    have hxt1 := (binPoly_coeff_zero_or_one_and_evals (x t)).2.2.1
    have hxn1 := (binPoly_coeff_zero_or_one_and_evals (x (t + 1))).2.2.1
    have hqc1 := (binPoly_coeff_zero_or_one_and_evals (syracuseCarryInt (x t))).2.2.1
    change (syracuseCarryPoly (x t)).eval 1 = (popcount2 (syracuseCarryInt (x t)) : ℤ) at hqc1
    rw [← hstep t] at hev1
    rw [hxt1, hxn1, hqc1] at hev1
    have hpop_c := popcount2_syracuseCarryInt_eq_val_add_residual (hodd t)
    omega
  have hstep_sum :
      ∑ t ∈ Finset.range m, (2 * popcount2 (x t) + 1) =
        ∑ t ∈ Finset.range m,
          (popcount2 (x (t + 1)) + padicValNat 2 (3 * x t + 1) +
            popcount2 (syracuseResidualCarryInt (x t))) := by
    refine Finset.sum_congr rfl ?_
    intro t _
    exact hstep_pt t
  have hshift : ∑ t ∈ Finset.range m, popcount2 (x (t + 1)) =
      ∑ t ∈ Finset.range m, popcount2 (x t) := by
    have h1 := Finset.sum_range_succ' (fun t => popcount2 (x t)) m
    have h2 := Finset.sum_range_succ (fun t => popcount2 (x t)) m
    rw [hper] at h2
    omega
  have hcons_all : ∑ t ∈ Finset.range m, popcount2 (x t) + m =
      S + ∑ t ∈ Finset.range m, popcount2 (syracuseResidualCarryInt (x t)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hshift] at hstep_sum
    have h2sum : ∑ t ∈ Finset.range m, 2 * popcount2 (x t) =
        2 * ∑ t ∈ Finset.range m, popcount2 (x t) := (Finset.mul_sum _ _ _).symm
    have h1sum : ∑ _t ∈ Finset.range m, (1 : ℕ) = m := by simp
    dsimp [S]
    rw [h2sum, h1sum] at hstep_sum
    omega
  refine ⟨hcons_all, ?_, ?_, ?_⟩
  · intro hx0_gt1
    have hx_ge3_lt : ∀ r : ℕ, r < m → 3 ≤ x r := by
      intro r hrm
      have hrodd := hodd r
      by_contra hlt
      have hr1 : x r = 1 := by omega
      have hsyr1 : syracuseOdd 1 = 1 := syracuseOdd_one
      have hreach : ∀ u : ℕ, x (r + u) = 1 := by
        intro u
        induction u with
        | zero => simpa using hr1
        | succ u ih => rw [← add_assoc, hstep (r + u), ih, hsyr1]
      have hm1 : x m = 1 := by
        rw [show m = r + (m - r) by omega]
        exact hreach (m - r)
      rw [hper] at hm1
      omega
    have hper_all : ∀ u : ℕ, x (u + m) = x u := by
      intro u
      induction u with
      | zero => simpa using hper
      | succ u ih =>
        rw [show u + 1 + m = (u + m) + 1 by ring, hstep (u + m), ih, ← hstep u]
    have hx_ge3 : ∀ t : ℕ, 3 ≤ x t := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t ih =>
        by_cases htm : t < m
        · exact hx_ge3_lt t htm
        · have hsub_lt : t - m < t := by omega
          have heq : x t = x (t - m) := by
            simpa [show t - m + m = t by omega] using hper_all (t - m)
          rw [heq]
          exact ih (t - m) hsub_lt
    have hlt_4m : 2 ^ S * x m < 4 ^ m * x 0 :=
      two_pow_partHalving_mul_orbit_lt_of_ge_three x hx_ge3 hstep m hm
    rw [hper] at hlt_4m
    have hx0_pos : 0 < x 0 := by omega
    have hpow_lt : 2 ^ S < 4 ^ m := Nat.lt_of_mul_lt_mul_right hlt_4m
    have h4eq : 4 ^ m = 2 ^ (2 * m) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    rw [h4eq] at hpow_lt
    have hS_lt : S < 2 * m := by
      by_contra hle
      have h2m_le : 2 ^ (2 * m) ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hpop_ge2 : ∀ t ∈ Finset.range m, 2 ≤ popcount2 (x t) := by
      intro t _
      have h3 := hx_ge3 t
      have ho := hodd t
      rcases Nat.even_or_odd' (x t / 2) with ⟨q, hq | hq⟩
      · have hx_eq : x t = 2 * (2 * q) + 1 := by omega
        have hq0 : q ≠ 0 := by omega
        rw [hx_eq, popcount2_two_mul_add_one, popcount2_two_mul]
        have hpq := popcount2_pos_of_ne_zero hq0
        omega
      · have hx_eq : x t = 2 * (2 * q + 1) + 1 := by omega
        rw [hx_eq, popcount2_two_mul_add_one, popcount2_two_mul_add_one]
        omega
    have hsum_ge2m : 2 * m ≤ ∑ t ∈ Finset.range m, popcount2 (x t) := by
      calc 2 * m = ∑ _t ∈ Finset.range m, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ t ∈ Finset.range m, popcount2 (x t) := Finset.sum_le_sum hpop_ge2
    have hres_ge : m + 1 ≤ ∑ t ∈ Finset.range m, popcount2 (syracuseResidualCarryInt (x t)) := by
      omega
    have hnot_fib : ¬ (∀ t < m, adjOnes2 (x t) = 0) := by
      intro hfib
      have hsum0 : ∑ t ∈ Finset.range m, popcount2 (syracuseResidualCarryInt (x t)) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro t ht
        have hr0 := ((residual_carry_fibbinary_and_paired_run_rigidity (hodd t)).2.1).mpr
          (hfib t (Finset.mem_range.mp ht))
        rw [hr0, popcount2_zero]
      omega
    exact ⟨fun t _ => hx_ge3 t, hS_lt, hres_ge, hnot_fib⟩
  · intro L K hinj hlen
    have hpinch := injective_cycle_hamming_carry_pinch x m L K hodd hstep hper hinj hlen
    have hk_le : m ≤ S := by
      have hpt : ∀ j ∈ Finset.range m, 1 ≤ padicValNat 2 (3 * x j + 1) := by
        intro j _
        have hj := hodd j
        have hdvd : 2 ^ 1 ∣ 3 * x j + 1 := by omega
        rw [Nat.padicValNat_def]
        exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp hdvd
      have hsum := Finset.sum_le_sum hpt
      simpa [S] using hsum
    omega
  · intro ρ hgt hρ1 hρ2 hρ
    have hbez := (bezout_adjoint_and_perron_frobenius_gap_bounds).2 hm hgt hρ1 hρ2 hρ
    obtain ⟨hgap_eq, hgap_lo, _⟩ := hbez
    obtain ⟨_, _, _, hpeak⟩ := perron_frobenius_gibbs_carry_expectation_and_peak m hm x hodd hstep hper hρ1 hρ2 hρ
    rcases hpeak with ⟨t, ht, hpeak_t⟩
    refine ⟨t, ht, ?_⟩
    have h2r_pos : 0 < 2 - ρ := by linarith
    have hA_pos : 0 < Polynomial.aeval ρ (bezoutAdjointPoly S m) := by
      have hD_pos : (0 : ℝ) < (2 : ℝ) ^ S - (3 : ℝ) ^ m := by
        have hZ : ((3 ^ m : ℕ) : ℝ) < ((2 ^ S : ℕ) : ℝ) := by exact_mod_cast hgt
        push_cast at hZ; linarith
      nlinarith
    have hmul_peak : (ρ - 1) * Polynomial.aeval ρ (bezoutAdjointPoly S m) ≤
        ((2 - ρ) * Polynomial.aeval ρ (bezoutAdjointPoly S m)) * (ρ ^ bitLength2 (3 * x t + 1) - 1) := by
      calc (ρ - 1) * Polynomial.aeval ρ (bezoutAdjointPoly S m)
          ≤ ((2 - ρ) * (ρ ^ bitLength2 (3 * x t + 1) - 1)) *
              Polynomial.aeval ρ (bezoutAdjointPoly S m) :=
            mul_le_mul_of_nonneg_right hpeak_t (le_of_lt hA_pos)
        _ = ((2 - ρ) * Polynomial.aeval ρ (bezoutAdjointPoly S m)) *
              (ρ ^ bitLength2 (3 * x t + 1) - 1) := by ring
    rw [hgap_eq] at hmul_peak
    have hmul_lo : ((S - m : ℕ) : ℝ) * (ρ - 1) * ρ ^ (S - 1) ≤
        (ρ - 1) * Polynomial.aeval ρ (bezoutAdjointPoly S m) := by
      calc ((S - m : ℕ) : ℝ) * (ρ - 1) * ρ ^ (S - 1)
          = (ρ - 1) * (((S - m : ℕ) : ℝ) * ρ ^ (S - 1)) := by ring
        _ ≤ (ρ - 1) * Polynomial.aeval ρ (bezoutAdjointPoly S m) :=
            mul_le_mul_of_nonneg_left hgap_lo (by linarith)
    exact le_trans hmul_lo hmul_peak

end InvariantFilterSoundness
