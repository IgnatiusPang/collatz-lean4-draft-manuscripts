/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import InvariantFilterSoundness.CarryPolyFoundations
import InvariantFilterSoundness.InjectiveHammingCarryPinch
import InvariantFilterSoundness.MultiRootSpectralRigidity

/-!
# Newman `{0, 1}[X]` Quotient Core & Inner Annulus (`NewmanQuotientPolyCore`)

Core definitions (`isNewmanPoly`, `syracuseResidualCarryInt`, `syracuseResidualCarryPoly`) and
Theorems 1–4 (`newman_poly_canonical_uniqueness`, `mahler_unit_circle_pole_eliminates_all_f1_f3_f7_ghosts`,
`newman_quotient_iff_syracuse_cycle`, `characteristic_roots_inner_radius_and_open_annulus`).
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

lemma popcount2_pos_of_ne_zero {n : ℕ} (hn : n ≠ 0) : 1 ≤ popcount2 n := by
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

lemma coeff_binPoly_lt_two_pow {n i : ℕ} (hn : n < 2 ^ i) :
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

lemma coeff_binPoly_dyadic_shell {n i : ℕ} (hlo : 2 ^ i ≤ n) (hhi : n < 2 ^ (i + 1)) :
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

end InvariantFilterSoundness
