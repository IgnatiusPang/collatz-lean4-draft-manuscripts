/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic
import InvariantFilterSoundness.CarryPolyFoundations
import InvariantFilterSoundness.CuttingPlaneMahlerIntegralityGate
import InvariantFilterSoundness.BiRadixFrobeniusHankel
import InvariantFilterSoundness.PhantomGateSoundness
import InvariantFilterSoundness.MultiRootSpectralRigidity

/-!
# Track 5A Closed-Loop Bi-Radix Degree & RLT Core (`ClosedLoopBiRadixCore`)

Degree/short-step helpers and Declarations 1–2
(`closed_loop_biradix_polynomial_degree_bound`, `z6_noninteger_phantom_lacks_finite_biradix_polynomial`).
-/

namespace InvariantFilterSoundness

open scoped BigOperators
open Polynomial

/-! ## Helper Lemmas: Degrees, Polynomial Bounds, and `collatzShortStep` / `syracuseOdd` -/

private lemma binPoly_coeff_eq_zero_of_lt' {n k : ℕ} (hk : n < 2 ^ k) :
    (binPoly n).coeff k = 0 := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp at hk; exact hk
    subst hn0; simp
  | succ k ih =>
    rw [binPoly_step_decomp n]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, zero_add]
    exact ih (by rw [pow_succ'] at hk; omega)

private lemma ternPoly_coeff_eq_zero_of_lt' {n k : ℕ} (hk : n < 3 ^ k) :
    (ternPoly n).coeff k = 0 := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp at hk; exact hk
    subst hn0; simp
  | succ k ih =>
    rw [ternPoly_step_decomp n]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, zero_add]
    exact ih (by rw [pow_succ'] at hk; omega)

lemma binPoly_natDegree_le_of_lt {n L : ℕ} (hL : 1 ≤ L) (hn : n < 2 ^ L) :
    (binPoly n).natDegree ≤ L - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro k hk
  apply binPoly_coeff_eq_zero_of_lt'
  have hLk : L ≤ k := by omega
  exact lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hLk)

private lemma ternPoly_natDegree_le_of_lt {n L : ℕ} (hL : 1 ≤ L) (hn : n < 3 ^ L) :
    (ternPoly n).natDegree ≤ L - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro k hk
  apply ternPoly_coeff_eq_zero_of_lt'
  have hLk : L ≤ k := by omega
  exact lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hLk)

private lemma binPoly_natDegree_le_log2 {n : ℕ} :
    (binPoly n).natDegree ≤ Nat.log 2 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hle := binPoly_natDegree_le_of_lt (by omega) hlt
    omega

private lemma ternPoly_natDegree_le_log3 {n : ℕ} :
    (ternPoly n).natDegree ≤ Nat.log 3 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hlt : n < 3 ^ (Nat.log 3 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hle := ternPoly_natDegree_le_of_lt (by omega) hlt
    omega

private lemma nat_log_pow_le_floor_logb {b S A : ℕ} (hb : 1 < b) (hS : 1 ≤ S) :
    Nat.log b (S ^ A) ≤ Nat.floor ((A : ℝ) * Real.logb b S) := by
  have hpow_pos : S ^ A ≠ 0 := Nat.ne_of_gt (Nat.one_le_pow A S hS)
  have hpow_le : b ^ Nat.log b (S ^ A) ≤ S ^ A := Nat.pow_log_le_self b hpow_pos
  have hpow_R : ((b : ℝ) ^ Nat.log b (S ^ A)) ≤ (S : ℝ) ^ A := by exact_mod_cast hpow_le
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  have hlog_le : Real.log ((b : ℝ) ^ Nat.log b (S ^ A)) ≤ Real.log ((S : ℝ) ^ A) :=
    Real.log_le_log (pow_pos hb_pos _) hpow_R
  rw [Real.log_pow, Real.log_pow] at hlog_le
  have hlogb_le : (Nat.log b (S ^ A) : ℝ) ≤ (A : ℝ) * Real.logb b S := by
    rw [Real.logb, ← mul_div_assoc]
    exact (le_div_iff₀ hlog_pos).mpr (by linarith)
  exact Nat.le_floor hlogb_le

lemma syracuseCarryInt_lt_three_mul_add_one (n : ℕ) :
    syracuseCarryInt n < 3 * n + 1 := by
  unfold syracuseCarryInt
  have hle := rippleCarryBits_le_add (2 * n) n true
  omega

lemma syracuseOdd_pos' {n : ℕ} (hn : 1 ≤ n) : 1 ≤ syracuseOdd n := by
  unfold syracuseOdd
  have hdvd : 2 ^ padicValNat 2 (3 * n + 1) ∣ 3 * n + 1 := by
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr le_rfl
  have hmul := Nat.mul_div_cancel' hdvd
  rcases Nat.eq_zero_or_pos ((3 * n + 1) / 2 ^ padicValNat 2 (3 * n + 1)) with hz | hp
  · rw [hz, mul_zero] at hmul
    omega
  · exact hp

lemma syracuseOdd_odd' {n : ℕ} (hn : 1 ≤ n) : syracuseOdd n % 2 = 1 := by
  unfold syracuseOdd
  set k := padicValNat 2 (3 * n + 1)
  have hdvd : 2 ^ k ∣ 3 * n + 1 := by
    dsimp [k]
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr le_rfl
  have hmul := Nat.mul_div_cancel' hdvd
  by_contra hne
  have hev : 2 ∣ (3 * n + 1) / 2 ^ k := by omega
  have hdvd2 : 2 ^ (k + 1) ∣ 3 * n + 1 := by
    rw [pow_succ, ← hmul]
    exact Nat.mul_dvd_mul_left (2 ^ k) hev
  have hk_eq : k = multiplicity 2 (3 * n + 1) := by
    dsimp [k]
    rw [Nat.padicValNat_def]
  rw [hk_eq] at hdvd2
  have hle := (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp hdvd2
  omega

lemma two_pow_padicVal_mul_syracuseOdd {n : ℕ} (hn : 1 ≤ n) :
    2 ^ padicValNat 2 (3 * n + 1) * syracuseOdd n = 3 * n + 1 := by
  unfold syracuseOdd
  refine Nat.mul_div_cancel' ?_
  rw [Nat.padicValNat_def]
  exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr le_rfl

lemma syracuse_step_iter_collatzShortStep {n : ℕ} (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    collatzShortStep^[padicValNat 2 (3 * n + 1)] n = syracuseOdd n ∧
    (∀ j < padicValNat 2 (3 * n + 1),
      decide (collatzShortStep^[j] n % 2 = 1) = if j = 0 then true else false) := by
  let k := padicValNat 2 (3 * n + 1)
  have hk_pos : 1 ≤ k := padicValNat_three_mul_add_one_pos hodd
  have hpow := two_pow_padicVal_mul_syracuseOdd hn
  have hiter_sub : ∀ j ≤ k, 1 ≤ j →
      collatzShortStep^[j] n = 2 ^ (k - j) * syracuseOdd n := by
    intro j hj hj1
    induction j with
    | zero => omega
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rcases eq_or_ne j 0 with rfl | hj_ne
      · simp only [Function.iterate_zero, id_eq, collatzShortStep, Nat.zero_add]
        have hne0 : n % 2 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
        have hpow_split : 2 ^ k = 2 * 2 ^ (k - 1) := by
          have hk1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk1, pow_succ']
        rw [hpow_split, mul_assoc] at hpow
        have h2mul : 2 * (2 ^ (k - 1) * syracuseOdd n) = 3 * n + 1 := hpow
        omega
      · have ih' := ih (by omega) (by omega)
        rw [ih']
        have hkmj : 1 ≤ k - j := by omega
        have hpow_split : 2 ^ (k - j) = 2 * 2 ^ (k - (j + 1)) := by
          have h1 : k - j = (k - (j + 1)) + 1 := by omega
          conv_lhs => rw [h1, pow_succ']
        rw [hpow_split, mul_assoc, collatzShortStep]
        have heven : (2 * (2 ^ (k - (j + 1)) * syracuseOdd n)) % 2 = 0 := by omega
        simp [heven]
  refine ⟨?_, ?_⟩
  · have h := hiter_sub k le_rfl hk_pos
    simpa [Nat.sub_self] using h
  · intro j hj
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [hodd]
    · have hj1 : 1 ≤ j := by omega
      rw [hiter_sub j (le_of_lt hj) hj1]
      have hkmj : 1 ≤ k - j := by omega
      have hpow2 : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
      have heven : (2 ^ (k - j) * syracuseOdd n) % 2 = 0 := by
        rcases hpow2 with ⟨q, hq⟩
        rw [hq, mul_assoc]
        omega
      simp [hj0, heven]

lemma syracuse_cycle_S_pos_and_gt {m : ℕ} (hm : 1 ≤ m) (x : ℕ → ℕ)
    (hodd : ∀ t, 1 ≤ x t ∧ x t % 2 = 1)
    (hstep : ∀ t, x (t + 1) = syracuseOdd (x t)) (hper : x m = x 0) :
    let S := ∑ j ∈ Finset.range m, padicValNat 2 (3 * x j + 1)
    1 ≤ S ∧ 3 ^ m < 2 ^ S ∧ m < S := by
  intro S
  have hS_pos : 1 ≤ S := by
    have hk0 : 1 ≤ padicValNat 2 (3 * x 0 + 1) :=
      padicValNat_three_mul_add_one_pos (hodd 0).2
    have hm1 : m = (m - 1) + 1 := by omega
    have hsplit : S = padicValNat 2 (3 * x 0 + 1) +
        ∑ j ∈ Finset.range (m - 1), padicValNat 2 (3 * x (j + 1) + 1) := by
      dsimp [S]
      conv_lhs => rw [hm1, Finset.sum_range_succ']
      omega
    omega
  have hcyc := syracuse_cycle_curve_and_zariski_jet_divisibility m hm x
    (fun t => (hodd t).2) hstep hper
  have hev2 := congrArg (Polynomial.eval 2) hcyc.1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat] at hev2
  have hfx0 : (binPoly (x 0)).eval 2 = (x 0 : ℤ) :=
    (binPoly_coeff_zero_or_one_and_evals (x 0)).2.1
  have hB2_pos : (0 : ℤ) <
      (∑ t ∈ Finset.range m, ((Polynomial.X + 1 : Polynomial ℤ) ^ (m - 1 - t) *
        Polynomial.X ^ (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)))).eval 2 := by
    rw [sum_poly_eval]
    apply Finset.sum_pos
    · intro t _
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one]
      positivity
    · exact Finset.nonempty_range_iff.mpr (by omega)
  rw [hfx0] at hev2
  have h3m_lt_2S : 3 ^ m < 2 ^ S := by
    have hx0_pos : (0 : ℤ) < (x 0 : ℤ) := by exact_mod_cast (hodd 0).1
    have hmul_pos : (0 : ℤ) < ((2 : ℤ) ^ S - (3 : ℤ) ^ m) * (x 0 : ℤ) := by
      dsimp [S]
      norm_num at hev2
      linarith
    have hdiff_pos : (0 : ℤ) < (2 : ℤ) ^ S - (3 : ℤ) ^ m := by nlinarith
    have hltZ : ((3 ^ m : ℕ) : ℤ) < ((2 ^ S : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast hltZ
  have hm_lt_S : m < S := by
    by_contra hle
    have hSm : S ≤ m := by omega
    have h2S : 2 ^ S ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hSm
    have h23 : 2 ^ m < 3 ^ m := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  exact ⟨hS_pos, h3m_lt_2S, hm_lt_S⟩

/-! ## Declaration 1: Bounded-Degree Closed-Loop Bi-Radix Polynomial Realisation -/

/-- **Declaration 1 (`closed_loop_biradix_polynomial_degree_bound`):**
Any positive odd `m`-step Syracuse cycle (`1 ≤ m`, `x m = x 0`, `S = ∑_{j<m} v₂(3 x_j + 1)`)
whose maximum state satisfies `x_max ≤ S^A` realises exact `{0, 1}[X]` binary polynomials
`f_{x_t}` of degree `≤ ⌊A log₂ S⌋` (`≤ Nat.log 2 (S^A)`) and `{0, 1, 2}[Y]` ternary polynomials
`g_{x_t}` of degree `≤ ⌊A log₃ S⌋` (`≤ Nat.log 3 (S^A)`) solving
`biradix_glued_cycle_characteristic_system` simultaneously with `f_{x_t}(2) = g_{x_t}(3) = x_t`. -/
theorem closed_loop_biradix_polynomial_degree_bound (m A x_max : ℕ) (hm : 1 ≤ m)
    (x : ℕ → ℕ) (hodd : ∀ t, 1 ≤ x t ∧ x t % 2 = 1)
    (hstep : ∀ t, x (t + 1) = syracuseOdd (x t)) (hper : x m = x 0)
    (hmax : ∀ t, x t ≤ x_max)
    (hpoly_ht : x_max ≤ (∑ j ∈ Finset.range m, padicValNat 2 (3 * x j + 1)) ^ A) :
    let P := fun t => ∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)
    let S := P m
    let B2 := ∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t
    let Q2 := ∑ t ∈ Finset.range m,
      (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t * syracuseCarryPoly (x t)
    let B3 : Polynomial ℤ :=
      ∑ t ∈ Finset.range m, Polynomial.X ^ (m - 1 - t) * (2 : Polynomial ℤ) ^ P t
    let C3 : Polynomial ℤ :=
      ∑ t ∈ Finset.range m,
        Polynomial.X ^ (m - 1 - t) * (2 : Polynomial ℤ) ^ P t * ternSyracuseCarryPoly (x t)
    (1 ≤ S) ∧
    (∀ t : ℕ,
      ((∀ i, (binPoly (x t)).coeff i = 0 ∨ (binPoly (x t)).coeff i = 1) ∧
       (∀ i, 0 ≤ (ternPoly (x t)).coeff i ∧ (ternPoly (x t)).coeff i ≤ 2) ∧
       (binPoly (x t)).natDegree ≤ Nat.log 2 (S ^ A) ∧
       (binPoly (x t)).natDegree ≤ Nat.floor ((A : ℝ) * Real.logb 2 S) ∧
       (ternPoly (x t)).natDegree ≤ Nat.log 3 (S ^ A) ∧
       (ternPoly (x t)).natDegree ≤ Nat.floor ((A : ℝ) * Real.logb 3 S) ∧
       (binPoly (x t)).eval 2 = (ternPoly (x t)).eval 3 ∧
       (ternPoly (x t)).eval 3 = (x t : ℤ))) ∧
    (((Polynomial.X + 1) ^ m - Polynomial.X ^ S) * binPoly (x 0) + B2 = (2 - Polynomial.X) * Q2) ∧
    (((2 : Polynomial ℤ) ^ S - Polynomial.X ^ m) * ternPoly (x 0) - B3 = (3 - Polynomial.X) * C3) := by
  intro P S B2 Q2 B3 C3
  have hS_pos := (syracuse_cycle_S_pos_and_gt hm x hodd hstep hper).1
  have hgl := biradix_glued_cycle_characteristic_system m hm x (fun t => (hodd t).2) hstep hper
  refine ⟨hS_pos, ?_, hgl.1, hgl.2.1⟩
  intro t
  have hxt_le : x t ≤ S ^ A := (hmax t).trans hpoly_ht
  have hdeg2_log : (binPoly (x t)).natDegree ≤ Nat.log 2 (S ^ A) :=
    binPoly_natDegree_le_log2.trans (Nat.log_mono_right hxt_le)
  have hdeg3_log : (ternPoly (x t)).natDegree ≤ Nat.log 3 (S ^ A) :=
    ternPoly_natDegree_le_log3.trans (Nat.log_mono_right hxt_le)
  have hdeg2_floor : (binPoly (x t)).natDegree ≤ Nat.floor ((A : ℝ) * Real.logb 2 S) :=
    hdeg2_log.trans (nat_log_pow_le_floor_logb (by decide) hS_pos)
  have hdeg3_floor : (ternPoly (x t)).natDegree ≤ Nat.floor ((A : ℝ) * Real.logb 3 S) :=
    hdeg3_log.trans (nat_log_pow_le_floor_logb (by decide) hS_pos)
  exact ⟨(binPoly_coeff_zero_or_one_and_evals (x t)).1,
    (ternary_frey_carry_curve_step_identity (x t)).1.1,
    hdeg2_log, hdeg2_floor, hdeg3_log, hdeg3_floor,
    (hgl.2.2 t).1, (hgl.2.2 t).2⟩

/-! ## Declaration 2: Side B Completeness Separation & Universal Sherali-Adams RLT Integrality -/

/-- Canonical `(65, 41)` `wEvader65` Syracuse halving word (`m = 41`, `S = 65`). -/
def wEvader65Word : List ℕ :=
  [1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2,
   1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2]

private lemma sum_shift_split_rlt (D : ℕ) (f : ℕ → ℚ) (i : ℕ) (hi : i ≤ D) :
    (∑ j ∈ (Finset.range (D + 2)).erase i, f j) =
      (∑ j ∈ (Finset.range (D + 1)).erase i, f j) + f (D + 1) := by
  have hmem : D + 1 ∈ (Finset.range (D + 2)).erase i := by
    rw [Finset.mem_erase, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  rw [← Finset.add_sum_erase _ _ hmem, add_comm]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_erase, Finset.mem_range]
  omega

private lemma rlt_level1_binary_forcing :
    ∀ (D : ℕ) (c : ℕ → ℚ) (y : ℕ → ℕ → ℚ) (x₀ : ℚ),
      (∀ i ≤ D, 0 ≤ c i ∧ c i ≤ 1) →
      (∀ i ≤ D, ∀ j ≤ D, i ≠ j → y i j = y j i) →
      (∀ i ≤ D, ∀ j ≤ D, i ≠ j →
        0 ≤ y i j ∧ y i j ≤ c i ∧ y i j ≤ c j ∧ c i + c j - 1 ≤ y i j) →
      x₀ = ∑ i ∈ Finset.range (D + 1), c i * (2 : ℚ) ^ i →
      (∀ i ≤ D, (x₀ - (2 : ℚ) ^ i) * c i =
        ∑ j ∈ (Finset.range (D + 1)).erase i, (2 : ℚ) ^ j * y i j) →
      (∀ i ≤ D, c i = 0 ∨ c i = 1) ∧
      (∃ n : ℕ, n < 2 ^ (D + 1) ∧ x₀ = (n : ℚ)) := by
  intro D
  induction D with
  | zero =>
    intro c y x₀ hc _ _ hx0 hrlt
    have hx_eq : x₀ = c 0 := by simpa using hx0
    have hr0 := hrlt 0 le_rfl
    simp only [Nat.zero_add, Finset.range_one, Finset.erase_singleton, Finset.sum_empty,
      pow_zero] at hr0
    rw [hx_eq] at hr0
    have hmul0 : c 0 * (c 0 - 1) = 0 := by linarith
    have hbin : c 0 = 0 ∨ c 0 = 1 := by
      rcases mul_eq_zero.mp hmul0 with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    refine ⟨fun i hi => ?_, ?_⟩
    · have hi0 : i = 0 := by omega
      subst hi0
      exact hbin
    rcases hbin with h0 | h1
    · exact ⟨0, by decide, by rw [hx_eq, h0]; norm_num⟩
    · exact ⟨1, by decide, by rw [hx_eq, h1]; norm_num⟩
  | succ D ih =>
    intro c y x₀ hc hsym hmc hx0 hrlt
    have hx_split : x₀ = (∑ i ∈ Finset.range (D + 1), c i * (2 : ℚ) ^ i) +
        c (D + 1) * (2 : ℚ) ^ (D + 1) := by
      rw [hx0, Finset.sum_range_succ]
    have hrange_erase : (Finset.range (D + 2)).erase (D + 1) = Finset.range (D + 1) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_range]
      omega
    have hrD := hrlt (D + 1) le_rfl
    rw [hrange_erase] at hrD
    rcases lt_or_ge x₀ ((2 : ℚ) ^ (D + 1)) with hlt | hge
    · have hcD_nonneg : 0 ≤ c (D + 1) := (hc (D + 1) le_rfl).1
      have hlhs_nonpos : (x₀ - (2 : ℚ) ^ (D + 1)) * c (D + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hcD_nonneg
      have hrhs_nonneg : 0 ≤ ∑ j ∈ Finset.range (D + 1), (2 : ℚ) ^ j * y (D + 1) j := by
        refine Finset.sum_nonneg ?_
        intro j hj
        have hj_le : j ≤ D := by have := Finset.mem_range.mp hj; omega
        exact mul_nonneg (by positivity) (hmc (D + 1) le_rfl j (by omega) (by omega)).1
      have hlhs_zero : (x₀ - (2 : ℚ) ^ (D + 1)) * c (D + 1) = 0 := by linarith
      have hcD0 : c (D + 1) = 0 :=
        (mul_eq_zero.mp hlhs_zero).resolve_left (by linarith)
      have hsum_zero : ∑ j ∈ Finset.range (D + 1), (2 : ℚ) ^ j * y (D + 1) j = 0 := by linarith
      have hy_zero : ∀ j ≤ D, y (D + 1) j = 0 := by
        intro j hj
        have hterm0 : (2 : ℚ) ^ j * y (D + 1) j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun k hk => by
            have hk_le : k ≤ D := by have := Finset.mem_range.mp hk; omega
            exact mul_nonneg (by positivity) (hmc (D + 1) le_rfl k (by omega) (by omega)).1)).mp
            hsum_zero j (Finset.mem_range.mpr (by omega))
        exact (mul_eq_zero.mp hterm0).resolve_left (by positivity)
      have hx0' : x₀ = ∑ i ∈ Finset.range (D + 1), c i * (2 : ℚ) ^ i := by
        rw [hx_split, hcD0, zero_mul, add_zero]
      have hrlt' : ∀ i ≤ D, (x₀ - (2 : ℚ) ^ i) * c i =
          ∑ j ∈ (Finset.range (D + 1)).erase i, (2 : ℚ) ^ j * y i j := by
        intro i hi
        have hri := hrlt i (by omega)
        rw [sum_shift_split_rlt D (fun j => (2 : ℚ) ^ j * y i j) i hi] at hri
        have hyiD : y i (D + 1) = 0 := by
          rw [hsym i (by omega) (D + 1) le_rfl (by omega)]
          exact hy_zero i hi
        rw [hyiD, mul_zero, add_zero] at hri
        exact hri
      obtain ⟨ih_bin, n, hn_lt, hn_eq⟩ := ih c y x₀
        (fun i hi => hc i (by omega))
        (fun i hi j hj hij => hsym i (by omega) j (by omega) hij)
        (fun i hi j hj hij => hmc i (by omega) j (by omega) hij)
        hx0' hrlt'
      refine ⟨fun i hi => ?_, n, lt_of_lt_of_le hn_lt (Nat.pow_le_pow_right (by decide) (by omega)), hn_eq⟩
      by_cases hiD : i = D + 1
      · subst hiD; exact Or.inl hcD0
      · exact ih_bin i (by omega)
    · have hcD_le1 : c (D + 1) ≤ 1 := (hc (D + 1) le_rfl).2
      have hgeom : ∑ j ∈ Finset.range (D + 1), (2 : ℚ) ^ j = (2 : ℚ) ^ (D + 1) - 1 := by
        clear * -
        induction D with
        | zero => norm_num
        | succ d ihd =>
          rw [Finset.sum_range_succ, ihd, pow_succ']
          ring
      have hmc_lb :
          ∑ j ∈ Finset.range (D + 1), (2 : ℚ) ^ j * (c (D + 1) + c j - 1) ≤
            ∑ j ∈ Finset.range (D + 1), (2 : ℚ) ^ j * y (D + 1) j := by
        refine Finset.sum_le_sum ?_
        intro j hj
        have hj_le : j ≤ D := by have := Finset.mem_range.mp hj; omega
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (hmc (D + 1) le_rfl j (by omega) (by omega)).2.2.2
      have hmc_eval :
          ∑ j ∈ Finset.range (D + 1), (2 : ℚ) ^ j * (c (D + 1) + c j - 1) =
            ((2 : ℚ) ^ (D + 1) - 1) * (c (D + 1) - 1) +
              (x₀ - c (D + 1) * (2 : ℚ) ^ (D + 1)) := by
        have hsum_split :
            ∑ j ∈ Finset.range (D + 1), (2 : ℚ) ^ j * (c (D + 1) + c j - 1) =
              (∑ j ∈ Finset.range (D + 1), (2 : ℚ) ^ j) * (c (D + 1) - 1) +
                ∑ j ∈ Finset.range (D + 1), c j * (2 : ℚ) ^ j := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro j _
          ring
        rw [hsum_split, hgeom]
        linarith [hx_split]
      have hineq : (x₀ - (2 : ℚ) ^ (D + 1) + 1) * (1 - c (D + 1)) ≤ 0 := by
        linarith [hrD, hmc_lb, hmc_eval]
      have hpos_coef : 0 < x₀ - (2 : ℚ) ^ (D + 1) + 1 := by linarith
      have h1mc : 1 - c (D + 1) ≤ 0 := by nlinarith
      have hcD1 : c (D + 1) = 1 := by linarith
      have hy_eq_c : ∀ j ≤ D, y (D + 1) j = c j := by
        intro j hj
        have hmcj := hmc (D + 1) le_rfl j (by omega) (by omega)
        have hlo : c j ≤ y (D + 1) j := by linarith [hmcj.2.2.2, hcD1]
        have hhi : y (D + 1) j ≤ c j := hmcj.2.2.1
        linarith
      let x₀' : ℚ := x₀ - (2 : ℚ) ^ (D + 1)
      have hx0' : x₀' = ∑ i ∈ Finset.range (D + 1), c i * (2 : ℚ) ^ i := by
        dsimp [x₀']
        rw [hx_split, hcD1, one_mul]
        ring
      have hrlt' : ∀ i ≤ D, (x₀' - (2 : ℚ) ^ i) * c i =
          ∑ j ∈ (Finset.range (D + 1)).erase i, (2 : ℚ) ^ j * y i j := by
        intro i hi
        have hri := hrlt i (by omega)
        rw [sum_shift_split_rlt D (fun j => (2 : ℚ) ^ j * y i j) i hi] at hri
        have hyiD : y i (D + 1) = c i := by
          rw [hsym i (by omega) (D + 1) le_rfl (by omega)]
          exact hy_eq_c i hi
        rw [hyiD] at hri
        dsimp [x₀']
        linarith
      obtain ⟨ih_bin, n, hn_lt, hn_eq⟩ := ih c y x₀'
        (fun i hi => hc i (by omega))
        (fun i hi j hj hij => hsym i (by omega) j (by omega) hij)
        (fun i hi j hj hij => hmc i (by omega) j (by omega) hij)
        hx0' hrlt'
      refine ⟨fun i hi => ?_, n + 2 ^ (D + 1), ?_, ?_⟩
      · by_cases hiD : i = D + 1
        · subst hiD; exact Or.inr hcD1
        · exact ih_bin i (by omega)
      · rw [pow_succ']
        omega
      · dsimp [x₀'] at hn_eq
        push_cast
        linarith

private lemma odd_of_rlt_c0_one (D : ℕ) (c : ℕ → ℚ) (n : ℕ)
    (hbin : ∀ i ≤ D, c i = 0 ∨ c i = 1) (hc0 : c 0 = 1)
    (heq : (n : ℚ) = ∑ i ∈ Finset.range (D + 1), c i * (2 : ℚ) ^ i) :
    n % 2 = 1 := by
  let b : ℕ → ℕ := fun i => if c i = 1 then 1 else 0
  have hb : ∀ i ≤ D, c i = (b i : ℚ) := by
    intro i hi
    rcases hbin i hi with h0 | h1
    · simp [b, h0]
    · simp [b, h1]
  have heq_nat : n = ∑ i ∈ Finset.range (D + 1), b i * 2 ^ i := by
    have hq : (n : ℚ) = ((∑ i ∈ Finset.range (D + 1), b i * 2 ^ i : ℕ) : ℚ) := by
      rw [heq]
      push_cast
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hi_le : i ≤ D := by have := Finset.mem_range.mp hi; omega
      rw [hb i hi_le]
    exact_mod_cast hq
  rw [heq_nat, Finset.sum_range_succ']
  simp only [pow_zero, mul_one]
  have hb0 : b 0 = 1 := by simp [b, hc0]
  have h2dvd : 2 ∣ ∑ i ∈ Finset.range D, b (i + 1) * 2 ^ (i + 1) := by
    refine Finset.dvd_sum ?_
    intro i _
    refine dvd_mul_of_dvd_right ?_ _
    rw [pow_succ]
    exact dvd_mul_left 2 _
  rcases h2dvd with ⟨q, hq⟩
  rw [hq, hb0]
  omega

/-- **Declaration 2 (`z6_noninteger_phantom_lacks_finite_biradix_polynomial`):**
Side B completeness separation proving:
1. No non-integer rational `C / (2^S - 3^m) ∈ ℤ_(6) \ ℤ` (`1 ≤ m`, `3^m < 2^S`, `¬ (2^S - 3^m) ∣ C`)
   admits any finite-degree integer polynomial `f : Polynomial ℤ` with `((f.eval 2 : ℤ) : ℚ) = C / (2^S - 3^m)`
   or solving the cycle carry identity `((X+1)^m - X^S) * f + B₂ = (2 - X) * Q₂` with `B₂(2) = C`,
   nor any finite base-2 or base-3 expansion.
2. Explicit `wEvader65` (`S = 65, m = 41`) instantiation for both `C₆₅ = 3^41 - 2^41` and the
   `41`-step word `wEvader65Word`.
3. Universal `∀ D : ℕ` Sherali-Adams Level-1 RLT integrality soundness: the RLT equations
   `(x₀ - 2^i) c_i = ∑_{j ≠ i} 2^j y_{i,j}` paired with McCormick bounds on `y_{i,j}` and
   `0 ≤ c_i ≤ 1` (`c_0 = 1`) force every `c_i ∈ {0, 1}` and `x₀ ∈ ℕ` odd, blocking all
   `ℤ_(6) \ ℤ` phantoms at every finite degree `D`. -/
theorem z6_noninteger_phantom_lacks_finite_biradix_polynomial :
    (∀ (S m C : ℕ), 1 ≤ m → 3 ^ m < 2 ^ S → ¬ ((2 ^ S - 3 ^ m) ∣ C) →
      let D := 2 ^ S - 3 ^ m
      1 < D ∧ Nat.Coprime D 6 ∧
      (¬ ∃ z : ℤ, (z : ℚ) = (C : ℚ) / D) ∧
      (∀ f : Polynomial ℤ, ((f.eval 2 : ℤ) : ℚ) ≠ (C : ℚ) / D) ∧
      (∀ (f B₂ Q₂ : Polynomial ℤ), B₂.eval 2 = (C : ℤ) →
        ((Polynomial.X + 1) ^ m - Polynomial.X ^ S) * f + B₂ ≠ (2 - Polynomial.X) * Q₂) ∧
      (∀ (K : ℕ) (b : ℕ → ℕ), (∑ i ∈ Finset.range K, (b i : ℚ) * 2 ^ i) ≠ (C : ℚ) / D) ∧
      (∀ (K : ℕ) (b : ℕ → ℕ), (∑ i ∈ Finset.range K, (b i : ℚ) * 3 ^ i) ≠ (C : ℚ) / D)) ∧
    (let D₆₅ := 2 ^ 65 - 3 ^ 41
     let C₆₅ := C_short (List.replicate 41 true ++ List.replicate 24 false)
     let P₆₅ := fun t => ∑ j ∈ Finset.range t, (wEvader65Word.getD j 0)
     let B₆₅ : ℕ := ∑ t ∈ Finset.range 41, 3 ^ (40 - t) * 2 ^ (P₆₅ t)
     1 < D₆₅ ∧ Nat.Coprime D₆₅ 6 ∧ ¬ (D₆₅ ∣ C₆₅) ∧ ¬ (D₆₅ ∣ B₆₅) ∧
     (∀ f : Polynomial ℤ, ((f.eval 2 : ℤ) : ℚ) ≠ (C₆₅ : ℚ) / D₆₅) ∧
     (∀ f : Polynomial ℤ, ((f.eval 2 : ℤ) : ℚ) ≠ (B₆₅ : ℚ) / D₆₅)) ∧
    (∀ (D : ℕ) (c : ℕ → ℚ) (y : ℕ → ℕ → ℚ) (x₀ : ℚ),
      (∀ i ≤ D, 0 ≤ c i ∧ c i ≤ 1) →
      c 0 = 1 →
      (∀ i ≤ D, ∀ j ≤ D, i ≠ j → y i j = y j i) →
      (∀ i ≤ D, ∀ j ≤ D, i ≠ j →
        0 ≤ y i j ∧ y i j ≤ c i ∧ y i j ≤ c j ∧ c i + c j - 1 ≤ y i j) →
      x₀ = ∑ i ∈ Finset.range (D + 1), c i * (2 : ℚ) ^ i →
      (∀ i ≤ D, (x₀ - (2 : ℚ) ^ i) * c i =
        ∑ j ∈ (Finset.range (D + 1)).erase i, (2 : ℚ) ^ j * y i j) →
      (∀ i ≤ D, c i = 0 ∨ c i = 1) ∧
      (∃ n : ℕ, n < 2 ^ (D + 1) ∧ n % 2 = 1 ∧ x₀ = (n : ℚ)) ∧
      (∀ (S m C : ℕ), 3 ^ m < 2 ^ S → ¬ ((2 ^ S - 3 ^ m) ∣ C) →
        x₀ ≠ (C : ℚ) / ((2 ^ S - 3 ^ m : ℕ) : ℚ))) := by
  have hgen :
      ∀ (S m C : ℕ), 1 ≤ m → 3 ^ m < 2 ^ S → ¬ ((2 ^ S - 3 ^ m) ∣ C) →
        let D := 2 ^ S - 3 ^ m
        1 < D ∧ Nat.Coprime D 6 ∧
        (¬ ∃ z : ℤ, (z : ℚ) = (C : ℚ) / D) ∧
        (∀ f : Polynomial ℤ, ((f.eval 2 : ℤ) : ℚ) ≠ (C : ℚ) / D) ∧
        (∀ (f B₂ Q₂ : Polynomial ℤ), B₂.eval 2 = (C : ℤ) →
          ((Polynomial.X + 1) ^ m - Polynomial.X ^ S) * f + B₂ ≠ (2 - Polynomial.X) * Q₂) ∧
        (∀ (K : ℕ) (b : ℕ → ℕ), (∑ i ∈ Finset.range K, (b i : ℚ) * 2 ^ i) ≠ (C : ℚ) / D) ∧
        (∀ (K : ℕ) (b : ℕ → ℕ), (∑ i ∈ Finset.range K, (b i : ℚ) * 3 ^ i) ≠ (C : ℚ) / D) := by
    intro S m C hm hlt hndvd D
    have hD_def : D = 2 ^ S - 3 ^ m := rfl
    have hD_ne1 : D ≠ 1 := by
      intro h1
      apply hndvd
      rw [← hD_def, h1]
      exact one_dvd C
    have hD_gt1 : 1 < D := by dsimp [D]; omega
    have hS_pos : 1 ≤ S := by
      by_contra h0
      have hS0 : S = 0 := by omega
      rw [hS0, pow_zero] at hlt
      have h3m : 3 ≤ 3 ^ m := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hm)
      omega
    have hcop2 : Nat.Coprime D 2 := by
      refine (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).symm
      intro hd2
      have h2S : 2 ∣ 2 ^ S := dvd_pow_self 2 (by omega)
      have h3m_eq : 3 ^ m = 2 ^ S - D := by
        dsimp [D]
        exact (Nat.sub_sub_self hlt.le).symm
      have hd3m : 2 ∣ 3 ^ m := by
        rw [h3m_eq]
        exact Nat.dvd_sub h2S hd2
      have h23 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hd3m
      omega
    have hcop3 : Nat.Coprime D 3 := by
      refine (Nat.prime_three.coprime_iff_not_dvd.mpr ?_).symm
      intro hd3
      have h3m : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
      have h2S_eq : 2 ^ S = D + 3 ^ m := by
        dsimp [D]
        exact (Nat.sub_add_cancel hlt.le).symm
      have hd2S : 3 ∣ 2 ^ S := by
        rw [h2S_eq]
        exact dvd_add hd3 h3m
      have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd2S
      omega
    have hcop6 : Nat.Coprime D 6 := by
      rw [show (6 : ℕ) = 2 * 3 by decide]
      exact hcop2.mul_right hcop3
    obtain ⟨_, _, hnot_int, _, _, hnt2, hnt3⟩ :=
      z6_rational_cycle_nonterminating_biradix_periodicity D C hD_gt1 hcop6 hndvd
    refine ⟨hD_gt1, hcop6, hnot_int, ?_, ?_, hnt2, hnt3⟩
    · intro f hev
      exact hnot_int ⟨f.eval 2, hev⟩
    · intro f B₂ Q₂ hB2 heq
      have hev2 := congrArg (Polynomial.eval 2) heq
      simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_ofNat] at hev2
      rw [hB2] at hev2
      have hDZ : ((D : ℕ) : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ m := by
        dsimp [D]
        have hlt' : 3 ^ m ≤ 2 ^ S := hlt.le
        zify [hlt']
      apply hndvd
      refine Int.natCast_dvd_natCast.mp ⟨f.eval 2, ?_⟩
      rw [hDZ]
      norm_num at hev2
      linarith
  refine ⟨hgen, ?_, ?_⟩
  · dsimp only
    have h65 := fixed_word_chvatal_gomory_rank_one_collapse.2.1
    dsimp only at h65
    obtain ⟨hD65, hcop65, _, hndvdC, _, _⟩ := h65
    have hlt65 : 3 ^ 41 < 2 ^ 65 := by norm_num
    have hndvdB : ¬ ((2 ^ 65 - 3 ^ 41) ∣
        ∑ t ∈ Finset.range 41, 3 ^ (40 - t) * 2 ^ (∑ j ∈ Finset.range t, wEvader65Word.getD j 0)) := by
      intro hdvd
      have hval : (∑ t ∈ Finset.range 41,
          3 ^ (40 - t) * 2 ^ (∑ j ∈ Finset.range t, wEvader65Word.getD j 0)) % (2 ^ 65 - 3 ^ 41) =
          372610449038550493 := by
        norm_num [wEvader65Word, Finset.sum_range_succ]
      have hz := Nat.mod_eq_zero_of_dvd hdvd
      rw [hval] at hz
      norm_num at hz
    have hgenC := hgen 65 41 (C_short (List.replicate 41 true ++ List.replicate 24 false))
      (by decide) hlt65 hndvdC
    have hgenB := hgen 65 41
      (∑ t ∈ Finset.range 41, 3 ^ (40 - t) * 2 ^ (∑ j ∈ Finset.range t, wEvader65Word.getD j 0))
      (by decide) hlt65 hndvdB
    exact ⟨hD65, hcop65, hndvdC, hndvdB, hgenC.2.2.2.1, hgenB.2.2.2.1⟩
  · intro D c y x₀ hc hc0 hsym hmc hx0 hrlt
    obtain ⟨hbin, n, hn_lt, hn_eq⟩ := rlt_level1_binary_forcing D c y x₀ hc hsym hmc hx0 hrlt
    have hn_odd := odd_of_rlt_c0_one D c n hbin hc0 (hx0 ▸ hn_eq).symm
    refine ⟨hbin, ⟨n, hn_lt, hn_odd, hn_eq⟩, ?_⟩
    intro S m C hlt hndvd heq
    rw [hn_eq] at heq
    have hD_pos : 0 < 2 ^ S - 3 ^ m := by omega
    have hD_ne0 : ((2 ^ S - 3 ^ m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    have hq_mul : (n : ℚ) * ((2 ^ S - 3 ^ m : ℕ) : ℚ) = (C : ℚ) := by
      rw [heq, div_mul_cancel₀ _ hD_ne0]
    have hnat_mul : n * (2 ^ S - 3 ^ m) = C := by exact_mod_cast hq_mul
    exact hndvd ⟨n, by rw [← hnat_mul, mul_comm]⟩

end InvariantFilterSoundness
