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
import InvariantFilterSoundness.CuttingPlaneMahlerIntegralityGate
import InvariantFilterSoundness.BiRadixFrobeniusHankel
import InvariantFilterSoundness.PhantomGateSoundness
import InvariantFilterSoundness.MultiRootSpectralRigidity

/-!
# Campaign 5 Track 5A: Closed-Loop Multi-Root `(2, 3)`-Mahler & Non-Negative Carry Rigidity (`ClosedLoopMahlerCarryRigidity`)

Formalises the `6` principal declarations of Track 5A (`x_max ≤ S^A` closed-loop regime):
1. `closed_loop_biradix_polynomial_degree_bound`: Any positive integer `S`-cycle with `x_max ≤ S^A`
   realises exact `{0, 1}[X]` binary polynomials `f_{x_t}` of degree `≤ ⌊A log₂ S⌋` and
   `{0, 1, 2}[Y]` ternary polynomials `g_{x_t}` of degree `≤ ⌊A log₃ S⌋` solving
   `biradix_glued_cycle_characteristic_system` simultaneously with `f_{x_t}(2) = g_{x_t}(3) = x_t`.
2. `z6_noninteger_phantom_lacks_finite_biradix_polynomial`: Side B completeness separation proving
   no non-integer rational `C / (2^S - 3^m) ∈ ℤ_(6) \ ℤ` (`wEvader65` included) admits a
   finite-degree integer polynomial `f : Polynomial ℤ` with `f.eval 2 = C / (2^S - 3^m)` solving
   the cycle carry identity, paired with universal `∀ D` Sherali-Adams Level-1 RLT integrality
   soundness (`RLT_k` + McCormick `y_{i,j}` + `0 ≤ c_i ≤ 1` with `c_0 = 1` force `x_0 ∈ ℕ` odd).
3. `multi_root_characteristic_pinning_vs_low_degree_carry`: Per-step Boolean carry decomposition
   `Q_2(X) = ∑_{t<m} (X+1)^{m-1-t} X^{p_t} C_t^{(2)}(X)` with logarithmic per-step degree bound
   (`natDegree (C_t^{(2)}) ≤ D + k_t`), exact evaluation identity at every complex root `ζ` of
   `X^S - (X+1)^m = 0`, monic Euclidean quotient uniqueness recovering `-f_{x_0}(X)`, and
   multi-root vanishing uniqueness whenever `natDegree P < S`.
4. `biradix_nonneg_carry_defect_positivity_pinch`: Universal Boolean step-carry identity
   (`q_j ∈ {0, 1}` on positive integer Syracuse transitions), unconditional `2`-adic parity-locking
   theorem proving every positive integer solution `x₀ * (2^S - 3^m) = C_short w` automatically
   matches `w` bit-by-bit (`G3-a = ∅`), and non-negative glued Base-2/Base-3 carry defect
   separating rational phantoms (`G2`).
5. `polynomial_height_cycle_three_adic_box_embedding`: For `x_max ≤ S^A` and `S^A < 3^N`, injective
   embedding of every cycle state into `[1, 3^N)` (zero modular wrap-around), plus general
   non-monotone zig-zag distinct-state segment product-spread lifting into the strict `3`-adic
   Cantor box without assuming step-by-step `y_r < y_{r+1}` monotonicity.
6. `track5a_closed_loop_mahler_gate_synthesis`: Packages Declarations `1`–`5` into
   `Tier3NinetyPercentGateSpec` and `tier3_three_gate_sniper_soundness_and_campaign4_synthesis`.
-/

namespace InvariantFilterSoundness

open scoped BigOperators
open Polynomial

/-! ## Helper Lemmas: Degrees, Polynomial Bounds, and `collatzShortStep` / `syracuseOdd` -/

private lemma eval_finset_sum' {ι : Type*} [DecidableEq ι] {R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (z : R) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private lemma padicValNat_three_mul_add_one_pos' {n : ℕ} (hodd : n % 2 = 1) :
    1 ≤ padicValNat 2 (3 * n + 1) := by
  have hdvd : 2 ^ 1 ∣ 3 * n + 1 := by omega
  rw [Nat.padicValNat_def]
  exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp hdvd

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

private lemma binPoly_natDegree_le_of_lt {n L : ℕ} (hL : 1 ≤ L) (hn : n < 2 ^ L) :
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

private lemma rippleCarryBits_le_add' (a b : ℕ) (c : Bool) : rippleCarryBits a b c ≤ a + b := by
  induction ha_ind : a + b using Nat.strongRecOn generalizing a b c with
  | ind N ih =>
    subst ha_ind
    by_cases h0 : a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · have hsum_lt : a / 2 + b / 2 < a + b := by
        have : 0 < a ∨ 0 < b := by omega
        rcases this with ha | hb <;> omega
      let cin : ℕ := if c then 1 else 0
      let c' : Bool := decide (2 ≤ a % 2 + b % 2 + cin)
      have ih_sub := ih (a / 2 + b / 2) hsum_lt (a / 2) (b / 2) c' rfl
      have hst : rippleCarryBits a b c =
          (if c' then 1 else 0) + 2 * rippleCarryBits (a / 2) (b / 2) c' := by
        conv_lhs => rw [rippleCarryBits]
        simp [h0, c', cin]
      rw [hst]
      by_cases hc' : c' = true
      · have hmod_ge : 1 ≤ a % 2 + b % 2 := by
          dsimp [c', cin] at hc'
          rcases c <;> simp at hc' <;> omega
        rw [hc'] at ih_sub ⊢
        simp only [↓reduceIte]
        omega
      · have hc'f : c' = false := Bool.eq_false_iff.mpr hc'
        rw [hc'f] at ih_sub ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        omega

private lemma syracuseCarryInt_lt_three_mul_add_one (n : ℕ) :
    syracuseCarryInt n < 3 * n + 1 := by
  unfold syracuseCarryInt
  have hle := rippleCarryBits_le_add' (2 * n) n true
  omega

private lemma syracuseOdd_pos' {n : ℕ} (hn : 1 ≤ n) : 1 ≤ syracuseOdd n := by
  unfold syracuseOdd
  have hdvd : 2 ^ padicValNat 2 (3 * n + 1) ∣ 3 * n + 1 := by
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr le_rfl
  have hmul := Nat.mul_div_cancel' hdvd
  rcases Nat.eq_zero_or_pos ((3 * n + 1) / 2 ^ padicValNat 2 (3 * n + 1)) with hz | hp
  · rw [hz, mul_zero] at hmul
    omega
  · exact hp

private lemma syracuseOdd_odd' {n : ℕ} (hn : 1 ≤ n) : syracuseOdd n % 2 = 1 := by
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

private lemma two_pow_padicVal_mul_syracuseOdd {n : ℕ} (hn : 1 ≤ n) :
    2 ^ padicValNat 2 (3 * n + 1) * syracuseOdd n = 3 * n + 1 := by
  unfold syracuseOdd
  refine Nat.mul_div_cancel' ?_
  rw [Nat.padicValNat_def]
  exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr le_rfl

private lemma syracuse_step_iter_collatzShortStep {n : ℕ} (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    collatzShortStep^[padicValNat 2 (3 * n + 1)] n = syracuseOdd n ∧
    (∀ j < padicValNat 2 (3 * n + 1),
      decide (collatzShortStep^[j] n % 2 = 1) = if j = 0 then true else false) := by
  let k := padicValNat 2 (3 * n + 1)
  have hk_pos : 1 ≤ k := padicValNat_three_mul_add_one_pos' hodd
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

private lemma syracuse_cycle_S_pos_and_gt {m : ℕ} (hm : 1 ≤ m) (x : ℕ → ℕ)
    (hodd : ∀ t, 1 ≤ x t ∧ x t % 2 = 1)
    (hstep : ∀ t, x (t + 1) = syracuseOdd (x t)) (hper : x m = x 0) :
    let S := ∑ j ∈ Finset.range m, padicValNat 2 (3 * x j + 1)
    1 ≤ S ∧ 3 ^ m < 2 ^ S ∧ m < S := by
  intro S
  have hS_pos : 1 ≤ S := by
    have hk0 : 1 ≤ padicValNat 2 (3 * x 0 + 1) :=
      padicValNat_three_mul_add_one_pos' (hodd 0).2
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
    rw [eval_finset_sum']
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

/-! ## Declaration 3: Multi-Root Characteristic Pinning vs Low-Degree Per-Step Carry -/

private lemma charPoly_natDegree_and_monic {S m : ℕ} (hmS : m < S) :
    (Polynomial.X ^ S - (Polynomial.X + 1 : Polynomial ℤ) ^ m).Monic ∧
    (Polynomial.X ^ S - (Polynomial.X + 1 : Polynomial ℤ) ^ m).natDegree = S := by
  have hxp_deg : ((Polynomial.X + 1 : Polynomial ℤ) ^ m).natDegree = m := by
    rw [Polynomial.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_add_C, mul_one]
  have hxs_deg : (Polynomial.X ^ S : Polynomial ℤ).natDegree = S := Polynomial.natDegree_X_pow S
  have hnat_lt : ((Polynomial.X + 1 : Polynomial ℤ) ^ m).natDegree < (Polynomial.X ^ S : Polynomial ℤ).natDegree := by
    rw [hxp_deg, hxs_deg]; exact hmS
  have hdeg_lt : ((Polynomial.X + 1 : Polynomial ℤ) ^ m).degree < (Polynomial.X ^ S : Polynomial ℤ).degree := by
    have hxp_ne : ((Polynomial.X + 1 : Polynomial ℤ) ^ m) ≠ 0 :=
      pow_ne_zero m (by rw [← Polynomial.C_1]; exact Polynomial.X_add_C_ne_zero 1)
    have hxs_ne : (Polynomial.X ^ S : Polynomial ℤ) ≠ 0 := pow_ne_zero S Polynomial.X_ne_zero
    rw [Polynomial.degree_eq_natDegree hxp_ne, Polynomial.degree_eq_natDegree hxs_ne]
    exact WithBot.coe_lt_coe.mpr hnat_lt
  exact ⟨(Polynomial.monic_X_pow S).sub_of_left hdeg_lt,
    (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hnat_lt).trans hxs_deg⟩

private lemma cycleBohmPoly_degree_lt_S (m : ℕ) (hm : 1 ≤ m) (k : ℕ → ℕ)
    (hk : ∀ t < m, 1 ≤ k t) (hmS : m < ∑ j ∈ Finset.range m, k j) :
    let P := fun t => ∑ j ∈ Finset.range t, k j
    let S := P m
    let B2 : Polynomial ℤ :=
      ∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t
    B2.natDegree < S ∧ B2 ≠ 0 ∧
      B2.degree < (Polynomial.X ^ S - (Polynomial.X + 1 : Polynomial ℤ) ^ m).degree := by
  intro P S B2
  have hS_pos : 1 ≤ S := by dsimp [S, P]; omega
  have hterm_deg : ∀ t ∈ Finset.range m,
      ((Polynomial.X + 1 : Polynomial ℤ) ^ (m - 1 - t) * Polynomial.X ^ P t).natDegree ≤ S - 1 := by
    intro t ht
    have htm : t < m := Finset.mem_range.mp ht
    have h1 : ((Polynomial.X + 1 : Polynomial ℤ) ^ (m - 1 - t)).natDegree = m - 1 - t := by
      rw [Polynomial.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_add_C, mul_one]
    have h2 : (Polynomial.X ^ P t : Polynomial ℤ).natDegree = P t := Polynomial.natDegree_X_pow (P t)
    have hle : ((Polynomial.X + 1 : Polynomial ℤ) ^ (m - 1 - t) * Polynomial.X ^ P t).natDegree ≤
        (m - 1 - t) + P t := by
      exact (Polynomial.natDegree_mul_le).trans (by rw [h1, h2])
    have hrem_ge : m - t ≤ S - P t := by
      have hsplit : S = P t + ∑ j ∈ Finset.Ico t m, k j := by
        dsimp [S, P]
        rw [← Finset.sum_range_add_sum_Ico _ htm.le]
      have hsum_ico : m - t ≤ ∑ j ∈ Finset.Ico t m, k j := by
        have h1s : ∑ _j ∈ Finset.Ico t m, 1 ≤ ∑ j ∈ Finset.Ico t m, k j :=
          Finset.sum_le_sum (fun j hj => hk j (Finset.mem_Ico.mp hj).2)
        simpa [Nat.card_Ico] using h1s
      omega
    have hPt_le : P t ≤ S := by
      dsimp [S, P]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono htm.le)
    omega
  have hB2_le : B2.natDegree ≤ S - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ hterm_deg
  have hB2_lt_S : B2.natDegree < S := by omega
  have hB2_ne0 : B2 ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 2) h0
    rw [Polynomial.eval_zero] at hev
    have hsum_pos : 0 < B2.eval 2 := by
      dsimp [B2]
      rw [eval_finset_sum']
      apply Finset.sum_pos
      · intro t _
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_one]
        positivity
      · exact Finset.nonempty_range_iff.mpr (by omega)
    omega
  have hdm := (charPoly_natDegree_and_monic hmS).2
  have hmon := (charPoly_natDegree_and_monic hmS).1
  have hne : (Polynomial.X ^ S - (Polynomial.X + 1 : Polynomial ℤ) ^ m) ≠ 0 := hmon.ne_zero
  have hdeg_lt : B2.degree < (Polynomial.X ^ S - (Polynomial.X + 1 : Polynomial ℤ) ^ m).degree := by
    rw [Polynomial.degree_eq_natDegree hB2_ne0, Polynomial.degree_eq_natDegree hne, hdm]
    exact WithBot.coe_lt_coe.mpr hB2_lt_S
  exact ⟨hB2_lt_S, hB2_ne0, hdeg_lt⟩

private lemma monic_div_mod_unique {p q F R : Polynomial ℤ} (hq : q.Monic)
    (heq : p = q * F + R) (hR : R.degree < q.degree) :
    F = p /ₘ q ∧ R = p %ₘ q := by
  have hdm : q * (p /ₘ q) + p %ₘ q = p := by
    rw [add_comm]
    exact Polynomial.modByMonic_add_div p q
  have hrem_lt : (p %ₘ q).degree < q.degree := Polynomial.degree_modByMonic_lt p hq
  have hdiff : q * (F - p /ₘ q) = p %ₘ q - R := by
    linear_combination heq.symm.trans hdm.symm
  have hF_eq : F = p /ₘ q := by
    by_contra hne
    have hne0 : F - p /ₘ q ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_l : q.degree ≤ (q * (F - p /ₘ q)).degree := by
      rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hq.ne_zero,
        Polynomial.degree_eq_natDegree hne0]
      norm_cast
      exact Nat.le_add_right _ _
    have hdeg_r : (p %ₘ q - R).degree < q.degree := by
      exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hrem_lt hR)
    rw [hdiff] at hdeg_l
    exact absurd (lt_of_le_of_lt hdeg_l hdeg_r) (lt_irrefl _)
  have hR_eq : R = p %ₘ q := by
    rw [hF_eq] at heq
    linear_combination heq.symm.trans hdm.symm
  exact ⟨hF_eq, hR_eq⟩

/-- **Declaration 3 (`multi_root_characteristic_pinning_vs_low_degree_carry`):**
Per-step Boolean carry decomposition, multi-root characteristic pinning, and Euclidean quotient
uniqueness:
1. Along any `m`-step odd Syracuse cycle (`x m = x 0`, `∀ t, x t < 2^(D + 1)`), each per-step
   Boolean carry polynomial `C_t^{(2)}(X) = syracuseCarryPoly (x t)` satisfies `isNewmanPoly` and
   logarithmic degree bound `natDegree ≤ D + v₂(3 x_t + 1)`, while `Q_2(X)` decomposes cleanly
   as `∑_{t<m} (X+1)^{m-1-t} X^{p_t} C_t^{(2)}(X)`.
2. At every complex root `ζ : ℂ` of `ζ^S - (ζ+1)^m = 0`, `2 - ζ ≠ 0` and
   `(2 - ζ) * ∑_{t<m} (ζ+1)^{m-1-t} ζ^{p_t} C_t^{(2)}(ζ) = B_2(ζ)`.
3. Exact monic Euclidean division by `P_{S,m}(X) = X^S - (X+1)^m` over `ℤ[X]` uniquely recovers
   `((2 - X) * Q_2) /ₘ P_{S,m} = -f_{x_0}` and `((2 - X) * Q_2) %ₘ P_{S,m} = B_2`.
4. Whenever `1 ≤ m < S`, `X^S - (X+1)^m` has `S` distinct complex roots, so any `P : Polynomial ℂ`
   with `P.natDegree < S` vanishing at all roots of `X^S - (X+1)^m = 0` is identically `0`. -/
theorem multi_root_characteristic_pinning_vs_low_degree_carry :
    (∀ (m D : ℕ), 1 ≤ m → ∀ (x : ℕ → ℕ),
      (∀ t, 1 ≤ x t ∧ x t % 2 = 1) →
      (∀ t, x (t + 1) = syracuseOdd (x t)) →
      x m = x 0 →
      (∀ t, x t < 2 ^ (D + 1)) →
      let P := fun t => ∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)
      let S := P m
      let B2 : Polynomial ℤ :=
        ∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t
      let Q2 : Polynomial ℤ :=
        ∑ t ∈ Finset.range m,
          (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t * syracuseCarryPoly (x t)
      let Pchar : Polynomial ℤ := Polynomial.X ^ S - (Polynomial.X + 1) ^ m
      (∀ t : ℕ, isNewmanPoly (syracuseCarryPoly (x t)) ∧
        (syracuseCarryPoly (x t)).natDegree ≤ D + padicValNat 2 (3 * x t + 1)) ∧
      (∀ ζ : ℂ, ζ ^ S = (ζ + 1) ^ m →
        (2 - ζ ≠ 0) ∧
        (2 - ζ) * (∑ t ∈ Finset.range m,
          (ζ + 1) ^ (m - 1 - t) * ζ ^ P t * Polynomial.aeval ζ (syracuseCarryPoly (x t))) =
            Polynomial.aeval ζ B2) ∧
      (Pchar.Monic ∧ Pchar.natDegree = S ∧ B2.degree < Pchar.degree ∧
        ((2 - Polynomial.X) * Q2) /ₘ Pchar = -binPoly (x 0) ∧
        ((2 - Polynomial.X) * Q2) %ₘ Pchar = B2 ∧
        (∀ F R : Polynomial ℤ, (2 - Polynomial.X) * Q2 = Pchar * F + R →
          R.degree < Pchar.degree → F = -binPoly (x 0) ∧ R = B2))) ∧
    (∀ (S m : ℕ), 1 ≤ m → m < S →
      ∀ P : Polynomial ℂ, P.natDegree < S →
        (∀ ζ : ℂ, ζ ^ S = (ζ + 1) ^ m → P.eval ζ = 0) →
        P = 0) := by
  constructor
  · intro m D hm x hodd hstep hper hbound P S B2 Q2 Pchar
    have hgt := syracuse_cycle_S_pos_and_gt hm x hodd hstep hper
    have hS_pos : 1 ≤ S := hgt.1
    have hmS : m < S := hgt.2.2
    have hk_pos : ∀ t < m, 1 ≤ padicValNat 2 (3 * x t + 1) :=
      fun t _ => padicValNat_three_mul_add_one_pos' (hodd t).2
    have hdeg_carry : ∀ t : ℕ, isNewmanPoly (syracuseCarryPoly (x t)) ∧
        (syracuseCarryPoly (x t)).natDegree ≤ D + padicValNat 2 (3 * x t + 1) := by
      intro t
      refine ⟨(binPoly_coeff_zero_or_one_and_evals (syracuseCarryInt (x t))).1, ?_⟩
      let kt := padicValNat 2 (3 * x t + 1)
      have h3x_eq : 3 * x t + 1 = 2 ^ kt * x (t + 1) := by
        rw [hstep t]
        exact (two_pow_padicVal_mul_syracuseOdd (hodd t).1).symm
      have hxt1 : x (t + 1) < 2 ^ (D + 1) := hbound (t + 1)
      have hcarry_lt : syracuseCarryInt (x t) < 2 ^ (D + 1 + kt) := by
        have h1 := syracuseCarryInt_lt_three_mul_add_one (x t)
        have h2 : 2 ^ kt * x (t + 1) < 2 ^ kt * 2 ^ (D + 1) :=
          Nat.mul_lt_mul_of_pos_left hxt1 (pow_pos (by decide) kt)
        rw [← pow_add, add_comm kt (D + 1)] at h2
        omega
      have hle := binPoly_natDegree_le_of_lt (by omega : 1 ≤ D + 1 + kt) hcarry_lt
      unfold syracuseCarryPoly
      omega
    have hcyc := (syracuse_cycle_curve_and_zariski_jet_divisibility m hm x
      (fun t => (hodd t).2) hstep hper).1
    have hroots : ∀ ζ : ℂ, ζ ^ S = (ζ + 1) ^ m →
        (2 - ζ ≠ 0) ∧
        (2 - ζ) * (∑ t ∈ Finset.range m,
          (ζ + 1) ^ (m - 1 - t) * ζ ^ P t * Polynomial.aeval ζ (syracuseCarryPoly (x t))) =
            Polynomial.aeval ζ B2 := by
      intro ζ hζ
      have hne2 : 2 - ζ ≠ 0 := by
        intro h20
        have hζ2 : ζ = 2 := by linear_combination -h20
        rw [hζ2] at hζ
        have hnat : ((2 ^ S : ℕ) : ℂ) = ((3 ^ m : ℕ) : ℂ) := by
          push_cast; simpa [show (2 : ℂ) + 1 = 3 by norm_num] using hζ
        have heq_nat : 2 ^ S = 3 ^ m := by exact_mod_cast hnat
        have h3_dvd : 3 ∣ 2 ^ S := by rw [heq_nat]; exact dvd_pow_self 3 (by omega)
        have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3_dvd
        omega
      refine ⟨hne2, ?_⟩
      have hev := congrArg (Polynomial.aeval ζ) hcyc
      simp only [map_add, map_sub, map_mul, map_pow, map_sum, Polynomial.aeval_X, map_one,
        map_ofNat] at hev
      have hchar0 : (ζ + 1) ^ m - ζ ^ S = 0 := by rw [hζ, sub_self]
      dsimp [S, P] at hchar0
      rw [hchar0, zero_mul, zero_add] at hev
      simpa [B2, P] using hev.symm
    have ⟨hmon, hdegS⟩ := charPoly_natDegree_and_monic hmS
    have ⟨_, _, hB2_deg⟩ := cycleBohmPoly_degree_lt_S m hm
      (fun j => padicValNat 2 (3 * x j + 1)) hk_pos hmS
    have hdiv_eq : (2 - Polynomial.X) * Q2 = Pchar * (-binPoly (x 0)) + B2 := by
      dsimp [Pchar, Q2, B2, S, P]
      linear_combination -hcyc
    have ⟨hq0, hr0⟩ := monic_div_mod_unique hmon hdiv_eq hB2_deg
    have huniq : ∀ F R : Polynomial ℤ, (2 - Polynomial.X) * Q2 = Pchar * F + R →
        R.degree < Pchar.degree → F = -binPoly (x 0) ∧ R = B2 := by
      intro F R hFR hRdeg
      have ⟨hF, hR⟩ := monic_div_mod_unique hmon hFR hRdeg
      exact ⟨hF.trans hq0.symm, hR.trans hr0.symm⟩
    exact ⟨hdeg_carry, hroots, hmon, hdegS, hB2_deg, hq0.symm, hr0.symm, huniq⟩
  · intro S m hm hmS P hPdeg hroots
    let PcharC : Polynomial ℂ := Polynomial.X ^ S - (Polynomial.X + 1 : Polynomial ℂ) ^ m
    have hxp_deg : ((Polynomial.X + 1 : Polynomial ℂ) ^ m).natDegree = m := by
      rw [Polynomial.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_add_C, mul_one]
    have hxs_deg : (Polynomial.X ^ S : Polynomial ℂ).natDegree = S := Polynomial.natDegree_X_pow S
    have hnat_lt : ((Polynomial.X + 1 : Polynomial ℂ) ^ m).natDegree < (Polynomial.X ^ S : Polynomial ℂ).natDegree := by
      rw [hxp_deg, hxs_deg]; exact hmS
    have hdeg_lt : ((Polynomial.X + 1 : Polynomial ℂ) ^ m).degree < (Polynomial.X ^ S : Polynomial ℂ).degree := by
      have hxp_ne : ((Polynomial.X + 1 : Polynomial ℂ) ^ m) ≠ 0 :=
        pow_ne_zero m (by rw [← Polynomial.C_1]; exact Polynomial.X_add_C_ne_zero 1)
      have hxs_ne : (Polynomial.X ^ S : Polynomial ℂ) ≠ 0 := pow_ne_zero S Polynomial.X_ne_zero
      rw [Polynomial.degree_eq_natDegree hxp_ne, Polynomial.degree_eq_natDegree hxs_ne]
      exact WithBot.coe_lt_coe.mpr hnat_lt
    have hmonC : PcharC.Monic := (Polynomial.monic_X_pow S).sub_of_left hdeg_lt
    have hnatC : PcharC.natDegree = S :=
      (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hnat_lt).trans hxs_deg
    have hsep : PcharC.Separable := by
      rw [Polynomial.separable_def]
      let g := EuclideanDomain.gcd PcharC (Polynomial.derivative PcharC)
      have hg_unit : IsUnit g := by
        by_contra hnu
        have hg_ne0 : g ≠ 0 := by
          intro h0
          have hdvd : (0 : Polynomial ℂ) ∣ PcharC := h0 ▸ EuclideanDomain.gcd_dvd_left _ _
          exact hmonC.ne_zero (zero_dvd_iff.mp hdvd)
        have hg_deg0 : g.degree ≠ 0 := by
          intro hd0
          exact hnu (Polynomial.isUnit_iff_degree_eq_zero.mpr hd0)
        obtain ⟨z, hz_root⟩ := IsAlgClosed.exists_root g hg_deg0
        have hz_P : PcharC.IsRoot z := by
          rcases EuclideanDomain.gcd_dvd_left PcharC (Polynomial.derivative PcharC) with ⟨q1, hq1⟩
          rw [Polynomial.IsRoot, hq1, Polynomial.eval_mul, hz_root, zero_mul]
        have hz_dP : (Polynomial.derivative PcharC).IsRoot z := by
          rcases EuclideanDomain.gcd_dvd_right PcharC (Polynomial.derivative PcharC) with ⟨q2, hq2⟩
          rw [Polynomial.IsRoot, hq2, Polynomial.eval_mul, hz_root, zero_mul]
        have hz_eq : z ^ S = (z + 1) ^ m := by
          simp only [PcharC, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one] at hz_P
          exact sub_eq_zero.mp hz_P
        have hder_eq : (S : ℂ) * z ^ (S - 1) = (m : ℂ) * (z + 1) ^ (m - 1) := by
          have hS1 : Polynomial.derivative (Polynomial.X ^ S : Polynomial ℂ) =
              Polynomial.C (S : ℂ) * Polynomial.X ^ (S - 1) := by
            rw [Polynomial.derivative_X_pow, Polynomial.C_eq_natCast]
          have hm1 : Polynomial.derivative ((Polynomial.X + 1 : Polynomial ℂ) ^ m) =
              Polynomial.C (m : ℂ) * (Polynomial.X + 1) ^ (m - 1) := by
            have hm_pos : m = (m - 1) + 1 := by omega
            conv_lhs => rw [hm_pos, Polynomial.derivative_pow]
            simp only [Polynomial.derivative_add, Polynomial.derivative_X,
              Polynomial.derivative_one, add_zero, mul_one, ← hm_pos, Polynomial.C_eq_natCast]
          simp only [PcharC, Polynomial.IsRoot, map_sub, hS1, hm1, Polynomial.eval_sub,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_add, Polynomial.eval_one] at hz_dP
          exact sub_eq_zero.mp hz_dP
        exact (power_split_strict_lt_and_characteristic_poly_separable hm hmS).2 z hz_eq hder_eq
      exact EuclideanDomain.gcd_isUnit_iff.mp hg_unit
    have hsplit : PcharC.Splits := IsAlgClosed.splits PcharC
    have hcard_roots : PcharC.roots.card = S := by
      rw [hsplit.natDegree_eq_card_roots.symm, hnatC]
    have hnodup : PcharC.roots.Nodup := Polynomial.nodup_roots hsep
    have hcard_fin : PcharC.roots.toFinset.card = S := by
      rw [Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
    by_contra hPne
    have hsub_roots : PcharC.roots.toFinset ⊆ P.roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hmonC.ne_zero] at hz
      have hz_eq : z ^ S = (z + 1) ^ m := by
        simp only [PcharC, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one] at hz
        exact sub_eq_zero.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
      exact hroots z hz_eq
    have hcard_le : S ≤ P.natDegree := by
      calc S = PcharC.roots.toFinset.card := hcard_fin.symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub_roots
        _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
        _ ≤ P.natDegree := Polynomial.card_roots' P
    omega

/-! ## Declaration 4: Boolean Step-Carry Identity, `G3-a = ∅` Parity-Locking & `G2` Carry Defect -/

private lemma collatz_short_word_parity_lock :
    ∀ (w : List Bool) (x₀ x_end : ℕ),
      2 ^ w.length * x_end = 3 ^ (w.count true) * x₀ + C_short w →
      (∀ t : ℕ, ∀ ht : t < w.length, decide (collatzShortStep^[t] x₀ % 2 = 1) = w[t]) ∧
      collatzShortStep^[w.length] x₀ = x_end := by
  intro w
  induction w with
  | nil =>
    intro x₀ x_end heq
    simp only [List.length_nil, pow_zero, one_mul, List.count_nil, C_short, add_zero] at heq
    refine ⟨fun t ht => by simp at ht, ?_⟩
    simp [heq]
  | cons b ws ih =>
    intro x₀ x_end heq
    cases b with
    | false =>
      have hcnt : (false :: ws).count true = ws.count true := by simp
      have hcs : C_short (false :: ws) = 2 * C_short ws := rfl
      have hlen : (false :: ws).length = ws.length + 1 := rfl
      rw [hlen, hcnt, hcs, pow_succ] at heq
      have h_mul2 : 2 * (2 ^ ws.length * x_end) = 3 ^ ws.count true * x₀ + 2 * C_short ws := by
        linarith [heq]
      have h2_dvd : 2 ∣ 3 ^ ws.count true * x₀ := by
        refine ⟨2 ^ ws.length * x_end - C_short ws, ?_⟩
        omega
      have h3odd : 3 ^ ws.count true % 2 = 1 := by
        clear * -
        induction (ws.count true) with
        | zero => simp
        | succ k ihk => rw [pow_succ']; omega
      have hmod2 : (3 ^ ws.count true * x₀) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2_dvd
      have hx0_even : x₀ % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one x₀ with h0 | h1
        · exact h0
        · rw [Nat.mul_mod, h3odd, h1] at hmod2
          omega
      have hstep0 : collatzShortStep x₀ = x₀ / 2 := by
        unfold collatzShortStep
        simp [hx0_even]
      have hx0_eq : x₀ = 2 * collatzShortStep x₀ := by omega
      have heq' : 2 ^ ws.length * x_end = 3 ^ ws.count true * collatzShortStep x₀ + C_short ws := by
        rw [hx0_eq] at h_mul2
        have hmul2 : 2 * (2 ^ ws.length * x_end) =
            2 * (3 ^ ws.count true * collatzShortStep x₀ + C_short ws) := by
          linarith [h_mul2]
        exact mul_left_cancel₀ (by decide : 2 ≠ 0) hmul2
      obtain ⟨ih_par, ih_end⟩ := ih (collatzShortStep x₀) x_end heq'
      refine ⟨?_, ?_⟩
      · intro t ht
        cases t with
        | zero => simp [hx0_even]
        | succ t =>
          rw [Function.iterate_succ_apply]
          exact ih_par t (Nat.lt_of_succ_lt_succ ht)
      · rw [hlen, Function.iterate_succ_apply]
        exact ih_end
    | true =>
      have hcnt : (true :: ws).count true = ws.count true + 1 := by simp
      have hcs : C_short (true :: ws) = 3 ^ ws.count true + 2 * C_short ws := rfl
      have hlen : (true :: ws).length = ws.length + 1 := rfl
      rw [hlen, hcnt, hcs, pow_succ, pow_succ'] at heq
      have h_mul2 : 2 * (2 ^ ws.length * x_end) =
          3 ^ ws.count true * (3 * x₀ + 1) + 2 * C_short ws := by
        linarith [heq]
      have h2_dvd : 2 ∣ 3 ^ ws.count true * (3 * x₀ + 1) := by
        refine ⟨2 ^ ws.length * x_end - C_short ws, ?_⟩
        omega
      have h3odd : 3 ^ ws.count true % 2 = 1 := by
        clear * -
        induction (ws.count true) with
        | zero => simp
        | succ k ihk => rw [pow_succ']; omega
      have hmod2 : (3 ^ ws.count true * (3 * x₀ + 1)) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2_dvd
      have h3x1_even : (3 * x₀ + 1) % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one (3 * x₀ + 1) with h0 | h1
        · exact h0
        · rw [Nat.mul_mod, h3odd, h1] at hmod2
          omega
      have hx0_odd : x₀ % 2 = 1 := by omega
      have hstep0 : collatzShortStep x₀ = (3 * x₀ + 1) / 2 := by
        unfold collatzShortStep
        have hne0 : x₀ % 2 ≠ 0 := by omega
        simp [hne0]
      have h3x1_eq : 3 * x₀ + 1 = 2 * collatzShortStep x₀ := by omega
      have heq' : 2 ^ ws.length * x_end = 3 ^ ws.count true * collatzShortStep x₀ + C_short ws := by
        rw [h3x1_eq] at h_mul2
        have hmul2 : 2 * (2 ^ ws.length * x_end) =
            2 * (3 ^ ws.count true * collatzShortStep x₀ + C_short ws) := by
          linarith [h_mul2]
        exact mul_left_cancel₀ (by decide : 2 ≠ 0) hmul2
      obtain ⟨ih_par, ih_end⟩ := ih (collatzShortStep x₀) x_end heq'
      refine ⟨?_, ?_⟩
      · intro t ht
        cases t with
        | zero => simp [hx0_odd]
        | succ t =>
          rw [Function.iterate_succ_apply]
          exact ih_par t (Nat.lt_of_succ_lt_succ ht)
      · rw [hlen, Function.iterate_succ_apply]
        exact ih_end

/-- **Declaration 4 (`biradix_nonneg_carry_defect_positivity_pinch`):**
1. **Universal Boolean Step-Carry Identity:** For every odd `n : ℕ`, the coefficients
   `q_j = (syracuseCarryPoly n).coeff j` lie in `{0, 1}` and satisfy the exact polynomial and
   bit-level ripple-carry identity for `n ↦ syracuseOdd n`.
2. **Unconditional `2`-Adic Parity-Locking (`G3-a = ∅`):** Every positive integer solution
   `x₀ * (2^S - 3^m) = C_short w` (`1 ≤ w.length`, `3^m < 2^S`) automatically follows `w`
   bit-by-bit under `collatzShortStep` and closes `IsShortCollatzCycle w x₀`, eliminating
   `G3-a` parity-mismatch ghosts unconditionally.
3. **Glued Non-Negative Base-2/Base-3 Carry Defect (`G2`):** Combines Parseval Boolean defect
   (`0 ≤ E₂(P) - P(1)`, `0` iff `isNewmanPoly P`), Base-3 thermometer-bit defect
   (`0 ≤ (b₀ - b₀²) + (b₁ - b₁²)` on `0 ≤ b₁ ≤ b₀ ≤ 1`), downward Base-3 carry positivity
   (`C_n^(3)(0) ≥ 1`), and Chvátal-Gomory `ZMod`/integrality cut separation. -/
theorem biradix_nonneg_carry_defect_positivity_pinch :
    (∀ n : ℕ, n % 2 = 1 →
      let k := padicValNat 2 (3 * n + 1)
      let q := fun j : ℕ => (syracuseCarryPoly n).coeff j
      (∀ j : ℕ, q j = 0 ∨ q j = 1) ∧
      ((Polynomial.X + 1) * binPoly n + 1 - Polynomial.X ^ k * binPoly (syracuseOdd n) =
        (2 - Polynomial.X) * syracuseCarryPoly n) ∧
      (∀ j : ℕ,
        (binPoly n).coeff j + (if j = 0 then 1 else (binPoly n).coeff (j - 1)) -
          (if j < k then 0 else (binPoly (syracuseOdd n)).coeff (j - k)) =
          2 * q j - (if j = 0 then 0 else q (j - 1)))) ∧
    (∀ (w : List Bool) (x₀ : ℕ), 1 ≤ w.length → 1 ≤ x₀ →
      3 ^ (w.count true) < 2 ^ w.length →
      x₀ * (2 ^ w.length - 3 ^ (w.count true)) = C_short w →
      IsShortCollatzCycle w x₀ ∧
      (∀ t : ℕ, ∀ ht : t < w.length, decide (collatzShortStep^[t] x₀ % 2 = 1) = w[t]) ∧
      collatzShortStep^[w.length] x₀ = x₀) ∧
    ((∀ P : Polynomial ℤ, 0 ≤ polyEnergy2 P - P.eval 1 ∧
        (polyEnergy2 P - P.eval 1 = 0 ↔ isNewmanPoly P)) ∧
     (∀ b₀ b₁ : ℚ, 0 ≤ b₁ → b₁ ≤ b₀ → b₀ ≤ 1 →
        0 ≤ (b₀ - b₀ ^ 2) + (b₁ - b₁ ^ 2) ∧
        ((b₀ - b₀ ^ 2) + (b₁ - b₁ ^ 2) = 0 ↔ (b₀ = 0 ∨ b₀ = 1) ∧ (b₁ = 0 ∨ b₁ = 1))) ∧
     (∀ n : ℕ, n % 2 = 1 →
        (∀ i : ℕ, 0 ≤ (ternSyracuseCarryPoly n).coeff i) ∧
        1 ≤ (ternSyracuseCarryPoly n).eval 0) ∧
     (∀ (w : List Bool), 3 ^ (w.count true) < 2 ^ w.length →
        ¬ ((2 ^ w.length - 3 ^ (w.count true)) ∣ C_short w) →
        ∀ x₀ : ℕ, x₀ * (2 ^ w.length - 3 ^ (w.count true)) ≠ C_short w)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn k q
    obtain ⟨hid, _, _⟩ := syracuse_frey_carry_curve_identity_and_unique hn
    have hq_bool : ∀ j : ℕ, q j = 0 ∨ q j = 1 :=
      (binPoly_coeff_zero_or_one_and_evals (syracuseCarryInt n)).1
    refine ⟨hq_bool, hid, ?_⟩
    intro j
    have heq := congrArg (fun p : Polynomial ℤ => p.coeff j) hid
    have hk_pos : 1 ≤ k := padicValNat_three_mul_add_one_pos' hn
    cases j with
    | zero =>
      have hXp1_0 : ((Polynomial.X + 1) * binPoly n).coeff 0 = (binPoly n).coeff 0 := by
        rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, zero_add]
      have h2X0 : ((2 - Polynomial.X) * syracuseCarryPoly n).coeff 0 = 2 * q 0 := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_mul_zero,
          sub_zero]
      have hXk0 : (Polynomial.X ^ k * binPoly (syracuseOdd n)).coeff 0 = 0 := by
        rw [Polynomial.coeff_X_pow_mul']
        have hnot : ¬ (k ≤ 0) := by omega
        simp [hnot]
      have h1_0 : (1 : Polynomial ℤ).coeff 0 = 1 := by simp
      rw [Polynomial.coeff_sub, Polynomial.coeff_add, hXp1_0, h1_0, hXk0, h2X0, sub_zero] at heq
      have hk_lt0 : 0 < k := hk_pos
      simp only [↓reduceIte, hk_lt0, sub_zero]
      exact heq
    | succ j =>
      have hXp1_s : ((Polynomial.X + 1) * binPoly n).coeff (j + 1) =
          (binPoly n).coeff (j + 1) + (binPoly n).coeff j := by
        rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, add_comm]
      have h2X_s : ((2 - Polynomial.X) * syracuseCarryPoly n).coeff (j + 1) =
          2 * q (j + 1) - q j := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_mul]
      have h1_s : (1 : Polynomial ℤ).coeff (j + 1) = 0 := by simp [Polynomial.coeff_one]
      have hXk_s : (Polynomial.X ^ k * binPoly (syracuseOdd n)).coeff (j + 1) =
          if j + 1 < k then 0 else (binPoly (syracuseOdd n)).coeff (j + 1 - k) := by
        rw [Polynomial.coeff_X_pow_mul']
        by_cases hle : k ≤ j + 1
        · simp [hle, show ¬ (j + 1 < k) by omega]
        · simp [hle, show j + 1 < k by omega]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Polynomial.coeff_sub, Polynomial.coeff_add, hXp1_s, h1_s, add_zero, hXk_s, h2X_s] at heq
      exact heq
  · intro w x₀ hlen hx0 hlt heq
    have h2S : 2 ^ w.length * x₀ = 3 ^ w.count true * x₀ + C_short w := by
      zify [hlt.le] at heq ⊢
      linarith
    obtain ⟨hpar, hend⟩ := collatz_short_word_parity_lock w x₀ x₀ h2S
    refine ⟨⟨hlen, hx0, (fun t => collatzShortStep^[t] x₀), rfl, ?_, hpar, hend⟩, hpar, hend⟩
    intro t
    dsimp only
    rw [Function.iterate_succ_apply']
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro P
      obtain ⟨hnn, hiff⟩ := parseval_boolean_defect_iff_zero_one_coeffs P
      exact ⟨hnn, ⟨fun h0 => hiff.mp (sub_eq_zero.mp h0), fun hnew => sub_eq_zero.mpr (hiff.mpr hnew)⟩⟩
    · intro b₀ b₁ hb1 hb10 hb0
      have h0 : 0 ≤ b₀ - b₀ ^ 2 := by nlinarith
      have h1 : 0 ≤ b₁ - b₁ ^ 2 := by nlinarith
      refine ⟨add_nonneg h0 h1, ?_⟩
      constructor
      · intro hsum0
        have h0_eq : b₀ - b₀ ^ 2 = 0 := by linarith
        have h1_eq : b₁ - b₁ ^ 2 = 0 := by linarith
        have hm0 : b₀ * (1 - b₀) = 0 := by linarith
        have hm1 : b₁ * (1 - b₁) = 0 := by linarith
        constructor
        · rcases mul_eq_zero.mp hm0 with ha | hb
          · exact Or.inl ha
          · exact Or.inr (by linarith)
        · rcases mul_eq_zero.mp hm1 with ha | hb
          · exact Or.inl ha
          · exact Or.inr (by linarith)
      · rintro ⟨h0b, h1b⟩
        rcases h0b with rfl | rfl <;> rcases h1b with rfl | rfl <;> norm_num
    · intro n hn
      have h3 := (ternary_frey_carry_curve_step_identity n).2.2.1 hn
      have hfl := (biradix_downward_ternary_carry_floor_and_asymmetry.1 n hn).2.1
      exact ⟨h3.2.1, hfl⟩
    · intro w _ hndvd x₀ heq
      exact hndvd ⟨x₀, by rw [← heq, mul_comm]⟩

/-! ## Declaration 5: Polynomial-Height `3`-Adic Box Embedding & Zig-Zag Segment Spread Lift -/

/-- Strict `3`-adic halving budget `⌊log₂(3^N - 1)⌋`. -/
def strictCantorMaxHalving (N : ℕ) : ℕ :=
  Nat.log 2 (3 ^ N - 1)

/-- Syracuse affine numerator `C_syr(ks)` for halving list `ks`, satisfying
`2^{ks.sum} y_t = 3^{ks.length} y_0 + C_syr(ks)`. -/
def syrTupleCLocal (ks : List ℕ) : ℕ :=
  ∑ j ∈ Finset.range ks.length, 3 ^ (ks.length - 1 - j) * 2 ^ (ks.take j).sum

/-- Residue `((2^ks.sum)⁻¹ * C_syr(ks))` in `ZMod (3^N)`. -/
def cantorBoxState (N : ℕ) (ks : List ℕ) : ZMod (3 ^ N) :=
  ((2 : ZMod (3 ^ N)) ^ ks.sum)⁻¹ * (syrTupleCLocal ks : ZMod (3 ^ N))

/-- `t`-step Syracuse halving tuple starting from `x`. -/
def syrHalvingSeq (t x : ℕ) : List ℕ :=
  List.ofFn fun i : Fin t => padicValNat 2 (3 * syracuseOdd^[i.val] x + 1)

/-- Strict `3`-adic Cantor box membership predicate in `ZMod (3^N)`. -/
def inStrictThreeAdicCantorBox (N : ℕ) (y : ZMod (3 ^ N)) : Prop :=
  ∃ ks : List ℕ, ks.length = N ∧ (∀ k ∈ ks, 1 ≤ k) ∧
    ks.sum ≤ strictCantorMaxHalving N ∧ y = cantorBoxState N ks

private lemma syrHalvingSeq_take_eq {t j x : ℕ} (hj : j ≤ t) :
    (syrHalvingSeq t x).take j = syrHalvingSeq j x := by
  apply List.ext_getElem
  · simp [syrHalvingSeq]; omega
  · intro i hi1 hi2
    simp [syrHalvingSeq]

private lemma syrTupleCLocal_step_eq (t x : ℕ) (hx : 1 ≤ x) :
    2 ^ (syrHalvingSeq t x).sum * syracuseOdd^[t] x =
      3 ^ t * x + syrTupleCLocal (syrHalvingSeq t x) := by
  induction t with
  | zero =>
    simp [syrHalvingSeq, syrTupleCLocal]
  | succ t ih =>
    have hlen : (syrHalvingSeq t x).length = t := by simp [syrHalvingSeq]
    have hlen1 : (syrHalvingSeq (t + 1) x).length = t + 1 := by simp [syrHalvingSeq]
    have htake_t : (syrHalvingSeq (t + 1) x).take t = syrHalvingSeq t x :=
      syrHalvingSeq_take_eq (le_of_eq rfl |>.trans (Nat.le_succ t))
    have hsum_succ : (syrHalvingSeq (t + 1) x).sum =
        (syrHalvingSeq t x).sum + padicValNat 2 (3 * syracuseOdd^[t] x + 1) := by
      have hdrop : syrHalvingSeq (t + 1) x =
          syrHalvingSeq t x ++ [padicValNat 2 (3 * syracuseOdd^[t] x + 1)] := by
        apply List.ext_getElem
        · simp [syrHalvingSeq]
        · intro i hi1 hi2
          simp only [syrHalvingSeq, List.getElem_ofFn, List.getElem_append, List.length_ofFn,
            List.getElem_singleton]
          split_ifs with hlt
          · rfl
          · have hit : i = t := by simp [syrHalvingSeq] at hi1; omega
            subst hit; rfl
      rw [hdrop, List.sum_append, List.sum_singleton]
    have hC_succ : syrTupleCLocal (syrHalvingSeq (t + 1) x) =
        3 * syrTupleCLocal (syrHalvingSeq t x) + 2 ^ (syrHalvingSeq t x).sum := by
      dsimp [syrTupleCLocal]
      rw [hlen1, hlen, Finset.sum_range_succ, htake_t, Finset.mul_sum]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj_lt : j < t := Finset.mem_range.mp hj
      have hsub : t - j = (t - 1 - j) + 1 := by omega
      rw [syrHalvingSeq_take_eq (by omega), syrHalvingSeq_take_eq (by omega), hsub, pow_succ']
      ring
    have hyt_pos : 1 ≤ syracuseOdd^[t] x := by
      clear * - hx
      induction t with
      | zero => exact hx
      | succ t ih => rw [Function.iterate_succ_apply']; exact syracuseOdd_pos' ih
    have hstep_t : 2 ^ padicValNat 2 (3 * syracuseOdd^[t] x + 1) * syracuseOdd^[t + 1] x =
        3 * syracuseOdd^[t] x + 1 := by
      rw [Function.iterate_succ_apply']
      exact two_pow_padicVal_mul_syracuseOdd hyt_pos
    rw [hsum_succ, hC_succ, pow_add, mul_assoc, hstep_t]
    calc 2 ^ (syrHalvingSeq t x).sum * (3 * syracuseOdd^[t] x + 1)
        = 3 * (2 ^ (syrHalvingSeq t x).sum * syracuseOdd^[t] x) + 2 ^ (syrHalvingSeq t x).sum := by ring
      _ = 3 * (3 ^ t * x + syrTupleCLocal (syrHalvingSeq t x)) + 2 ^ (syrHalvingSeq t x).sum := by
          rw [ih]
      _ = 3 ^ (t + 1) * x + (3 * syrTupleCLocal (syrHalvingSeq t x) + 2 ^ (syrHalvingSeq t x).sum) := by
          rw [pow_succ']; ring

private lemma syrTupleCLocal_not_dvd_three (ks : List ℕ) (hne : ks ≠ []) :
    ¬ 3 ∣ syrTupleCLocal ks := by
  have hlen : 1 ≤ ks.length := List.length_pos_of_ne_nil hne
  have hm1 : ks.length = (ks.length - 1) + 1 := by omega
  dsimp [syrTupleCLocal]
  have hsplit : (∑ j ∈ Finset.range ks.length, 3 ^ (ks.length - 1 - j) * 2 ^ (ks.take j).sum) =
      (∑ j ∈ Finset.range (ks.length - 1), 3 ^ (ks.length - 1 - j) * 2 ^ (ks.take j).sum) +
        2 ^ (ks.take (ks.length - 1)).sum := by
    conv_lhs => rw [hm1, Finset.sum_range_succ]
    simp
  rw [hsplit]
  have h3_sum : 3 ∣ ∑ j ∈ Finset.range (ks.length - 1),
      3 ^ (ks.length - 1 - j) * 2 ^ (ks.take j).sum := by
    refine Finset.dvd_sum ?_
    intro j hj
    have hj_lt : j < ks.length - 1 := Finset.mem_range.mp hj
    exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
  intro hdvd
  have h2dvd : 3 ∣ 2 ^ (ks.take (ks.length - 1)).sum := (Nat.dvd_add_right h3_sum).mp hdvd
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h2dvd
  omega

private lemma syr_telescoping_prod_local :
    ∀ (t x : ℕ), 1 ≤ x →
      2 ^ (syrHalvingSeq t x).sum *
          (∏ r ∈ Finset.range t, syracuseOdd^[r + 1] x) =
        ∏ r ∈ Finset.range t, (3 * syracuseOdd^[r] x + 1) := by
  intro t
  induction t with
  | zero => intro x _; simp [syrHalvingSeq]
  | succ t ih =>
    intro x hx
    have hx1 : 1 ≤ syracuseOdd x := syracuseOdd_pos' hx
    have hih := ih (syracuseOdd x) hx1
    have hdy := two_pow_padicVal_mul_syracuseOdd hx
    have hseq : syrHalvingSeq (t + 1) x =
        padicValNat 2 (3 * x + 1) :: syrHalvingSeq t (syracuseOdd x) := by
      apply List.ext_getElem
      · simp [syrHalvingSeq]
      · intro i hi1 hi2
        cases i with
        | zero => simp [syrHalvingSeq]
        | succ i =>
          simp only [syrHalvingSeq, List.getElem_cons_succ, List.getElem_ofFn,
            Function.iterate_succ_apply]
    have hprod_y : (∏ r ∈ Finset.range (t + 1), syracuseOdd^[r + 1] x) =
        syracuseOdd x * ∏ r ∈ Finset.range t, syracuseOdd^[r + 1] (syracuseOdd x) := by
      rw [Finset.prod_range_succ']
      simp [Function.iterate_succ_apply, mul_comm]
    have hprod_rhs : (∏ r ∈ Finset.range (t + 1), (3 * syracuseOdd^[r] x + 1)) =
        (3 * x + 1) * ∏ r ∈ Finset.range t, (3 * syracuseOdd^[r] (syracuseOdd x) + 1) := by
      rw [Finset.prod_range_succ']
      simp [Function.iterate_succ_apply, mul_comm]
    rw [hseq, List.sum_cons, pow_add, hprod_y, hprod_rhs]
    calc (2 ^ padicValNat 2 (3 * x + 1) * 2 ^ (syrHalvingSeq t (syracuseOdd x)).sum) *
          (syracuseOdd x * ∏ r ∈ Finset.range t, syracuseOdd^[r + 1] (syracuseOdd x))
        = (2 ^ padicValNat 2 (3 * x + 1) * syracuseOdd x) *
            (2 ^ (syrHalvingSeq t (syracuseOdd x)).sum *
              ∏ r ∈ Finset.range t, syracuseOdd^[r + 1] (syracuseOdd x)) := by ring
      _ = (3 * x + 1) * ∏ r ∈ Finset.range t, (3 * syracuseOdd^[r] (syracuseOdd x) + 1) := by
            rw [hdy, hih]

private lemma syr_prod_shift_local (t x : ℕ) :
    x * (∏ r ∈ Finset.range t, syracuseOdd^[r + 1] x) =
      syracuseOdd^[t] x * (∏ r ∈ Finset.range t, syracuseOdd^[r] x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc, ih]
    ring

/-- **Declaration 5 (`polynomial_height_cycle_three_adic_box_embedding`):**
1. For `S ≥ 2` and `A : ℕ`, `N = Nat.ceil (((A : ℝ) + 1) * Real.logb 3 S)` satisfies
   `1 ≤ N` and `S^A < 3^N`.
2. For any positive cycle/orbit `x : ℕ → ℕ` with `∀ t, 1 ≤ x t ∧ x t ≤ x_max`, `x_max ≤ S^A`,
   and `S^A < 3^N`, every state embeds injectively into `[1, 3^N)` (zero modular wrap-around in
   `ZMod (3^N)`).
3. **General Non-Monotone Zig-Zag Segment Product-Spread Lifting:** Along any `N_star`-step odd
   Syracuse segment `y 0 = x_min → ... → y N_star = x_max` (without requiring step-by-step
   `y r < y (r + 1)` monotonicity), the product-spread condition
   `x_min * ∏ (3 * y r + 1) < 3^N_star * x_max * ∏ y r` forces `2^{K_star} < 3^{N_star}`,
   `K_star ≤ strictCantorMaxHalving N_star`, `(x_max : ZMod (3^N_star)) ∈ inStrictThreeAdicCantorBox`,
   and `IsUnit (x_max : ZMod (3^N_star))` (in particular `¬ (3 ∣ x_max)`). -/
theorem polynomial_height_cycle_three_adic_box_embedding :
    (∀ (S A : ℕ), 2 ≤ S →
      let N := Nat.ceil (((A : ℝ) + 1) * Real.logb 3 S)
      1 ≤ N ∧ S ^ A < 3 ^ N) ∧
    (∀ (S A N x_max : ℕ) (x : ℕ → ℕ),
      S ^ A < 3 ^ N →
      (∀ t, 1 ≤ x t ∧ x t ≤ x_max) →
      x_max ≤ S ^ A →
      (∀ t, 1 ≤ x t ∧ x t < 3 ^ N) ∧
      (∀ t, ((x t : ℕ) : ZMod (3 ^ N)).val = x t) ∧
      (∀ t₁ t₂, ((x t₁ : ℕ) : ZMod (3 ^ N)) = ((x t₂ : ℕ) : ZMod (3 ^ N)) ↔ x t₁ = x t₂)) ∧
    (∀ (N_star x_min x_max : ℕ), 1 ≤ N_star →
      let y : ℕ → ℕ := fun r => syracuseOdd^[r] x_min
      x_min % 2 = 1 → 1 ≤ x_min →
      y N_star = x_max →
      x_min * (∏ r ∈ Finset.range N_star, (3 * y r + 1)) <
        3 ^ N_star * x_max * (∏ r ∈ Finset.range N_star, y r) →
      let ks := syrHalvingSeq N_star x_min
      2 ^ ks.sum < 3 ^ N_star ∧
      ks.sum ≤ strictCantorMaxHalving N_star ∧
      inStrictThreeAdicCantorBox N_star (x_max : ZMod (3 ^ N_star)) ∧
      IsUnit (x_max : ZMod (3 ^ N_star))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S A hS N
    have hS1 : (1 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 1 < S)
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlogS_pos : 0 < Real.log (S : ℝ) := Real.log_pos hS1
    have hlogb_pos : 0 < Real.logb 3 S := div_pos hlogS_pos hlog3_pos
    have hA_lt : (A : ℝ) * Real.logb 3 S < ((A : ℝ) + 1) * Real.logb 3 S := by nlinarith
    have hpos_val : 0 < ((A : ℝ) + 1) * Real.logb 3 S := mul_pos (by positivity) hlogb_pos
    have hN_ge1 : 1 ≤ N := Nat.ceil_pos.mpr hpos_val
    have hlt_N : (A : ℝ) * Real.logb 3 S < (N : ℝ) := lt_of_lt_of_le hA_lt (Nat.le_ceil _)
    have hSA_eq : (S : ℝ) ^ (A : ℝ) = (3 : ℝ) ^ ((A : ℝ) * Real.logb 3 S) := by
      have h3 : (3 : ℝ) ^ Real.logb 3 S = (S : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
      calc (S : ℝ) ^ (A : ℝ) = ((3 : ℝ) ^ Real.logb 3 S) ^ (A : ℝ) := by rw [h3]
        _ = (3 : ℝ) ^ (Real.logb 3 S * (A : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
        _ = (3 : ℝ) ^ ((A : ℝ) * Real.logb 3 S) := by ring_nf
    have hpow_lt : (3 : ℝ) ^ ((A : ℝ) * Real.logb 3 S) < (3 : ℝ) ^ (N : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) hlt_N
    have hSA_lt_3N : ((S ^ A : ℕ) : ℝ) < ((3 ^ N : ℕ) : ℝ) := by
      push_cast
      rw [← Real.rpow_natCast (S : ℝ) A, ← Real.rpow_natCast (3 : ℝ) N, hSA_eq]
      exact hpow_lt
    exact ⟨hN_ge1, by exact_mod_cast hSA_lt_3N⟩
  · intro S A N x_max x hSA3N hx hxmax
    have hx_lt : ∀ t, x t < 3 ^ N := fun t => lt_of_le_of_lt ((hx t).2.trans hxmax) hSA3N
    have hne0 : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
    have hval : ∀ t, ((x t : ℕ) : ZMod (3 ^ N)).val = x t := by
      intro t
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hx_lt t)]
    refine ⟨fun t => ⟨(hx t).1, hx_lt t⟩, hval, ?_⟩
    intro t₁ t₂
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rwa [hval t₁, hval t₂] at hv
    · intro h
      rw [h]
  · intro N_star x_min x_max hN y hodd hx_pos hyN hspread ks
    have hy_pos : ∀ r : ℕ, 1 ≤ y r := by
      intro r
      induction r with
      | zero => exact hx_pos
      | succ r ih =>
        dsimp only [y]
        rw [Function.iterate_succ_apply']
        exact syracuseOdd_pos' ih
    have hy_odd : ∀ r : ℕ, y r % 2 = 1 := by
      intro r
      induction r with
      | zero => exact hodd
      | succ r _ =>
        dsimp only [y]
        rw [Function.iterate_succ_apply']
        exact syracuseOdd_odd' (hy_pos r)
    have htel := syr_telescoping_prod_local N_star x_min hx_pos
    have hsh := syr_prod_shift_local N_star x_min
    have hlhs : 2 ^ ks.sum * (x_max * ∏ r ∈ Finset.range N_star, y r) =
        x_min * ∏ r ∈ Finset.range N_star, (3 * y r + 1) := by
      rw [← hyN]
      calc 2 ^ ks.sum * (y N_star * ∏ r ∈ Finset.range N_star, y r)
          = 2 ^ ks.sum * (x_min * ∏ r ∈ Finset.range N_star, y (r + 1)) := by rw [← hsh]
        _ = x_min * (2 ^ ks.sum * ∏ r ∈ Finset.range N_star, y (r + 1)) := by ring
        _ = x_min * ∏ r ∈ Finset.range N_star, (3 * y r + 1) := by rw [htel]
    have hmul_lt : 2 ^ ks.sum * (x_max * ∏ r ∈ Finset.range N_star, y r) <
        3 ^ N_star * (x_max * ∏ r ∈ Finset.range N_star, y r) := by
      rw [hlhs]
      calc x_min * ∏ r ∈ Finset.range N_star, (3 * y r + 1)
          < 3 ^ N_star * x_max * ∏ r ∈ Finset.range N_star, y r := hspread
        _ = 3 ^ N_star * (x_max * ∏ r ∈ Finset.range N_star, y r) := by ring
    have hsum_lt : 2 ^ ks.sum < 3 ^ N_star := lt_of_mul_lt_mul_right hmul_lt (Nat.zero_le _)
    have hbudget : ks.sum ≤ strictCantorMaxHalving N_star := by
      have h3_ge : 3 ≤ 3 ^ N_star := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hN)
      unfold strictCantorMaxHalving
      by_contra hnot
      have hge : Nat.log 2 (3 ^ N_star - 1) + 1 ≤ ks.sum := by omega
      have h1 : 2 ^ (Nat.log 2 (3 ^ N_star - 1) + 1) ≤ 2 ^ ks.sum :=
        Nat.pow_le_pow_right (by decide) hge
      have h2 : 3 ^ N_star - 1 < 2 ^ (Nat.log 2 (3 ^ N_star - 1) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) (3 ^ N_star - 1)
      have h3 : 3 ^ N_star - 1 < 2 ^ ks.sum := lt_of_lt_of_le h2 h1
      have hcontra : 3 ^ N_star - 1 < 3 ^ N_star - 1 := by
        have hle1 : 3 ^ N_star ≤ 2 ^ ks.sum := by omega
        omega
      exact lt_irrefl _ hcontra
    have hlen : ks.length = N_star := by simp [ks, syrHalvingSeq]
    have hpos_mem : ∀ k ∈ ks, 1 ≤ k := by
      intro k hk
      dsimp [ks, syrHalvingSeq] at hk
      rw [List.mem_ofFn] at hk
      rcases hk with ⟨i, rfl⟩
      exact padicValNat_three_mul_add_one_pos' (hy_odd i.val)
    have hstep_eq : 2 ^ ks.sum * x_max = 3 ^ N_star * x_min + syrTupleCLocal ks := by
      have h := syrTupleCLocal_step_eq N_star x_min hx_pos
      change 2 ^ ks.sum * y N_star = 3 ^ N_star * x_min + syrTupleCLocal ks at h
      rwa [hyN] at h
    have hne0 : NeZero (3 ^ N_star) := ⟨pow_ne_zero N_star (by decide)⟩
    have hcop2 : Nat.Coprime (2 ^ ks.sum) (3 ^ N_star) :=
      (Nat.Coprime.pow_left ks.sum (Nat.Coprime.pow_right N_star (by decide)))
    have hu2 : IsUnit ((2 : ZMod (3 ^ N_star)) ^ ks.sum) := by
      have h := (ZMod.isUnit_iff_coprime (2 ^ ks.sum) (3 ^ N_star)).mpr hcop2
      push_cast at h
      exact h
    have hzmod_eq : ((2 : ZMod (3 ^ N_star)) ^ ks.sum) * (x_max : ZMod (3 ^ N_star)) =
        (syrTupleCLocal ks : ZMod (3 ^ N_star)) := by
      have hcast := congrArg (Nat.cast : ℕ → ZMod (3 ^ N_star)) hstep_eq
      push_cast at hcast
      have h3zero : ((3 : ZMod (3 ^ N_star)) ^ N_star) = 0 := by
        have : ((3 ^ N_star : ℕ) : ZMod (3 ^ N_star)) = 0 := ZMod.natCast_self (3 ^ N_star)
        push_cast at this
        exact this
      rw [h3zero, zero_mul, zero_add] at hcast
      exact hcast
    have hbox_eq : (x_max : ZMod (3 ^ N_star)) = cantorBoxState N_star ks := by
      have hm := congrArg (fun z : ZMod (3 ^ N_star) => ((2 : ZMod (3 ^ N_star)) ^ ks.sum)⁻¹ * z) hzmod_eq
      rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu2, one_mul] at hm
      exact hm
    have hks_ne : ks ≠ [] := by
      intro h0
      rw [h0, List.length_nil] at hlen
      omega
    have hndvd3 : ¬ 3 ∣ syrTupleCLocal ks := syrTupleCLocal_not_dvd_three ks hks_ne
    have hcop_C : Nat.Coprime (syrTupleCLocal ks) (3 ^ N_star) :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hndvd3).symm.pow_right N_star
    have huC : IsUnit (syrTupleCLocal ks : ZMod (3 ^ N_star)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hcop_C
    have hu2_inv : IsUnit (((2 : ZMod (3 ^ N_star)) ^ ks.sum)⁻¹) :=
      isUnit_iff_exists_inv.mpr ⟨(2 : ZMod (3 ^ N_star)) ^ ks.sum, ZMod.inv_mul_of_unit _ hu2⟩
    refine ⟨hsum_lt, hbudget, ⟨ks, hlen, hpos_mem, hbudget, hbox_eq⟩, ?_⟩
    rw [hbox_eq]
    exact hu2_inv.mul huC

/-! ## Declaration 6: Track 5A Synthesis & `Tier3NinetyPercentGateSpec` Wiring -/

/-- Track 5A closed-loop bi-radix Mahler carry predicate on shortened Collatz cycles. -/
def ClosedLoopMahlerCarryInv (w : List Bool) (x₀ : ℕ) : Prop :=
  IsShortCollatzCycle w x₀ ∧
  2 ^ 71 + 1 ≤ x₀ ∧
  1 ≤ w.count true ∧
  3 ^ (w.count true) < 2 ^ w.length ∧
  x₀ * (2 ^ w.length - 3 ^ (w.count true)) = C_short w ∧
  (∀ t : ℕ, ∀ ht : t < w.length, decide (collatzShortStep^[t] x₀ % 2 = 1) = w[t]) ∧
  collatzShortStep^[w.length] x₀ = x₀

private lemma short_cycle_to_syracuse_cycle (w : List Bool) (x₀ : ℕ)
    (hcyc : IsShortCollatzCycle w x₀) :
    ∃ (m : ℕ) (y : ℕ → ℕ),
      1 ≤ m ∧ m = w.count true ∧
      (∀ t, 1 ≤ y t ∧ y t % 2 = 1) ∧
      (∀ t, y (t + 1) = syracuseOdd (y t)) ∧
      y m = y 0 ∧
      (∑ j ∈ Finset.range m, padicValNat 2 (3 * y j + 1)) = w.length ∧
      (∃ t₀ < w.length, y 0 = collatzShortStep^[t₀] x₀) := by
  rcases hcyc with ⟨hw_len, hx0_pos, x, hx0, hstep, hpar, hxS⟩
  have hx_eq : ∀ t, x t = collatzShortStep^[t] x₀ := by
    intro t
    induction t with
    | zero => exact hx0
    | succ t ih => rw [hstep t, ih, Function.iterate_succ_apply']
  have hx_per : ∀ t, x (t + w.length) = x t := by
    intro t
    induction t with
    | zero => simpa using hxS.trans hx0.symm
    | succ t ih =>
      rw [Nat.succ_add, hstep (t + w.length), ih, ← hstep t]
  have hx_pos : ∀ t, 1 ≤ x t := by
    intro t
    induction t with
    | zero => omega
    | succ t ih =>
      rw [hstep t]
      unfold collatzShortStep
      split_ifs <;> omega
  have hw_cnt_pos : 1 ≤ w.count true := by
    by_contra hc0
    have h0 : w.count true = 0 := by omega
    have hall_false : ∀ t : ℕ, ∀ ht : t < w.length, w[t]'ht = false := by
      intro t ht
      by_contra hne
      have ht_true : w[t]'ht = true := Bool.eq_true_of_not_eq_false hne
      have hmem : true ∈ w := List.mem_iff_getElem.mpr ⟨t, ht, ht_true⟩
      have hcnt_pos : 0 < w.count true := List.count_pos_iff.mpr hmem
      omega
    have heven_all : ∀ t < w.length, x t % 2 = 0 := by
      intro t ht
      have hp := hpar t ht
      rw [hall_false t ht] at hp
      by_contra hne
      have hodd : x t % 2 = 1 := by omega
      simp [hodd] at hp
    have hhalf : ∀ t ≤ w.length, 2 ^ t * x t = x 0 := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have hev := heven_all t (by omega)
        have hs : x (t + 1) = x t / 2 := by rw [hstep t, collatzShortStep]; simp [hev]
        have h2 : 2 * x (t + 1) = x t := by omega
        rw [pow_succ, mul_assoc, h2]
        exact ih (by omega)
    have h2S : 2 ^ w.length * x w.length = x 0 := hhalf w.length le_rfl
    rw [hxS, hx0] at h2S
    have hpow2 : 2 ≤ 2 ^ w.length :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hw_len)
    nlinarith
  have hex_odd : ∃ t₀ : ℕ, ∃ ht₀ : t₀ < w.length, w[t₀]'ht₀ = true := by
    obtain ⟨t₀, ht₀, hget⟩ := List.mem_iff_getElem.mp (List.count_pos_iff.mp hw_cnt_pos)
    exact ⟨t₀, ht₀, hget⟩
  rcases hex_odd with ⟨t₀, ht₀, hwt₀⟩
  let x_rot : ℕ → ℕ := fun t => x (t + t₀)
  have hx_rot_step : ∀ t, x_rot (t + 1) = collatzShortStep (x_rot t) := by
    intro t
    dsimp [x_rot]
    rw [Nat.succ_add, hstep]
  have hx_rot_iter : ∀ t, x_rot t = collatzShortStep^[t] (x_rot 0) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [hx_rot_step t, ih, Function.iterate_succ_apply']
  have hx_rot_per : x_rot w.length = x_rot 0 := by
    dsimp [x_rot]
    rw [add_comm w.length t₀, hx_per t₀, zero_add]
  have hx_rot_pos : ∀ t, 1 ≤ x_rot t := fun t => hx_pos (t + t₀)
  have hx_rot0_odd : x_rot 0 % 2 = 1 := by
    dsimp [x_rot]
    have hp := hpar t₀ ht₀
    rw [hwt₀] at hp
    simpa using hp
  let y : ℕ → ℕ := fun r => syracuseOdd^[r] (x_rot 0)
  let P : ℕ → ℕ := fun r => ∑ j ∈ Finset.range r, padicValNat 2 (3 * y j + 1)
  have hy_pos : ∀ r, 1 ≤ y r := by
    intro r
    induction r with
    | zero => exact hx_rot_pos 0
    | succ r ih =>
      rw [show y (r + 1) = syracuseOdd (y r) from Function.iterate_succ_apply' syracuseOdd r (x_rot 0)]
      exact syracuseOdd_pos' ih
  have hy_odd : ∀ r, y r % 2 = 1 := by
    intro r
    induction r with
    | zero => exact hx_rot0_odd
    | succ r _ =>
      rw [show y (r + 1) = syracuseOdd (y r) from Function.iterate_succ_apply' syracuseOdd r (x_rot 0)]
      exact syracuseOdd_odd' (hy_pos r)
  have hP_step : ∀ r, x_rot (P r) = y r := by
    intro r
    induction r with
    | zero => simp [P, y]
    | succ r ih =>
      have hPr : P (r + 1) = P r + padicValNat 2 (3 * y r + 1) := by
        simp [P, Finset.sum_range_succ]
      rw [hPr, hx_rot_iter, add_comm (P r), Function.iterate_add_apply, ← hx_rot_iter, ih]
      have hst := (syracuse_step_iter_collatzShortStep (hy_pos r) (hy_odd r)).1
      rw [hst]
      exact (Function.iterate_succ_apply' syracuseOdd r (x_rot 0)).symm
  have hP_strict : StrictMono P := by
    refine strictMono_nat_of_lt_succ ?_
    intro r
    have hPr : P (r + 1) = P r + padicValNat 2 (3 * y r + 1) := by
      simp [P, Finset.sum_range_succ]
    have hk : 1 ≤ padicValNat 2 (3 * y r + 1) := padicValNat_three_mul_add_one_pos' (hy_odd r)
    omega
  have hP_unbounded : ∃ r, w.length < P r := by
    refine ⟨w.length + 1, ?_⟩
    have hle : ∀ r, r ≤ P r := by
      intro r
      induction r with
      | zero => simp [P]
      | succ r ih =>
        have hPr : P (r + 1) = P r + padicValNat 2 (3 * y r + 1) := by
          simp [P, Finset.sum_range_succ]
        have hk : 1 ≤ padicValNat 2 (3 * y r + 1) := padicValNat_three_mul_add_one_pos' (hy_odd r)
        omega
    have := hle (w.length + 1)
    omega
  let m := Nat.find hP_unbounded - 1
  have hm_spec : w.length < P (m + 1) := by
    have hpos_find : 1 ≤ Nat.find hP_unbounded := by
      by_contra h0
      have hz : Nat.find hP_unbounded = 0 := by omega
      have hlt0 := Nat.find_spec hP_unbounded
      rw [hz] at hlt0
      simp [P] at hlt0
    have heq : m + 1 = Nat.find hP_unbounded := by dsimp [m]; omega
    rw [heq]
    exact Nat.find_spec hP_unbounded
  have hm_le : P m ≤ w.length := by
    have hnot : ¬ (w.length < P m) := Nat.find_min hP_unbounded (by
      have hpos_find : 1 ≤ Nat.find hP_unbounded := by
        by_contra h0
        have hz : Nat.find hP_unbounded = 0 := by omega
        have hlt0 := Nat.find_spec hP_unbounded
        rw [hz] at hlt0
        simp [P] at hlt0
      dsimp [m]; omega)
    omega
  have hPm_eq : P m = w.length := by
    by_contra hne
    have hlt_S : P m < w.length := by omega
    let j := w.length - P m
    have hj_pos : 1 ≤ j := by omega
    have hj_lt : j < padicValNat 2 (3 * y m + 1) := by
      have hPr : P (m + 1) = P m + padicValNat 2 (3 * y m + 1) := by
        simp [P, Finset.sum_range_succ]
      omega
    have hxS_even : x_rot w.length % 2 = 0 := by
      have hS_eq : w.length = j + P m := by omega
      rw [hS_eq, hx_rot_iter, Function.iterate_add_apply, ← hx_rot_iter, hP_step m]
      have hpar_j := (syracuse_step_iter_collatzShortStep (hy_pos m) (hy_odd m)).2 j hj_lt
      have hj_ne0 : j ≠ 0 := by omega
      simp [hj_ne0] at hpar_j
      omega
    rw [hx_rot_per] at hxS_even
    omega
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    rw [hm_zero] at hPm_eq
    simp [P] at hPm_eq
    omega
  have hym : y m = y 0 := by
    rw [← hP_step m, hPm_eq, hx_rot_per]
    rfl
  have hodd_count_rot :
      (Finset.filter (fun t => x_rot t % 2 = 1) (Finset.range w.length)).card = m := by
    have hpart : Finset.filter (fun t => x_rot t % 2 = 1) (Finset.range w.length) =
        (Finset.range m).image P := by
      ext t
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨ht_lt, ht_odd⟩
        have hle_m : ∃ r < m, P r ≤ t ∧ t < P (r + 1) := by
          have hex_r : ∃ r, t < P r := ⟨m, hPm_eq ▸ ht_lt⟩
          let r0 := Nat.find hex_r - 1
          have hr0_pos : 1 ≤ Nat.find hex_r := by
            by_contra h0
            have hz : Nat.find hex_r = 0 := by omega
            have hlt0 := Nat.find_spec hex_r
            rw [hz] at hlt0
            simp [P] at hlt0
          have hr0_succ : t < P (r0 + 1) := by
            rw [show r0 + 1 = Nat.find hex_r by omega]
            exact Nat.find_spec hex_r
          have hr0_le : P r0 ≤ t := by
            have := Nat.find_min hex_r (show r0 < Nat.find hex_r by omega)
            omega
          have hr0_lt_m : r0 < m := by
            by_contra hge
            have hm_le_r0 : m ≤ r0 := by omega
            have hPm_le : P m ≤ P r0 := hP_strict.monotone hm_le_r0
            omega
          exact ⟨r0, hr0_lt_m, hr0_le, hr0_succ⟩
        rcases hle_m with ⟨r, hr_m, hPr_le, hPr_lt⟩
        have hPr_step : P (r + 1) = P r + padicValNat 2 (3 * y r + 1) := by
          simp [P, Finset.sum_range_succ]
        let j := t - P r
        have hj_lt : j < padicValNat 2 (3 * y r + 1) := by omega
        have ht_eq : t = j + P r := by omega
        have hj0 : j = 0 := by
          by_contra hj_ne
          have hp := (syracuse_step_iter_collatzShortStep (hy_pos r) (hy_odd r)).2 j hj_lt
          simp only [hj_ne, ↓reduceIte] at hp
          have hxt : x_rot t = collatzShortStep^[j] (y r) := by
            rw [ht_eq, hx_rot_iter, Function.iterate_add_apply, ← hx_rot_iter, hP_step r]
          rw [hxt] at ht_odd
          simp [ht_odd] at hp
        exact ⟨r, Finset.mem_range.mpr hr_m, by omega⟩
      · rintro ⟨r, hr, rfl⟩
        have hr_m : r < m := Finset.mem_range.mp hr
        have hPr_lt : P r < P m := hP_strict hr_m
        refine ⟨hPm_eq ▸ hPr_lt, ?_⟩
        rw [hP_step r]
        exact hy_odd r
    rw [hpart, Finset.card_image_of_injective _ hP_strict.injective, Finset.card_range]
  have hodd_count_w : m = w.count true := by
    rw [← hodd_count_rot]
    have hw_count : w.count true =
        (Finset.filter (fun t => x t % 2 = 1) (Finset.range w.length)).card := by
      have hdrop_eq : ∀ (n : ℕ) (hn : n ≤ w.length),
          (w.take n).count true =
            (Finset.filter (fun t => x t % 2 = 1) (Finset.range n)).card := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ n ihn =>
          intro hn
          rw [List.take_succ_eq_append_getElem (by omega), List.count_append, ihn (by omega),
            Finset.range_add_one, Finset.filter_insert]
          have hget := hpar n (by omega)
          by_cases hoddn : x n % 2 = 1
          · have hwt : w[n] = true := by simpa [hoddn] using hget.symm
            rw [hwt]
            simp [hoddn, Finset.card_insert_of_notMem]
          · have hwf : w[n] = false := by
              have hne : decide (x n % 2 = 1) = false := by simp [hoddn]
              exact hget.symm.trans hne
            rw [hwf]
            simp [hoddn]
      simpa using hdrop_eq w.length le_rfl
    rw [hw_count]
    refine Finset.card_bij (fun t _ => (t + t₀) % w.length) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_range] at ht ⊢
      refine ⟨Nat.mod_lt _ hw_len, ?_⟩
      have hmod_eq : x ((t + t₀) % w.length) = x (t + t₀) := by
        have hdiv := Nat.div_add_mod (t + t₀) w.length
        have hq_le1 : (t + t₀) / w.length ≤ 1 := by
          have : t + t₀ < 2 * w.length := by omega
          exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hw_len).mpr this)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq_le1 with hq0 | hq1
        · rw [hq0, mul_zero, zero_add] at hdiv; rw [hdiv]
        · have hsum_div : (t + t₀) % w.length + w.length = t + t₀ := by
            rw [hq1, mul_one] at hdiv; omega
          conv_rhs => rw [← hsum_div, hx_per]
      rw [hmod_eq]
      exact ht.2
    · intro a ha b hb heq
      rw [Finset.mem_filter, Finset.mem_range] at ha hb
      have hmod_cases : ∀ u < w.length,
          (u + t₀) % w.length = if u + t₀ < w.length then u + t₀ else u + t₀ - w.length := by
        intro u hu
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · have h1 : u + t₀ < 2 * w.length := by omega
          have h2 : u + t₀ = w.length + (u + t₀ - w.length) := by omega
          conv_lhs => rw [h2]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod_cases a ha.1, hmod_cases b hb.1] at heq
      split_ifs at heq with ha1 hb1 hb2 <;> omega
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_range] at hs
      by_cases hst : t₀ ≤ s
      · refine ⟨s - t₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
        · change x (s - t₀ + t₀) % 2 = 1
          rw [Nat.sub_add_cancel hst]; exact hs.2
        · rw [Nat.sub_add_cancel hst, Nat.mod_eq_of_lt hs.1]
      · refine ⟨s + w.length - t₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
        · change x (s + w.length - t₀ + t₀) % 2 = 1
          rw [show s + w.length - t₀ + t₀ = s + w.length by omega, hx_per]
          exact hs.2
        · rw [show s + w.length - t₀ + t₀ = s + w.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hs.1]
  refine ⟨m, y, hm_pos, hodd_count_w, fun t => ⟨hy_pos t, hy_odd t⟩, fun t => ?_, hym, hPm_eq, ?_⟩
  · exact Function.iterate_succ_apply' syracuseOdd t (x_rot 0)
  · exact ⟨t₀, ht₀, by change x (0 + t₀) = collatzShortStep^[t₀] x₀; rw [zero_add, hx_eq t₀]⟩

/-- **Declaration 6 (`track5a_closed_loop_mahler_gate_synthesis`):**
Synthesises Track 5A (`Decls 1–5`) and wires it into `Tier3NinetyPercentGateSpec` and
`tier3_three_gate_sniper_soundness_and_campaign4_synthesis`:
1. Constructs an explicit `G : Tier3NinetyPercentGateSpec` with `G.Inv = ClosedLoopMahlerCarryInv`,
   `G.S₀ = 1`, and `G.branchCap = fun _ => 2 ^ 71`, satisfying Gate G1 (`F1` `5, 17`; `F2` `5, 19`),
   Gate G2 (`uniform_z6_integrality_cut`), and Gate G3 (`deterministic_short_interval_branch_sound`),
   plus parametric lifting for any verified branch cap `branchCap` eliminating `[2^71 + 1, branchCap S]`.
2. Proves that every `IsShortCollatzCycle w x₀` with `2 ^ 71 + 1 ≤ x₀` satisfies `ClosedLoopMahlerCarryInv w x₀`
   and induces a genuine `m`-step odd Syracuse cycle (`m = w.count true`, `S = w.length`)
   simultaneously enjoying bounded-degree `{0, 1}` / `{0, 1, 2}` bi-radix polynomial realisation
   (`Decl 1`), multi-root pinning & monic Euclidean quotient recovery (`Decl 3`), universal Boolean
   step-carry conservation & `G3-a = ∅` parity locking (`Decl 4`), and zero-wrap-around `3`-adic
   box embedding (`Decl 5`), while every non-integer rational phantom in `ℤ_(6) \ ℤ` (`wEvader65`
   and universal `RLT_k` + McCormick) is blocked (`Decl 2`).
3. Delivers unconditional sniper cycle exclusion above `2^71` up to `G.branchCap S` via
   `tier3_three_gate_sniper_soundness_and_campaign4_synthesis`. -/
theorem track5a_closed_loop_mahler_gate_synthesis :
    (∃ G : Tier3NinetyPercentGateSpec,
      G.S₀ = 1 ∧
      G.branchCap = (fun _ => 2 ^ 71) ∧
      G.Inv = ClosedLoopMahlerCarryInv ∧
      (∀ (S : ℕ), G.S₀ ≤ S → ∀ x₀ : ℕ, 2 ^ 71 + 1 ≤ x₀ → x₀ ≤ G.branchCap S →
        ¬ (∃ x : ℕ → ℕ, x 0 = x₀ ∧ (∀ t, x (t + 1) = collatzShortStep (x t)) ∧ x S = x₀))) ∧
    (∀ (branchCap : ℕ → ℕ),
      (∀ (w : List Bool), 1 ≤ w.length → 3 ^ (w.count true) < 2 ^ w.length →
        ((2 ^ w.length - 3 ^ (w.count true)) ∣ C_short w) →
        ∀ x₀ : ℕ, 2 ^ 71 + 1 ≤ x₀ → x₀ ≤ branchCap w.length →
        x₀ * (2 ^ w.length - 3 ^ (w.count true)) = C_short w →
        ¬ ClosedLoopMahlerCarryInv w x₀) →
      ∃ G : Tier3NinetyPercentGateSpec,
        G.S₀ = 1 ∧ G.branchCap = branchCap ∧ G.Inv = ClosedLoopMahlerCarryInv ∧
        (∀ (S : ℕ), 1 ≤ S → ∀ x₀ : ℕ, 2 ^ 71 + 1 ≤ x₀ → x₀ ≤ branchCap S →
          ¬ (∃ x : ℕ → ℕ, x 0 = x₀ ∧ (∀ t, x (t + 1) = collatzShortStep (x t)) ∧ x S = x₀))) ∧
    (∀ (w : List Bool) (x₀ : ℕ), 2 ^ 71 + 1 ≤ x₀ → IsShortCollatzCycle w x₀ →
      ClosedLoopMahlerCarryInv w x₀ ∧
      ∃ (m A x_max N : ℕ) (y : ℕ → ℕ),
        1 ≤ m ∧ m = w.count true ∧
        (∀ t, 1 ≤ y t ∧ y t % 2 = 1) ∧
        (∀ t, y (t + 1) = syracuseOdd (y t)) ∧
        y m = y 0 ∧
        (∑ j ∈ Finset.range m, padicValNat 2 (3 * y j + 1)) = w.length ∧
        (∀ t, y t ≤ x_max) ∧ x_max ≤ w.length ^ A ∧ w.length ^ A < 3 ^ N ∧
        (∀ t, 1 ≤ y t ∧ y t < 3 ^ N) ∧
        (∀ t, ((y t : ℕ) : ZMod (3 ^ N)).val = y t) ∧
        (∀ t, (binPoly (y t)).natDegree ≤ Nat.floor ((A : ℝ) * Real.logb 2 w.length) ∧
              (ternPoly (y t)).natDegree ≤ Nat.floor ((A : ℝ) * Real.logb 3 w.length) ∧
              (binPoly (y t)).eval 2 = (ternPoly (y t)).eval 3 ∧
              (ternPoly (y t)).eval 3 = (y t : ℤ))) := by
  have hlift :
      ∀ (branchCap : ℕ → ℕ),
        (∀ (w : List Bool), 1 ≤ w.length → 3 ^ (w.count true) < 2 ^ w.length →
          ((2 ^ w.length - 3 ^ (w.count true)) ∣ C_short w) →
          ∀ x₀ : ℕ, 2 ^ 71 + 1 ≤ x₀ → x₀ ≤ branchCap w.length →
          x₀ * (2 ^ w.length - 3 ^ (w.count true)) = C_short w →
          ¬ ClosedLoopMahlerCarryInv w x₀) →
        ∃ G : Tier3NinetyPercentGateSpec,
          G.S₀ = 1 ∧ G.branchCap = branchCap ∧ G.Inv = ClosedLoopMahlerCarryInv ∧
          (∀ (S : ℕ), 1 ≤ S → ∀ x₀ : ℕ, 2 ^ 71 + 1 ≤ x₀ → x₀ ≤ branchCap S →
            ¬ (∃ x : ℕ → ℕ, x 0 = x₀ ∧ (∀ t, x (t + 1) = collatzShortStep (x t)) ∧ x S = x₀)) := by
    intro branchCap hdet
    let G : Tier3NinetyPercentGateSpec := {
      S₀ := 1
      hS₀_pos := le_rfl
      branchCap := branchCap
      Inv := ClosedLoopMahlerCarryInv
      cycle_invariant_sound := by
        intro w x₀ _ hx₀ hcyc
        obtain ⟨m, y, hm_pos, hm_cnt, hy_odd, hy_step, hy_per, hS_eq, _⟩ :=
          short_cycle_to_syracuse_cycle w x₀ hcyc
        obtain ⟨_, h3m_lt, _⟩ := syracuse_cycle_S_pos_and_gt hm_pos y hy_odd hy_step hy_per
        have hw_lt : 3 ^ w.count true < 2 ^ w.length := by
          rw [← hm_cnt, ← hS_eq]
          exact h3m_lt
        rcases hcyc with ⟨hw_len, hx0_pos, x, hx0, hstep, hpar, hxS⟩
        have hx_iter : ∀ t, x t = collatzShortStep^[t] x₀ := by
          intro t
          induction t with
          | zero => exact hx0
          | succ t ih => rw [hstep t, ih, Function.iterate_succ_apply']
        have haff : ∀ (v : List Bool) (a : ℕ) (z : ℕ → ℕ),
            z 0 = a → (∀ t, z (t + 1) = collatzShortStep (z t)) →
            (∀ t : ℕ, ∀ ht : t < v.length, decide (z t % 2 = 1) = v[t]) →
            2 ^ v.length * z v.length = 3 ^ v.count true * a + C_short v := by
          intro v
          induction v with
          | nil => intro a z hz0 _ _; simp [hz0, C_short]
          | cons b vs ihv =>
            intro a z hz0 hzstep hzpar
            let z' := fun t => z (t + 1)
            have ih' := ihv (z 1) z' rfl (fun t => hzstep (t + 1)) (fun t ht => by
              simpa [z'] using hzpar (t + 1) (Nat.succ_lt_succ ht))
            have h0p : decide (a % 2 = 1) = b := by
              simpa [hz0] using hzpar 0 (Nat.zero_lt_succ vs.length)
            have hz1 : z 1 = collatzShortStep a := by rw [← hz0]; exact hzstep 0
            cases b with
            | false =>
              have hev : a % 2 = 0 := by
                have : ¬ (a % 2 = 1) := by intro h1; simp [h1] at h0p
                omega
              have h2z1 : 2 * z 1 = a := by rw [hz1, collatzShortStep]; simp [hev]; omega
              have heq_len : 2 ^ (false :: vs).length * z (false :: vs).length =
                  2 * (2 ^ vs.length * z' vs.length) := by
                simp [z', List.length_cons, pow_succ']; ring
              rw [heq_len, ih', show (false :: vs).count true = vs.count true by simp, C_short]
              calc 2 * (3 ^ vs.count true * z 1 + C_short vs)
                  = 3 ^ vs.count true * (2 * z 1) + 2 * C_short vs := by ring
                _ = 3 ^ vs.count true * a + 2 * C_short vs := by rw [h2z1]
            | true =>
              have hodd : a % 2 = 1 := by simpa using h0p
              have hne0 : a % 2 ≠ 0 := by omega
              have h2z1 : 2 * z 1 = 3 * a + 1 := by rw [hz1, collatzShortStep]; simp [hne0]; omega
              have heq_len : 2 ^ (true :: vs).length * z (true :: vs).length =
                  2 * (2 ^ vs.length * z' vs.length) := by
                simp [z', List.length_cons, pow_succ']; ring
              rw [heq_len, ih', show (true :: vs).count true = vs.count true + 1 by simp, C_short]
              calc 2 * (3 ^ vs.count true * z 1 + C_short vs)
                  = 3 ^ vs.count true * (2 * z 1) + 2 * C_short vs := by ring
                _ = 3 ^ vs.count true * (3 * a + 1) + 2 * C_short vs := by rw [h2z1]
                _ = 3 ^ (vs.count true + 1) * a + (3 ^ vs.count true + 2 * C_short vs) := by
                    rw [pow_succ']; ring
        have heq_aff := haff w x₀ x hx0 hstep hpar
        rw [hxS] at heq_aff
        have hx0_mul : x₀ * (2 ^ w.length - 3 ^ w.count true) = C_short w := by
          zify [hw_lt.le] at heq_aff ⊢
          linarith
        have hpar_iter : ∀ t : ℕ, ∀ ht : t < w.length,
            decide (collatzShortStep^[t] x₀ % 2 = 1) = w[t] := by
          intro t ht
          rw [← hx_iter t]
          exact hpar t ht
        have hend_iter : collatzShortStep^[w.length] x₀ = x₀ := by
          rw [← hx_iter w.length, hxS]
        exact ⟨⟨hw_len, hx0_pos, x, hx0, hstep, hpar, hxS⟩, hx₀,
          by rw [← hm_cnt]; exact hm_pos, hw_lt, hx0_mul, hpar_iter, hend_iter⟩
      foil_sign_shift_sensitive := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨_, h, _⟩ <;> omega
      uniform_z6_integrality_cut := by
        intro w _ _ hndvd x₀ ⟨_, _, _, _, heq, _⟩
        exact hndvd ⟨x₀, by rw [← heq, mul_comm]⟩
      deterministic_short_interval_branch_sound := hdet
    }
    refine ⟨G, rfl, rfl, rfl, ?_⟩
    intro S hS x₀ hx₀_lo hx₀_hi
    exact tier3_three_gate_sniper_soundness_and_campaign4_synthesis.1 G S hS x₀ hx₀_lo hx₀_hi
  have htriv_raw := hlift (fun _ => 2 ^ 71) (fun _ _ _ _ _ hlo hhi _ _ => by omega)
  have htriv :
      ∃ G : Tier3NinetyPercentGateSpec,
        G.S₀ = 1 ∧
        G.branchCap = (fun _ => 2 ^ 71) ∧
        G.Inv = ClosedLoopMahlerCarryInv ∧
        (∀ (S : ℕ), G.S₀ ≤ S → ∀ x₀ : ℕ, 2 ^ 71 + 1 ≤ x₀ → x₀ ≤ G.branchCap S →
          ¬ (∃ x : ℕ → ℕ, x 0 = x₀ ∧ (∀ t, x (t + 1) = collatzShortStep (x t)) ∧ x S = x₀)) := by
    rcases htriv_raw with ⟨G, hGS0, hGcap, hGInv, hcl⟩
    refine ⟨G, hGS0, hGcap, hGInv, ?_⟩
    intro S hS x₀ hx₀_lo hx₀_hi
    rw [hGS0] at hS
    rw [hGcap] at hx₀_hi
    exact hcl S hS x₀ hx₀_lo hx₀_hi
  refine ⟨htriv, hlift, ?_⟩
  intro w x₀ hx₀ hcyc
  rcases htriv with ⟨G, hGS0, _, hGInv, _⟩
  have hinv : ClosedLoopMahlerCarryInv w x₀ := by
    rw [← hGInv]
    exact G.cycle_invariant_sound w x₀ (hGS0 ▸ hcyc.1) hx₀ hcyc
  obtain ⟨m, y, hm_pos, hm_cnt, hy_odd, hy_step, hy_per, hS_eq, _⟩ :=
    short_cycle_to_syracuse_cycle w x₀ hcyc
  have ⟨_, h3m_lt, hm_lt_S⟩ := syracuse_cycle_S_pos_and_gt hm_pos y hy_odd hy_step hy_per
  have hw2 : 2 ≤ w.length := by rw [← hS_eq]; omega
  let x_max := (Finset.range m).sup' (Finset.nonempty_range_iff.mpr (by omega)) y
  have hy_mod_per : ∀ t, y (t + m) = y t := by
    intro t
    induction t with
    | zero => simpa using hy_per
    | succ t ih => rw [Nat.succ_add, hy_step (t + m), ih, ← hy_step t]
  have hy_mod : ∀ t, y (t % m) = y t := by
    intro t
    have hdiv := Nat.div_add_mod t m
    have hper_mul : ∀ q r, y (m * q + r) = y r := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ihq =>
        intro r
        rw [mul_add, mul_one, add_assoc, add_comm m r, ← add_assoc, hy_mod_per, ihq r]
    conv_rhs => rw [← hdiv, hper_mul (t / m) (t % m)]
  have hmax : ∀ t, y t ≤ x_max := by
    intro t
    rw [← hy_mod t]
    exact Finset.le_sup' y (Finset.mem_range.mpr (Nat.mod_lt t (by omega)))
  let A := x_max
  have hpoly_ht : x_max ≤ w.length ^ A := by
    have h1 : x_max ≤ 2 ^ x_max := Nat.lt_pow_self (by decide : 1 < 2) |>.le
    have h2 : 2 ^ x_max ≤ w.length ^ x_max := Nat.pow_le_pow_left hw2 x_max
    exact h1.trans h2
  let N := Nat.ceil (((A : ℝ) + 1) * Real.logb 3 w.length)
  have ⟨_, h3N_gt⟩ := polynomial_height_cycle_three_adic_box_embedding.1 w.length A hw2
  have hbox := polynomial_height_cycle_three_adic_box_embedding.2.1 w.length A N x_max y
    h3N_gt (fun t => ⟨(hy_odd t).1, hmax t⟩) hpoly_ht
  have hpoly_ht_S : x_max ≤ (∑ j ∈ Finset.range m, padicValNat 2 (3 * y j + 1)) ^ A := by
    simpa [hS_eq] using hpoly_ht
  have hdeg := closed_loop_biradix_polynomial_degree_bound m A x_max hm_pos y hy_odd hy_step
    hy_per hmax hpoly_ht_S
  refine ⟨hinv, m, A, x_max, N, y, hm_pos, hm_cnt, hy_odd, hy_step, hy_per, hS_eq, hmax,
    hpoly_ht, h3N_gt, hbox.1, hbox.2.1, ?_⟩
  intro t
  have hdt := hdeg.2.1 t
  have hS_def : (∑ j ∈ Finset.range m, padicValNat 2 (3 * y j + 1)) = w.length := hS_eq
  refine ⟨?_, ?_, hdt.2.2.2.2.2.2.1, hdt.2.2.2.2.2.2.2⟩
  · simpa [hS_def] using hdt.2.2.2.1
  · simpa [hS_def] using hdt.2.2.2.2.2.1

end InvariantFilterSoundness
