/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracusePrimitiveCosetExtremalBase
import CollatzAnalytic.TwinRootElementaryBoundsBase
import Mathlib.Tactic

/-!
# Syracuse Primitive Operator Norm, Extremal Attainment, and Multi-Foils (`SB #752` Core)

Builds on `SyracusePrimitiveCosetExtremalBase` (importing
`SyracusePrimitiveAliasingAndCosetBase`, `SyracusePrimitiveHadamardAndPostnikovBase`, and
`SyracusePrimitiveCharactersBase`) to prove:
- Theorem A3 universal finite-`M` 1-step operator norm bound `‖T_α f‖₂² ≤ σ_+(α)² ‖f‖₂²`,
- Exact finite-`M` coset-`1` extremal witness `f = G_M^* w` achieving `cosetMaxEig(π / 3^M, z)`
  and asymptotic convergence `→ σ_+(α)`,
- Multi-foil separation and non-vacuity witnesses (`3x + 1`, `3x + 5`, `3x - 1`, `5x + 1`
  including `cTwoP 5 (twinRootS 5) > 1` and literal integer cycles),
- Principal exported bundle `sb752_syracuse_primitive_hadamard_postnikov_and_spectral_core`.

External attribution & scope distinction:
- Explicitly credits `JMDJYS/syracuse-fourier-energy` (23 November 2026, Lean `4.24.0`, `34` theorems,
  Theorem 1.1 primitive Fourier energy limit, Theorem 1.4 primitive Mackey tensor factorisation
  `B_d^(0) ≅ p^(-1/2) conj(A_d) ⊗ A_d` with `5/7 I ≤ H_d ≤ 9/7 I` and `‖B_d^(0)‖² ≤ 27/49`,
  Theorem 1.6 amenable Følner obstruction) and `rStation collatz_336` (`gaylord`, 2026, primitive
  Dirichlet character upper bound `|E χ(X_N)| ≤ 12 ℓ² 3^(-ℓ/2)`).
- What is specifically formalised here in `SB #752` (and extended to `p = 5` and all odd Artin
  primes in `SB #755`--`#759`) is the exact all-`M` Postnikov stationary-phase equality
  `‖G_{M, c}(m', m)‖ = 1 / (2 * 3^((M - 2) / 2))` (Complex-Hadamard flatness and column isometry
  `G_M^* G_M = 3 I`), exact finite-`M` primitive Parseval aliasing deficit, and exact 6-mode coset
  Hermitian Toeplitz operator-norm attainment `→ σ_+(α)`.

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
Zero `sorry`, zero `native_decide`, zero `maxHeartbeats`, zero `MeasureTheory`, zero `Padic`.
-/

namespace CollatzAnalytic

open Finset Complex Filter Topology
open scoped BigOperators

/-! ## Section 1: Theorem A3 Universal Finite-`M` Operator Norm Upper Bound -/

/-- Universal finite-`M` 1-step operator norm bound `‖T_α f‖₂² ≤ σ_+(α)² ‖f‖₂²`. -/
theorem syracuse_one_step_operator_norm_upper_bound
    (M : ℕ) (hM : 2 ≤ M) (c : ℤ) (hc : ¬ ((3 : ℤ) ∣ c)) {α : ℝ} (hα : 0 < α) (f : ℕ → ℂ) :
    ∑ m' ∈ primModes3Pow (M + 1),
      ‖∑ m ∈ primModes3Pow M, syracuseStepOperatorMatrix M c α m' m * f m‖ ^ 2 ≤
      sigmaPlusSq α * ∑ m ∈ primModes3Pow M, ‖f m‖ ^ 2 := by
  let y : ℕ → ℂ := fun m' => ∑ m ∈ primModes3Pow M, syracuseCouplingG M c m' m * f m
  have hfac : ∀ m', ∑ m ∈ primModes3Pow M, syracuseStepOperatorMatrix M c α m' m * f m =
      syracuseDiagLambda M m' α * y m' := fun m' => by
    unfold syracuseStepOperatorMatrix; dsimp only [y]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hfac, norm_mul, mul_pow]
  rw [primModes_coset_bijection M hM, Finset.sum_biUnion (coset_disjoint M)]
  exact (Finset.sum_le_sum fun m0 _ => coset_block_le M m0 hM c hc hα f).trans_eq <| by
    rw [← Finset.mul_sum, ← Finset.sum_biUnion (coset_disjoint M),
      ← primModes_coset_bijection M hM, col_iso_parseval M hM c hc f]; ring


/-- Exact finite-`M` coset-`1` extremal witness and asymptotic limit `→ σ_+(α)`. -/
theorem syracuse_one_step_operator_norm_exact_attainment_and_tendsto {α : ℝ} (hα : 0 < α) :
    (∀ M : ℕ, 2 ≤ M → ∀ c : ℤ, ¬ ((3 : ℤ) ∣ c) →
      ∃ f : ℕ → ℂ, (0 < ∑ m ∈ primModes3Pow M, ‖f m‖ ^ 2) ∧
        (∑ m' ∈ primModes3Pow (M + 1),
          ‖∑ m ∈ primModes3Pow M, syracuseStepOperatorMatrix M c α m' m * f m‖ ^ 2 =
          cosetMaxEig (Real.pi / (3 ^ M : ℝ)) ((2 : ℝ) ^ (-α)) *
            ∑ m ∈ primModes3Pow M, ‖f m‖ ^ 2)) ∧
    Tendsto (fun M : ℕ => Real.sqrt (cosetMaxEig (Real.pi / (3 ^ M : ℝ)) ((2 : ℝ) ^ (-α))))
      atTop (nhds (sigmaPlus α)) := by
  refine ⟨fun M hM c hc => ?_, ?_⟩
  · have hpos : 0 < 3 ^ (M - 1) := by positivity
    have h1lt := pow3_pred_gt1 M hM
    let a : ℕ → ℝ := fun r => (‖syracuseDiagLambda M (1 + r * 3 ^ (M - 1)) α‖ ^ 2 +
      ‖syracuseDiagLambda M (1 + (r + 3) * 3 ^ (M - 1)) α‖ ^ 2) / 2
    set b : ℂ := ((a 0 : ℂ) + (a 1 : ℂ) * omega3 + (a 2 : ℂ) * omega3 ^ 2) / 3
    set v₂ : ℂ := if b = 0 then 1 else starRingEnd ℂ b / (‖b‖ : ℂ)
    have hv₂_n : ‖v₂‖ = 1 := by
      dsimp only [v₂]; split_ifs with hb
      · simp
      · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (norm_pos_iff.mpr hb), div_self (norm_ne_zero_iff.mpr hb)]
    have hv₂_b : (v₂ * b).re = ‖b‖ := by
      dsimp only [v₂]; split_ifs with hb
      · simp [hb]
      · rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ b) b, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, show ((‖b‖ ^ 2 : ℝ) : ℂ) / (‖b‖ : ℂ) = ((‖b‖ : ℝ) : ℂ) by
            rw [Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hb)],
          Complex.ofReal_re]
    let wv : ℕ → ℂ := fun m' =>
      if m' % 3 ^ (M - 1) = 1 then
        starRingEnd ℂ (chi3Pow (M + 1) m' (c.emod (3 ^ (M + 1) : ℤ)).toNat) *
          (omega3 ^ (m' / 3 ^ (M - 1)) + v₂ * omega3 ^ (2 * (m' / 3 ^ (M - 1))))
      else 0
    let f : ℕ → ℂ := fun m =>
      ∑ m' ∈ primModes3Pow (M + 1), starRingEnd ℂ (syracuseCouplingG M c m' m) * wv m'
    have hGf := coset1_exact_eval M hM c hc v₂
    have hw_nsq : ∀ r : ℕ, ‖wv (1 + r * 3 ^ (M - 1))‖ ^ 2 = 2 + 2 * (v₂ * omega3 ^ r).re := fun r => by
      dsimp only [wv]; rw [ite_eq_left (by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1lt]),
        norm_mul, Complex.norm_conj, norm_chi3Pow, one_mul,
        show (1 + r * 3 ^ (M - 1)) / 3 ^ (M - 1) = r by
          rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt h1lt, zero_add]]
      have hre := congrArg Complex.re (show ((‖omega3 ^ r + v₂ * omega3 ^ (2 * r)‖ ^ 2 : ℝ) : ℂ) =
          (2 : ℂ) + v₂ * omega3 ^ r + starRingEnd ℂ (v₂ * omega3 ^ r) by
        have h1 : starRingEnd ℂ (omega3 ^ r) * omega3 ^ r = 1 := by
          rw [← c_norm_sq_eq, omega3_pow_norm]; norm_num
        have h2 : starRingEnd ℂ (omega3 ^ (2 * r)) * omega3 ^ (2 * r) = 1 := by
          rw [← c_norm_sq_eq, omega3_pow_norm]; norm_num
        have h3 : starRingEnd ℂ v₂ * v₂ = 1 := by rw [← c_norm_sq_eq, hv₂_n]; norm_num
        have h4 : starRingEnd ℂ (omega3 ^ r) * omega3 ^ (2 * r) = omega3 ^ r := by
          rw [map_pow, omega3_conj, ← pow_mul, ← pow_add,
            show 2 * r + 2 * r = 3 * r + r by ring, pow_add, pow_mul, omega3_cube, one_pow, one_mul]
        have h5 : starRingEnd ℂ v₂ * starRingEnd ℂ (omega3 ^ (2 * r)) * omega3 ^ r =
            starRingEnd ℂ (v₂ * omega3 ^ r) := by
          rw [map_mul, mul_assoc, show starRingEnd ℂ (omega3 ^ (2 * r)) * omega3 ^ r =
              starRingEnd ℂ (omega3 ^ r) by
            simpa [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm] using
              congrArg (starRingEnd ℂ) h4]
        rw [c_norm_sq_eq, map_add, map_mul,
          show (starRingEnd ℂ (omega3 ^ r) + starRingEnd ℂ v₂ * starRingEnd ℂ (omega3 ^ (2 * r))) *
              (omega3 ^ r + v₂ * omega3 ^ (2 * r)) =
            starRingEnd ℂ (omega3 ^ r) * omega3 ^ r +
              (starRingEnd ℂ v₂ * v₂) * (starRingEnd ℂ (omega3 ^ (2 * r)) * omega3 ^ (2 * r)) +
              v₂ * (starRingEnd ℂ (omega3 ^ r) * omega3 ^ (2 * r)) +
              starRingEnd ℂ v₂ * starRingEnd ℂ (omega3 ^ (2 * r)) * omega3 ^ r by ring,
          h1, h2, h3, h4, h5]; ring)
      simp only [Complex.ofReal_re, Complex.add_re, Complex.conj_re, Complex.re_ofNat] at hre; linarith
    have hw_sum : ∑ m' ∈ primModes3Pow (M + 1), ‖wv m'‖ ^ 2 = 12 := by
      rw [show ∑ m' ∈ primModes3Pow (M + 1), ‖wv m'‖ ^ 2 =
          ∑ m' ∈ (primModes3Pow (M + 1)).filter (fun m' => m' % 3 ^ (M - 1) = 1), ‖wv m'‖ ^ 2 by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun m' _ => by
          by_cases h : m' % 3 ^ (M - 1) = 1 <;> simp [h, wv],
        coset1_filt M hM, Finset.sum_image (fun x _ y _ h =>
          Nat.eq_of_mul_eq_mul_right hpos (Nat.add_left_cancel h))]
      simp_rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hw_nsq]
      have hre0 := congrArg Complex.re (show v₂ + v₂ * omega3 + v₂ * omega3 ^ 2 = 0 by
        linear_combination v₂ * omega3_sum_zero)
      rw [omega3_cube, show omega3 ^ 4 = omega3 by
          rw [show 4 = 3 + 1 by decide, pow_add, omega3_cube, one_mul, pow_one],
        show omega3 ^ 5 = omega3 ^ 2 by rw [show 5 = 3 + 2 by decide, pow_add, omega3_cube, one_mul]]
      simp only [pow_zero, pow_one, mul_one, Complex.add_re, Complex.zero_re] at hre0 ⊢; linarith
    have hf_norm : 3 * ∑ m ∈ primModes3Pow M, ‖f m‖ ^ 2 = 108 := by
      rw [← col_iso_parseval M hM c hc f,
        Finset.sum_congr rfl fun m' hm' => by
          rw [hGf m' hm', norm_mul, mul_pow, show ‖(3 : ℂ)‖ = 3 by norm_num],
        ← Finset.mul_sum, hw_sum]; norm_num
    refine ⟨f, by linarith, ?_⟩
    have hlam_sum : ∑ m' ∈ primModes3Pow (M + 1), ‖syracuseDiagLambda M m' α‖ ^ 2 * ‖wv m'‖ ^ 2 =
        12 * ((a 0 + a 1 + a 2) / 3 + ‖b‖) := by
      rw [show ∑ m' ∈ primModes3Pow (M + 1), ‖syracuseDiagLambda M m' α‖ ^ 2 * ‖wv m'‖ ^ 2 =
          ∑ m' ∈ (primModes3Pow (M + 1)).filter (fun m' => m' % 3 ^ (M - 1) = 1),
            ‖syracuseDiagLambda M m' α‖ ^ 2 * ‖wv m'‖ ^ 2 by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun m' _ => by
          by_cases h : m' % 3 ^ (M - 1) = 1 <;> simp [h, wv],
        coset1_filt M hM, Finset.sum_image (fun x _ y _ h =>
          Nat.eq_of_mul_eq_mul_right hpos (Nat.add_left_cancel h))]
      simp_rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hw_nsq]
      rw [omega3_cube, show omega3 ^ 4 = omega3 by
          rw [show 4 = 3 + 1 by decide, pow_add, omega3_cube, one_mul, pow_one],
        show omega3 ^ 5 = omega3 ^ 2 by rw [show 5 = 3 + 2 by decide, pow_add, omega3_cube, one_mul]]
      have hre_b : v₂.re * a 0 + (v₂ * omega3).re * a 1 +
          (v₂ * omega3 ^ 2).re * a 2 = 3 * (v₂ * b).re := by
        have := congrArg Complex.re (show v₂ * (a 0 : ℂ) +
          (v₂ * omega3) * (a 1 : ℂ) + (v₂ * omega3 ^ 2) * (a 2 : ℂ) = 3 * (v₂ * b) by
          dsimp only [b]; ring)
        simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using this
      rw [hv₂_b] at hre_b; simp only [pow_zero, pow_one, mul_one] at hre_b ⊢
      dsimp only [a] at hre_b ⊢; linarith
    have hdb := coset_a_eq_and_bound M 1 hM hα; dsimp only at hdb
    rw [Finset.sum_congr rfl fun m' hm' =>
        show ‖∑ m ∈ primModes3Pow M, syracuseStepOperatorMatrix M c α m' m * f m‖ ^ 2 =
          9 * (‖syracuseDiagLambda M m' α‖ ^ 2 * ‖wv m'‖ ^ 2) by
      rw [show ∑ m ∈ primModes3Pow M, syracuseStepOperatorMatrix M c α m' m * f m =
          syracuseDiagLambda M m' α * (∑ m ∈ primModes3Pow M, syracuseCouplingG M c m' m * f m) by
        unfold syracuseStepOperatorMatrix; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring,
        hGf m' hm', norm_mul, norm_mul, mul_pow, mul_pow, show ‖(3 : ℂ)‖ = 3 by norm_num]; ring,
      ← Finset.mul_sum, hlam_sum,
      show (a 0 + a 1 + a 2) / 3 + ‖b‖ =
        cosetMaxEig (Real.pi / (3 ^ M : ℝ)) ((2 : ℝ) ^ (-α)) / 3 by
      have hth : Real.pi * ((1 : ℕ) : ℝ) / ((3 ^ M : ℕ) : ℝ) = Real.pi / (3 ^ M : ℝ) := by
        push_cast; ring
      rw [hth] at hdb
      exact hdb]
    rw [show ∑ m ∈ primModes3Pow M, ‖f m‖ ^ 2 = 36 by linarith]; ring
  · set z : ℝ := (2 : ℝ) ^ (-α); have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
    have hθ : Tendsto (fun M : ℕ => Real.pi / (3 ^ M : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3))
    have hcont : Continuous (fun θ : ℝ => cosetMaxEig θ z) := by
      unfold cosetMaxEig
      have hden_ne : ∀ θ : ℝ, ‖1 - ((z : ℂ) ^ 2 * Complex.exp (2 * Complex.I * θ)) ^ 3‖ ^ 2 ≠ 0 :=
        fun θ => by
          have hge : 1 - z ^ 6 ≤ ‖1 - ((z : ℂ) ^ 2 * Complex.exp (2 * Complex.I * θ)) ^ 3‖ := by
            have h1 := norm_sub_norm_le (1 : ℂ) (((z : ℂ) ^ 2 * Complex.exp (2 * Complex.I * θ)) ^ 3)
            rw [norm_one, norm_pow, norm_mul,
              show (2 : ℂ) * Complex.I * θ = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one,
              show (z : ℂ) ^ 2 = ((z ^ 2 : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
            have : (z ^ 2) ^ 3 = z ^ 6 := by ring
            have heq_t : ((z ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) =
                (z : ℂ) ^ 2 * Complex.exp (2 * Complex.I * θ) := by push_cast; ring_nf
            rw [heq_t] at h1; linarith
          have hpos6 : 0 < 1 - z ^ 6 := sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (by decide))
          exact pow_ne_zero 2 (lt_of_lt_of_le hpos6 hge).ne'
      have hu_c : Continuous (fun θ : ℝ => (z : ℂ) ^ 2 * Complex.exp (2 * Complex.I * θ)) :=
        continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      have hub_c : Continuous (fun θ : ℝ => (z : ℂ) ^ 2 * Complex.exp (-2 * Complex.I * θ)) :=
        continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      exact (continuous_const.mul (continuous_const.add
        ((hu_c.mul continuous_const).add ((hub_c.pow 2).mul continuous_const)).norm)).div
        (((continuous_const.sub (hu_c.pow 3)).norm).pow 2) hden_ne
    have h0 := (syracuse_coset_max_eig_le_sigma_plus_sq 0 hα).2
    have hlim := (Real.continuous_sqrt.comp hcont).continuousAt.tendsto.comp hθ
    change Tendsto (fun M : ℕ => Real.sqrt (cosetMaxEig (Real.pi / (3 ^ M : ℝ)) ((2 : ℝ) ^ (-α))))
      atTop (nhds (Real.sqrt (cosetMaxEig 0 ((2 : ℝ) ^ (-α))))) at hlim
    rwa [h0] at hlim

/-! ## Section 4: Multi-Foil Non-Vacuity & Principal Exported Bundle -/

private def collatzStep (a c : ℤ) (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else a * x + c

private lemma twinRootS_five_gt_three_fifths :
    (3 : ℝ) / 5 < CollatzAnalytic.TwinRootElementaryBoundsBase.twinRootS 5 := by
  have hs := CollatzAnalytic.TwinRootElementaryBoundsBase.twinRoot_spec (p := 5) (by decide)
  set s := CollatzAnalytic.TwinRootElementaryBoundsBase.twinRootS 5
  let φ : ℝ → ℝ := fun x => Real.log ((2 : ℝ) ^ x - 1) + (1 - x) * Real.log 5
  let dφ : ℝ → ℝ := fun x => ((2 : ℝ) ^ x / ((2 : ℝ) ^ x - 1)) * Real.log 2 - Real.log 5
  have hphi_s : φ s = 0 := by
    dsimp [φ]; rw [hs.2.2.1, Nat.cast_ofNat, Real.log_rpow (by norm_num : (0 : ℝ) < 5)]; ring
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt φ (dφ x) x := fun x hx => by
    have h2x : 0 < (2 : ℝ) ^ x - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hx)
    have hpow : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ t - 1) ((2 : ℝ) ^ x * Real.log 2) x := by
      have h' : HasDerivAt (fun t : ℝ => Real.exp (Real.log 2 * t) - 1)
          (Real.exp (Real.log 2 * x) * Real.log 2) x := by
        simpa using ((Real.hasDerivAt_exp (Real.log 2 * x)).comp x
          (by simpa using (hasDerivAt_id x).const_mul (Real.log 2))).sub_const 1
      have hfeq : (fun t : ℝ => Real.exp (Real.log 2 * t) - 1) = (fun t : ℝ => (2 : ℝ) ^ t - 1) :=
        funext fun t => by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      rwa [hfeq, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h'
    exact ((hpow.log h2x.ne').fun_add (by
      simpa using ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).mul_const (Real.log 5))).congr_deriv
      (by dsimp [dφ]; ring)
  have hanti : ∀ {x y : ℝ}, 0 < x → x < y → dφ y < dφ x := fun {x y} hx hxy => by
    have hx1 := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hx
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hxy
    have hrat : (2 : ℝ) ^ y / ((2 : ℝ) ^ y - 1) < (2 : ℝ) ^ x / ((2 : ℝ) ^ x - 1) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    dsimp [dφ]; nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have h2lt : (2 : ℝ) ^ ((3 : ℝ) / 5) < 1516 / 1000 := by
    by_contra h; push Not at h
    have := pow_le_pow_left₀ (by norm_num) h 5
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((3 : ℝ) / 5)) 5,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at this; norm_num at this
  have h5lt : (5 : ℝ) ^ ((2 : ℝ) / 5) < 1904 / 1000 := by
    by_contra h; push Not at h
    have := pow_le_pow_left₀ (by norm_num) h 5
    rw [← Real.rpow_natCast ((5 : ℝ) ^ ((2 : ℝ) / 5)) 5,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)] at this; norm_num at this
  have h5gt : (1000 : ℝ) / 1904 < (5 : ℝ) ^ ((3 : ℝ) / 5 - 1) := by
    rw [show (3 : ℝ) / 5 - 1 = -((2 : ℝ) / 5) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5),
      lt_inv_comm₀ (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)]; linarith
  have hφ35 : φ (3 / 5) < 0 := by
    have := Real.log_lt_log (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num : (0 : ℝ) < 3 / 5)))
      (lt_trans (by linarith : (2 : ℝ) ^ ((3 : ℝ) / 5) - 1 < 1000 / 1904) h5gt)
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 5)] at this; dsimp [φ]; linarith
  by_contra hle; push Not at hle
  have hlt : s < 3 / 5 := lt_of_le_of_ne hle fun he => hφ35.ne (he ▸ hphi_s)
  obtain ⟨c1, ⟨hc1l, hc1h⟩, hd1⟩ := exists_hasDerivAt_eq_slope φ dφ hlt
    (fun z hz => (hd z (lt_of_lt_of_le hs.1 hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => hd z (lt_trans hs.1 hz.1))
  obtain ⟨c2, ⟨hc2l, _⟩, hd2⟩ := exists_hasDerivAt_eq_slope φ dφ (by norm_num : (3 : ℝ) / 5 < 1)
    (fun z hz => (hd z (lt_of_lt_of_le (by norm_num) hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => hd z (lt_trans (by norm_num) hz.1))
  rw [hphi_s, sub_zero] at hd1; rw [show φ 1 = 0 by dsimp [φ]; norm_num, zero_sub] at hd2
  linarith [hanti (lt_trans hs.1 hc1l) (lt_trans hc1h hc2l),
    hd1 ▸ div_neg_of_neg_of_pos hφ35 (sub_pos.mpr hlt), hd2 ▸ div_pos (neg_pos.mpr hφ35) (by norm_num)]

/-- Multi-foil separation and explicit non-vacuity witnesses (`3x+1`, `3x+5`, `3x-1`, `5x+1`). -/
theorem sb752_multi_foil_and_nonvacuity_witnesses :
    (cTwoP 3 1 = 1 ∧ cTwoP 5 1 = 5 / 3 ∧
      cTwoP 3 (Real.log (5 / 4) / Real.log 2) = 1 / 3 ∧
      3 * cTwoP 3 (Real.log (6 / 5) / Real.log 2) < 1 ∧
      1 < cTwoP 5 (CollatzAnalytic.TwinRootElementaryBoundsBase.twinRootS 5)) ∧
    ((collatzStep 3 1)^[3] 1 = 1 ∧ (collatzStep 3 5)^[3] 5 = 5 ∧ (collatzStep 3 5)^[4] 1 = 1 ∧
      (collatzStep 3 (-1))^[5] 5 = 5 ∧ (collatzStep 3 (-1))^[18] 17 = 17 ∧
      (collatzStep 5 1)^[10] 13 = 13) ∧
    ((∃ m ∈ primModes3Pow 2, ∃ m' ∈ primModes3Pow 3,
        ‖syracuseCouplingG 2 1 m' m‖ = 1 / 2 ∧ ‖syracuseCouplingG 2 5 m' m‖ = 1 / 2 ∧
        ‖syracuseCouplingG 2 (-1) m' m‖ = 1 / 2) ∧
      (∃ m ∈ primModes3Pow 3, ∃ m' ∈ primModes3Pow 4,
        ‖syracuseCouplingG 3 1 m' m‖ = 1 / (2 * Real.sqrt 3)) ∧
      (∃ m ∈ primModes3Pow 5, ∃ m' ∈ primModes3Pow 6,
        ‖syracuseCouplingG 5 1 m' m‖ ^ 2 = 1 / 108)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2r : ∀ r : ℝ, 0 < r → (2 : ℝ) ^ (-(Real.log r / Real.log 2)) = r⁻¹ := fun r hr => by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      show Real.log 2 * -(Real.log r / Real.log 2) = -Real.log r by field_simp [hl2.ne'],
      Real.exp_neg, Real.exp_log hr]
  have hc2_5 : 1 < cTwoP 5 (CollatzAnalytic.TwinRootElementaryBoundsBase.twinRootS 5) := by
    have h2_35 : (3 : ℝ) / 2 < (2 : ℝ) ^ ((3 : ℝ) / 5) := by
      by_contra h; push Not at h
      have := pow_le_pow_left₀ (Real.rpow_pos_of_pos (by norm_num) _).le h 5
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at this; norm_num at this
    have h2s := lt_trans h2_35 (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) twinRootS_five_gt_three_fifths)
    have h2p : 0 < (2 : ℝ) ^ CollatzAnalytic.TwinRootElementaryBoundsBase.twinRootS 5 :=
      Real.rpow_pos_of_pos (by norm_num) _
    unfold cTwoP; rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), lt_div_iff₀ (by positivity)]
    field_simp [h2p.ne']; linarith
  refine ⟨⟨by unfold cTwoP; norm_num, by unfold cTwoP; norm_num,
      by unfold cTwoP; rw [h2r (5 / 4) (by norm_num)]; norm_num,
      by unfold cTwoP; rw [h2r (6 / 5) (by norm_num)]; norm_num, hc2_5⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨⟨1, by decide, 1, by decide,
        by simpa using (syracuseCouplingG_complex_hadamard_flatness 2 (by decide) 1 (by decide) 1 (by decide) 1 (by decide)).1,
        by simpa using (syracuseCouplingG_complex_hadamard_flatness 2 (by decide) 5 (by decide) 1 (by decide) 1 (by decide)).1,
        by simpa using (syracuseCouplingG_complex_hadamard_flatness 2 (by decide) (-1) (by decide) 1 (by decide) 1 (by decide)).1⟩,
     ⟨1, by decide, 1, by decide, by
        have h := (syracuseCouplingG_complex_hadamard_flatness 3 (by decide) 1 (by decide) 1 (by decide) 1 (by decide)).1
        rw [show (((3 : ℕ) : ℝ) - 2) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h; exact h⟩,
     ⟨1, by decide, 1, by decide, by
        have h := (syracuseCouplingG_complex_hadamard_flatness 5 (by decide) 1 (by decide) 1 (by decide) 1 (by decide)).2
        norm_num at h; exact h⟩⟩⟩

/-- Principal Wave 123 Milestone B1 bundle (`SB #752`): Theorems A1, A2, A3, and Multi-Foil Witnesses. -/
theorem sb752_syracuse_primitive_hadamard_postnikov_and_spectral_core :
    (∀ M : ℕ, 2 ≤ M → ∀ c : ℤ, ¬ ((3 : ℤ) ∣ c) →
      (∀ m ∈ primModes3Pow M, ∀ m' ∈ primModes3Pow (M + 1),
        ‖syracuseCouplingG M c m' m‖ = 1 / (2 * (3 : ℝ) ^ (((M : ℝ) - 2) / 2)) ∧
        ‖syracuseCouplingG M c m' m‖ ^ 2 = 1 / (4 * (3 : ℝ) ^ (M - 2))) ∧
      (∀ m₁ ∈ primModes3Pow M, ∀ m₂ ∈ primModes3Pow M,
        ∑ m' ∈ primModes3Pow (M + 1),
          starRingEnd ℂ (syracuseCouplingG M c m' m₁) * syracuseCouplingG M c m' m₂ =
        if m₁ = m₂ then 3 else 0) ∧
      (∀ m' ∈ primModes3Pow (M + 1), ∑ m ∈ primModes3Pow M, ‖syracuseCouplingG M c m' m‖ ^ 2 = 1)) ∧
    (∀ M k : ℕ, 2 ≤ M → 1 ≤ k → ∀ C : ℤ, ¬ ((3 : ℤ) ∣ C) →
      ∀ m ∈ primModes3Pow M, ∀ m' ∈ primModes3Pow (M + k),
        ‖syracuseKStepKernel M k C m' m‖ = 1 / (2 * (3 : ℝ) ^ (((M : ℝ) - 2) / 2)) ∧
        syracuseKStepKernel M k C m' m =
          chi3Pow M m (C.emod (3 ^ M : ℤ)).toNat *
            starRingEnd ℂ (chi3Pow (M + k) m' (C.emod (3 ^ (M + k) : ℤ)).toNat) *
            syracuseKStepKernel M k 1 m' m) ∧
    (∀ M : ℕ, 1 ≤ M → ∀ α : ℝ, 0 < α →
      3 * ((4 * (3 : ℝ) ^ (M - 1))⁻¹ * ∑ m' ∈ primModes3Pow (M + 1), ‖syracuseDiagLambda M m' α‖ ^ 2) =
        cTwoP 3 α * ((1 - (qM M α) ^ 2) / (1 + qM M α + (qM M α) ^ 2)) ∧
      3 * ((4 * (3 : ℝ) ^ (M - 1))⁻¹ * ∑ m' ∈ primModes3Pow (M + 1), ‖syracuseDiagLambda M m' α‖ ^ 2) - cTwoP 3 α < 0) ∧
    (∀ α : ℝ, 0 < α →
      (1 < sigmaPlus α ∧ sigmaPlus α < Real.sqrt 3) ∧
      (∀ θ₀ : ℝ, cosetMaxEig θ₀ ((2 : ℝ) ^ (-α)) ≤ sigmaPlusSq α) ∧
      cosetMaxEig 0 ((2 : ℝ) ^ (-α)) = sigmaPlusSq α ∧
      (∀ M : ℕ, 2 ≤ M → ∀ c : ℤ, ¬ ((3 : ℤ) ∣ c) → ∀ f : ℕ → ℂ,
        ∑ m' ∈ primModes3Pow (M + 1),
          ‖∑ m ∈ primModes3Pow M, syracuseStepOperatorMatrix M c α m' m * f m‖ ^ 2 ≤
          sigmaPlusSq α * ∑ m ∈ primModes3Pow M, ‖f m‖ ^ 2) ∧
      (∀ M : ℕ, 2 ≤ M → ∀ c : ℤ, ¬ ((3 : ℤ) ∣ c) →
        ∃ f : ℕ → ℂ, (0 < ∑ m ∈ primModes3Pow M, ‖f m‖ ^ 2) ∧
          ∑ m' ∈ primModes3Pow (M + 1),
            ‖∑ m ∈ primModes3Pow M, syracuseStepOperatorMatrix M c α m' m * f m‖ ^ 2 =
            cosetMaxEig (Real.pi / (3 ^ M : ℝ)) ((2 : ℝ) ^ (-α)) *
              ∑ m ∈ primModes3Pow M, ‖f m‖ ^ 2) ∧
      Tendsto (fun M : ℕ => Real.sqrt (cosetMaxEig (Real.pi / (3 ^ M : ℝ)) ((2 : ℝ) ^ (-α))))
        atTop (nhds (sigmaPlus α))) ∧
    (1 < cTwoP 5 (CollatzAnalytic.TwinRootElementaryBoundsBase.twinRootS 5) ∧
      cTwoP 3 1 = 1 ∧ cTwoP 5 1 = 5 / 3) :=
  ⟨fun M hM c hc =>
    ⟨fun m hm m' hm' => syracuseCouplingG_complex_hadamard_flatness M hM c hc m hm m' hm',
     (syracuseCouplingG_column_isometry_and_row_norm M hM c hc).1,
     (syracuseCouplingG_column_isometry_and_row_norm M hM c hc).2⟩,
   fun M k hM hk C hC m hm m' hm' => syracuseKStepKernel_flatness_and_covariance M k hM hk C hC m hm m' hm',
   fun M hM _ hα => ⟨syracuse_primitive_parseval_aliasing_exact M hM hα,
     (syracuse_primitive_aliasing_negative_bias M hM hα).2⟩,
   fun _ hα => ⟨syracuse_sigma_plus_strict_bounds hα,
     fun θ₀ => (syracuse_coset_max_eig_le_sigma_plus_sq θ₀ hα).1,
     (syracuse_coset_max_eig_le_sigma_plus_sq 0 hα).2,
     fun M hM c hc f => syracuse_one_step_operator_norm_upper_bound M hM c hc hα f,
     (syracuse_one_step_operator_norm_exact_attainment_and_tendsto hα).1,
     (syracuse_one_step_operator_norm_exact_attainment_and_tendsto hα).2⟩,
   let mf := sb752_multi_foil_and_nonvacuity_witnesses.1
   ⟨mf.2.2.2.2, mf.1, mf.2.1⟩⟩

end CollatzAnalytic

/- APAF Bioinformatics | SyracusePrimitiveHadamardAndPostnikovCore.lean | Approved | 2026-12-31 -/
