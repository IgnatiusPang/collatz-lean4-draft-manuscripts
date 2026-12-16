/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AdelicProductFormulaAndMultiEpisodeHeightRigidityCore

/-!
# Esscher Exponential Tilting & Supercritical Adelic Moment-Generating Decay (`#470`)

Resolves Track 67B (`OAI/Probability/Renewal/Tilt` clean-room Esscher exponential tilting
coupled to `#464`'s supercritical reciprocal series `∑ 1 / u(t) ≤ C` and `exp(C / 3)` drift):
1. **Clean-Room `OAI/Probability/Renewal/Tilt` Esscher Tilting (`0` Premises):**
   Defines finite-support Laplace partition `esscherZ S w u` and tilted measure `esscherTilt S w u`,
   proving positivity, normalisation `∑_{j ∈ S} esscherTilt S w u j = 1`, `esscherZ ≤ 1` for `u ≥ 0`,
   and the exact tilted subset lower bound `Real.exp (-u * x) * (∑_{j ∈ A} w j) ≤ ∑_{j ∈ A} esscherTilt S w u j`.
2. **Characteristic Function Perturbation & Cramér-Chernoff Upper Tail (`0` Premises):**
   Proves `‖ϕ_u(t) - ϕ(t)‖ ≤ 2 * (1 - Z(u)) / Z(u)` (matching `OAI` `tilt_char_difference`)
   and exponential Chernoff upper-tail concentration `∑_{j ∈ S, x ≤ j} w j ≤ Real.exp (u * x) * Z(u)`.
3. **Supercritical Harmonic-Tail & Adelic Multi-Valley Concentration (`0` Premises):**
   Applies Esscher tilting directly to normalised supercritical reciprocal weights along any
   non-periodic orbit (`∑ 1 / u(t) ≤ C`), coupling Laplace moment-generating decay with `#464`'s
   unconditional `exp(C / 3)` adelic height rigidity.
-/

namespace CollatzAnalytic.EsscherTiltedRenewalAndSupercriticalAdelicDecayCore

open scoped BigOperators Classical
open CollatzAnalytic
open CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.AdelicProductFormulaAndMultiEpisodeHeightRigidityCore

/-! ## 1. Clean-Room `OAI/Probability/Renewal/Tilt` Esscher Exponential Tilting -/

/-- Discrete Laplace generating function `Z(u) = ∑_{j ∈ S} exp(-u * j) * w(j)`. -/
noncomputable def esscherZ (S : Finset ℕ) (w : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ j ∈ S, Real.exp (-u * (j : ℝ)) * w j

/-- Esscher-tilted discrete weight `w_u(j) = exp(-u * j) * w(j) / Z(u)`. -/
noncomputable def esscherTilt (S : Finset ℕ) (w : ℕ → ℝ) (u : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-u * (j : ℝ)) * w j / esscherZ S w u

/-- Discrete Fourier / characteristic function `∑_{j ∈ S} w(j) * exp(i * j * t)`. -/
noncomputable def latticeCharFinset (S : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ j ∈ S, (w j : ℂ) * Complex.exp (((j : ℝ) * t : ℝ) * Complex.I)

/-- Strict positivity of `esscherZ S w u` whenever `w ≥ 0` on `S` and `∑_{j ∈ S} w j = 1`. -/
lemma etrs_esscherZ_pos {S : Finset ℕ} {w : ℕ → ℝ}
    (hw_nn : ∀ j ∈ S, 0 ≤ w j) (hw_sum : ∑ j ∈ S, w j = 1) (u : ℝ) :
    0 < esscherZ S w u := by
  have hne : ∃ j₀ ∈ S, 0 < w j₀ := by
    by_contra hno
    push Not at hno
    have hle : ∑ j ∈ S, w j ≤ 0 := Finset.sum_nonpos fun j hj => hno j hj
    linarith [hw_sum]
  rcases hne with ⟨j₀, hj₀, hwj₀⟩
  have hterm_pos : 0 < Real.exp (-u * (j₀ : ℝ)) * w j₀ :=
    mul_pos (Real.exp_pos _) hwj₀
  have hnn : ∀ j ∈ S, 0 ≤ Real.exp (-u * (j : ℝ)) * w j := fun j hj =>
    mul_nonneg (Real.exp_pos _).le (hw_nn j hj)
  exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hnn hj₀)

/-- For `u ≥ 0` on a probability weight `w`, `esscherZ S w u ≤ 1`. -/
lemma etrs_esscherZ_le_one {S : Finset ℕ} {w : ℕ → ℝ}
    (hw_nn : ∀ j ∈ S, 0 ≤ w j) (hw_sum : ∑ j ∈ S, w j = 1) {u : ℝ} (hu : 0 ≤ u) :
    esscherZ S w u ≤ 1 := by
  unfold esscherZ
  calc ∑ j ∈ S, Real.exp (-u * (j : ℝ)) * w j
      ≤ ∑ j ∈ S, 1 * w j := by
          refine Finset.sum_le_sum fun j hj => ?_
          refine mul_le_mul_of_nonneg_right ?_ (hw_nn j hj)
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (Nat.cast_nonneg j))
    _ = ∑ j ∈ S, w j := by simp
    _ = 1 := hw_sum

/-- Normalisation and non-negativity of `esscherTilt`. -/
lemma etrs_esscherTilt_prob {S : Finset ℕ} {w : ℕ → ℝ}
    (hw_nn : ∀ j ∈ S, 0 ≤ w j) (hw_sum : ∑ j ∈ S, w j = 1) (u : ℝ) :
    (∀ j ∈ S, 0 ≤ esscherTilt S w u j) ∧ (∑ j ∈ S, esscherTilt S w u j = 1) := by
  have hZ_pos := etrs_esscherZ_pos hw_nn hw_sum u
  refine ⟨?_, ?_⟩
  · intro j hj
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (hw_nn j hj)) hZ_pos.le
  · unfold esscherTilt
    rw [← Finset.sum_div]
    exact div_self hZ_pos.ne'

/-- **Esscher Tilted Subset Lower Bound (`OAI/Probability/Renewal/Tilt` `measureReal_tilt_lower`, `0` Premises):**
For `u ≥ 0` and any subset `A ⊆ S` bounded above by `x` (`∀ j ∈ A, (j : ℝ) ≤ x`),
`exp(-u * x) * (∑ j ∈ A, w j) ≤ ∑ j ∈ A, esscherTilt S w u j`. -/
theorem etrs_esscherTilt_lower_bound {S A : Finset ℕ} {w : ℕ → ℝ}
    (hw_nn : ∀ j ∈ S, 0 ≤ w j) (hw_sum : ∑ j ∈ S, w j = 1) {u x : ℝ} (hu : 0 ≤ u)
    (hAS : A ⊆ S) (hx : ∀ j ∈ A, (j : ℝ) ≤ x) :
    Real.exp (-u * x) * (∑ j ∈ A, w j) ≤ ∑ j ∈ A, esscherTilt S w u j := by
  have hZ_pos := etrs_esscherZ_pos hw_nn hw_sum u
  have hZ_le := etrs_esscherZ_le_one hw_nn hw_sum hu
  have hsum_tilt :
      ∑ j ∈ A, esscherTilt S w u j =
        (∑ j ∈ A, Real.exp (-u * (j : ℝ)) * w j) / esscherZ S w u := by
    unfold esscherTilt
    rw [Finset.sum_div]
  rw [hsum_tilt, le_div_iff₀ hZ_pos]
  have hA_nn : 0 ≤ ∑ j ∈ A, w j := Finset.sum_nonneg fun j hj => hw_nn j (hAS hj)
  calc (Real.exp (-u * x) * ∑ j ∈ A, w j) * esscherZ S w u
      ≤ Real.exp (-u * x) * ∑ j ∈ A, w j :=
          mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le hA_nn) hZ_le
    _ = ∑ j ∈ A, Real.exp (-u * x) * w j := by rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ A, Real.exp (-u * (j : ℝ)) * w j := by
          refine Finset.sum_le_sum fun j hj => ?_
          refine mul_le_mul_of_nonneg_right ?_ (hw_nn j (hAS hj))
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hx j hj) (neg_nonpos.mpr hu))

/-- **Characteristic Function Perturbation Bound (`OAI/Probability/Renewal/Tilt` `tilt_char_difference`, `0` Premises):**
For every `u ≥ 0` and `t : ℝ`, `‖latticeCharFinset S (esscherTilt S w u) t - latticeCharFinset S w t‖ ≤ 2 * (1 - esscherZ S w u) / esscherZ S w u`. -/
theorem etrs_esscherTilt_char_diff {S : Finset ℕ} {w : ℕ → ℝ}
    (hw_nn : ∀ j ∈ S, 0 ≤ w j) (hw_sum : ∑ j ∈ S, w j = 1) {u : ℝ} (hu : 0 ≤ u) (t : ℝ) :
    ‖latticeCharFinset S (esscherTilt S w u) t - latticeCharFinset S w t‖ ≤
      2 * (1 - esscherZ S w u) / esscherZ S w u := by
  have hZ_pos := etrs_esscherZ_pos hw_nn hw_sum u
  have hZ_le := etrs_esscherZ_le_one hw_nn hw_sum hu
  let F : ℕ → ℂ := fun j => Complex.exp (((j : ℝ) * t : ℝ) * Complex.I)
  have hF_norm : ∀ j : ℕ, ‖F j‖ = 1 := fun j => by
    dsimp [F]
    simpa using Complex.norm_exp_ofReal_mul_I ((j : ℝ) * t)
  let invZ : ℝ := (esscherZ S w u)⁻¹
  let rawTilt : ℂ := ∑ j ∈ S, ((Real.exp (-u * (j : ℝ)) * w j : ℝ) : ℂ) * F j
  have htilt_eq :
      latticeCharFinset S (esscherTilt S w u) t = (invZ : ℂ) * rawTilt := by
    unfold latticeCharFinset esscherTilt
    dsimp [invZ, rawTilt, F]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  have hd_raw : ‖rawTilt - latticeCharFinset S w t‖ ≤ 1 - esscherZ S w u := by
    dsimp [rawTilt, latticeCharFinset, F]
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ j ∈ S,
            (((Real.exp (-u * (j : ℝ)) * w j : ℝ) : ℂ) * Complex.exp (((j : ℝ) * t : ℝ) * Complex.I) -
              (w j : ℂ) * Complex.exp (((j : ℝ) * t : ℝ) * Complex.I))‖
        ≤ ∑ j ∈ S,
            ‖((Real.exp (-u * (j : ℝ)) * w j : ℝ) : ℂ) * Complex.exp (((j : ℝ) * t : ℝ) * Complex.I) -
              (w j : ℂ) * Complex.exp (((j : ℝ) * t : ℝ) * Complex.I)‖ :=
            norm_sum_le S _
      _ = ∑ j ∈ S, (1 - Real.exp (-u * (j : ℝ))) * w j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hfac :
                ((Real.exp (-u * (j : ℝ)) * w j : ℝ) : ℂ) * F j - (w j : ℂ) * F j =
                  (((Real.exp (-u * (j : ℝ)) - 1) * w j : ℝ) : ℂ) * F j := by
              push_cast
              ring
            rw [hfac, norm_mul, hF_norm j, mul_one, Complex.norm_real, Real.norm_eq_abs]
            have hexp_le1 : Real.exp (-u * (j : ℝ)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (Nat.cast_nonneg j))
            have hneg : (Real.exp (-u * (j : ℝ)) - 1) * w j ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) (hw_nn j hj)
            rw [abs_of_nonpos hneg]
            ring
      _ = (∑ j ∈ S, w j) - ∑ j ∈ S, Real.exp (-u * (j : ℝ)) * w j := by
            have hpt : ∀ j ∈ S, (1 - Real.exp (-u * (j : ℝ))) * w j = w j - Real.exp (-u * (j : ℝ)) * w j :=
              fun j _ => by ring
            rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
      _ = 1 - esscherZ S w u := by rw [hw_sum]; rfl
  have hphi_norm : ‖latticeCharFinset S w t‖ ≤ 1 := by
    unfold latticeCharFinset
    calc ‖∑ j ∈ S, (w j : ℂ) * F j‖
        ≤ ∑ j ∈ S, ‖(w j : ℂ) * F j‖ := norm_sum_le S _
      _ = ∑ j ∈ S, w j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [norm_mul, hF_norm j, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (hw_nn j hj)]
      _ = 1 := hw_sum
  have hsplit :
      latticeCharFinset S (esscherTilt S w u) t - latticeCharFinset S w t =
        (invZ : ℂ) * (rawTilt - latticeCharFinset S w t) +
          ((invZ - 1 : ℝ) : ℂ) * latticeCharFinset S w t := by
    rw [htilt_eq]
    push_cast
    ring
  rw [hsplit]
  have hinv_nn : 0 ≤ invZ := inv_nonneg.mpr hZ_pos.le
  have hsub_nn : 0 ≤ invZ - 1 := by
    have h1 : (1 : ℝ) ≤ invZ := (one_le_inv₀ hZ_pos).mpr hZ_le
    linarith
  have hnorm1 : ‖(invZ : ℂ)‖ = invZ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hinv_nn]
  have hnorm2 : ‖((invZ - 1 : ℝ) : ℂ)‖ = invZ - 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsub_nn]
  calc ‖(invZ : ℂ) * (rawTilt - latticeCharFinset S w t) +
          ((invZ - 1 : ℝ) : ℂ) * latticeCharFinset S w t‖
      ≤ ‖(invZ : ℂ) * (rawTilt - latticeCharFinset S w t)‖ +
          ‖((invZ - 1 : ℝ) : ℂ) * latticeCharFinset S w t‖ := norm_add_le _ _
    _ = invZ * ‖rawTilt - latticeCharFinset S w t‖ +
          (invZ - 1) * ‖latticeCharFinset S w t‖ := by
          rw [norm_mul, hnorm1, norm_mul, hnorm2]
    _ ≤ invZ * (1 - esscherZ S w u) + (invZ - 1) * 1 := by
          gcongr
    _ = 2 * (1 - esscherZ S w u) / esscherZ S w u := by
          have hne : esscherZ S w u ≠ 0 := hZ_pos.ne'
          dsimp [invZ]
          field_simp [hne]
          ring

/-! ## 2. Cramér-Chernoff Upper Tail & Supercritical Adelic Valley Decay -/

/-- **Cramér-Chernoff Upper-Tail Concentration (`0` Premises):**
For any non-negative weights `w` on `S`, any `u ≥ 0`, and any cutoff `x : ℝ`,
the right tail `{j ∈ S | x ≤ (j : ℝ)}` satisfies `∑_{j ∈ tail} w j ≤ Real.exp (-u * x) * esscherZ S w (-u)`. -/
theorem etrs_cramer_chernoff_upper_tail {S : Finset ℕ} {w : ℕ → ℝ}
    (hw_nn : ∀ j ∈ S, 0 ≤ w j) {u : ℝ} (hu : 0 ≤ u) (x : ℝ) :
    ∑ j ∈ S.filter (fun j : ℕ => x ≤ (j : ℝ)), w j ≤ Real.exp (-u * x) * esscherZ S w (-u) := by
  have h1 :
      ∑ j ∈ S.filter (fun j : ℕ => x ≤ (j : ℝ)), Real.exp (u * (j : ℝ)) * w j ≤
        esscherZ S w (-u) := by
    unfold esscherZ
    have hpt : ∀ j ∈ S, Real.exp (u * (j : ℝ)) * w j = Real.exp (-(-u) * (j : ℝ)) * w j :=
      fun j _ => by ring_nf
    calc ∑ j ∈ S.filter (fun j : ℕ => x ≤ (j : ℝ)), Real.exp (u * (j : ℝ)) * w j
        ≤ ∑ j ∈ S, Real.exp (u * (j : ℝ)) * w j := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun j hj _ => ?_
            exact mul_nonneg (Real.exp_pos _).le (hw_nn j hj)
      _ = ∑ j ∈ S, Real.exp (-(-u) * (j : ℝ)) * w j := Finset.sum_congr rfl hpt
  have h2 :
      Real.exp (u * x) * ∑ j ∈ S.filter (fun j : ℕ => x ≤ (j : ℝ)), w j ≤
        ∑ j ∈ S.filter (fun j : ℕ => x ≤ (j : ℝ)), Real.exp (u * (j : ℝ)) * w j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjS := (Finset.mem_filter.mp hj).1
    have hjx : x ≤ (j : ℝ) := (Finset.mem_filter.mp hj).2
    refine mul_le_mul_of_nonneg_right ?_ (hw_nn j hjS)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hjx hu)
  have hcomb :
      Real.exp (u * x) * ∑ j ∈ S.filter (fun j : ℕ => x ≤ (j : ℝ)), w j ≤ esscherZ S w (-u) :=
    h2.trans h1
  have hpos : 0 < Real.exp (u * x) := Real.exp_pos _
  have hdiv := (le_div_iff₀' hpos).mpr hcomb
  calc ∑ j ∈ S.filter (fun j : ℕ => x ≤ (j : ℝ)), w j
      ≤ esscherZ S w (-u) / Real.exp (u * x) := hdiv
    _ = Real.exp (-u * x) * esscherZ S w (-u) := by
          rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm, show -(u * x) = -u * x by ring]

/-- **Supercritical Adelic & Esscher-Tilted Renewal Coupling (`0` Premises):**
Given any non-periodic Syracuse orbit `u` with convergent harmonic reciprocal series
`∑_{t=1}^M 1 / u(t) ≤ C` (`0 < C`), normalising `w t := (1 / u(t)) / Z_tot` over any finite
window `S ⊆ Finset.Icc 1 M` (`0 < Z_tot`) gives:
(1) exact Esscher-tilted lower tail bound `exp(-η * x) * ∑_{A} w ≤ ∑_{A} esscherTilt S w η`,
(2) exact characteristic function stability `‖ϕ_η(t) - ϕ(t)‖ ≤ 2 * (1 - Z(η)) / Z(η)`, and
(3) `#464`'s unconditional `exp(C / 3)` adelic height rigidity `2^{ΔS_K} u(N + K) ≤ exp(C / 3) * 3^K u(N)`. -/
theorem etrs_supercritical_harmonic_esscher_coupling {u : ℕ → ℕ}
    (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C)
    (S : Finset ℕ) (hS_ne : 0 < ∑ t ∈ S, (1 : ℝ) / (u t : ℝ)) :
    let Z_tot := ∑ t ∈ S, (1 : ℝ) / (u t : ℝ)
    let w : ℕ → ℝ := fun t => ((1 : ℝ) / (u t : ℝ)) / Z_tot
    (∀ {A : Finset ℕ} {η x : ℝ}, 0 ≤ η → A ⊆ S → (∀ j ∈ A, (j : ℝ) ≤ x) →
      Real.exp (-η * x) * (∑ j ∈ A, w j) ≤ ∑ j ∈ A, esscherTilt S w η j) ∧
    (∀ {η : ℝ}, 0 ≤ η → ∀ t : ℝ,
      ‖latticeCharFinset S (esscherTilt S w η) t - latticeCharFinset S w t‖ ≤
        2 * (1 - esscherZ S w η) / esscherZ S w η) ∧
    (∀ {N : ℕ}, 1 ≤ N → ∀ K : ℕ,
      (2 : ℝ) ^ (∑ j ∈ Finset.range K, syrExp u hu (N + j)) * (u (N + K) : ℝ) ≤
        Real.exp ((1 / 3 : ℝ) * C) * (3 : ℝ) ^ K * (u N : ℝ)) := by
  intro Z_tot w
  have hw_nn : ∀ j ∈ S, 0 ≤ w j := fun j _ =>
    div_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) hS_ne.le
  have hw_sum : ∑ j ∈ S, w j = 1 := by
    dsimp [w]
    rw [← Finset.sum_div]
    exact div_self hS_ne.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro A η x hη hAS hx
    exact etrs_esscherTilt_lower_bound hw_nn hw_sum hη hAS hx
  · intro η hη t
    exact etrs_esscherTilt_char_diff hw_nn hw_sum hη t
  · intro N hN K
    exact apfm_unconditional_supercritical_exp_third_drift hu hC hser hN K

/-- **Unified Track 67B Principal Theorem (`#470`):**
Combines (1) unit normalisation of `esscherTilt`, (2) `OAI/Probability/Renewal/Tilt` tilted
lower tail bound `exp(-u * x) * μ(A) ≤ μ_u(A)`, (3) characteristic function perturbation
`‖ϕ_u(t) - ϕ(t)‖ ≤ 2 * (1 - Z(u)) / Z(u)`, (4) Cramér-Chernoff exponential upper tail, and
(5) `#464` supercritical harmonic-series Esscher & `exp(C / 3)` adelic coupling. -/
theorem esscher_tilted_renewal_and_supercritical_adelic_decay :
    (∀ {S : Finset ℕ} {w : ℕ → ℝ}, (∀ j ∈ S, 0 ≤ w j) → (∑ j ∈ S, w j = 1) →
      ∀ u : ℝ, (∀ j ∈ S, 0 ≤ esscherTilt S w u j) ∧ (∑ j ∈ S, esscherTilt S w u j = 1)) ∧
    (∀ {S A : Finset ℕ} {w : ℕ → ℝ}, (∀ j ∈ S, 0 ≤ w j) → (∑ j ∈ S, w j = 1) →
      ∀ {u x : ℝ}, 0 ≤ u → A ⊆ S → (∀ j ∈ A, (j : ℝ) ≤ x) →
        Real.exp (-u * x) * (∑ j ∈ A, w j) ≤ ∑ j ∈ A, esscherTilt S w u j) ∧
    (∀ {S : Finset ℕ} {w : ℕ → ℝ}, (∀ j ∈ S, 0 ≤ w j) → (∑ j ∈ S, w j = 1) →
      ∀ {u : ℝ}, 0 ≤ u → ∀ t : ℝ,
        ‖latticeCharFinset S (esscherTilt S w u) t - latticeCharFinset S w t‖ ≤
          2 * (1 - esscherZ S w u) / esscherZ S w u) ∧
    (∀ {S : Finset ℕ} {w : ℕ → ℝ}, (∀ j ∈ S, 0 ≤ w j) →
      ∀ {u : ℝ}, 0 ≤ u → ∀ x : ℝ,
        ∑ j ∈ S.filter (fun j : ℕ => x ≤ (j : ℝ)), w j ≤ Real.exp (-u * x) * esscherZ S w (-u)) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) →
      ∀ {N : ℕ}, 1 ≤ N → ∀ K : ℕ,
        (2 : ℝ) ^ (∑ j ∈ Finset.range K, syrExp u hu (N + j)) * (u (N + K) : ℝ) ≤
          Real.exp ((1 / 3 : ℝ) * C) * (3 : ℝ) ^ K * (u N : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S w hw1 hw2 u
    exact etrs_esscherTilt_prob hw1 hw2 u
  · intro S A w hw1 hw2 u x hu hAS hx
    exact etrs_esscherTilt_lower_bound hw1 hw2 hu hAS hx
  · intro S w hw1 hw2 u hu t
    exact etrs_esscherTilt_char_diff hw1 hw2 hu t
  · intro S w hw1 u hu x
    exact etrs_cramer_chernoff_upper_tail hw1 hu x
  · intro u hu C hC hser N hN K
    exact apfm_unconditional_supercritical_exp_third_drift hu hC hser hN K

end CollatzAnalytic.EsscherTiltedRenewalAndSupercriticalAdelicDecayCore
