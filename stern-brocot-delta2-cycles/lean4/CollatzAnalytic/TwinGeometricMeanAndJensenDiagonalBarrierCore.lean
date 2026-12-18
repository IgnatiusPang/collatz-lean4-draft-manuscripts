/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AllFrequencyThreeRegimeSupermartingaleCore
import CollatzAnalytic.CarryDigitTransducerAndEndpointZVBase
import CollatzAnalytic.PythagoreanTwinPairingAndGapKPersistenceBase

/-!
# Coupled Twin Cross-Correlation Supermartingales & Jensen Diagonal Barrier (`#590`)

Principal Declaration `#590` (`transducer_pythagorean_twin_gap_k_and_jensen_barrier_core`):
1. **Universal `k`-Independent Coupled Twin Cross-Correlation & Geometric-Mean Supermartingales:**
   Proves `C s j ≤ G s j` (unconditioned tilted) and `C s j ≤ pEsc s j + G s j` (conditioned ballot
   corridor) for coupled twin pair observables `c_pair s j ≤ cG s j` (`c_r * c_{r'} ≤ 1 / 2` and
   `Real.sqrt (c_r * c_{r'}) ≤ 1 / Real.sqrt 2` at odd `a(s, j)`), plus the exact pathwise
   product & twin-minimum bound `min (∏ c1) (∏ c2) ≤ (1 / Real.sqrt 2) ^ S_odd.card`.
2. **Exact Single-Path Parseval-Jensen Diagonal Lower Bound (`DE-0215`):**
   Proves `∑ r ∈ Finset.range M, ∏ i ∈ S, Real.cos (π * r * a i / M) ^ 2 ≥ M * (1 / 2) ^ S.card`
   and combines with exact tilted path weighting to force
   `2 ^ k * (1 - q₁ / 2) ^ P ≤ ∑ r < 2^k, E_π[∏ cos^2]`.
3. **Bundled `#590` Core:** Re-exports `CarryDigitTransducerAndEndpointZVBase` (exact 2D transducer,
   `Z_half` 4-state even-carry collapse, `bad2_zv` 4-zero equivalence, terminal `Z_V` exclusion)
   and `PythagoreanTwinPairingAndGapKPersistenceBase` (Pythagorean twin pairing, unified R2+R3
   odd-frequency collinearity, gap-`G` `K`-persistence, and small-`j` loud-cluster forcing).
-/

namespace CollatzAnalytic.TwinGeometricMeanAndJensenDiagonalBarrierCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.VerticalRecurrenceAndBaseThreeZeroBlockBase
open CollatzAnalytic.NearHalfParityAndExactFourPowZeroBlockBase
open CollatzAnalytic.SmallGammaKInvariantAndLatticeCollinearityBase
open CollatzAnalytic.CarryDigitTransducerAndEndpointZVBase
open CollatzAnalytic.PythagoreanTwinPairingAndGapKPersistenceBase

/-! ## 1. Coupled Twin Cross-Correlation Supermartingales & Pathwise Twin-Minimum Floor -/

/-- **Universal Coupled Twin Cross-Correlation & Geometric-Mean Tilted Supermartingale:**
For any coupled twin observable `C s j` with `0 ≤ q₀ s j, q₁ s j, q₂ s j` and
`0 ≤ c_pair s j ≤ cG s j` (e.g. `c_r * c_{r'} ≤ 1 / 2` or `Real.sqrt (c_r * c_{r'}) ≤ 1 / Real.sqrt 2`
at odd `a(s, j)`), backward induction on `P - s` yields `C s j ≤ G s j` uniformly across `s ≤ P, j : ℤ`. -/
theorem coupled_twin_cross_tilted_supermartingale_le (P : ℕ)
    (q₀ q₁ q₂ c_pair cG C G : ℕ → ℤ → ℝ)
    (hq : ∀ s j, s < P → 0 ≤ q₀ s j ∧ 0 ≤ q₁ s j ∧ 0 ≤ q₂ s j)
    (hc : ∀ s j, s < P → 0 ≤ c_pair s j ∧ c_pair s j ≤ cG s j)
    (hC_nn : ∀ s j, s ≤ P → 0 ≤ C s j)
    (hC_base : ∀ j, C P j ≤ G P j)
    (hC_step : ∀ s j, s < P →
      C s j ≤ q₀ s j * C (s + 1) j + q₁ s j * c_pair s j * C (s + 1) (j + 1) +
        q₂ s j * C (s + 1) (j + 2))
    (hG_step : ∀ s j, s < P →
      q₀ s j * G (s + 1) j + q₁ s j * cG s j * G (s + 1) (j + 1) +
        q₂ s j * G (s + 1) (j + 2) ≤ G s j) :
    ∀ s ≤ P, ∀ j : ℤ, C s j ≤ G s j := by
  have hind : ∀ d ≤ P, ∀ j : ℤ, C (P - d) j ≤ G (P - d) j := by
    intro d hd
    induction d with
    | zero =>
        intro j
        simpa using hC_base j
    | succ d' ih =>
        intro j
        set s : ℕ := P - (d' + 1)
        have hsP : s < P := by omega
        have hs1 : s + 1 = P - d' := by omega
        have ih0 := ih (by omega) j
        have ih1 := ih (by omega) (j + 1)
        have ih2 := ih (by omega) (j + 2)
        rw [← hs1] at ih0 ih1 ih2
        obtain ⟨hq0, hq1, hq2⟩ := hq s j hsP
        obtain ⟨hcp_nn, hcp_le⟩ := hc s j hsP
        have hC1_nn : 0 ≤ C (s + 1) (j + 1) := hC_nn (s + 1) (j + 1) (by omega)
        have m0 := mul_le_mul_of_nonneg_left ih0 hq0
        have m1 : q₁ s j * c_pair s j * C (s + 1) (j + 1) ≤ q₁ s j * cG s j * G (s + 1) (j + 1) := by
          have ha : q₁ s j * c_pair s j * C (s + 1) (j + 1) ≤
              q₁ s j * cG s j * C (s + 1) (j + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcp_le hq1) hC1_nn
          have hb : q₁ s j * cG s j * C (s + 1) (j + 1) ≤ q₁ s j * cG s j * G (s + 1) (j + 1) :=
            mul_le_mul_of_nonneg_left ih1 (mul_nonneg hq1 (hcp_nn.trans hcp_le))
          exact ha.trans hb
        have m2 := mul_le_mul_of_nonneg_left ih2 hq2
        exact (hC_step s j hsP).trans (by linarith [hG_step s j hsP])
  intro s hs j
  simpa [show P - (P - s) = s by omega] using hind (P - s) (by omega) j

/-- **Universal Coupled Twin Cross-Correlation Conditioned Ballot-Corridor Supermartingale:**
Under corridor transition weights `p₀, p₁, p₂` and non-negative escape supermartingale `pEsc`,
`C s j ≤ pEsc s j + G s j` holds uniformly across all `s ≤ P` and `j : ℤ`. -/
theorem coupled_twin_cross_corridor_supermartingale_le (P : ℕ)
    (p₀ p₁ p₂ c_pair cG C pEsc G : ℕ → ℤ → ℝ)
    (hp : ∀ s j, s < P → 0 ≤ p₀ s j ∧ 0 ≤ p₁ s j ∧ 0 ≤ p₂ s j)
    (hc : ∀ s j, s < P → 0 ≤ c_pair s j ∧ c_pair s j ≤ cG s j ∧ cG s j ≤ 1)
    (hC_nn : ∀ s j, s ≤ P → 0 ≤ C s j)
    (hC_base : ∀ j, C P j ≤ pEsc P j + G P j)
    (hC_step : ∀ s j, s < P →
      C s j ≤ p₀ s j * C (s + 1) j + p₁ s j * c_pair s j * C (s + 1) (j + 1) +
        p₂ s j * C (s + 1) (j + 2))
    (hpEsc_nn : ∀ s j, s ≤ P → 0 ≤ pEsc s j)
    (hpEsc_step : ∀ s j, s < P →
      p₀ s j * pEsc (s + 1) j + p₁ s j * pEsc (s + 1) (j + 1) + p₂ s j * pEsc (s + 1) (j + 2) ≤ pEsc s j)
    (hG_step : ∀ s j, s < P →
      p₀ s j * G (s + 1) j + p₁ s j * cG s j * G (s + 1) (j + 1) +
        p₂ s j * G (s + 1) (j + 2) ≤ G s j) :
    ∀ s ≤ P, ∀ j : ℤ, C s j ≤ pEsc s j + G s j := by
  refine coupled_twin_cross_tilted_supermartingale_le P p₀ p₁ p₂ c_pair cG C
    (fun s j => pEsc s j + G s j) hp (fun s j hs => ⟨(hc s j hs).1, (hc s j hs).2.1⟩)
    hC_nn hC_base hC_step (fun s j hs => ?_)
  have hp1 := (hp s j hs).2.1
  have hcG1 := (hc s j hs).2.2
  have he1 := hpEsc_nn (s + 1) (j + 1) (by omega)
  have hc_esc : p₁ s j * cG s j * pEsc (s + 1) (j + 1) ≤ p₁ s j * pEsc (s + 1) (j + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp1 hcG1) he1
  have hesc := hpEsc_step s j hs
  have hG := hG_step s j hs
  linarith

private lemma finset_prod_le_pow (T : Finset ℕ) (f : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf0 : ∀ i ∈ T, 0 ≤ f i) (hfB : ∀ i ∈ T, f i ≤ B) :
    ∏ i ∈ T, f i ≤ B ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a T)
      have haB : f a ≤ B := hfB a (Finset.mem_insert_self a T)
      have hT0 : 0 ≤ ∏ i ∈ T, f i :=
        Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
      have hTB : ∏ i ∈ T, f i ≤ B ^ T.card :=
        ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfB i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul haB hTB hT0 hB

/-- **Pathwise Pythagorean Twin Product & Minimum Floor:**
Along any step subset `S_odd ⊆ S` where twin factors satisfy `0 ≤ c1 i, c2 i ≤ 1` on `S` and
`c1 i * c2 i ≤ 1 / 2` on `S_odd`, both `(∏ i ∈ S, c1 i) * (∏ i ∈ S, c2 i) ≤ (1 / 2) ^ S_odd.card`
and `min (∏ i ∈ S, c1 i) (∏ i ∈ S, c2 i) ≤ (1 / Real.sqrt 2) ^ S_odd.card` hold unconditionally. -/
theorem pythagorean_twin_pathwise_min_le (S S_odd : Finset ℕ) (hSub : S_odd ⊆ S)
    (c1 c2 : ℕ → ℝ)
    (hc : ∀ i ∈ S, 0 ≤ c1 i ∧ c1 i ≤ 1 ∧ 0 ≤ c2 i ∧ c2 i ≤ 1)
    (hodd : ∀ i ∈ S_odd, c1 i * c2 i ≤ 1 / 2) :
    (∏ i ∈ S, c1 i) * (∏ i ∈ S, c2 i) ≤ (1 / 2 : ℝ) ^ S_odd.card ∧
      min (∏ i ∈ S, c1 i) (∏ i ∈ S, c2 i) ≤ (1 / Real.sqrt 2) ^ S_odd.card := by
  have h_sdiff : ∏ i ∈ S \ S_odd, (c1 i * c2 i) ≤ 1 := by
    have hpow := finset_prod_le_pow (S \ S_odd) (fun i => c1 i * c2 i) 1 zero_le_one
      (fun i hi => mul_nonneg (hc i (Finset.sdiff_subset hi)).1 (hc i (Finset.sdiff_subset hi)).2.2.1)
      (fun i hi => by
        have h := hc i (Finset.sdiff_subset hi)
        calc c1 i * c2 i ≤ 1 * 1 := mul_le_mul h.2.1 h.2.2.2 h.2.2.1 zero_le_one
          _ = 1 := one_mul 1)
    simpa using hpow
  have h_odd_prod : ∏ i ∈ S_odd, (c1 i * c2 i) ≤ (1 / 2 : ℝ) ^ S_odd.card :=
    finset_prod_le_pow S_odd (fun i => c1 i * c2 i) (1 / 2) (by norm_num)
      (fun i hi => mul_nonneg (hc i (hSub hi)).1 (hc i (hSub hi)).2.2.1)
      (fun i hi => hodd i hi)
  have hprod : (∏ i ∈ S, c1 i) * (∏ i ∈ S, c2 i) ≤ (1 / 2 : ℝ) ^ S_odd.card := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_sdiff hSub]
    have hnn_odd : 0 ≤ ∏ i ∈ S_odd, (c1 i * c2 i) := Finset.prod_nonneg fun i hi => by
      have := hc i (hSub hi)
      exact mul_nonneg this.1 this.2.2.1
    calc (∏ i ∈ S \ S_odd, c1 i * c2 i) * ∏ i ∈ S_odd, c1 i * c2 i
        ≤ 1 * ∏ i ∈ S_odd, c1 i * c2 i := mul_le_mul_of_nonneg_right h_sdiff hnn_odd
      _ = ∏ i ∈ S_odd, c1 i * c2 i := one_mul _
      _ ≤ (1 / 2 : ℝ) ^ S_odd.card := h_odd_prod
  have hp1_nn : 0 ≤ ∏ i ∈ S, c1 i := Finset.prod_nonneg fun i hi => (hc i hi).1
  have hp2_nn : 0 ≤ ∏ i ∈ S, c2 i := Finset.prod_nonneg fun i hi => (hc i hi).2.2.1
  have hmin_nn : 0 ≤ min (∏ i ∈ S, c1 i) (∏ i ∈ S, c2 i) := le_min hp1_nn hp2_nn
  have hmin_sq : min (∏ i ∈ S, c1 i) (∏ i ∈ S, c2 i) ^ 2 ≤ ((1 / Real.sqrt 2) ^ S_odd.card) ^ 2 := by
    have hsq_half : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    calc min (∏ i ∈ S, c1 i) (∏ i ∈ S, c2 i) ^ 2
        = min (∏ i ∈ S, c1 i) (∏ i ∈ S, c2 i) * min (∏ i ∈ S, c1 i) (∏ i ∈ S, c2 i) := sq _
      _ ≤ (∏ i ∈ S, c1 i) * (∏ i ∈ S, c2 i) :=
          mul_le_mul (min_le_left _ _) (min_le_right _ _) hmin_nn hp1_nn
      _ ≤ (1 / 2 : ℝ) ^ S_odd.card := hprod
      _ = ((1 / Real.sqrt 2) ^ 2) ^ S_odd.card := by rw [hsq_half]
      _ = ((1 / Real.sqrt 2) ^ S_odd.card) ^ 2 := by rw [← pow_mul, mul_comm 2 S_odd.card, pow_mul]
  have hmin_le : min (∏ i ∈ S, c1 i) (∏ i ∈ S, c2 i) ≤ (1 / Real.sqrt 2) ^ S_odd.card := by
    rw [← Real.sqrt_sq hmin_nn, ← Real.sqrt_sq (by positivity : 0 ≤ (1 / Real.sqrt 2) ^ S_odd.card)]
    exact Real.sqrt_le_sqrt hmin_sq
  exact ⟨hprod, hmin_le⟩

/-! ## 2. Exact Single-Path Parseval-Jensen Diagonal Lower Bound (DE-0215) -/

private def trigW : Fin 3 → ℝ
  | 0 => 1 / 4
  | 1 => 1 / 2
  | 2 => 1 / 4

private def trigSgn : Fin 3 → ℤ
  | 0 => -1
  | 1 => 0
  | 2 => 1

private lemma trigW_nonneg (σ : Fin 3) : 0 ≤ trigW σ := by
  fin_cases σ <;> norm_num [trigW]

private lemma cos_sq_complex_three_term (θ : ℝ) :
    ((Real.cos θ : ℂ) ^ 2) = ∑ σ : Fin 3, (trigW σ : ℂ) *
      Complex.exp (2 * Complex.I * (θ : ℂ) * ((trigSgn σ : ℤ) : ℂ)) := by
  rw [Fin.sum_univ_three]
  simp only [trigW, trigSgn, Int.cast_neg, Int.cast_one, Int.cast_zero, mul_zero, mul_one, mul_neg,
    Complex.exp_zero]
  have hcos_exp : (Real.cos θ : ℂ) =
      (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) / 2 := by
    have hp := Complex.exp_mul_I (θ : ℂ)
    have hn : Complex.exp (-((θ : ℂ) * Complex.I)) = Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I := by
      rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      rw [Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg]
      ring
    rw [Complex.ofReal_cos]
    linear_combination -(hp + hn) / 2
  have he : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2p : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (2 * Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2n : Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp (-((θ : ℂ) * Complex.I)) =
      Complex.exp (-(2 * Complex.I * (θ : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hcos_exp]
  push_cast
  calc (((Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) / 2) ^ 2)
      = ((Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) +
          2 * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I))) +
          Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp (-((θ : ℂ) * Complex.I))) / 4) := by ring
    _ = ((Complex.exp (2 * Complex.I * (θ : ℂ)) + 2 * 1 +
          Complex.exp (-(2 * Complex.I * (θ : ℂ)))) / 4) := by rw [h2p, he, h2n]
    _ = (1 / 4 : ℂ) * Complex.exp (-(2 * Complex.I * (θ : ℂ))) + (1 / 2 : ℂ) * 1 +
          (1 / 4 : ℂ) * Complex.exp (2 * Complex.I * (θ : ℂ)) := by ring
  rw [mul_one]

private lemma sum_exp_range_re_nonneg (M : ℕ) (hM : 1 ≤ M) (m : ℤ) :
    (∑ r ∈ Finset.range M, Complex.exp ((r : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ)))).re =
      if (M : ℤ) ∣ m then (M : ℝ) else 0 := by
  set z : ℂ := 2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ)
  set ζ : ℂ := Complex.exp z
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_eq : ∀ r : ℕ, Complex.exp ((r : ℂ) * z) = ζ ^ r := fun r => by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]
  simp_rw [hr_eq]
  by_cases hd : (M : ℤ) ∣ m
  · simp only [hd, ite_true]
    obtain ⟨q, hq⟩ := hd
    have hζ1 : ζ = 1 := by
      dsimp [ζ, z]
      have hzq : 2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        have hmc : (m : ℂ) = (M : ℂ) * (q : ℂ) := by exact_mod_cast hq
        rw [hmc]; field_simp [hM_ne]
      rw [hzq]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hζ1]
  · simp only [hd, ite_false]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      dsimp [ζ] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmk : (m : ℂ) = ((M : ℤ) * k : ℤ) := by
        have hmul := congrArg (fun w : ℂ => w * (M : ℂ)) hk
        dsimp [z] at hmul
        rw [div_mul_cancel₀ _ hM_ne] at hmul
        have hcancel : (m : ℂ) = (k : ℂ) * (M : ℂ) := by
          apply mul_left_cancel₀ h2pi
          calc (2 * Real.pi * Complex.I : ℂ) * (m : ℂ) = 2 * Real.pi * Complex.I * (m : ℂ) := by ring
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) * (M : ℂ) := hmul
            _ = (2 * Real.pi * Complex.I) * ((k : ℂ) * (M : ℂ)) := by ring
        push_cast; rw [hcancel]; ring
      exact hd ⟨k, by exact_mod_cast hmk⟩
    have hζM : ζ ^ M = 1 := by
      dsimp [ζ, z]
      rw [← Complex.exp_nat_mul]
      have harg : (M : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hM_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [geom_sum_eq hζ_ne M, hζM, sub_self, zero_div, Complex.zero_re]

/-- **Finite-Group Cosine-Squared Product Orthogonality Floor:**
For all `M ≥ 1`, finite index set `S : Finset ℕ`, and integer weights `a : ℕ → ℤ`,
`(M : ℝ) * (1 / 2 : ℝ) ^ S.card ≤ ∑ r ∈ Finset.range M, ∏ i ∈ S, Real.cos (π * r * a i / M) ^ 2`. -/
theorem parseval_cos_sq_prod_range_ge {M : ℕ} (hM : 1 ≤ M) (S : Finset ℕ) (a : ℕ → ℤ) :
    (M : ℝ) * (1 / 2 : ℝ) ^ S.card ≤
      ∑ r ∈ Finset.range M, ∏ i ∈ S,
        Real.cos (Real.pi * ((r : ℝ) * (a i : ℝ)) / (M : ℝ)) ^ 2 := by
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set lhsC : ℂ := ∑ r ∈ Finset.range M, ∏ i ∈ S,
    ((Real.cos (Real.pi * ((r : ℝ) * (a i : ℝ)) / (M : ℝ)) : ℂ) ^ 2)
  have hlhs_re : lhsC.re = ∑ r ∈ Finset.range M, ∏ i ∈ S,
      Real.cos (Real.pi * ((r : ℝ) * (a i : ℝ)) / (M : ℝ)) ^ 2 := by
    have hcast : lhsC = ((∑ r ∈ Finset.range M, ∏ i ∈ S,
        Real.cos (Real.pi * ((r : ℝ) * (a i : ℝ)) / (M : ℝ)) ^ 2 : ℝ) : ℂ) := by
      dsimp [lhsC]
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
  rw [← hlhs_re]
  have hterm : ∀ r : ℕ, ∏ i ∈ S, ((Real.cos (Real.pi * ((r : ℝ) * (a i : ℝ)) / (M : ℝ)) : ℂ) ^ 2) =
      ∑ g : S → Fin 3, (∏ i : S, (trigW (g i) : ℂ)) *
        Complex.exp ((r : ℂ) * (2 * Real.pi * Complex.I *
          ((∑ i : S, trigSgn (g i) * a i.1 : ℤ) : ℂ) / (M : ℂ))) := by
    intro r
    rw [← Finset.prod_coe_sort S (fun i =>
      (Real.cos (Real.pi * ((r : ℝ) * (a i : ℝ)) / (M : ℝ)) : ℂ) ^ 2)]
    simp_rw [cos_sq_complex_three_term]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 1
    have hsum_eq : ∑ x : S, 2 * Complex.I *
          ((Real.pi * ((r : ℝ) * (a x.1 : ℝ)) / (M : ℝ) : ℝ) : ℂ) * ((trigSgn (g x) : ℤ) : ℂ) =
        (r : ℂ) * (2 * Real.pi * Complex.I *
          ((∑ i : S, trigSgn (g i) * a i.1 : ℤ) : ℂ) / (M : ℂ)) := by
      simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      field_simp [hM_ne]
    rw [hsum_eq]
  have hlhs_eq : lhsC = ∑ g : S → Fin 3, (∏ i : S, (trigW (g i) : ℂ)) *
      ∑ r ∈ Finset.range M, Complex.exp ((r : ℂ) * (2 * Real.pi * Complex.I *
        ((∑ i : S, trigSgn (g i) * a i.1 : ℤ) : ℂ) / (M : ℂ))) := by
    dsimp [lhsC]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    rfl
  rw [hlhs_eq, Complex.re_sum]
  have hre_g : ∀ g : S → Fin 3, 0 ≤ ((∏ i : S, (trigW (g i) : ℂ)) *
      ∑ r ∈ Finset.range M, Complex.exp ((r : ℂ) * (2 * Real.pi * Complex.I *
        ((∑ i : S, trigSgn (g i) * a i.1 : ℤ) : ℂ) / (M : ℂ)))).re := by
    intro g
    have hw_cast : (∏ i : S, (trigW (g i) : ℂ)) = ((∏ i : S, trigW (g i) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hw_cast, Complex.re_ofReal_mul]
    refine mul_nonneg (Finset.prod_nonneg fun i _ => trigW_nonneg (g i)) ?_
    rw [sum_exp_range_re_nonneg M hM]
    split_ifs
    · positivity
    · exact le_rfl
  set g0 : S → Fin 3 := fun _ => 1
  have hsingle := Finset.single_le_sum (fun g _ => hre_g g) (Finset.mem_univ g0)
  have hg0_val : ((∏ i : S, (trigW (g0 i) : ℂ)) *
      ∑ r ∈ Finset.range M, Complex.exp ((r : ℂ) * (2 * Real.pi * Complex.I *
        ((∑ i : S, trigSgn (g0 i) * a i.1 : ℤ) : ℂ) / (M : ℂ)))).re =
      (M : ℝ) * (1 / 2 : ℝ) ^ S.card := by
    have hw0 : (∏ i : S, (trigW (g0 i) : ℂ)) = (((1 / 2 : ℝ) ^ S.card : ℝ) : ℂ) := by
      have hr : (∏ i : S, trigW (g0 i)) = (1 / 2 : ℝ) ^ S.card := by
        simp [g0, trigW, Finset.prod_const]
      rw [← hr]; push_cast; rfl
    have hm0 : (∑ i : S, trigSgn (g0 i) * a i.1 : ℤ) = 0 := by
      simp [g0, trigSgn]
    rw [hw0, hm0, Complex.re_ofReal_mul, sum_exp_range_re_nonneg M hM]
    simp only [dvd_zero, ite_true]
    ring
  exact hg0_val.symm.trans_le hsingle

/-- **Exact Single-Path Parseval-Jensen Diagonal Lower Bound (`DE-0215`):**
For any `k, P : ℕ`, probability weights `q₀, q₁, q₂ : ℝ` summing to `1`, and step phase
assigner `α : (Fin P → Fin 3) → Fin P → ℤ`, the sum of Parseval-Jensen second moments over
all `2^k` frequencies is unconditionally bounded below by `2^k * (1 - q₁ / 2) ^ P`. -/
theorem jensen_parseval_diagonal_lower_bound (k P : ℕ) (q₀ q₁ q₂ : ℝ)
    (hq0 : 0 ≤ q₀) (hq1 : 0 ≤ q₁) (hq2 : 0 ≤ q₂) (hsum : q₀ + q₁ + q₂ = 1)
    (α : (Fin P → Fin 3) → Fin P → ℤ) :
    (2 ^ k : ℝ) * (1 - q₁ / 2) ^ P ≤
      ∑ r ∈ Finset.range (2 ^ k), ∑ π : Fin P → Fin 3,
        (∏ s : Fin P, (if π s = 0 then q₀ else if π s = 1 then q₁ else q₂)) *
          ∏ s ∈ Finset.univ.filter (fun s : Fin P => π s = 1),
            Real.cos (Real.pi * ((r : ℝ) * (α π s : ℝ)) / (2 ^ k : ℝ)) ^ 2 := by
  let qFun : Fin 3 → ℝ := fun d => if d = 0 then q₀ else if d = 1 then q₁ else q₂
  have hqFun_nn : ∀ d : Fin 3, 0 ≤ qFun d := fun d => by
    fin_cases d <;> assumption
  have hbinom : ∑ π : Fin P → Fin 3,
      (∏ s : Fin P, qFun (π s)) * (1 / 2 : ℝ) ^ (Finset.univ.filter (fun s : Fin P => π s = 1)).card =
      (1 - q₁ / 2) ^ P := by
    have hpow_prod : ∀ π : Fin P → Fin 3,
        (1 / 2 : ℝ) ^ (Finset.univ.filter (fun s : Fin P => π s = 1)).card =
          ∏ s : Fin P, (if π s = 1 then (1 / 2 : ℝ) else 1) := fun π => by
      rw [← Finset.prod_filter (p := fun s : Fin P => π s = 1) (f := fun _ => (1 / 2 : ℝ))]
      simp [Finset.prod_const]
    have hfact : ∀ π : Fin P → Fin 3,
        (∏ s : Fin P, qFun (π s)) * (1 / 2 : ℝ) ^ (Finset.univ.filter (fun s : Fin P => π s = 1)).card =
          ∏ s : Fin P, (qFun (π s) * if π s = 1 then (1 / 2 : ℝ) else 1) := fun π => by
      rw [hpow_prod π, Finset.prod_mul_distrib]
    simp_rw [hfact]
    rw [← Fintype.prod_sum (fun (s : Fin P) (d : Fin 3) => qFun d * if d = 1 then (1 / 2 : ℝ) else 1)]
    have hstep : (∑ d : Fin 3, qFun d * if d = 1 then (1 / 2 : ℝ) else 1) = 1 - q₁ / 2 := by
      rw [Fin.sum_univ_three]
      simp only [qFun, Fin.isValue, ite_true]
      norm_num
      linarith
    rw [Finset.prod_const, Finset.card_fin, hstep]
  have h1M : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h_each_pi : ∀ π : Fin P → Fin 3,
      (2 ^ k : ℝ) * ((∏ s : Fin P, qFun (π s)) *
        (1 / 2 : ℝ) ^ (Finset.univ.filter (fun s : Fin P => π s = 1)).card) ≤
      ∑ r ∈ Finset.range (2 ^ k), (∏ s : Fin P, qFun (π s)) *
        ∏ s ∈ Finset.univ.filter (fun s : Fin P => π s = 1),
          Real.cos (Real.pi * ((r : ℝ) * (α π s : ℝ)) / (2 ^ k : ℝ)) ^ 2 := by
    intro π
    let S_π : Finset ℕ := (Finset.univ.filter (fun s : Fin P => π s = 1)).image Fin.val
    let a_π : ℕ → ℤ := fun n => if hn : n < P then α π ⟨n, hn⟩ else 0
    have hcard : S_π.card = (Finset.univ.filter (fun s : Fin P => π s = 1)).card :=
      Finset.card_image_of_injective _ Fin.val_injective
    have hprod_eq : ∀ r : ℕ,
        ∏ s ∈ Finset.univ.filter (fun s : Fin P => π s = 1),
            Real.cos (Real.pi * ((r : ℝ) * (α π s : ℝ)) / (2 ^ k : ℝ)) ^ 2 =
          ∏ n ∈ S_π, Real.cos (Real.pi * ((r : ℝ) * (a_π n : ℝ)) / (2 ^ k : ℝ)) ^ 2 := by
      intro r
      dsimp [S_π]
      rw [Finset.prod_image (fun x _ y _ hxy => Fin.val_injective hxy)]
      refine Finset.prod_congr rfl fun s _ => ?_
      dsimp [a_π]
      simp [s.isLt]
    simp_rw [hprod_eq]
    have hpar := parseval_cos_sq_prod_range_ge h1M S_π a_π
    rw [hcard] at hpar
    have hq_nn : 0 ≤ ∏ s : Fin P, qFun (π s) := Finset.prod_nonneg fun s _ => hqFun_nn (π s)
    rw [← Finset.mul_sum]
    have hmul := mul_le_mul_of_nonneg_left hpar hq_nn
    push_cast at hmul ⊢
    linarith [show (2 ^ k : ℝ) * ((∏ s : Fin P, qFun (π s)) *
        (1 / 2 : ℝ) ^ (Finset.univ.filter (fun s : Fin P => π s = 1)).card) =
      (∏ s : Fin P, qFun (π s)) * ((2 ^ k : ℝ) *
        (1 / 2 : ℝ) ^ (Finset.univ.filter (fun s : Fin P => π s = 1)).card) by ring]
  have hsum_pi := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => h_each_pi π
  rw [← Finset.mul_sum, hbinom] at hsum_pi
  rw [Finset.sum_comm]
  exact hsum_pi

/-! ## 3. Bundled Principal Declaration `#590` -/

/-- **Wall 1 Core `#590` Principal Declaration:**
Bundles the unconditional 2D carry-digit transducer, `4`-state `Z_half` even-carry propagation,
`bad2_zv` four-zero-digit collapse, endpoint Bézout `Z_V` exclusion, Pythagorean twin pairing
(`r ↔ r + 2^(k - 1)`), universal `k`-independent coupled twin cross-correlation & geometric-mean
supermartingales (`E_π[W_r * W_{r'}] ≤ G_half`, `E_π[√(W_r * W_{r'})] ≤ G_odd`), pathwise
twin-minimum floor, cross-regime (II + III) odd-frequency primitive-line halving, universal
gap-`G` `K`-persistence across loud intermediates, small-`j` loud-cluster forcing, and exact
single-path Parseval-Jensen diagonal lower bound (`DE-0215`). -/
theorem transducer_pythagorean_twin_gap_k_and_jensen_barrier_core :
    ((∀ inv2B s j : ℕ,
        gridSwapDigitV inv2B s j ≤ 2 ∧
          gridSwapDigitV inv2B (s + 1) j ≤ 2 ∧
          gridSwapQuotH inv2B s j ≤ 3 ∧
          gridSwapQuotH inv2B s (j + 1) ≤ 3 ∧
          4 * gridSwapDigitV inv2B s j + gridSwapQuotH inv2B s j =
            gridSwapDigitV inv2B (s + 1) j + 3 * gridSwapQuotH inv2B s (j + 1) ∧
          gridSwapQuotH inv2B s j % 2 =
            (gridSwapDigitV inv2B (s + 1) j + gridSwapQuotH inv2B s (j + 1)) % 2) ∧
      (∀ inv2B s j : ℕ,
        gridSwapDigitV inv2B (s + 1) j % 2 = 0 →
        gridSwapDigitV inv2B (s + 1) (j + 1) % 2 = 0 →
        gridSwapQuotH inv2B s j % 2 = 0 →
        (gridSwapQuotH inv2B s (j + 1) = 0 ∨ gridSwapQuotH inv2B s (j + 1) = 2) ∧
          (gridSwapQuotH inv2B s (j + 2) = 0 ∨ gridSwapQuotH inv2B s (j + 2) = 2) ∧
          gridSwapInvA inv2B (s + 1) j % 2 = 0 ∧
          gridSwapInvA inv2B (s + 1) (j + 1) % 2 = 0 ∧
          gridSwapInvA inv2B (s + 1) (j + 2) % 2 = 0) ∧
      (∀ {j x1 x2 : ℕ}, 4 * x1 ≡ x2 [MOD 3 ^ (j + 5)] →
        (((x1 / 3 ^ (j + 1)) % 9 = 0 ∧ (x2 / 3 ^ (j + 1)) % 9 = 0 ∧
            (x2 / 3 ^ (j + 2)) % 9 = 0 ∧ (x2 / 3 ^ (j + 3)) % 9 = 0) ↔
          ((4 * (x1 % 3 ^ (j + 1))) / 3 ^ (j + 1) = 0 ∧ (x1 / 3 ^ (j + 1)) % 81 = 0))) ∧
      (∀ {dP L A B_b j_b : ℕ}, 4 ^ L * A = B_b → B_b < 3 ^ (j_b + 1) →
        2 ^ (2 * dP) * B_b ≡ 1 [MOD 3 ^ (j_b + 3)] →
        dP ≠ 1 ∧ (1 ≤ L → dP ≠ 0))) ∧
    ((∀ {r k e a : ℕ}, 1 ≤ k → a % 2 = 0 →
        |Real.cos (Real.pi * (((r + 2 ^ (k - 1)) * (3 ^ e * a) : ℕ) : ℝ) / (2 ^ k : ℝ))| =
          |Real.cos (Real.pi * ((r * (3 ^ e * a) : ℕ) : ℝ) / (2 ^ k : ℝ))|) ∧
      (∀ {r k e a : ℕ}, 1 ≤ k → a % 2 = 1 →
        let θ1 : ℝ := Real.pi * ((r * (3 ^ e * a) : ℕ) : ℝ) / (2 ^ k : ℝ)
        let θ2 : ℝ := Real.pi * (((r + 2 ^ (k - 1)) * (3 ^ e * a) : ℕ) : ℝ) / (2 ^ k : ℝ)
        Real.cos θ1 ^ 2 + Real.cos θ2 ^ 2 = 1 ∧
          |Real.cos θ1| * |Real.cos θ2| ≤ 1 / 2 ∧
          Real.sqrt (|Real.cos θ1| * |Real.cos θ2|) ≤ 1 / Real.sqrt 2) ∧
      (∀ (S : Finset (ℤ × ℤ)), S.Nonempty → ∀ {U j_b : ℕ} {B_K B_xi : ℤ},
        (∀ p ∈ S, p.1 ≠ 0) → (∀ p ∈ S, p.2 ≠ 0) →
        (∀ p ∈ S, |p.1| ≤ B_K) → (∀ p ∈ S, |p.2| ≤ B_xi) →
        (∀ p ∈ S, (3 : ℤ) ^ (j_b + 1) ∣ (2 : ℤ) ^ U * p.1 - p.2) →
        2 * B_K * B_xi < (3 : ℤ) ^ (j_b + 1) →
        (∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p = q) →
        ∃ K0 xi0 : ℤ, K0 ≠ 0 ∧ 0 < xi0 ∧ Int.gcd K0 xi0 = 1 ∧
          (∀ p ∈ S, ∃ m : ℤ, m ≠ 0 ∧ p.1 = m * K0 ∧ p.2 = m * xi0 ∧
            |m| * |K0| ≤ B_K ∧ |m| * xi0 ≤ B_xi) ∧
          S.card ≤ 2 * min (B_K / |K0|).toNat (B_xi / xi0).toNat ∧
          ((∀ p ∈ S, p.2 % 2 ≠ 0) →
            xi0 % 2 ≠ 0 ∧
            S.card ≤ 2 * ((min (B_K / |K0|).toNat (B_xi / xi0).toNat + 1) / 2))) ∧
      (∀ {G j0 d u k : ℕ} {K0 K1 xi C : ℤ}, d ≤ 2 * G →
        2 * ((4 : ℤ) ^ G + (3 : ℤ) ^ (2 * G)) ≤ C →
        (3 : ℤ) ^ (j0 + 1) ∣ (2 : ℤ) ^ (u + 2 * G + k) * K0 - xi →
        (3 : ℤ) ^ (j0 + d + 1) ∣ (2 : ℤ) ^ (u + k) * K1 - xi →
        |K0| * C < 2 * (3 : ℤ) ^ (j0 + 1) → |K1| * C < 2 * (3 : ℤ) ^ (j0 + d + 1) →
        K1 = (4 : ℤ) ^ G * K0) ∧
      (∀ {T G P2 k : ℕ} {xi C : ℤ} (s j : ℕ → ℕ) (K : ℕ → ℤ),
        2 * ((4 : ℤ) ^ G + (3 : ℤ) ^ (2 * G)) ≤ C →
        2 * (3 : ℤ) ^ (j 0 + 1) ≤ C →
        0 < |xi| → |xi| < (3 : ℤ) ^ (j T + 1) → 2 * s T ≤ P2 →
        (∀ t < T, s t ≤ s (t + 1) ∧ s (t + 1) - s t ≤ G ∧
          j t ≤ j (t + 1) ∧ j (t + 1) - j t ≤ 2 * (s (t + 1) - s t)) →
        (∀ t ≤ T, (3 : ℤ) ^ (j t + 1) ∣ (2 : ℤ) ^ (P2 - 2 * s t + k) * K t - xi) →
        (∀ t ≤ T, |K t| * C < 2 * (3 : ℤ) ^ (j t + 1)) → False)) ∧
    ((∀ (P : ℕ) (q₀ q₁ q₂ c_pair cG C G : ℕ → ℤ → ℝ),
        (∀ s j, s < P → 0 ≤ q₀ s j ∧ 0 ≤ q₁ s j ∧ 0 ≤ q₂ s j) →
        (∀ s j, s < P → 0 ≤ c_pair s j ∧ c_pair s j ≤ cG s j) →
        (∀ s j, s ≤ P → 0 ≤ C s j) →
        (∀ j, C P j ≤ G P j) →
        (∀ s j, s < P →
          C s j ≤ q₀ s j * C (s + 1) j + q₁ s j * c_pair s j * C (s + 1) (j + 1) +
            q₂ s j * C (s + 1) (j + 2)) →
        (∀ s j, s < P →
          q₀ s j * G (s + 1) j + q₁ s j * cG s j * G (s + 1) (j + 1) +
            q₂ s j * G (s + 1) (j + 2) ≤ G s j) →
        ∀ s ≤ P, ∀ j : ℤ, C s j ≤ G s j) ∧
      (∀ (S S_odd : Finset ℕ), S_odd ⊆ S → ∀ (c1 c2 : ℕ → ℝ),
        (∀ i ∈ S, 0 ≤ c1 i ∧ c1 i ≤ 1 ∧ 0 ≤ c2 i ∧ c2 i ≤ 1) →
        (∀ i ∈ S_odd, c1 i * c2 i ≤ 1 / 2) →
        (∏ i ∈ S, c1 i) * (∏ i ∈ S, c2 i) ≤ (1 / 2 : ℝ) ^ S_odd.card ∧
          min (∏ i ∈ S, c1 i) (∏ i ∈ S, c2 i) ≤ (1 / Real.sqrt 2) ^ S_odd.card) ∧
      (∀ (k P : ℕ) (q₀ q₁ q₂ : ℝ), 0 ≤ q₀ → 0 ≤ q₁ → 0 ≤ q₂ → q₀ + q₁ + q₂ = 1 →
        ∀ (α : (Fin P → Fin 3) → Fin P → ℤ),
        (2 ^ k : ℝ) * (1 - q₁ / 2) ^ P ≤
          ∑ r ∈ Finset.range (2 ^ k), ∑ π : Fin P → Fin 3,
            (∏ s : Fin P, (if π s = 0 then q₀ else if π s = 1 then q₁ else q₂)) *
              ∏ s ∈ Finset.univ.filter (fun s : Fin P => π s = 1),
                Real.cos (Real.pi * ((r : ℝ) * (α π s : ℝ)) / (2 ^ k : ℝ)) ^ 2)) :=
  ⟨⟨carry_digit_transducer_exact,
    zhalf_transducer_even_carry_propagation,
    fun h => bad2_zv_iff_four_zero_digits_and_zero_carry h,
    fun h4L hBlt hcong => zv_impossible_at_terminal_column h4L hBlt hcong⟩,
   ⟨fun hk ha => pythagorean_twin_even_cos_eq hk ha,
    fun hk ha => pythagorean_twin_odd_sum_sq_eq_one hk ha,
    fun S hS {_ _ _ _} hKn hxn hBK hBxi hcg hdet hinj =>
      cross_regime_r2_r3_odd_primitive_line_card_le S hS hKn hxn hBK hBxi hcg hdet hinj,
    fun hd hC hc0 hc1 hb0 hb1 => smallGammaK_gap_G_persistence hd hC hc0 hc1 hb0 hb1,
    fun s j K hC hs0 hxp hxl hse hst hc hb =>
      regime3_gap_G_loud_cluster_forced_from_small_j s j K hC hs0 hxp hxl hse hst hc hb⟩,
   ⟨coupled_twin_cross_tilted_supermartingale_le,
    pythagorean_twin_pathwise_min_le,
    jensen_parseval_diagonal_lower_bound⟩⟩

end

end CollatzAnalytic.TwinGeometricMeanAndJensenDiagonalBarrierCore

-- APAF Bioinformatics | TwinGeometricMeanAndJensenDiagonalBarrierCore.lean | Approved | 2026-12-18
