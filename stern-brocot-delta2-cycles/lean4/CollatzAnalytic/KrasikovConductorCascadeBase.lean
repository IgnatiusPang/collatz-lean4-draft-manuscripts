/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovConductorCascadeDefs

/-!
# Primitive Shell Energy Cascade & Haar Rigidity (`#651` Base 3 Facade: Section 2)

Re-exports `CollatzAnalytic.KrasikovConductorCascadeDefs` (Section 1: exact
conductor-shift vanishing, primitive-on-imprimitive vanishing, and imprimitive-block
nilpotency) inside the same namespace, and proves the Bessel inequality, weighted and
uniform primitive shell energy cascades, `p = 3, alpha = 1` boost, and locally-constant
Haar rigidity.
-/

namespace CollatzAnalytic.KrasikovConductorCascadeBase

noncomputable section

open scoped BigOperators Classical
open Complex Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovHenselAndPositivityBase
open CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore
open CollatzAnalytic.KrasikovTwoMapEntropyRigidityBase
open CollatzAnalytic.KrasikovMultiplicativeConvolutionBase
open CollatzAnalytic.KrasikovDirichletConductorShiftBase

/-! ## 2. Bessel Inequality & Exact Primitive Shell Energy Cascade -/

/-- Finite orthonormal-row Bessel inequality: `∑_{t ∈ S} ‖∑_{s ∈ T} U_{t,s} v_s‖² ≤ ∑_{s ∈ T} ‖v_s‖²`. -/
private lemma orthonormal_rows_bessel {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (U : α → β → ℂ) (v : β → ℂ)
    (horth : ∀ t₁ ∈ S, ∀ t₂ ∈ S,
      ∑ s ∈ T, U t₁ s * star (U t₂ s) = if t₁ = t₂ then 1 else 0) :
    ∑ t ∈ S, ‖∑ s ∈ T, U t s * v s‖ ^ 2 ≤ ∑ s ∈ T, ‖v s‖ ^ 2 := by
  let c : α → ℂ := fun t => ∑ s ∈ T, U t s * v s
  have hnn : 0 ≤ ∑ s ∈ T, (‖v s - ∑ t ∈ S, c t * star (U t s)‖ ^ 2) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ s ∈ T, ((‖v s - ∑ t ∈ S, c t * star (U t s)‖ ^ 2 : ℝ) : ℂ) =
      (∑ s ∈ T, ((‖v s‖ ^ 2 : ℝ) : ℂ)) - ∑ t ∈ S, ((‖c t‖ ^ 2 : ℝ) : ℂ) := by
    have hns : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
      rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
    simp_rw [hns]
    have hterm : ∀ s ∈ T,
        (v s - ∑ t ∈ S, c t * star (U t s)) * star (v s - ∑ t ∈ S, c t * star (U t s)) =
          v s * star (v s) -
          (∑ t ∈ S, c t * star (U t s * v s)) -
          (∑ t ∈ S, star (c t) * (U t s * v s)) +
          ∑ t₁ ∈ S, ∑ t₂ ∈ S, (c t₁ * star (c t₂)) * (U t₂ s * star (U t₁ s)) := fun s _ => by
      have hstar_sum : star (∑ t ∈ S, c t * star (U t s)) = ∑ t ∈ S, star (c t) * U t s := by
        rw [star_sum]
        exact Finset.sum_congr rfl fun t _ => by rw [star_mul', star_star, mul_comm]
      rw [star_sub, hstar_sum]
      have h1 : (∑ t ∈ S, c t * star (U t s)) * star (v s) = ∑ t ∈ S, c t * star (U t s * v s) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by simp only [star_mul']; ring
      have h2 : v s * ∑ t ∈ S, star (c t) * U t s = ∑ t ∈ S, star (c t) * (U t s * v s) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      have h3 : (∑ t₁ ∈ S, c t₁ * star (U t₁ s)) * (∑ t₂ ∈ S, star (c t₂) * U t₂ s) =
          ∑ t₁ ∈ S, ∑ t₂ ∈ S, (c t₁ * star (c t₂)) * (U t₂ s * star (U t₁ s)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t₂ _ => by ring
      linear_combination -h1 - h2 + h3
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib]
    have hA : ∑ s ∈ T, ∑ t ∈ S, c t * star (U t s * v s) = ∑ t ∈ S, c t * star (c t) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => by
        rw [← Finset.mul_sum]; dsimp [c]; rw [map_sum]
    have hB : ∑ s ∈ T, ∑ t ∈ S, star (c t) * (U t s * v s) = ∑ t ∈ S, c t * star (c t) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => by
        rw [← Finset.mul_sum]; dsimp [c]; ring
    have hC : ∑ s ∈ T, ∑ t₁ ∈ S, ∑ t₂ ∈ S, (c t₁ * star (c t₂)) * (U t₂ s * star (U t₁ s)) =
        ∑ t ∈ S, c t * star (c t) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
      rw [Finset.sum_comm]
      have hin : ∀ t₂ ∈ S, ∑ s ∈ T, (c t₁ * star (c t₂)) * (U t₂ s * star (U t₁ s)) =
          if t₂ = t₁ then c t₁ * star (c t₁) else 0 := fun t₂ ht₂ => by
        rw [← Finset.mul_sum, horth t₂ ht₂ t₁ ht₁]; split_ifs with he
        · subst he; ring
        · ring
      rw [Finset.sum_congr rfl hin]; simp [ht₁]
    rw [hA, hB, hC]; ring
  have hre := congrArg Complex.re hexp
  simp only [Complex.re_sum, Complex.sub_re, Complex.ofReal_re] at hre
  linarith

private lemma conductorShift_vanish_off_prim {p k t s : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hk : 1 ≤ k)
    (ht : t ∈ primFreqSetP p k)
    (hs : s ∈ Finset.range (Nat.totient (p ^ (k + 1))) \ primFreqSetP p (k + 1)) :
    conductorShiftMatrix p k c t s = 0 := by
  have ⟨hsr, hnot⟩ := Finset.mem_sdiff.mp hs
  have hdvd : p ∣ s := by
    by_contra hnd; apply hnot
    refine Finset.mem_filter.mpr ⟨hsr, ?_⟩
    unfold isPrimitiveFreqP; rw [ite_eq_right (by omega)]; exact ⟨Finset.mem_range.mp hsr, hnd⟩
  exact conductorShiftMatrix_prim_vanishes_on_imprim hp hp_odd hc hord2 hk
    (Finset.mem_filter.mp ht).2 hdvd

private lemma primShell_conductorShift_orth {p k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hk : 1 ≤ k)
    {t₁ t₂ : ℕ} (ht₁ : t₁ ∈ primFreqSetP p k) (ht₂ : t₂ ∈ primFreqSetP p k) :
    ∑ s ∈ primFreqSetP p (k + 1),
      (((Real.sqrt (p : ℝ) : ℝ) : ℂ) * conductorShiftMatrix p k c t₁ s) *
        star (((Real.sqrt (p : ℝ) : ℝ) : ℂ) * conductorShiftMatrix p k c t₂ s) =
      if t₁ = t₂ then 1 else 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hS_lt : ∀ t ∈ primFreqSetP p k, t < Nat.totient (p ^ k) :=
    fun t ht => Finset.mem_range.mp (Finset.mem_filter.mp ht).1
  have hsub : primFreqSetP p (k + 1) ⊆ Finset.range (Nat.totient (p ^ (k + 1))) :=
    Finset.filter_subset _ _
  have hfull := conductorShiftMatrix_row_orthogonality hp hp_odd hc hord2 hk (hS_lt t₁ ht₁) (hS_lt t₂ ht₂)
  have hsplit := Finset.sum_sdiff hsub
    (f := fun s => conductorShiftMatrix p k c t₁ s * star (conductorShiftMatrix p k c t₂ s))
  have hzero : ∑ s ∈ Finset.range (Nat.totient (p ^ (k + 1))) \ primFreqSetP p (k + 1),
      conductorShiftMatrix p k c t₁ s * star (conductorShiftMatrix p k c t₂ s) = 0 :=
    Finset.sum_eq_zero fun s hs => by
      rw [conductorShift_vanish_off_prim hp hp_odd hc hord2 hk ht₁ hs, zero_mul]
  rw [hzero, zero_add] at hsplit
  have hC_eq := hsplit.trans hfull
  calc _ = (((Real.sqrt (p : ℝ)) ^ 2 : ℝ) : ℂ) *
            ∑ s ∈ primFreqSetP p (k + 1),
              conductorShiftMatrix p k c t₁ s * star (conductorShiftMatrix p k c t₂ s) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by
              rw [star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    _ = ((p : ℝ) : ℂ) * (if t₁ = t₂ then (1 / (p : ℂ)) else 0) := by
          rw [Real.sq_sqrt hp_pos.le, hC_eq]
    _ = if t₁ = t₂ then 1 else 0 := by
          split_ifs with he
          · push_cast; field_simp [show (p : ℂ) ≠ 0 by exact_mod_cast hp.ne_zero]
          · simp

private lemma primShell_row_norm_sq {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hα : 0 < α) (hμ : 0 < μ)
    (heq : ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u)
    (hk : 1 ≤ k) {t : ℕ} (ht : t ∈ primFreqSetP p k) :
    ‖∑ s ∈ primFreqSetP p (k + 1),
        (((Real.sqrt (p : ℝ) : ℝ) : ℂ) * conductorShiftMatrix p k c t s) *
          dirichletHatP p (k + 1) (σ (k + 1)) s‖ ^ 2 =
      (μ ^ 2 / (p : ℝ) ^ (2 * α - 1)) *
        ‖(((2 : ℝ) ^ α : ℝ) : ℂ) - dirichletCharP p k t 2‖ ^ 2 * ‖dirichletHatP p k (σ k) t‖ ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hsub : primFreqSetP p (k + 1) ⊆ Finset.range (Nat.totient (p ^ (k + 1))) :=
    Finset.filter_subset _ _
  have hsplit := Finset.sum_sdiff hsub
    (f := fun s => conductorShiftMatrix p k c t s * dirichletHatP p (k + 1) (σ (k + 1)) s)
  have hz : ∑ s ∈ Finset.range (Nat.totient (p ^ (k + 1))) \ primFreqSetP p (k + 1),
      conductorShiftMatrix p k c t s * dirichletHatP p (k + 1) (σ (k + 1)) s = 0 :=
    Finset.sum_eq_zero fun s hs => by
      rw [conductorShift_vanish_off_prim hp hp_odd hc hord2 hk ht hs, zero_mul]
  rw [hz, zero_add] at hsplit
  have hfact1 := (dirichletHat_sigma_eq_mul hp hp_odd hord2 hα hμ heq hk t).2
  have hfact2 := dirichletHat_tau_eq_sum_conductorShift (σ := σ) hp hp_odd hc hord2 hα hμ hk t
  have hfact := hfact1.symm.trans hfact2
  set cSqrt : ℂ := ((Real.sqrt (p : ℝ) : ℝ) : ℂ)
  set cMu : ℂ := ((μ / (p : ℝ) ^ α : ℝ) : ℂ)
  have hsum_eq : ∑ s ∈ primFreqSetP p (k + 1),
      (cSqrt * conductorShiftMatrix p k c t s) *
        dirichletHatP p (k + 1) (σ (k + 1)) s =
      cSqrt * (cMu * ((((2 : ℝ) ^ α : ℝ) : ℂ) - dirichletCharP p k t 2) *
        dirichletHatP p k (σ k) t) := by
    have hmul_out : ∑ s ∈ primFreqSetP p (k + 1),
        (cSqrt * conductorShiftMatrix p k c t s) *
          dirichletHatP p (k + 1) (σ (k + 1)) s =
        cSqrt * ∑ s ∈ primFreqSetP p (k + 1),
          conductorShiftMatrix p k c t s * dirichletHatP p (k + 1) (σ (k + 1)) s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    rw [hmul_out, hsplit]
    exact congrArg (cSqrt * ·) hfact.symm
  rw [hsum_eq, norm_mul, norm_mul, norm_mul,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_of_nonneg (by positivity : 0 ≤ μ / (p : ℝ) ^ α),
      mul_pow, mul_pow, mul_pow, Real.sq_sqrt hp_pos.le, div_pow]
  have hpp : (p : ℝ) * (μ ^ 2 / ((p : ℝ) ^ α) ^ 2) = μ ^ 2 / (p : ℝ) ^ (2 * α - 1) := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ α) 2, ← Real.rpow_mul hp_pos.le,
        show α * (2 : ℕ) = 2 * α by push_cast; ring,
        Real.rpow_sub hp_pos, Real.rpow_one]
    field_simp [hp_pos.ne', (Real.rpow_pos_of_pos hp_pos (2 * α)).ne']
  calc (p : ℝ) * (μ ^ 2 / ((p : ℝ) ^ α) ^ 2 * ‖(((2 : ℝ) ^ α : ℝ) : ℂ) - dirichletCharP p k t 2‖ ^ 2 *
          ‖dirichletHatP p k (σ k) t‖ ^ 2)
      = ((p : ℝ) * (μ ^ 2 / ((p : ℝ) ^ α) ^ 2)) *
          ‖(((2 : ℝ) ^ α : ℝ) : ℂ) - dirichletCharP p k t 2‖ ^ 2 * ‖dirichletHatP p k (σ k) t‖ ^ 2 := by ring
    _ = _ := by rw [hpp]

/-- **Weighted & Uniform Primitive Shell Energy Cascade (`0` Axioms).** -/
theorem primShellEnergy_cascade {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hα : 0 < α) (hμ : 0 < μ)
    (heq : ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u)
    (hk : 1 ≤ k) :
    let m₁ : ℝ := μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α
    (μ ^ 2 / (p : ℝ) ^ (2 * α - 1)) *
      ∑ t ∈ primFreqSetP p k,
        ‖(((2 : ℝ) ^ α : ℝ) : ℂ) - dirichletCharP p k t 2‖ ^ 2 * ‖dirichletHatP p k (σ k) t‖ ^ 2 ≤
      primShellEnergy p (k + 1) σ ∧
    (p : ℝ) * m₁ ^ 2 * primShellEnergy p k σ ≤ primShellEnergy p (k + 1) σ := by
  intro m₁
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have hbessel := orthonormal_rows_bessel (primFreqSetP p k) (primFreqSetP p (k + 1))
    (fun t s => ((Real.sqrt (p : ℝ) : ℝ) : ℂ) * conductorShiftMatrix p k c t s)
    (fun s => dirichletHatP p (k + 1) (σ (k + 1)) s)
    (fun _ ht₁ _ ht₂ => primShell_conductorShift_orth hp hp_odd hc hord2 hk ht₁ ht₂)
  have hw : (μ ^ 2 / (p : ℝ) ^ (2 * α - 1)) *
      ∑ t ∈ primFreqSetP p k,
        ‖(((2 : ℝ) ^ α : ℝ) : ℂ) - dirichletCharP p k t 2‖ ^ 2 * ‖dirichletHatP p k (σ k) t‖ ^ 2 ≤
      primShellEnergy p (k + 1) σ := by
    rw [Finset.mul_sum]
    have hlhs := Finset.sum_congr rfl fun t ht =>
      (by rw [primShell_row_norm_sq hp hp_odd hc hord2 hα hμ heq hk ht]; ring :
        (μ ^ 2 / (p : ℝ) ^ (2 * α - 1)) *
          (‖(((2 : ℝ) ^ α : ℝ) : ℂ) - dirichletCharP p k t 2‖ ^ 2 * ‖dirichletHatP p k (σ k) t‖ ^ 2) =
          ‖∑ s ∈ primFreqSetP p (k + 1),
            (((Real.sqrt (p : ℝ) : ℝ) : ℂ) * conductorShiftMatrix p k c t s) *
              dirichletHatP p (k + 1) (σ (k + 1)) s‖ ^ 2)
    rw [hlhs]; exact hbessel
  refine ⟨hw, le_trans ?_ hw⟩
  have hcoef_eq : (p : ℝ) * m₁ ^ 2 = (μ ^ 2 / (p : ℝ) ^ (2 * α - 1)) * ((2 : ℝ) ^ α - 1) ^ 2 := by
    dsimp [m₁]; rw [div_pow, mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ α) 2,
      ← Real.rpow_mul hp_pos.le, show α * (2 : ℕ) = 2 * α by push_cast; ring,
      Real.rpow_sub hp_pos, Real.rpow_one]
    field_simp [hp_pos.ne', (Real.rpow_pos_of_pos hp_pos (2 * α)).ne']
  rw [hcoef_eq, mul_assoc, primShellEnergy, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
  have hlb : (2 : ℝ) ^ α - 1 ≤ ‖(((2 : ℝ) ^ α : ℝ) : ℂ) - dirichletCharP p k t 2‖ := by
    have htri := norm_sub_norm_le (((2 : ℝ) ^ α : ℝ) : ℂ) (dirichletCharP p k t 2)
    rw [Complex.norm_of_nonneg (by linarith), dirichletCharP, cycRoot_norm] at htri
    exact htri
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hlb 2) (sq_nonneg _)

/-- Sharp `p = 3, α = 1` level-1-to-2 boost: `E_prim(2) ≥ 3 * μ² * E_prim(1)`. -/
theorem p3_alpha1_primShellEnergy_boost {c : ℤ} {μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hμ : 0 < μ)
    (heq : ∀ u ∈ coprimeModP 3 1,
      ((3 : ℝ) / 2) ^ (1 : ℝ) / μ * σ 2 (oddChildModP 3 c 2 u) +
        (2 : ℝ) ^ (-(1 : ℝ)) * σ 1 (div2ModP 3 1 u) = σ 1 u) :
    3 * μ ^ 2 * primShellEnergy 3 1 σ ≤ primShellEnergy 3 2 σ := by
  have hord2 : orderOf (2 : ZMod (3 ^ 2)) = 3 * (3 - 1) := by
    have hdvd : orderOf (2 : ZMod (3 ^ 2)) ∣ 6 :=
      orderOf_dvd_of_pow_eq_one (by decide : (2 : ZMod (3 ^ 2)) ^ 6 = 1)
    have hpos : 0 < orderOf (2 : ZMod (3 ^ 2)) := Nat.pos_of_dvd_of_pos hdvd (by decide)
    have hne1 : orderOf (2 : ZMod (3 ^ 2)) ≠ 1 := fun h => by
      have := pow_orderOf_eq_one (2 : ZMod (3 ^ 2)); rw [h] at this; revert this; decide
    have hne2 : orderOf (2 : ZMod (3 ^ 2)) ≠ 2 := fun h => by
      have := pow_orderOf_eq_one (2 : ZMod (3 ^ 2)); rw [h] at this; revert this; decide
    have hne3 : orderOf (2 : ZMod (3 ^ 2)) ≠ 3 := fun h => by
      have := pow_orderOf_eq_one (2 : ZMod (3 ^ 2)); rw [h] at this; revert this; decide
    have hle : orderOf (2 : ZMod (3 ^ 2)) ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    have hmem : orderOf (2 : ZMod (3 ^ 2)) = 6 := by
      have := Nat.dvd_of_mod_eq_zero (Nat.mod_eq_zero_of_dvd hdvd)
      interval_cases orderOf (2 : ZMod (3 ^ 2)) <;> omega
    omega
  have hw := (primShellEnergy_cascade (p := 3) (k := 1) (c := c) (α := 1) (μ := μ)
    (by decide) (by decide) hc hord2 (by norm_num) hμ heq le_rfl).1
  have hset : primFreqSetP 3 1 = {1} := by
    ext t; simp [primFreqSetP, isPrimitiveFreqP, Nat.totient_prime (by decide : Nat.Prime 3)]
    omega
  have hchi2 : dirichletCharP 3 1 1 2 = -1 := by
    rw [dirichletCharP_two_eq (by decide) (by decide) hord2 le_rfl,
        pow_one, Nat.totient_prime (by decide : Nat.Prime 3)]
    unfold cycRoot
    rw [show (3 - 1 : ℕ) = 2 by decide]
    simp only [Nat.cast_one, Int.cast_one, mul_one]
    rw [show -(2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ)) =
        -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
  rw [hset, Finset.sum_singleton, hchi2] at hw
  have hnorm : ‖(((2 : ℝ) ^ (1 : ℝ) : ℝ) : ℂ) - (-1 : ℂ)‖ ^ 2 = 9 := by norm_num
  rw [hnorm] at hw
  have hE1 : primShellEnergy 3 1 σ = ‖dirichletHatP 3 1 (σ 1) 1‖ ^ 2 := by
    unfold primShellEnergy; rw [hset, Finset.sum_singleton]
  rw [hE1]
  have hcoef : (μ ^ 2 / (3 : ℝ) ^ (2 * (1 : ℝ) - 1)) * 9 = 3 * μ ^ 2 := by norm_num; ring
  calc 3 * μ ^ 2 * ‖dirichletHatP 3 1 (σ 1) 1‖ ^ 2
      = (μ ^ 2 / (3 : ℝ) ^ (2 * (1 : ℝ) - 1)) * (9 * ‖dirichletHatP 3 1 (σ 1) 1‖ ^ 2) := by
          rw [← mul_assoc, hcoef]
    _ ≤ primShellEnergy 3 2 σ := hw

/-- **Locally-Constant Haar Rigidity (`0` Axioms).**
If all primitive shells above level `K` vanish, then `σ = haarProbSystem p` and
`μ = kirchhoffLamP p α`. -/
theorem locally_constant_haar_rigidity {p : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hα : 0 < α) (hμ : 0 < μ) (hproj : IsProjectiveProbSystem p σ)
    (heq : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u)
    (hloc : ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ, K < m → primShellEnergy p m σ = 0) :
    (∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k, σ k u = haarProbSystem p k u) ∧
    μ = kirchhoffLamP p α := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have hm1_pos : 0 < μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α := by positivity
  obtain ⟨K, hK1, hK⟩ := hloc
  have hE_zero : ∀ m : ℕ, 1 ≤ m → primShellEnergy p m σ = 0 := by
    intro m hm
    by_cases hgt : K < m
    · exact hK m hgt
    · have hdown : ∀ d : ℕ, d ≤ K → primShellEnergy p (K + 1 - d) σ = 0 := fun d => by
        induction d with
        | zero => intro _; exact hK (K + 1) (by omega)
        | succ d ih =>
            intro hdk
            have h1 : 1 ≤ K - d := by omega
            have hcas := (primShellEnergy_cascade hp hp_odd hc hord2 hα hμ (heq (K - d) h1) h1).2
            rw [show K - d + 1 = K + 1 - d by omega, ih (by omega)] at hcas
            have hnn : 0 ≤ primShellEnergy p (K - d) σ :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hcp : 0 < (p : ℝ) * (μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α) ^ 2 := by positivity
            have he0 : primShellEnergy p (K - d) σ = 0 := by nlinarith
            simpa [show K + 1 - (d + 1) = K - d by omega] using he0
      have := hdown (K + 1 - m) (by omega)
      rwa [show K + 1 - (K + 1 - m) = m by omega] at this
  have hhat_prim_zero : ∀ m : ℕ, 1 ≤ m → ∀ t ∈ primFreqSetP p m, dirichletHatP p m (σ m) t = 0 := by
    intro m hm t ht
    have hs := hE_zero m hm
    have hnn : ∀ s ∈ primFreqSetP p m, 0 ≤ ‖dirichletHatP p m (σ m) s‖ ^ 2 := fun _ _ => sq_nonneg _
    have h0 : ‖dirichletHatP p m (σ m) t‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hs t ht
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hpull : ∀ k t : ℕ, 1 ≤ k →
      dirichletHatP p (k + 1) (σ (k + 1)) (p * t) = dirichletHatP p k (σ k) t := fun k t hk => by
    unfold dirichletHatP
    have hchar_eq : ∀ r ∈ coprimeModP p (k + 1),
        dirichletCharP p (k + 1) (p * t) r = dirichletCharP p k t (r % p ^ k) := fun r hr => by
      have hrel := totient_prime_pow_succ hp hk
      have hDk_pos : 0 < Nat.totient (p ^ k) := Nat.totient_pos.mpr (pow_pos hp.pos k)
      have hDk1_pos : 0 < Nat.totient (p ^ (k + 1)) := Nat.totient_pos.mpr (pow_pos hp.pos (k + 1))
      have hr_mod : r % p ^ k ∈ coprimeModP p k := coprimeModP_mem_iff.mpr ⟨
        Nat.mod_lt _ (pow_pos hp.pos k), by
          rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; exact (coprimeModP_mem_iff.mp hr).2⟩
      have h2eq : 2 ^ dlog2ModP p (k + 1) r % p ^ k = 2 ^ dlog2ModP p k (r % p ^ k) % p ^ k := by
        have h1 := pow2ModP_dlog2ModP hp hp_odd hord2 (by omega : 1 ≤ k + 1) hr
        have h2 := pow2ModP_dlog2ModP hp hp_odd hord2 hk hr_mod
        unfold pow2ModP at h1 h2
        calc 2 ^ dlog2ModP p (k + 1) r % p ^ k
            = (2 ^ dlog2ModP p (k + 1) r % p ^ (k + 1)) % p ^ k :=
              (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega : k ≤ k + 1))).symm
          _ = r % p ^ k := by rw [h1]
          _ = 2 ^ dlog2ModP p k (r % p ^ k) % p ^ k := h2.symm
      have hord_k : twoOrderP p k = Nat.totient (p ^ k) :=
        orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord2 k hk
      have hdj : (dlog2ModP p (k + 1) r : ℤ) ≡ (dlog2ModP p k (r % p ^ k) : ℤ)
          [ZMOD (Nat.totient (p ^ k) : ℤ)] := by
        set a := dlog2ModP p (k + 1) r; set b := dlog2ModP p k (r % p ^ k)
        have h2u : IsUnit (2 : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime 2 (p ^ k)).mpr
          ((Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
            have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega).pow_right k)
        have hz : (2 : ZMod (p ^ k)) ^ a = (2 : ZMod (p ^ k)) ^ b := by
          have := (ZMod.natCast_eq_natCast_iff (2 ^ a) (2 ^ b) (p ^ k)).mpr h2eq
          push_cast at this; exact this
        have hdvd : Nat.totient (p ^ k) ∣ (max a b - min a b) := by
          rw [← hord_k]; unfold twoOrderP; refine orderOf_dvd_of_pow_eq_one ?_
          rcases le_total a b with hle | hle
          · rw [max_eq_right hle, min_eq_left hle]
            exact (h2u.pow a).mul_left_cancel (by rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hz])
          · rw [max_eq_left hle, min_eq_right hle]
            exact (h2u.pow b).mul_left_cancel (by rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hz])
        refine Int.modEq_iff_dvd.mpr ?_
        rcases le_total a b with hle | hle
        · rw [max_eq_right hle, min_eq_left hle] at hdvd; rcases hdvd with ⟨q, hq⟩
          exact ⟨q, by
            have : (b : ℤ) - (a : ℤ) = (Nat.totient (p ^ k) : ℤ) * (q : ℤ) := by
              rw [← Nat.cast_sub hle, hq]; push_cast; ring
            linarith⟩
        · rw [max_eq_left hle, min_eq_right hle] at hdvd; rcases hdvd with ⟨q, hq⟩
          exact ⟨-(q : ℤ), by
            have : (a : ℤ) - (b : ℤ) = (Nat.totient (p ^ k) : ℤ) * (q : ℤ) := by
              rw [← Nat.cast_sub hle, hq]; push_cast; ring
            linarith⟩
      unfold dirichletCharP cycRoot
      have harg : ((p * t : ℕ) : ℤ) * (dlog2ModP p (k + 1) r : ℤ) ≡
          (p : ℤ) * ((t : ℤ) * (dlog2ModP p k (r % p ^ k) : ℤ)) [ZMOD (Nat.totient (p ^ (k + 1)) : ℤ)] := by
        rcases Int.modEq_iff_dvd.mp hdj.symm with ⟨w, hw⟩
        refine Int.modEq_iff_dvd.mpr ⟨-((t : ℤ) * w), ?_⟩
        rw [hrel]; push_cast; linear_combination -(p : ℤ) * (t : ℤ) * hw
      change cycRoot (Nat.totient (p ^ (k + 1))) _ = cycRoot (Nat.totient (p ^ k)) _
      rw [cycRoot_eq_of_modEq hDk1_pos harg]
      unfold cycRoot; congr 1
      have hrelC : (Nat.totient (p ^ (k + 1)) : ℂ) = (p : ℂ) * (Nat.totient (p ^ k) : ℂ) := by
        exact_mod_cast hrel
      rw [hrelC]; push_cast
      have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp [hpc]
    rw [Finset.sum_congr rfl fun r hr => by rw [hchar_eq r hr]]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := coprimeModP p (k + 1)) (t := coprimeModP p k) (g := fun r => r % p ^ k)
      (fun r hr => coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp.pos k), by
        rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; exact (coprimeModP_mem_iff.mp hr).2⟩)
      (fun r => (σ (k + 1) r : ℂ) * dirichletCharP p k t (r % p ^ k))
    rw [← hfib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have h1 : ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u),
        (σ (k + 1) r : ℂ) * dirichletCharP p k t (r % p ^ k) =
        (∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u), (σ (k + 1) r : ℂ)) *
          dirichletCharP p k t u := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
    rw [h1]; congr 1
    exact_mod_cast hproj.proj k hk u hu
  have hhat_zero : ∀ k : ℕ, 1 ≤ k → ∀ t : ℕ, 0 < t → t < Nat.totient (p ^ k) →
      dirichletHatP p k (σ k) t = 0 := fun k => by
    induction k with
    | zero => intro h; omega
    | succ k ih =>
        intro _ t ht0 ht
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
        · exact hhat_prim_zero 1 le_rfl t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, by
            unfold isPrimitiveFreqP; rw [if_pos rfl]
            rw [pow_one, Nat.totient_prime hp] at ht; exact ⟨ht0, ht⟩⟩)
        · by_cases hpd : p ∣ t
          · rcases hpd with ⟨t', rfl⟩
            rw [hpull k t' hk_pos]
            have hrel := totient_prime_pow_succ hp hk_pos
            exact ih hk_pos t' (Nat.pos_of_mul_pos_left ht0) (by rw [hrel] at ht; nlinarith [hp.pos])
          · exact hhat_prim_zero (k + 1) (by omega) t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, by
              unfold isPrimitiveFreqP; rw [if_neg (by omega)]; exact ⟨ht, hpd⟩⟩)
  have hsig_haar : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k, σ k u = haarProbSystem p k u := by
    intro k hk u hu
    have hinv := dirichlet_fourier_inversion (f := σ k) hp hp_odd hord2 hk hu
    have hD_pos : 0 < Nat.totient (p ^ k) := Nat.totient_pos.mpr (pow_pos hp.pos k)
    have hsum : ∑ s ∈ Finset.range (Nat.totient (p ^ k)),
        dirichletHatP p k (σ k) s * star (dirichletCharP p k s u) = 1 := by
      have honly : ∀ s ∈ Finset.range (Nat.totient (p ^ k)),
          dirichletHatP p k (σ k) s * star (dirichletCharP p k s u) =
            if s = 0 then 1 else 0 := fun s hs => by
        by_cases hs0 : s = 0
        · subst hs0; rw [if_pos rfl]
          unfold dirichletHatP dirichletCharP
          simp only [Nat.cast_zero, zero_mul, cycRoot_zero, mul_one, star_one]
          exact_mod_cast hproj.sum_one k hk
        · rw [if_neg hs0, hhat_zero k hk s (by omega) (Finset.mem_range.mp hs), zero_mul]
      rw [Finset.sum_congr rfl honly]; simp [hD_pos]
    rw [hsum, mul_one] at hinv
    have hreal : σ k u = 1 / (Nat.totient (p ^ k) : ℝ) := by
      have := congrArg Complex.re hinv
      simpa [Complex.div_ofReal_re] using this
    rw [hreal]; unfold haarProbSystem; rw [card_coprimeModP_eq_totient hp hk]
  refine ⟨hsig_haar, ?_⟩
  have h1mem : 1 ∈ coprimeModP p 1 := coprimeModP_mem_iff.mpr ⟨by
    rw [pow_one]; have := hp.two_le; omega, by
    rw [Nat.mod_eq_of_lt (by have := hp.two_le; omega : 1 < p)]; decide⟩
  have he1 := heq 1 le_rfl 1 h1mem
  rw [hsig_haar 2 (by omega) _ (oddChildModP_mem_loc hp hp_odd hc (by omega)),
      hsig_haar 1 le_rfl _ (by simpa [div2PowP_one] using div2PowP_mem (j := 1) hp hp_odd le_rfl h1mem),
      hsig_haar 1 le_rfl 1 h1mem] at he1
  have hhaar := (haarProbSystem_isExactTwoMapEigenmeasure (c := c) (α := α) hp hp_odd hc hα).2 1 le_rfl 1 h1mem
  have hpos2 : 0 < haarProbSystem p 2 (oddChildModP p c 2 1) := by
    unfold haarProbSystem
    have := (coprimeModP_nonempty hp (by omega : 1 ≤ 2)).card_pos; positivity
  have hcoef_eq : ((p : ℝ) / 2) ^ α / μ = ((p : ℝ) / 2) ^ α / kirchhoffLamP p α := by
    have : ((p : ℝ) / 2) ^ α / μ * haarProbSystem p 2 (oddChildModP p c 2 1) =
        ((p : ℝ) / 2) ^ α / kirchhoffLamP p α * haarProbSystem p 2 (oddChildModP p c 2 1) := by
      linarith
    exact mul_right_cancel₀ hpos2.ne' this
  have hnum_ne : ((p : ℝ) / 2) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by positivity) α).ne'
  have hlam_pos : 0 < kirchhoffLamP p α := by unfold kirchhoffLamP; positivity
  have := congrArg (fun x => x⁻¹) (mul_left_cancel₀ hnum_ne (by
    simpa [div_eq_mul_inv] using hcoef_eq))
  simpa using this

end

end CollatzAnalytic.KrasikovConductorCascadeBase

/- APAF Bioinformatics | KrasikovConductorCascadeBase.lean | Approved | 2026-12-26 -/
