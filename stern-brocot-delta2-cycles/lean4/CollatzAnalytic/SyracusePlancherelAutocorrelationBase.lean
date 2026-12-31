/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracusePrimitiveAliasingAndCosetBase
import Mathlib.Tactic

/-!
# Syracuse Plancherel Affine-Autocorrelation and Real-Cone Pullback Base (Pillar 2)

Pure Mathlib formalisation of Pillar 2 of `SB #753` (Milestone B1) in namespace
`CollatzAnalytic`, reusing `SB #752` definitions and lemmas from
`CollatzAnalytic.SyracusePrimitiveAliasingAndCosetBase`:
`subH3Pow`, `card_subH3Pow`, `ZeroFibreSum3`, `syracusePhysicalLift`,
`syracusePreSpectrum`, `affineAutocorr3`, `kurtosisPre2`, `zero_non_primitive_leakage`,
`quadratic_symmetry`, `pre_spectrum_eq_coupling_apply`, `parseval_l2_and_plancherel_l4`,
`fibre_coset_autocorr_and_kurtosis`, and `real_cone_pullback_blowup`.

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
Zero `sorry`, zero `native_decide`, zero `maxHeartbeats`, zero `MeasureTheory`, zero `Padic`.
-/

namespace CollatzAnalytic

open Finset Complex
open scoped BigOperators

/-! ## Section 1: Pillar 2 Definitions -/

/-- The subgroup `H_{M+1} = {t < 3^(M+1) : t % 3 = 1}` of cardinality `3^M`. -/
def subH3Pow (M : ℕ) : Finset ℕ := (Finset.range (3 ^ (M + 1))).filter (fun t => t % 3 = 1)
/-- Zero-fibre-sum condition on `δ` across every mod-`3^(M-1)` unit fibre. -/
def ZeroFibreSum3 (M : ℕ) (δ : ℕ → ℝ) : Prop :=
  ∀ w₀ ∈ unitMod3Pow (M - 1), ∑ j ∈ Finset.range 3, δ (w₀ + j * 3 ^ (M - 1)) = 0
/-- Physical lift of `δ` from `U_M` into `U_{M+1}` supported on `{y ≡ 4, 7 (mod 9)}`. -/
noncomputable def syracusePhysicalLift (M : ℕ) (δ : ℕ → ℝ) (y : ℕ) : ℝ :=
  if y ∈ unitMod3Pow (M + 1) ∧ y % 3 = 1 ∧ ¬ (3 ∣ (y - 1) / 3) then 3 * δ ((y - 1) / 3) else 0
/-- Pre-multiplier Fourier spectrum on `U_{M+1}`. -/
noncomputable def syracusePreSpectrum (M : ℕ) (δ : ℕ → ℝ) (m' : ℕ) : ℂ :=
  (1 / ((2 * 3 ^ M : ℕ) : ℂ)) * ∑ y ∈ unitMod3Pow (M + 1), (syracusePhysicalLift M δ y : ℂ) * starRingEnd ℂ (chi3Pow (M + 1) m' y)
/-- Affine (`+1`-shifted) multiplicative autocorrelation on `H_{M+1}`. -/
noncomputable def affineAutocorr3 (M : ℕ) (δ : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ w ∈ unitMod3Pow M, if ((t * w + (t - 1) / 3) % 3 ^ M) ∈ unitMod3Pow M then δ w * δ ((t * w + (t - 1) / 3) % 3 ^ M) else 0
/-- Primitive pre-multiplier spectral kurtosis `κ_{2,pre}(M+1)`. -/
noncomputable def kurtosisPre2 (M : ℕ) (δ : ℕ → ℝ) : ℝ :=
  ((4 * 3 ^ (M - 1) : ℕ) : ℝ) * (∑ m' ∈ primModes3Pow (M + 1), ‖syracusePreSpectrum M δ m'‖ ^ 4) / (∑ m' ∈ primModes3Pow (M + 1), ‖syracusePreSpectrum M δ m'‖ ^ 2) ^ 2

/-! ## Section 2: Structural Helpers -/

private lemma pow3_pred_mul (M : ℕ) (hM : 1 ≤ M) : 3 * 3 ^ (M - 1) = 3 ^ M := by
  cases M with | zero => omega | succ k => simp [pow_succ, mul_comm]
private lemma mem_subH3Pow_iff {M t : ℕ} : t ∈ subH3Pow M ↔ t < 3 ^ (M + 1) ∧ t % 3 = 1 := by simp [subH3Pow]
private lemma mem_subH3Pow_unit {M t : ℕ} (ht : t ∈ subH3Pow M) : t ∈ unitMod3Pow (M + 1) := by
  rw [mem_subH3Pow_iff] at ht; exact mem_unitMod3Pow_iff.mpr ⟨ht.1, by omega⟩
private lemma mul_mod_mem_unit {M t y : ℕ} (hM : 1 ≤ M) (ht : t ∈ unitMod3Pow M) (hy : y ∈ unitMod3Pow M) :
    (t * y) % 3 ^ M ∈ unitMod3Pow M :=
  mem_unitMod3Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity),
    ndvd3_mod hM (ndvd3_mul (mem_unitMod3Pow_iff.mp ht).2 (mem_unitMod3Pow_iff.mp hy).2)⟩
private lemma lift_mem_unit {M w : ℕ} (hw : w ∈ unitMod3Pow M) : 3 * w + 1 ∈ unitMod3Pow (M + 1) :=
  mem_unitMod3Pow_iff.mpr ⟨by have := (mem_unitMod3Pow_iff.mp hw).1; rw [pow_succ]; omega, by omega⟩
private lemma syracusePhysicalLift_of_lift {M : ℕ} (δ : ℕ → ℝ) {w : ℕ} (hw : w ∈ unitMod3Pow M) :
    syracusePhysicalLift M δ (3 * w + 1) = 3 * δ w := by
  have hw' := mem_unitMod3Pow_iff.mp hw; unfold syracusePhysicalLift
  rw [ite_eq_left ⟨lift_mem_unit hw, by omega, by simpa [show (3 * w + 1 - 1) / 3 = w by omega] using hw'.2⟩,
    show (3 * w + 1 - 1) / 3 = w by omega]
private lemma syracusePhysicalLift_eq_zero_of_ne_one {M : ℕ} (δ : ℕ → ℝ) {y : ℕ} (hy : y % 3 ≠ 1) :
    syracusePhysicalLift M δ y = 0 := by unfold syracusePhysicalLift; exact ite_eq_right (fun h => hy h.2.1)

/-- Cardinality of `subH3Pow M` is `3^M`. -/
theorem card_subH3Pow (M : ℕ) : (subH3Pow M).card = 3 ^ M := by
  have heq : subH3Pow M = (Finset.range (3 ^ M)).image (fun w => 3 * w + 1) := by
    ext t; simp only [mem_subH3Pow_iff, Finset.mem_range, Finset.mem_image]
    exact ⟨fun ⟨ht, hm⟩ => ⟨t / 3, by have : 3 * 3 ^ M = 3 ^ (M + 1) := by rw [pow_succ]; ring
                                      omega, by omega⟩,
           fun ⟨w, hw, h⟩ => ⟨by rw [pow_succ]; omega, by omega⟩⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]

private lemma sum_unitMod3Pow_fibres {α : Type*} [AddCommMonoid α] (M : ℕ) (hM : 2 ≤ M) (f : ℕ → α) :
    ∑ w ∈ unitMod3Pow M, f w = ∑ w₀ ∈ unitMod3Pow (M - 1), ∑ j ∈ Finset.range 3, f (w₀ + j * 3 ^ (M - 1)) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_nbij (fun p : ℕ × ℕ => p.1 + p.2 * 3 ^ (M - 1))
    (fun ⟨w₀, j⟩ hp => by
      simp only [Finset.mem_product, mem_unitMod3Pow_iff, Finset.mem_range] at hp ⊢
      have h3p := pow3_pred_mul M (by omega)
      have : 3 ∣ j * 3 ^ (M - 1) := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
      exact ⟨by nlinarith, by omega⟩)
    (fun ⟨w₁, j₁⟩ hp₁ ⟨w₂, j₂⟩ hp₂ heq => by
      simp only [Finset.mem_coe, Finset.mem_product, mem_unitMod3Pow_iff, Finset.mem_range] at hp₁ hp₂
      have hw_eq : w₁ = w₂ := by
        have hmod := congrArg (· % 3 ^ (M - 1)) heq
        simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₁.1.1, Nat.mod_eq_of_lt hp₂.1.1] using hmod
      subst hw_eq
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right (by positivity) (Nat.add_left_cancel heq)))
    (fun w hw => by
      rw [Finset.mem_coe, mem_unitMod3Pow_iff] at hw
      have h3p := pow3_pred_mul M (by omega); have hpos : 0 < 3 ^ (M - 1) := by positivity
      refine ⟨(w % 3 ^ (M - 1), w / 3 ^ (M - 1)), ?_, by dsimp only; rw [mul_comm]; exact Nat.mod_add_div w _⟩
      simp only [Finset.mem_coe, Finset.mem_product, mem_unitMod3Pow_iff, Finset.mem_range]
      exact ⟨⟨Nat.mod_lt _ hpos, ndvd3_mod (by omega) hw.2⟩,
        by have := Nat.div_mul_le_self w (3 ^ (M - 1)); nlinarith⟩)
    (fun _ _ => rfl)).symm

private lemma sum_lift_eq_sum_unit {α : Type*} [AddCommMonoid α]
    (M : ℕ) (δ : ℕ → ℝ) (g : ℕ → ℝ → α) (hg0 : ∀ y, g y 0 = 0) :
    ∑ y ∈ unitMod3Pow (M + 1), g y (syracusePhysicalLift M δ y) =
      ∑ w ∈ unitMod3Pow M, g (3 * w + 1) (3 * δ w) := by
  have hfilt : ∑ y ∈ unitMod3Pow (M + 1), g y (syracusePhysicalLift M δ y) =
      ∑ y ∈ (unitMod3Pow (M + 1)).filter (fun y => y % 3 = 1 ∧ ¬ (3 ∣ (y - 1) / 3)),
        g y (syracusePhysicalLift M δ y) :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => by
      have hn : ¬ (y ∈ unitMod3Pow (M + 1) ∧ y % 3 = 1 ∧ ¬ (3 ∣ (y - 1) / 3)) :=
        fun h => hnot (Finset.mem_filter.mpr ⟨hy, h.2⟩)
      simp [syracusePhysicalLift, hn, hg0]).symm
  rw [hfilt]
  exact (Finset.sum_nbij (fun w => 3 * w + 1)
    (fun w hw => Finset.mem_filter.mpr ⟨lift_mem_unit hw, by omega,
      by simpa [show (3 * w + 1 - 1) / 3 = w by omega] using (mem_unitMod3Pow_iff.mp hw).2⟩)
    (fun _ _ _ _ h => by dsimp only at h; omega)
    (fun y hy => by
      simp only [Finset.mem_coe, Finset.mem_filter, mem_unitMod3Pow_iff] at hy
      have hy_lt := hy.1.1; have hy1 := hy.2.1; have h3p : 3 * 3 ^ M = 3 ^ (M + 1) := by rw [pow_succ]; ring
      exact ⟨(y - 1) / 3, Finset.mem_coe.mpr (mem_unitMod3Pow_iff.mpr ⟨by omega, hy.2.2⟩),
        show 3 * ((y - 1) / 3) + 1 = y by omega⟩)
    (fun w hw => congrArg (g (3 * w + 1)) (syracusePhysicalLift_of_lift δ hw).symm)).symm

private lemma syracusePreSpectrum_eq_unit_sum (M : ℕ) (hM : 1 ≤ M) (δ : ℕ → ℝ) (m' : ℕ) :
    syracusePreSpectrum M δ m' =
      (1 / ((2 * 3 ^ (M - 1) : ℕ) : ℂ)) *
        ∑ w ∈ unitMod3Pow M, (δ w : ℂ) * starRingEnd ℂ (chi3Pow (M + 1) m' (3 * w + 1)) := by
  unfold syracusePreSpectrum
  rw [sum_lift_eq_sum_unit M δ (fun y r => (r : ℂ) * starRingEnd ℂ (chi3Pow (M + 1) m' y)) (fun _ => by simp),
    show ∑ w ∈ unitMod3Pow M, ((3 * δ w : ℝ) : ℂ) * starRingEnd ℂ (chi3Pow (M + 1) m' (3 * w + 1)) =
      (3 : ℂ) * ∑ w ∈ unitMod3Pow M, (δ w : ℂ) * starRingEnd ℂ (chi3Pow (M + 1) m' (3 * w + 1)) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by push_cast; ring, ← mul_assoc]
  congr 1
  have h3p : ((2 * 3 ^ M : ℕ) : ℂ) = 3 * ((2 * 3 ^ (M - 1) : ℕ) : ℂ) := by
    exact_mod_cast (by have := pow3_pred_mul M hM; linarith : 2 * 3 ^ M = 3 * (2 * 3 ^ (M - 1)))
  have hne : ((2 * 3 ^ (M - 1) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 2 * 3 ^ (M - 1)).ne'
  rw [h3p]; field_simp [hne]

private lemma dft_non_prim_zero (M : ℕ) (hM : 2 ≤ M) (δ : ℕ → ℝ) (hδ : ZeroFibreSum3 M δ) (k : ℕ) :
    ∑ w ∈ unitMod3Pow M, (δ w : ℂ) * starRingEnd ℂ (chi3Pow M (3 * k) w) = 0 := by
  rw [sum_unitMod3Pow_fibres M hM]; refine Finset.sum_eq_zero fun w₀ hw₀ => ?_
  have hconst : ∀ j ∈ Finset.range 3, chi3Pow M (3 * k) (w₀ + j * 3 ^ (M - 1)) = chi3Pow (M - 1) k w₀ := fun j _ => by
    have hnd : ¬ (3 ∣ w₀ + j * 3 ^ (M - 1)) := by
      have : 3 ∣ j * 3 ^ (M - 1) := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
      have := (mem_unitMod3Pow_iff.mp hw₀).2; omega
    have hl := chi3Pow_lift_mul_three (M - 1) k (w₀ + j * 3 ^ (M - 1)) (by omega) hnd
    rw [show M - 1 + 1 = M by omega] at hl
    exact hl.trans (chi3Pow_mod_eq (by omega) hnd (modEq_of_eq_add_mul (k := j) (by ring)))
  rw [Finset.sum_congr rfl fun j hj => by rw [hconst j hj], ← Finset.sum_mul,
    show ∑ j ∈ Finset.range 3, (δ (w₀ + j * 3 ^ (M - 1)) : ℂ) = 0 by exact_mod_cast hδ w₀ hw₀, zero_mul]

/-! ## Section 3: Zero Leakage, Quadratic Symmetry, and Coupling Action -/

/-- Exact vanishing of all non-primitive (`3 ∣ m'`) pre-multiplier modes under zero fibre sums. -/
theorem zero_non_primitive_leakage (M : ℕ) (hM : 2 ≤ M) (δ : ℕ → ℝ)
    (hδ : ZeroFibreSum3 M δ) (m' : ℕ) (hm' : 3 ∣ m') : syracusePreSpectrum M δ m' = 0 := by
  obtain ⟨k, rfl⟩ := hm'
  rw [syracusePreSpectrum_eq_unit_sum M (by omega) δ (3 * k), sum_unitMod3Pow_fibres M hM]
  suffices h : ∑ w₀ ∈ unitMod3Pow (M - 1), ∑ j ∈ Finset.range 3,
      (δ (w₀ + j * 3 ^ (M - 1)) : ℂ) *
        starRingEnd ℂ (chi3Pow (M + 1) (3 * k) (3 * (w₀ + j * 3 ^ (M - 1)) + 1)) = 0 by rw [h, mul_zero]
  refine Finset.sum_eq_zero fun w₀ hw₀ => ?_
  have h3p := pow3_pred_mul M (by omega)
  have hconst : ∀ j ∈ Finset.range 3,
      chi3Pow (M + 1) (3 * k) (3 * (w₀ + j * 3 ^ (M - 1)) + 1) = chi3Pow M k (3 * w₀ + 1) := fun j _ =>
    (chi3Pow_lift_mul_three M k _ (by omega) (by omega)).trans
      (chi3Pow_mod_eq (by omega) (by omega) (modEq_of_eq_add_mul (k := j) (by
        calc 3 * (w₀ + j * 3 ^ (M - 1)) + 1 = 3 * w₀ + 1 + (3 * 3 ^ (M - 1)) * j := by ring
          _ = 3 * w₀ + 1 + 3 ^ M * j := by rw [h3p])))
  rw [Finset.sum_congr rfl fun j hj => by rw [hconst j hj], ← Finset.sum_mul,
    show ∑ j ∈ Finset.range 3, (δ (w₀ + j * 3 ^ (M - 1)) : ℂ) = 0 by exact_mod_cast hδ w₀ hw₀, zero_mul]

/-- Exact quadratic-character symmetry `u(m' + 3^M) = u(m')` on `H_{M+1}`. -/
theorem quadratic_symmetry (M : ℕ) (hM : 2 ≤ M) (δ : ℕ → ℝ) (m' : ℕ) :
    syracusePreSpectrum M δ (m' + 3 ^ M) = syracusePreSpectrum M δ m' := by
  rw [syracusePreSpectrum_eq_unit_sum M (by omega), syracusePreSpectrum_eq_unit_sum M (by omega)]
  refine congrArg _ (Finset.sum_congr rfl fun w _ => congrArg ((δ w : ℂ) * ·) (congrArg (starRingEnd ℂ) ?_))
  set d := dlog3Pow (M + 1) (3 * w + 1)
  obtain ⟨t, ht⟩ : 2 ∣ d := (order_two_mod_three_pow 1 (by decide) d).mp <|
    ((two_pow_dlog3Pow (M := M + 1) (w := 3 * w + 1) (by omega) (by omega)).of_dvd
      (dvd_pow_self 3 (by omega))).trans (by change (3 * w + 1) % 3 = 1 % 3; omega)
  have h1 : eZ (2 * 3 ^ M) (((3 ^ M : ℕ) : ℤ) * (d : ℤ)) = 1 :=
    (eZ_eq_one_iff (by positivity) _).mpr ⟨(t : ℤ), by rw [ht]; push_cast; ring⟩
  rw [chi3Pow_eq_eZ, chi3Pow_eq_eZ, Nat.add_sub_cancel,
    show ((m' + 3 ^ M : ℕ) : ℤ) * (d : ℤ) = (m' : ℤ) * (d : ℤ) + ((3 ^ M : ℕ) : ℤ) * (d : ℤ) by push_cast; ring,
    eZ_add, h1, mul_one]

/-- Equivalence between the physical-lift spectrum and applying `syracuseCouplingG M 1`. -/
theorem pre_spectrum_eq_coupling_apply (M : ℕ) (hM : 2 ≤ M) (δ : ℕ → ℝ)
    (hδ : ZeroFibreSum3 M δ) (m' : ℕ) (_hm' : m' ∈ primModes3Pow (M + 1)) :
    syracusePreSpectrum M δ m' =
      ∑ m ∈ primModes3Pow M, syracuseCouplingG M 1 m' m *
        ((1 / ((2 * 3 ^ (M - 1) : ℕ) : ℂ)) *
          ∑ w ∈ unitMod3Pow M, (δ w : ℂ) * starRingEnd ℂ (chi3Pow M m w)) := by
  set q := 2 * 3 ^ (M - 1)
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < q).ne'
  have hfull : ∑ m ∈ primModes3Pow M, syracuseCouplingG M 1 m' m * ((1 / (q : ℂ)) * ∑ w ∈ unitMod3Pow M, (δ w : ℂ) * starRingEnd ℂ (chi3Pow M m w)) =
      ∑ m ∈ Finset.range q, syracuseCouplingG M 1 m' m * ((1 / (q : ℂ)) * ∑ w ∈ unitMod3Pow M, (δ w : ℂ) * starRingEnd ℂ (chi3Pow M m w)) := by
    have hsp := Finset.sum_filter_add_sum_filter_not (s := Finset.range q) (p := fun m => ¬ (3 ∣ m))
      (f := fun m => syracuseCouplingG M 1 m' m * ((1 / (q : ℂ)) * ∑ w ∈ unitMod3Pow M, (δ w : ℂ) * starRingEnd ℂ (chi3Pow M m w)))
    have hz : ∑ m ∈ (Finset.range q).filter (fun m => ¬¬ (3 ∣ m)), syracuseCouplingG M 1 m' m * ((1 / (q : ℂ)) * ∑ w ∈ unitMod3Pow M, (δ w : ℂ) * starRingEnd ℂ (chi3Pow M m w)) = 0 :=
      Finset.sum_eq_zero fun m hm => by obtain ⟨k, rfl⟩ := not_not.mp (Finset.mem_filter.mp hm).2; rw [dft_non_prim_zero M hM δ hδ k, mul_zero, mul_zero]
    rw [hz, add_zero] at hsp; exact hsp
  have harg : ∀ u ∈ unitMod3Pow M, ((3 * (u : ℤ) + 1).emod (3 ^ (M + 1) : ℤ)).toNat = 3 * u + 1 := fun u hu => by
    have hlt : 3 * u + 1 < 3 ^ (M + 1) := by have := (mem_unitMod3Pow_iff.mp hu).1; rw [pow_succ]; omega
    rw [show 3 * (u : ℤ) + 1 = ((3 * u + 1 : ℕ) : ℤ) by push_cast; rfl, nat_emod_toNat, Nat.mod_eq_of_lt hlt]
  rw [hfull]
  have hexp : ∑ m ∈ Finset.range q, syracuseCouplingG M 1 m' m * ((1 / (q : ℂ)) * ∑ w ∈ unitMod3Pow M, (δ w : ℂ) * starRingEnd ℂ (chi3Pow M m w)) =
      (1 / ((q : ℂ) * q)) * ∑ u ∈ unitMod3Pow M, ∑ w ∈ unitMod3Pow M, ((δ w : ℂ) * starRingEnd ℂ (chi3Pow (M + 1) m' (3 * u + 1))) *
        ∑ m ∈ Finset.range q, chi3Pow M m u * starRingEnd ℂ (chi3Pow M m w) := by
    have ht : ∀ m ∈ Finset.range q, syracuseCouplingG M 1 m' m * ((1 / (q : ℂ)) * ∑ w ∈ unitMod3Pow M, (δ w : ℂ) * starRingEnd ℂ (chi3Pow M m w)) =
        (1 / ((q : ℂ) * q)) * ∑ u ∈ unitMod3Pow M, ∑ w ∈ unitMod3Pow M, ((δ w : ℂ) * starRingEnd ℂ (chi3Pow (M + 1) m' (3 * u + 1))) * (chi3Pow M m u * starRingEnd ℂ (chi3Pow M m w)) := fun m _ => by
      unfold syracuseCouplingG
      rw [show (1 / (q : ℂ) * ∑ u ∈ unitMod3Pow M, chi3Pow M m u * starRingEnd ℂ (chi3Pow (M + 1) m' ((3 * (u : ℤ) + 1).emod (3 ^ (M + 1) : ℤ)).toNat)) *
            ((1 / (q : ℂ)) * ∑ w ∈ unitMod3Pow M, (δ w : ℂ) * starRingEnd ℂ (chi3Pow M m w)) =
          (1 / ((q : ℂ) * q)) * ((∑ u ∈ unitMod3Pow M, chi3Pow M m u * starRingEnd ℂ (chi3Pow (M + 1) m' (3 * u + 1))) * (∑ w ∈ unitMod3Pow M, (δ w : ℂ) * starRingEnd ℂ (chi3Pow M m w))) by
        rw [Finset.sum_congr rfl fun u hu => by rw [harg u hu]]; ring, Finset.sum_mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
  rw [hexp, syracusePreSpectrum_eq_unit_sum M (by omega) δ m']
  have hdiag : ∑ u ∈ unitMod3Pow M, ∑ w ∈ unitMod3Pow M, ((δ w : ℂ) * starRingEnd ℂ (chi3Pow (M + 1) m' (3 * u + 1))) * ∑ m ∈ Finset.range q, chi3Pow M m u * starRingEnd ℂ (chi3Pow M m w) =
      (q : ℂ) * ∑ u ∈ unitMod3Pow M, (δ u : ℂ) * starRingEnd ℂ (chi3Pow (M + 1) m' (3 * u + 1)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu => ?_
    have hq_def : 2 * 3 ^ (M - 1) = q := rfl
    rw [Finset.sum_congr rfl fun w hw => by rw [chi3Pow_point_orthog M u w (by omega) hu hw, hq_def],
      show ∑ w ∈ unitMod3Pow M, ((δ w : ℂ) * starRingEnd ℂ (chi3Pow (M + 1) m' (3 * u + 1))) * (if u = w then (q : ℂ) else 0) =
        ∑ w ∈ unitMod3Pow M, if u = w then ((δ w : ℂ) * starRingEnd ℂ (chi3Pow (M + 1) m' (3 * u + 1))) * (q : ℂ) else 0 from Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp,
      Finset.sum_ite_eq, ite_eq_left hu]; ring
  rw [hdiag]; dsimp only [q] at hq_ne ⊢; field_simp [hq_ne]

/-! ## Section 4: Parseval `L^2` and Plancherel `L^4` Identities -/

private lemma sum_prim_eq_sum_range (M : ℕ) (hM : 2 ≤ M) (δ : ℕ → ℝ) (hδ : ZeroFibreSum3 M δ)
    (g : ℂ → ℝ) (hg0 : g 0 = 0) :
    ∑ m' ∈ primModes3Pow (M + 1), g (syracusePreSpectrum M δ m') =
      ∑ m' ∈ Finset.range (2 * 3 ^ M), g (syracusePreSpectrum M δ m') := by
  have hsp := Finset.sum_filter_add_sum_filter_not (s := Finset.range (2 * 3 ^ M))
    (p := fun m' => ¬ (3 ∣ m')) (f := fun m' => g (syracusePreSpectrum M δ m'))
  have hz : ∑ m' ∈ (Finset.range (2 * 3 ^ M)).filter (fun m' => ¬¬ (3 ∣ m')),
      g (syracusePreSpectrum M δ m') = 0 := Finset.sum_eq_zero fun m' hm' => by
    rw [zero_non_primitive_leakage M hM δ hδ m' (not_not.mp (Finset.mem_filter.mp hm').2), hg0]
  unfold primModes3Pow; simp only [Nat.add_sub_cancel]; linarith

private lemma affineAutocorr3_one (M : ℕ) (δ : ℕ → ℝ) :
    affineAutocorr3 M δ 1 = ∑ w ∈ unitMod3Pow M, (δ w) ^ 2 :=
  Finset.sum_congr rfl fun w hw => by simp [Nat.mod_eq_of_lt (mem_unitMod3Pow_iff.mp hw).1, hw, sq]

private lemma lift_autocorr_eq (M : ℕ) (δ : ℕ → ℝ) (t : ℕ) :
    ∑ y ∈ unitMod3Pow (M + 1),
      syracusePhysicalLift M δ y * syracusePhysicalLift M δ ((t * y) % 3 ^ (M + 1)) =
      if t % 3 = 1 then 9 * affineAutocorr3 M δ t else 0 := by
  by_cases h1 : t % 3 = 1
  · rw [ite_eq_left h1, sum_lift_eq_sum_unit M δ
      (fun y r => r * syracusePhysicalLift M δ ((t * y) % 3 ^ (M + 1))) (fun _ => by simp)]
    unfold affineAutocorr3; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
    set a := t * w + (t - 1) / 3; set w' := a % 3 ^ M
    have hprod : (t * (3 * w + 1)) % 3 ^ (M + 1) = 3 * w' + 1 := by
      have ht_eq : t = 3 * ((t - 1) / 3) + 1 := by omega
      have hlin : t * (3 * w + 1) = 3 * a + 1 := by
        dsimp only [a]; calc t * (3 * w + 1) = 3 * (t * w) + t := by ring
          _ = 3 * (t * w) + (3 * ((t - 1) / 3) + 1) := by rw [← ht_eq]
          _ = 3 * (t * w + (t - 1) / 3) + 1 := by ring
      have ha : 3 * a + 1 = (3 * w' + 1) + (3 ^ M * 3) * (a / 3 ^ M) := by
        have hdm : a = 3 ^ M * (a / 3 ^ M) + w' := (Nat.div_add_mod a (3 ^ M)).symm
        calc 3 * a + 1 = 3 * (3 ^ M * (a / 3 ^ M) + w') + 1 := by rw [← hdm]
          _ = (3 * w' + 1) + (3 ^ M * 3) * (a / 3 ^ M) := by ring
      have hlt : 3 * w' + 1 < 3 ^ M * 3 := by have := Nat.mod_lt a (by positivity : 0 < 3 ^ M); omega
      rw [hlin, pow_succ, ha, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hprod]
    by_cases hw' : w' ∈ unitMod3Pow M
    · rw [ite_eq_left hw', syracusePhysicalLift_of_lift δ hw']; ring
    · rw [ite_eq_right hw']
      have hz : syracusePhysicalLift M δ (3 * w' + 1) = 0 := by
        unfold syracusePhysicalLift
        exact ite_eq_right fun ⟨_, _, hnd⟩ => hw' <| mem_unitMod3Pow_iff.mpr
          ⟨Nat.mod_lt _ (by positivity), by simpa [show (3 * w' + 1 - 1) / 3 = w' by omega] using hnd⟩
      rw [hz, mul_zero, mul_zero]
  · rw [ite_eq_right h1]; refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy1 : y % 3 = 1
    · have hty : (t * y) % 3 ^ (M + 1) % 3 ≠ 1 := by
        rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega)), Nat.mul_mod, hy1, mul_one, Nat.mod_mod]
        exact h1
      rw [syracusePhysicalLift_eq_zero_of_ne_one δ hty, mul_zero]
    · rw [syracusePhysicalLift_eq_zero_of_ne_one δ hy1, zero_mul]

private lemma norm_sq_preSpectrum_fourier (M : ℕ) (δ : ℕ → ℝ) (m' : ℕ) :
    ((‖syracusePreSpectrum M δ m'‖ ^ 2 : ℝ) : ℂ) = (1 / ((2 * 3 ^ M : ℕ) : ℂ) ^ 2) * ∑ t ∈ subH3Pow M, ((9 * affineAutocorr3 M δ t : ℝ) : ℂ) * chi3Pow (M + 1) m' t := by
  set N := 2 * 3 ^ M; set U := unitMod3Pow (M + 1)
  have hNc : starRingEnd ℂ (1 / (N : ℂ)) = 1 / (N : ℂ) := by rw [map_div₀, map_one, map_natCast]
  rw [c_norm_sq_eq]; unfold syracusePreSpectrum
  rw [map_mul, hNc, map_sum,
    show ((1 / (N : ℂ)) * ∑ y₁ ∈ U, starRingEnd ℂ ((syracusePhysicalLift M δ y₁ : ℂ) * starRingEnd ℂ (chi3Pow (M + 1) m' y₁))) *
      ((1 / (N : ℂ)) * ∑ y₂ ∈ U, (syracusePhysicalLift M δ y₂ : ℂ) * starRingEnd ℂ (chi3Pow (M + 1) m' y₂)) =
      (1 / (N : ℂ) ^ 2) * ((∑ y₁ ∈ U, (syracusePhysicalLift M δ y₁ : ℂ) * chi3Pow (M + 1) m' y₁) * (∑ y₂ ∈ U, (syracusePhysicalLift M δ y₂ : ℂ) * starRingEnd ℂ (chi3Pow (M + 1) m' y₂))) by
      rw [Finset.sum_congr rfl fun y _ => by rw [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]]; ring]
  congr 1; rw [Finset.sum_mul_sum, Finset.sum_comm]
  have hreidx : ∀ y₂ ∈ U, ∑ y₁ ∈ U, (syracusePhysicalLift M δ y₁ : ℂ) * chi3Pow (M + 1) m' y₁ * ((syracusePhysicalLift M δ y₂ : ℂ) * starRingEnd ℂ (chi3Pow (M + 1) m' y₂)) =
      ∑ t ∈ U, ((syracusePhysicalLift M δ y₂ * syracusePhysicalLift M δ ((t * y₂) % 3 ^ (M + 1)) : ℝ) : ℂ) * chi3Pow (M + 1) m' t := fun y₂ hy₂ => by
    have hy₂' := mem_unitMod3Pow_iff.mp hy₂; obtain ⟨v, hv⟩ := exists_inv3 (a := y₂) (n := M + 1) hy₂'.2
    exact (Finset.sum_nbij (fun t => (t * y₂) % 3 ^ (M + 1))
      (fun t ht => mul_mod_mem_unit (by omega) ht hy₂)
      (fun t₁ ht₁ t₂ ht₂ heq => by
        have h1 := mem_unitMod3Pow_iff.mp ht₁; have h2 := mem_unitMod3Pow_iff.mp ht₂
        simpa [Nat.ModEq, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] using Nat.ModEq.cancel_right_of_coprime (cop3pow hy₂'.2).symm heq)
      (fun y₁ hy₁ => by
        have hy₁' := mem_unitMod3Pow_iff.mp hy₁
        refine ⟨(y₁ * v) % 3 ^ (M + 1), Finset.mem_coe.mpr (mem_unitMod3Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), ndvd3_mod (by omega) (ndvd3_mul hy₁'.2 (inv_ndvd3 (by omega) hv))⟩), ?_⟩
        have hc : ((y₁ * v) % 3 ^ (M + 1)) * y₂ ≡ y₁ [MOD 3 ^ (M + 1)] :=
          ((Nat.mod_modEq (y₁ * v) _).mul_right y₂).trans (by rw [mul_assoc, mul_comm v y₂]; simpa using hv.mul_left y₁)
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hy₁'.1] using hc)
      (fun t ht => by
        have ht' := mem_unitMod3Pow_iff.mp ht
        rw [chi3Pow_mod_eq (by omega) (ndvd3_mod (by omega) (ndvd3_mul ht'.2 hy₂'.2)) (Nat.mod_modEq _ _), chi3Pow_mul (by omega) ht'.2 hy₂'.2, Complex.ofReal_mul]
        calc (syracusePhysicalLift M δ y₂ : ℂ) * (syracusePhysicalLift M δ ((t * y₂) % 3 ^ (M + 1)) : ℂ) * chi3Pow (M + 1) m' t
            = (syracusePhysicalLift M δ ((t * y₂) % 3 ^ (M + 1)) : ℂ) * (chi3Pow (M + 1) m' t * (chi3Pow (M + 1) m' y₂ * starRingEnd ℂ (chi3Pow (M + 1) m' y₂))) * (syracusePhysicalLift M δ y₂ : ℂ) := by rw [chi3Pow_mul_conj]; ring
          _ = _ := by ring)).symm
  rw [Finset.sum_congr rfl hreidx, Finset.sum_comm, Finset.sum_congr rfl fun t _ => by rw [← Finset.sum_mul, ← Complex.ofReal_sum, lift_autocorr_eq M δ t]]
  have hsub : U.filter (fun t => t % 3 = 1) = subH3Pow M := by
    ext t; simp only [Finset.mem_filter, mem_unitMod3Pow_iff, mem_subH3Pow_iff, U]
    exact ⟨fun ⟨⟨hlt, _⟩, h1⟩ => ⟨hlt, h1⟩, fun ⟨hlt, h1⟩ => ⟨⟨hlt, by omega⟩, h1⟩⟩
  rw [← hsub, Finset.sum_filter]; exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp

/-- Exact Parseval `L^2` and Plancherel `L^4` affine-autocorrelation identities. -/
theorem parseval_l2_and_plancherel_l4 (M : ℕ) (hM : 2 ≤ M) (δ : ℕ → ℝ) (hδ : ZeroFibreSum3 M δ) :
    (∑ m' ∈ primModes3Pow (M + 1), ‖syracusePreSpectrum M δ m'‖ ^ 2 =
      (9 / ((2 * 3 ^ M : ℕ) : ℝ)) * affineAutocorr3 M δ 1) ∧
    (∑ m' ∈ primModes3Pow (M + 1), ‖syracusePreSpectrum M δ m'‖ ^ 4 =
      (81 / ((2 * 3 ^ M : ℕ) : ℝ) ^ 3) * ∑ t ∈ subH3Pow M, (affineAutocorr3 M δ t) ^ 2) := by
  set N := 2 * 3 ^ M
  have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < N).ne'
  have h1_mem : 1 ∈ subH3Pow M := mem_subH3Pow_iff.mpr
    ⟨lt_of_lt_of_le (by norm_num : 1 < 3 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega)), rfl⟩
  refine ⟨?_, ?_⟩
  · rw [sum_prim_eq_sum_range M hM δ hδ (fun z => ‖z‖ ^ 2) (by simp)]
    exact_mod_cast (show ((∑ m' ∈ Finset.range N, ‖syracusePreSpectrum M δ m'‖ ^ 2 : ℝ) : ℂ) =
        (((9 / (N : ℝ)) * affineAutocorr3 M δ 1 : ℝ) : ℂ) by
      have hchi : ∀ t ∈ subH3Pow M,
          ((9 * affineAutocorr3 M δ t : ℝ) : ℂ) * ∑ m' ∈ Finset.range N, chi3Pow (M + 1) m' t =
          if t = 1 then ((9 * affineAutocorr3 M δ t : ℝ) : ℂ) * (N : ℂ) else 0 := fun t ht => by
        have hp := chi3Pow_point_orthog (M + 1) t 1 (by omega) (mem_subH3Pow_unit ht) (mem_subH3Pow_unit h1_mem)
        simp only [Nat.add_sub_cancel, chi3Pow_one (M + 1) _ (by omega), map_one, mul_one] at hp
        rw [hp]; split_ifs <;> simp [N]
      rw [Complex.ofReal_sum, Finset.sum_congr rfl fun m' _ => norm_sq_preSpectrum_fourier M δ m',
        ← Finset.mul_sum, Finset.sum_comm,
        Finset.sum_congr rfl fun t ht => by rw [← Finset.mul_sum, hchi t ht],
        Finset.sum_ite_eq', ite_eq_left h1_mem]
      have hN_eq : ((2 * 3 ^ M : ℕ) : ℂ) = (N : ℂ) := rfl
      rw [hN_eq]; push_cast; field_simp [hN_ne])
  · rw [sum_prim_eq_sum_range M hM δ hδ (fun z => ‖z‖ ^ 4) (by simp)]
    exact_mod_cast (show ((∑ m' ∈ Finset.range N, ‖syracusePreSpectrum M δ m'‖ ^ 4 : ℝ) : ℂ) =
        (((81 / (N : ℝ) ^ 3) * ∑ t ∈ subH3Pow M, (affineAutocorr3 M δ t) ^ 2 : ℝ) : ℂ) by
      rw [Complex.ofReal_sum]
      have h4 : ∀ m' ∈ Finset.range N, ((‖syracusePreSpectrum M δ m'‖ ^ 4 : ℝ) : ℂ) =
          (1 / (N : ℂ) ^ 4) * ∑ t₁ ∈ subH3Pow M, ∑ t₂ ∈ subH3Pow M,
            (((9 * affineAutocorr3 M δ t₁) * (9 * affineAutocorr3 M δ t₂) : ℝ) : ℂ) *
              (chi3Pow (M + 1) m' t₁ * starRingEnd ℂ (chi3Pow (M + 1) m' t₂)) := fun m' _ => by
        have hns : ((‖syracusePreSpectrum M δ m'‖ ^ 2 : ℝ) : ℂ) =
            (1 / (N : ℂ) ^ 2) * ∑ t₁ ∈ subH3Pow M,
              ((9 * affineAutocorr3 M δ t₁ : ℝ) : ℂ) * chi3Pow (M + 1) m' t₁ :=
          norm_sq_preSpectrum_fourier M δ m'
        have hnc : ((‖syracusePreSpectrum M δ m'‖ ^ 2 : ℝ) : ℂ) =
            (1 / (N : ℂ) ^ 2) * ∑ t₂ ∈ subH3Pow M,
              ((9 * affineAutocorr3 M δ t₂ : ℝ) : ℂ) * starRingEnd ℂ (chi3Pow (M + 1) m' t₂) := by
          have hc := congrArg (starRingEnd ℂ) hns
          have hconj_s : starRingEnd ℂ (1 / (N : ℂ) ^ 2) = 1 / (N : ℂ) ^ 2 := by
            rw [map_div₀, map_one, map_pow, map_natCast]
          rw [Complex.conj_ofReal, map_mul, hconj_s, map_sum] at hc
          refine hc.trans (congrArg _ (Finset.sum_congr rfl fun t₂ _ => ?_))
          rw [map_mul, Complex.conj_ofReal]
        have hsq : ((‖syracusePreSpectrum M δ m'‖ ^ 4 : ℝ) : ℂ) =
            ((‖syracusePreSpectrum M δ m'‖ ^ 2 : ℝ) : ℂ) * ((‖syracusePreSpectrum M δ m'‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
        have hmul := congrArg₂ (· * ·) hns hnc
        rw [← hsq] at hmul; rw [hmul]
        set S1 := ∑ t₁ ∈ subH3Pow M, ((9 * affineAutocorr3 M δ t₁ : ℝ) : ℂ) * chi3Pow (M + 1) m' t₁
        set S2 := ∑ t₂ ∈ subH3Pow M, ((9 * affineAutocorr3 M δ t₂ : ℝ) : ℂ) * starRingEnd ℂ (chi3Pow (M + 1) m' t₂)
        rw [show (1 / (N : ℂ) ^ 2 * S1) * (1 / (N : ℂ) ^ 2 * S2) = (1 / (N : ℂ) ^ 4) * (S1 * S2) by ring,
          Finset.sum_mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by push_cast; ring)
      have hmid : ∀ t₁ ∈ subH3Pow M,
          ∑ m' ∈ Finset.range N, ∑ t₂ ∈ subH3Pow M,
            (((9 * affineAutocorr3 M δ t₁) * (9 * affineAutocorr3 M δ t₂) : ℝ) : ℂ) *
              (chi3Pow (M + 1) m' t₁ * starRingEnd ℂ (chi3Pow (M + 1) m' t₂)) =
          (N : ℂ) * (((9 * affineAutocorr3 M δ t₁) ^ 2 : ℝ) : ℂ) := fun t₁ ht₁ => by
        have hin : ∀ t₂ ∈ subH3Pow M,
            (((9 * affineAutocorr3 M δ t₁) * (9 * affineAutocorr3 M δ t₂) : ℝ) : ℂ) *
              ∑ m' ∈ Finset.range N, chi3Pow (M + 1) m' t₁ * starRingEnd ℂ (chi3Pow (M + 1) m' t₂) =
            if t₁ = t₂ then (((9 * affineAutocorr3 M δ t₁) * (9 * affineAutocorr3 M δ t₂) : ℝ) : ℂ) * (N : ℂ)
            else 0 := fun t₂ ht₂ => by
          have hp := chi3Pow_point_orthog (M + 1) t₁ t₂ (by omega) (mem_subH3Pow_unit ht₁) (mem_subH3Pow_unit ht₂)
          simp only [Nat.add_sub_cancel] at hp; rw [hp]; split_ifs <;> simp [N]
        rw [Finset.sum_comm, Finset.sum_congr rfl fun t₂ ht₂ => by rw [← Finset.mul_sum, hin t₂ ht₂],
          Finset.sum_ite_eq, ite_eq_left ht₁]; push_cast; ring
      rw [Finset.sum_congr rfl h4, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl hmid,
        ← Finset.mul_sum]
      push_cast; field_simp [hN_ne]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)

/-! ## Section 5: Fibre-Coset Autocorrelation and Kurtosis Formula -/

/-- Exact fibre-coset autocorrelation values `-1/2` and reduced kurtosis formulas. -/
theorem fibre_coset_autocorr_and_kurtosis (M : ℕ) (hM : 2 ≤ M) (δ : ℕ → ℝ) (hδ : ZeroFibreSum3 M δ) :
    affineAutocorr3 M δ (1 + 3 ^ M) = -(1 / 2) * affineAutocorr3 M δ 1 ∧
    affineAutocorr3 M δ (1 + 2 * 3 ^ M) = -(1 / 2) * affineAutocorr3 M δ 1 ∧
    (0 < affineAutocorr3 M δ 1 →
      kurtosisPre2 M δ = (2 / 3) * ∑ t ∈ subH3Pow M, (affineAutocorr3 M δ t / affineAutocorr3 M δ 1) ^ 2 ∧
      kurtosisPre2 M δ = 1 + (2 / 3) * ∑ t ∈ (subH3Pow M).filter (fun t => t % 3 ^ M ≠ 1),
        (affineAutocorr3 M δ t / affineAutocorr3 M δ 1) ^ 2) := by
  have h3p := pow3_pred_mul M (by omega)
  have hshift : ∀ j ∈ ({1, 2} : Finset ℕ), affineAutocorr3 M δ (1 + j * 3 ^ M) = -(1 / 2) * affineAutocorr3 M δ 1 := by
    intro j hj; have hj12 : j = 1 ∨ j = 2 := by simpa using hj
    rw [affineAutocorr3_one M δ]; unfold affineAutocorr3
    rw [sum_unitMod3Pow_fibres M hM, sum_unitMod3Pow_fibres M hM, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₀ hw₀ => ?_
    have hw₀' := mem_unitMod3Pow_iff.mp hw₀
    have hterm : ∀ i ∈ Finset.range 3,
        (if ((1 + j * 3 ^ M) * (w₀ + i * 3 ^ (M - 1)) + ((1 + j * 3 ^ M) - 1) / 3) % 3 ^ M ∈ unitMod3Pow M then
          δ (w₀ + i * 3 ^ (M - 1)) *
            δ (((1 + j * 3 ^ M) * (w₀ + i * 3 ^ (M - 1)) + ((1 + j * 3 ^ M) - 1) / 3) % 3 ^ M) else 0) =
        δ (w₀ + i * 3 ^ (M - 1)) * δ (w₀ + ((i + j) % 3) * 3 ^ (M - 1)) := fun i _ => by
      have hdiv : ((1 + j * 3 ^ M) - 1) / 3 = j * 3 ^ (M - 1) := by
        rw [Nat.add_sub_cancel_left, show j * 3 ^ M = 3 * (j * 3 ^ (M - 1)) by rw [← h3p]; ring]
        exact Nat.mul_div_cancel_left _ (by norm_num)
      have hlt : w₀ + ((i + j) % 3) * 3 ^ (M - 1) < 3 ^ M := by
        have := Nat.mod_lt (i + j) (by norm_num : 0 < 3); nlinarith [hw₀'.1]
      have hi_eq : (i + j) * 3 ^ (M - 1) = ((i + j) % 3) * 3 ^ (M - 1) + 3 ^ M * ((i + j) / 3) := by
        calc (i + j) * 3 ^ (M - 1) = (3 * ((i + j) / 3) + (i + j) % 3) * 3 ^ (M - 1) := by rw [Nat.div_add_mod]
          _ = ((i + j) % 3) * 3 ^ (M - 1) + (3 * 3 ^ (M - 1)) * ((i + j) / 3) := by ring
          _ = _ := by rw [h3p]
      have hmod : ((1 + j * 3 ^ M) * (w₀ + i * 3 ^ (M - 1)) + ((1 + j * 3 ^ M) - 1) / 3) % 3 ^ M =
          w₀ + ((i + j) % 3) * 3 ^ (M - 1) := by
        rw [hdiv, show (1 + j * 3 ^ M) * (w₀ + i * 3 ^ (M - 1)) + j * 3 ^ (M - 1) =
          (w₀ + ((i + j) % 3) * 3 ^ (M - 1)) + 3 ^ M * (j * (w₀ + i * 3 ^ (M - 1)) + (i + j) / 3) by linarith,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      have hmem : w₀ + ((i + j) % 3) * 3 ^ (M - 1) ∈ unitMod3Pow M := mem_unitMod3Pow_iff.mpr
        ⟨hlt, by have : 3 ∣ ((i + j) % 3) * 3 ^ (M - 1) := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _; omega⟩
      rw [hmod, ite_eq_left hmem]
    rw [Finset.sum_congr rfl hterm]
    have hsum0 := hδ w₀ hw₀
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, add_zero, one_mul] at hsum0 ⊢
    rcases hj12 with rfl | rfl <;> norm_num <;>
      linear_combination (1 / 2 : ℝ) * (δ w₀ + δ (w₀ + 3 ^ (M - 1)) + δ (w₀ + 2 * 3 ^ (M - 1))) * hsum0
  have h1 : affineAutocorr3 M δ (1 + 3 ^ M) = -(1 / 2) * affineAutocorr3 M δ 1 := by simpa using hshift 1 (by simp)
  have h2 : affineAutocorr3 M δ (1 + 2 * 3 ^ M) = -(1 / 2) * affineAutocorr3 M δ 1 := hshift 2 (by simp)
  refine ⟨h1, h2, fun hA1 => ?_⟩
  have ⟨hl2, hl4⟩ := parseval_l2_and_plancherel_l4 M hM δ hδ
  have hk : kurtosisPre2 M δ = (2 / 3) * ∑ t ∈ subH3Pow M, (affineAutocorr3 M δ t / affineAutocorr3 M δ 1) ^ 2 := by
    unfold kurtosisPre2; rw [hl2, hl4]
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ (M - 1) := by positivity
    have h3pow : (3 : ℝ) ^ M = 3 * (3 : ℝ) ^ (M - 1) := by exact_mod_cast h3p.symm
    rw [show ∑ t ∈ subH3Pow M, (affineAutocorr3 M δ t / affineAutocorr3 M δ 1) ^ 2 =
        (∑ t ∈ subH3Pow M, (affineAutocorr3 M δ t) ^ 2) / (affineAutocorr3 M δ 1) ^ 2 by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => div_pow _ _ 2]
    push_cast; rw [h3pow]; field_simp [h3pos.ne', hA1.ne']; ring
  refine ⟨hk, ?_⟩; rw [hk]
  set P := 3 ^ M
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := subH3Pow M)
    (p := fun t => t % P = 1) (f := fun t => (affineAutocorr3 M δ t / affineAutocorr3 M δ 1) ^ 2)
  have hP_gt1 : 1 < P := lt_of_lt_of_le (by norm_num : 1 < 3 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hP3 : 3 ^ (M + 1) = P * 3 := by rw [pow_succ]
  have hcoset : (subH3Pow M).filter (fun t => t % P = 1) = ({1, 1 + P, 1 + 2 * P} : Finset ℕ) := by
    ext t; simp only [Finset.mem_filter, mem_subH3Pow_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hlt, _⟩, hmod⟩
      have hd : t = P * (t / P) + 1 := by have := (Nat.div_add_mod t P).symm; rw [hmod] at this; exact this
      have hq : t / P < 3 := by rw [hP3, hd] at hlt; by_contra hge; push Not at hge; nlinarith
      match hqv : t / P with
      | 0 => left; rw [hqv] at hd; simpa using hd
      | 1 => right; left; rw [hqv] at hd; omega
      | 2 => right; right; rw [hqv] at hd; omega
      | n + 3 => omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨by rw [hP3]; omega, rfl⟩, Nat.mod_eq_of_lt hP_gt1⟩
      · exact ⟨⟨by rw [hP3]; omega, by have : 3 ∣ P := dvd_pow_self 3 (by omega); omega⟩,
          by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hP_gt1]⟩
      · exact ⟨⟨by rw [hP3]; omega,
          by have : 3 ∣ 2 * P := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _; omega⟩,
          by rw [mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hP_gt1]⟩
  have hcval : ∑ t ∈ (subH3Pow M).filter (fun t => t % P = 1),
      (affineAutocorr3 M δ t / affineAutocorr3 M δ 1) ^ 2 = 3 / 2 := by
    rw [hcoset, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton, h1, h2]
    field_simp [hA1.ne']; ring
  linarith

/-! ## Section 6: Exact Real-Cone Pullback Kurtosis Blowup -/

private lemma sum_subH_chi_eval (M : ℕ) (hM : 2 ≤ M) (k : ℤ) :
    ∑ w ∈ unitMod3Pow M, eZ (2 * 3 ^ M) (k * (dlog3Pow (M + 1) (3 * w + 1) : ℤ)) =
      (if ((3 ^ M : ℕ) : ℤ) ∣ k then ((3 ^ M : ℕ) : ℂ) else 0) -
      (if ((3 ^ (M - 1) : ℕ) : ℤ) ∣ k then ((3 ^ (M - 1) : ℕ) : ℂ) else 0) := by
  have hsum_d : ∀ (r : ℕ) (hr : 1 ≤ r) (hrM : r ≤ M),
      ∑ y ∈ (unitMod3Pow (M + 1)).filter (fun y => y % 3 ^ r = 1), eZ (2 * 3 ^ M) (k * (dlog3Pow (M + 1) y : ℤ)) =
      if ((3 ^ (M + 1 - r) : ℕ) : ℤ) ∣ k then ((3 ^ (M + 1 - r) : ℕ) : ℂ) else 0 := by
    intro r hr hrM; set d := 2 * 3 ^ (r - 1); set s := 3 ^ (M + 1 - r)
    have hds : d * s = 2 * 3 ^ M := by dsimp only [d, s]; rw [mul_assoc, ← pow_add]; congr 2; omega
    have hnb : ∑ t ∈ Finset.range s, eZ s (k * (t : ℤ)) = ∑ y ∈ (unitMod3Pow (M + 1)).filter (fun y => y % 3 ^ r = 1), eZ (2 * 3 ^ M) (k * (dlog3Pow (M + 1) y : ℤ)) :=
      Finset.sum_nbij (fun t => 2 ^ (d * t) % 3 ^ (M + 1))
        (fun t _ => by
          have hnd : ¬ (3 ∣ 2 ^ (d * t)) := fun h => by have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h; omega
          refine Finset.mem_filter.mpr ⟨mem_unitMod3Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), ndvd3_mod (by omega) hnd⟩, ?_⟩
          rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (by omega))]
          have hord := (order_two_mod_three_pow r hr (d * t)).mpr (dvd_mul_right d t); change 2 ^ (d * t) % 3 ^ r = 1 % 3 ^ r at hord
          rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le (by norm_num : 1 < 3 ^ 1) (Nat.pow_le_pow_right (by norm_num) hr))] at hord)
        (fun t₁ ht₁ t₂ ht₂ heq => by
          simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
          have hord := (two_pow_modEq_iff_order_dvd (M + 1) (by omega) (d * t₁) (d * t₂)).mp heq; rw [Nat.add_sub_cancel, ← hds] at hord
          simpa [Nat.ModEq, Nat.mod_eq_of_lt ht₁, Nat.mod_eq_of_lt ht₂] using modEq_mul_left_cancel (by positivity : 0 < d) hord)
        (fun y hy => by
          simp only [Finset.mem_coe, Finset.mem_filter, mem_unitMod3Pow_iff] at hy
          have hlt := dlog3Pow_lt (by omega : 1 ≤ M + 1) hy.1.2; rw [Nat.add_sub_cancel, ← hds] at hlt
          have h2 : 2 ^ dlog3Pow (M + 1) y ≡ 1 [MOD 3 ^ r] :=
            ((two_pow_dlog3Pow (by omega : 1 ≤ M + 1) hy.1.2).of_dvd (Nat.pow_dvd_pow 3 (by omega))).trans
              (by change y % 3 ^ r = 1 % 3 ^ r; rw [hy.2]; exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (by norm_num : 1 < 3 ^ 1) (Nat.pow_le_pow_right (by norm_num) hr))).symm)
          obtain ⟨t, ht⟩ := (order_two_mod_three_pow r hr _).mp h2; change dlog3Pow (M + 1) y = d * t at ht
          refine ⟨t, Finset.mem_coe.mpr (Finset.mem_range.mpr (lt_of_mul_lt_mul_left (ht ▸ hlt) (Nat.zero_le d))), ?_⟩
          dsimp only; rw [← ht]; simpa [Nat.ModEq, Nat.mod_eq_of_lt hy.1.1] using two_pow_dlog3Pow (by omega : 1 ≤ M + 1) hy.1.2)
        (fun t ht => by
          have ht' := Finset.mem_range.mp ht
          have hnd : ¬ (3 ∣ 2 ^ (d * t) % 3 ^ (M + 1)) := ndvd3_mod (by omega) fun h => by have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h; omega
          have hdl : dlog3Pow (M + 1) (2 ^ (d * t) % 3 ^ (M + 1)) = d * t := by
            have hc := dlog3Pow_eq_of_pow_modEq (by omega : 1 ≤ M + 1) hnd (Nat.mod_modEq _ _).symm
            have h1 := dlog3Pow_lt (by omega : 1 ≤ M + 1) hnd; rw [Nat.add_sub_cancel] at hc h1
            have h2 : d * t < 2 * 3 ^ M := by rw [← hds]; nlinarith
            simpa [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using hc
          rw [hdl, ← hds, mul_comm d s, show k * ((d * t : ℕ) : ℤ) = (d : ℤ) * (k * (t : ℤ)) by push_cast; ring, eZ_div_mul s d (by positivity)])
    rw [← hnb, eZ_geom_sum (by positivity)]
  have hs1 : ∑ y ∈ (unitMod3Pow (M + 1)).filter (fun y => y % 3 = 1), eZ (2 * 3 ^ M) (k * (dlog3Pow (M + 1) y : ℤ)) = if ((3 ^ M : ℕ) : ℤ) ∣ k then ((3 ^ M : ℕ) : ℂ) else 0 := by
    simpa [show M + 1 - 1 = M by omega, pow_one] using hsum_d 1 (by decide) (by omega)
  have hs2 : ∑ y ∈ (unitMod3Pow (M + 1)).filter (fun y => y % 9 = 1), eZ (2 * 3 ^ M) (k * (dlog3Pow (M + 1) y : ℤ)) = if ((3 ^ (M - 1) : ℕ) : ℤ) ∣ k then ((3 ^ (M - 1) : ℕ) : ℂ) else 0 := by
    simpa [show M + 1 - 2 = M - 1 by omega] using hsum_d 2 (by decide) hM
  have hsub : (unitMod3Pow (M + 1)).filter (fun y => y % 9 = 1) ⊆ (unitMod3Pow (M + 1)).filter (fun y => y % 3 = 1) :=
    fun y hy => by simp only [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, by omega⟩
  have hdiff : ∑ y ∈ (unitMod3Pow (M + 1)).filter (fun y => y % 3 = 1) \ (unitMod3Pow (M + 1)).filter (fun y => y % 9 = 1), eZ (2 * 3 ^ M) (k * (dlog3Pow (M + 1) y : ℤ)) =
      ∑ w ∈ unitMod3Pow M, eZ (2 * 3 ^ M) (k * (dlog3Pow (M + 1) (3 * w + 1) : ℤ)) :=
    (Finset.sum_nbij (fun w => 3 * w + 1)
      (fun w hw => Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨lift_mem_unit hw, by omega⟩, fun h9 => (mem_unitMod3Pow_iff.mp hw).2 (by have := (Finset.mem_filter.mp h9).2; omega)⟩)
      (fun _ _ _ _ h => by dsimp only at h; omega)
      (fun y hy => by
        simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter, mem_unitMod3Pow_iff] at hy
        have hy_lt := hy.1.1.1; have hy_nd := hy.1.1.2; have hy1 := hy.1.2; have h3p : 3 * 3 ^ M = 3 ^ (M + 1) := by rw [pow_succ]; ring
        exact ⟨(y - 1) / 3, Finset.mem_coe.mpr (mem_unitMod3Pow_iff.mpr ⟨by omega, fun hd => hy.2 ⟨⟨hy_lt, hy_nd⟩, by omega⟩⟩), show 3 * ((y - 1) / 3) + 1 = y by omega⟩)
      (fun _ _ => rfl)).symm
  rw [← hdiff, Finset.sum_sdiff_eq_sub (f := fun y => eZ (2 * 3 ^ M) (k * (dlog3Pow (M + 1) y : ℤ))) hsub, hs1, hs2]

private lemma pullback_spec_coeff (M : ℕ) (hM : 2 ≤ M) (k : ℤ) :
    (1 / ((2 * 3 ^ (M - 1) : ℕ) : ℂ)) * (1 / 2 : ℂ) *
      ((if ((3 ^ M : ℕ) : ℤ) ∣ k then ((3 ^ M : ℕ) : ℂ) else 0) -
       (if ((3 ^ (M - 1) : ℕ) : ℤ) ∣ k then ((3 ^ (M - 1) : ℕ) : ℂ) else 0)) =
    ((if ((3 ^ M : ℕ) : ℤ) ∣ k then (1 / 2 : ℝ)
      else if ((3 ^ (M - 1) : ℕ) : ℤ) ∣ k then -(1 / 4 : ℝ) else 0 : ℝ) : ℂ) := by
  have h3ne : ((3 ^ (M - 1) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 3 ^ (M - 1)).ne'
  have h3pow : ((3 ^ M : ℕ) : ℂ) = 3 * ((3 ^ (M - 1) : ℕ) : ℂ) := by exact_mod_cast (pow3_pred_mul M (by omega)).symm
  by_cases hM_d : ((3 ^ M : ℕ) : ℤ) ∣ k
  · have hMm1_d : ((3 ^ (M - 1) : ℕ) : ℤ) ∣ k := dvd_trans (by exact_mod_cast Nat.pow_dvd_pow 3 (by omega : M - 1 ≤ M)) hM_d
    rw [ite_eq_left hM_d, ite_eq_left hMm1_d, ite_eq_left hM_d, h3pow]; push_cast; field_simp [h3ne]; ring
  · rw [ite_eq_right hM_d, ite_eq_right hM_d, zero_sub]
    by_cases hMm1_d : ((3 ^ (M - 1) : ℕ) : ℤ) ∣ k
    · rw [ite_eq_left hMm1_d, ite_eq_left hMm1_d]; push_cast; field_simp [h3ne]; ring
    · rw [ite_eq_right hMm1_d, ite_eq_right hMm1_d]; simp

private lemma pullback_moment_eval (M : ℕ) (hM : 2 ≤ M) (f : ℕ → ℝ)
    (hspec : ∀ m' ∈ primModes3Pow (M + 1), f m' =
      (if ((3 ^ M : ℕ) : ℤ) ∣ 1 - (m' : ℤ) then (1 / 2 : ℝ) else if ((3 ^ (M - 1) : ℕ) : ℤ) ∣ 1 - (m' : ℤ) then -(1 / 4 : ℝ) else 0) +
      (if ((3 ^ M : ℕ) : ℤ) ∣ -1 - (m' : ℤ) then (1 / 2 : ℝ) else if ((3 ^ (M - 1) : ℕ) : ℤ) ∣ -1 - (m' : ℤ) then -(1 / 4 : ℝ) else 0))
    (p : ℕ) (hp : 0 < p) :
    ∑ m' ∈ primModes3Pow (M + 1), |f m'| ^ p = 2 * ((1 / 2 : ℝ) ^ p + (1 / 4 : ℝ) ^ p + (1 / 4 : ℝ) ^ p + (1 / 2 : ℝ) ^ p + (1 / 4 : ℝ) ^ p + (1 / 4 : ℝ) ^ p) := by
  set s := 3 ^ (M - 1); have h3s : 3 * s = 3 ^ M := pow3_pred_mul M (by omega)
  have hs_ge3 : 3 ≤ s := le_trans (by norm_num : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hs_dvd3 : 3 ∣ s := dvd_pow_self 3 (by omega)
  have hsdvd : (s : ℤ) ∣ ((3 ^ M : ℕ) : ℤ) := ⟨3, by exact_mod_cast h3s.symm.trans (mul_comm 3 s)⟩
  have hs_ne : (s : ℤ) ≠ 0 := by exact_mod_cast (by positivity : 0 < s).ne'
  set A : Finset ℕ := (Finset.range 6).image (fun k => 1 + k * s)
  set B : Finset ℕ := (Finset.range 6).image (fun k => (k + 1) * s - 1)
  have hA_sub : A ⊆ primModes3Pow (M + 1) := fun m hm => by
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩; have := Finset.mem_range.mp hk
    exact mem_primModes3Pow_iff.mpr ⟨by rw [Nat.add_sub_cancel]; nlinarith, by have : 3 ∣ k * s := dvd_mul_of_dvd_right hs_dvd3 k; omega⟩
  have hB_sub : B ⊆ primModes3Pow (M + 1) := fun m hm => by
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩; have hk' := Finset.mem_range.mp hk
    have hpos : 1 ≤ (k + 1) * s := by nlinarith
    have hle6 : (k + 1) * s ≤ 6 * s := Nat.mul_le_mul_right s (by omega)
    exact mem_primModes3Pow_iff.mpr ⟨by rw [Nat.add_sub_cancel]; omega, by have : 3 ∣ (k + 1) * s := dvd_mul_of_dvd_right hs_dvd3 (k + 1); omega⟩
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun m hmA hmB => by
    rcases Finset.mem_image.mp hmA with ⟨k₁, _, rfl⟩; rcases Finset.mem_image.mp hmB with ⟨k₂, _, heq⟩
    have : 3 ∣ k₁ * s := dvd_mul_of_dvd_right hs_dvd3 k₁; have : 3 ∣ (k₂ + 1) * s := dvd_mul_of_dvd_right hs_dvd3 (k₂ + 1)
    have : 1 ≤ (k₂ + 1) * s := by nlinarith;
    omega
  rw [(Finset.sum_subset (Finset.union_subset hA_sub hB_sub) fun m' hm' hnot => by
      have hm_lt := (mem_primModes3Pow_iff.mp hm').1; rw [Nat.add_sub_cancel] at hm_lt
      have hnd1 : ¬ ((s : ℤ) ∣ 1 - (m' : ℤ)) := fun ⟨q, hq⟩ => hnot <| Finset.mem_union_left B <| by
        have : 1 ≤ m' := by have := (mem_primModes3Pow_iff.mp hm').2; omega
        have hq_le : 0 ≤ -q := by nlinarith
        refine Finset.mem_image.mpr ⟨(-q).toNat, Finset.mem_range.mpr ?_, ?_⟩
        · exact_mod_cast lt_of_mul_lt_mul_right (show ((-q).toNat : ℤ) * s < 6 * s by rw [Int.toNat_of_nonneg hq_le]; linarith) (by positivity : (0 : ℤ) ≤ s)
        · exact_mod_cast (show (1 : ℤ) + ((-q).toNat : ℤ) * s = m' by rw [Int.toNat_of_nonneg hq_le]; linarith)
      have hnd2 : ¬ ((s : ℤ) ∣ -1 - (m' : ℤ)) := fun ⟨q, hq⟩ => hnot <| Finset.mem_union_right A <| by
        have hq_pos : 1 ≤ -q := by nlinarith
        refine Finset.mem_image.mpr ⟨(-q - 1).toNat, Finset.mem_range.mpr ?_, ?_⟩
        · have : (-q - 1).toNat + 1 ≤ 6 := by exact_mod_cast le_of_mul_le_mul_right (show (((-q - 1).toNat : ℤ) + 1) * s ≤ 6 * s by rw [Int.toNat_of_nonneg (by omega)]; linarith) (by positivity : (0 : ℤ) < s)
          omega
        · have : 1 ≤ ((-q - 1).toNat + 1) * s := by nlinarith
          have : ((((-q - 1).toNat + 1) * s : ℕ) : ℤ) - 1 = (m' : ℤ) := by push_cast; rw [Int.toNat_of_nonneg (by omega)]; linarith
          omega
      rw [hspec m' hm', ite_eq_right (fun hd => hnd1 (dvd_trans hsdvd hd)), ite_eq_right hnd1,
        ite_eq_right (fun hd => hnd2 (dvd_trans hsdvd hd)), ite_eq_right hnd2, add_zero, abs_zero, zero_pow hp.ne']).symm,
    Finset.sum_union hAB_disj,
    Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right (by positivity) (Nat.add_left_cancel h)),
    Finset.sum_image (fun a _ b _ h => by
      have : 1 ≤ (a + 1) * s := by nlinarith;
      have : 1 ≤ (b + 1) * s := by nlinarith
      have := Nat.eq_of_mul_eq_mul_right (by positivity) (by omega : (a + 1) * s = (b + 1) * s); omega)]
  have hA : ∀ k ∈ Finset.range 6, |f (1 + k * s)| = if k % 3 = 0 then (1 / 2 : ℝ) else 1 / 4 := fun k hk => by
    have hd1 : (s : ℤ) ∣ 1 - ((1 + k * s : ℕ) : ℤ) := ⟨-(k : ℤ), by push_cast; ring⟩
    have hd1M : ((3 ^ M : ℕ) : ℤ) ∣ 1 - ((1 + k * s : ℕ) : ℤ) ↔ k % 3 = 0 := by
      rw [show ((3 ^ M : ℕ) : ℤ) = (s : ℤ) * 3 by exact_mod_cast h3s.symm.trans (mul_comm 3 s),
        show (1 : ℤ) - ((1 + k * s : ℕ) : ℤ) = (s : ℤ) * (-(k : ℤ)) by push_cast; ring, mul_dvd_mul_iff_left hs_ne]; omega
    have hnd2 : ¬ ((s : ℤ) ∣ -1 - ((1 + k * s : ℕ) : ℤ)) := fun ⟨q, hq⟩ => by
      have := Int.le_of_dvd (by norm_num : (0 : ℤ) < 2) (show (s : ℤ) ∣ 2 from ⟨-(k : ℤ) - q, by push_cast at hq; linarith⟩); omega
    rw [hspec _ (hA_sub (Finset.mem_image.mpr ⟨k, hk, rfl⟩)), ite_eq_right (fun hd => hnd2 (dvd_trans hsdvd hd)), ite_eq_right hnd2, add_zero]
    by_cases hk3 : k % 3 = 0
    · rw [ite_eq_left (hd1M.mpr hk3), ite_eq_left hk3]; norm_num
    · rw [ite_eq_right (mt hd1M.mp hk3), ite_eq_left hd1, ite_eq_right hk3]; norm_num
  have hB : ∀ k ∈ Finset.range 6, |f ((k + 1) * s - 1)| = if (k + 1) % 3 = 0 then (1 / 2 : ℝ) else 1 / 4 := fun k hk => by
    have hcast : (((k + 1) * s - 1 : ℕ) : ℤ) = ((k : ℤ) + 1) * (s : ℤ) - 1 := by rw [Nat.cast_sub (by nlinarith)]; push_cast; rfl
    have hd2 : (s : ℤ) ∣ -1 - (((k + 1) * s - 1 : ℕ) : ℤ) := ⟨-((k : ℤ) + 1), by rw [hcast]; ring⟩
    have hd2M : ((3 ^ M : ℕ) : ℤ) ∣ -1 - (((k + 1) * s - 1 : ℕ) : ℤ) ↔ (k + 1) % 3 = 0 := by
      rw [show ((3 ^ M : ℕ) : ℤ) = (s : ℤ) * 3 by exact_mod_cast h3s.symm.trans (mul_comm 3 s), hcast,
        show (-1 : ℤ) - (((k : ℤ) + 1) * (s : ℤ) - 1) = (s : ℤ) * (-((k : ℤ) + 1)) by ring, mul_dvd_mul_iff_left hs_ne]; omega
    have hnd1 : ¬ ((s : ℤ) ∣ 1 - (((k + 1) * s - 1 : ℕ) : ℤ)) := fun ⟨q, hq⟩ => by
      have := Int.le_of_dvd (by norm_num : (0 : ℤ) < 2) (show (s : ℤ) ∣ 2 from ⟨((k : ℤ) + 1) + q, by rw [hcast] at hq; linarith⟩); omega
    rw [hspec _ (hB_sub (Finset.mem_image.mpr ⟨k, hk, rfl⟩)), ite_eq_right (fun hd => hnd1 (dvd_trans hsdvd hd)), ite_eq_right hnd1, zero_add]
    by_cases hk3 : (k + 1) % 3 = 0
    · rw [ite_eq_left (hd2M.mpr hk3), ite_eq_left hk3]; norm_num
    · rw [ite_eq_right (mt hd2M.mp hk3), ite_eq_left hd2, ite_eq_right hk3]; norm_num
  have hsumA : ∑ k ∈ Finset.range 6, |f (1 + k * s)| ^ p = ∑ k ∈ Finset.range 6, (if k % 3 = 0 then (1 / 2 : ℝ) else 1 / 4) ^ p :=
    Finset.sum_congr rfl fun k hk => by rw [hA k hk]
  have hsumB : ∑ k ∈ Finset.range 6, |f ((k + 1) * s - 1)| ^ p = ∑ k ∈ Finset.range 6, (if (k + 1) % 3 = 0 then (1 / 2 : ℝ) else 1 / 4) ^ p :=
    Finset.sum_congr rfl fun k hk => by rw [hB k hk]
  rw [hsumA, hsumB]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring

private lemma eZ_re_mul_conj (q : ℕ) (a b : ℤ) :
    ((eZ q a).re : ℂ) * starRingEnd ℂ (eZ q b) = (1 / 2 : ℂ) * (eZ q (a - b) + eZ q (-a - b)) := by
  have hre : ((eZ q a).re : ℂ) = (1 / 2 : ℂ) * (eZ q a + starRingEnd ℂ (eZ q a)) := by
    rw [Complex.add_conj]; push_cast; ring
  rw [hre, eZ_conj, eZ_conj, mul_assoc, add_mul, ← eZ_add, ← eZ_add]
  simp only [sub_eq_add_neg]

/-- Exact real-cone pullback witness achieving kurtosis `(1 / 2) * 3^(M - 1)`. -/
theorem real_cone_pullback_blowup (M : ℕ) (hM : 2 ≤ M) :
    let δ_pull : ℕ → ℝ := fun w => (chi3Pow (M + 1) 1 ((3 * w + 1) % 3 ^ (M + 1))).re
    (∀ w, -1 ≤ δ_pull w ∧ δ_pull w ≤ 1) ∧ ZeroFibreSum3 M δ_pull ∧
    0 < affineAutocorr3 M δ_pull 1 ∧ kurtosisPre2 M δ_pull = (1 / 2 : ℝ) * (3 : ℝ) ^ (M - 1) := by
  dsimp only
  set δ_pull : ℕ → ℝ := fun w => (chi3Pow (M + 1) 1 ((3 * w + 1) % 3 ^ (M + 1))).re
  have h3p := pow3_pred_mul M (by omega)
  have hbd : ∀ w, -1 ≤ δ_pull w ∧ δ_pull w ≤ 1 := fun w =>
    abs_le.mp ((Complex.abs_re_le_norm _).trans (norm_chi3Pow _ _ _).le)
  have hzfs : ZeroFibreSum3 M δ_pull := fun w₀ hw₀ => by
    set y₀ := 3 * w₀ + 1; have hy₀_nd : ¬ (3 ∣ y₀) := by omega
    obtain ⟨d, hd⟩ := exists_inv3 (a := y₀) (n := M + 1) hy₀_nd
    obtain ⟨v, hv⟩ := exists_inv3 (a := uCoeff (M - 1)) (n := 1) (by have := (four_pow_three_pow_eq (M - 1)).2; omega)
    have hcsum : ∑ j ∈ Finset.range 3,
        chi3Pow (M + 1) 1 ((3 * (w₀ + j * 3 ^ (M - 1)) + 1) % 3 ^ (M + 1)) = 0 := by
      have hterm : ∀ j ∈ Finset.range 3,
          chi3Pow (M + 1) 1 ((3 * (w₀ + j * 3 ^ (M - 1)) + 1) % 3 ^ (M + 1)) =
            chi3Pow (M + 1) 1 y₀ * eZ 3 (((v * d : ℕ) : ℤ) * (j : ℤ)) := fun j hj => by
        have hlt_y : 3 * (w₀ + j * 3 ^ (M - 1)) + 1 < 3 ^ (M + 1) := by
          have := Finset.mem_range.mp hj; have := (mem_unitMod3Pow_iff.mp hw₀).1; rw [pow_succ]; nlinarith
        rw [Nat.mod_eq_of_lt hlt_y]
        have hcong : 3 * (w₀ + j * 3 ^ (M - 1)) + 1 ≡ y₀ * (1 + 3 ^ M * (d * j)) [MOD 3 ^ (M + 1)] := by
          rw [show 3 * (w₀ + j * 3 ^ (M - 1)) + 1 = y₀ + 3 ^ M * j by
                dsimp only [y₀]; calc 3 * (w₀ + j * 3 ^ (M - 1)) + 1 = 3 * w₀ + 1 + (3 * 3 ^ (M - 1)) * j := by ring
                  _ = 3 * w₀ + 1 + 3 ^ M * j := by rw [h3p],
            show y₀ * (1 + 3 ^ M * (d * j)) = y₀ + 3 ^ M * ((y₀ * d) * j) by ring]
          have hm' := ((hd.mul_right j).symm.mul_left' (3 ^ M)).of_dvd (dvd_mul_left (3 ^ (M + 1)) (3 ^ M))
          simpa [one_mul] using hm'.add_left y₀
        rw [chi3Pow_mod_eq (by omega) (by omega) hcong, chi3Pow_mul (by omega) hy₀_nd (ndvd3_one_add (by omega))]
        congr 1
        refine (chi3Pow_one_add_lin M (M + 1) 1 v (d * j) (by omega) (by omega) (by omega)
          (by simpa [Nat.add_sub_cancel] using hv)).trans ?_
        rw [show M + 1 - M = 1 by omega, pow_one]; congr 1; push_cast; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, eZ_geom_sum (by norm_num : 0 < 3),
        ite_eq_right fun hd3 => ndvd3_mul (inv_ndvd3 (by decide) hv) (inv_ndvd3 (by omega) hd)
          (Int.natCast_dvd_natCast.mp hd3), mul_zero]
    simpa [δ_pull, Complex.re_sum] using congrArg Complex.re hcsum
  let f : ℕ → ℝ := fun m' =>
    (if ((3 ^ M : ℕ) : ℤ) ∣ 1 - (m' : ℤ) then (1 / 2 : ℝ)
     else if ((3 ^ (M - 1) : ℕ) : ℤ) ∣ 1 - (m' : ℤ) then -(1 / 4 : ℝ) else 0) +
    (if ((3 ^ M : ℕ) : ℤ) ∣ -1 - (m' : ℤ) then (1 / 2 : ℝ)
     else if ((3 ^ (M - 1) : ℕ) : ℤ) ∣ -1 - (m' : ℤ) then -(1 / 4 : ℝ) else 0)
  have hspec : ∀ m' ∈ primModes3Pow (M + 1), syracusePreSpectrum M δ_pull m' = (f m' : ℂ) := by
    intro m' _; rw [syracusePreSpectrum_eq_unit_sum M (by omega) δ_pull m']
    have hrew : ∑ w ∈ unitMod3Pow M, (δ_pull w : ℂ) * starRingEnd ℂ (chi3Pow (M + 1) m' (3 * w + 1)) =
        (1 / 2 : ℂ) *
          ((∑ w ∈ unitMod3Pow M, eZ (2 * 3 ^ M) ((1 - (m' : ℤ)) * (dlog3Pow (M + 1) (3 * w + 1) : ℤ))) +
           (∑ w ∈ unitMod3Pow M, eZ (2 * 3 ^ M) ((-1 - (m' : ℤ)) * (dlog3Pow (M + 1) (3 * w + 1) : ℤ)))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun w hw => ?_
      have hlt : 3 * w + 1 < 3 ^ (M + 1) := by have := (mem_unitMod3Pow_iff.mp hw).1; rw [pow_succ]; omega
      dsimp only [δ_pull]; rw [Nat.mod_eq_of_lt hlt, chi3Pow_eq_eZ, chi3Pow_eq_eZ, Nat.add_sub_cancel]
      have h := eZ_re_mul_conj (2 * 3 ^ M) ((1 : ℕ) * (dlog3Pow (M + 1) (3 * w + 1) : ℤ))
        ((m' : ℤ) * (dlog3Pow (M + 1) (3 * w + 1) : ℤ))
      refine h.trans (congrArg ((1 / 2 : ℂ) * ·) ?_)
      rw [show ((1 : ℕ) : ℤ) * (dlog3Pow (M + 1) (3 * w + 1) : ℤ) - (m' : ℤ) * (dlog3Pow (M + 1) (3 * w + 1) : ℤ) =
            (1 - (m' : ℤ)) * (dlog3Pow (M + 1) (3 * w + 1) : ℤ) by push_cast; ring,
          show -(((1 : ℕ) : ℤ) * (dlog3Pow (M + 1) (3 * w + 1) : ℤ)) - (m' : ℤ) * (dlog3Pow (M + 1) (3 * w + 1) : ℤ) =
            (-1 - (m' : ℤ)) * (dlog3Pow (M + 1) (3 * w + 1) : ℤ) by push_cast; ring]
    rw [hrew, sum_subH_chi_eval M hM (1 - (m' : ℤ)), sum_subH_chi_eval M hM (-1 - (m' : ℤ))]
    rw [← mul_assoc, mul_add, pullback_spec_coeff M hM (1 - (m' : ℤ)), pullback_spec_coeff M hM (-1 - (m' : ℤ))]
    dsimp only [f]; push_cast; rfl
  have hnorm : ∀ p : ℕ, 0 < p → ∑ m' ∈ primModes3Pow (M + 1), ‖syracusePreSpectrum M δ_pull m'‖ ^ p =
      2 * ((1 / 2 : ℝ) ^ p + (1 / 4 : ℝ) ^ p + (1 / 4 : ℝ) ^ p +
           (1 / 2 : ℝ) ^ p + (1 / 4 : ℝ) ^ p + (1 / 4 : ℝ) ^ p) := fun p hp => by
    rw [Finset.sum_congr rfl fun m' hm' => by rw [hspec m' hm', Complex.norm_real, Real.norm_eq_abs]]
    exact pullback_moment_eval M hM f (fun _ _ => rfl) p hp
  have hL2 : ∑ m' ∈ primModes3Pow (M + 1), ‖syracusePreSpectrum M δ_pull m'‖ ^ 2 = 3 / 2 := by
    rw [hnorm 2 (by decide)]; norm_num
  have hL4 : ∑ m' ∈ primModes3Pow (M + 1), ‖syracusePreSpectrum M δ_pull m'‖ ^ 4 = 9 / 32 := by
    rw [hnorm 4 (by decide)]; norm_num
  have hA1_pos : 0 < affineAutocorr3 M δ_pull 1 := by
    have hp := (parseval_l2_and_plancherel_l4 M hM δ_pull hzfs).1
    rw [hL2] at hp
    have hc : 0 < 9 / ((2 * 3 ^ M : ℕ) : ℝ) := by positivity
    nlinarith
  exact ⟨hbd, hzfs, hA1_pos, by unfold kurtosisPre2; rw [hL2, hL4]; push_cast; ring⟩

end CollatzAnalytic

/- APAF Bioinformatics | SyracusePlancherelAutocorrelationBase.lean | Approved | 2026-12-31 -/
