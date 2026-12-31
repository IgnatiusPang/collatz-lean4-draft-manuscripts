/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracusePrimitive5CharactersBase
import CollatzAnalytic.SyracusePrimitive5HadamardAndPostnikovBase
import Mathlib.Tactic

/-!
# Syracuse 5-Adic Plancherel Affine-Autocorrelation and Real-Cone Pullback Base (`SB #756`)

Pure Mathlib / `Finset.sum` formalisation of the 5-adic Plancherel, affine-autocorrelation,
and real-cone pullback theory in namespace `CollatzAnalytic`, mirroring
`SyracusePlancherelAutocorrelationBase.lean` for `p = 5`:
- `subH5Pow`, `card_subH5Pow` (`|H_{M+1}^{(5)}| = 5^M`)
- `ZeroFibreSum5`, `syracusePhysicalLift5`, `syracusePreSpectrum5`, `affineAutocorr5`,
  `kurtosisPre2_5`
- `zero_non_primitive_leakage5` (`u(m') = 0` for `5 ∣ m'`)
- `fourfold_symmetry5` (`u(m' + 5^M) = u(m')` for all `M ≥ 2`)
- `pre_spectrum_eq_coupling_apply5`
- `parseval_l2_and_plancherel_l4_5`
- `fibre_coset_autocorr_and_kurtosis5` (exact `S_4 = S_1`, `S_3 = S_2`, `∑_{j=1}^4 S_j = -A_5(1)`,
  exact kurtosis formula, and Cauchy-Schwarz lower bound `1 + (4/5) * ∑_{t % 5^M ≠ 1} (A_5(t)/A_5(1))^2 ≤ κ`)
- `real_cone_pullback_blowup5` (`L^2 = 5/2`, `L^4 = 65/128`, kurtosis `(13/10) * 5^(M - 1)`)

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
Zero `sorry`, zero `native_decide`, zero `maxHeartbeats`, zero `MeasureTheory`, zero `Padic`.
-/

namespace CollatzAnalytic

open Finset Complex
open scoped BigOperators

/-! ## Section 1: Pillar Definitions -/

/-- The subgroup `H_{M+1}^{(5)} = {t < 5^(M+1) : t % 5 = 1}` of cardinality `5^M`. -/
def subH5Pow (M : ℕ) : Finset ℕ := (Finset.range (5 ^ (M + 1))).filter (fun t => t % 5 = 1)
/-- Zero-fibre-sum condition on `δ` across every mod-`5^(M-1)` unit fibre. -/
def ZeroFibreSum5 (M : ℕ) (δ : ℕ → ℝ) : Prop :=
  ∀ w₀ ∈ unitMod5Pow (M - 1), ∑ j ∈ Finset.range 5, δ (w₀ + j * 5 ^ (M - 1)) = 0
/-- Physical lift of `δ` from `U_M^{(5)}` into `U_{M+1}^{(5)}` supported on `{y ≡ 1 (mod 5), 5 ∤ (y - 1) / 5}`. -/
noncomputable def syracusePhysicalLift5 (M : ℕ) (δ : ℕ → ℝ) (y : ℕ) : ℝ :=
  if y ∈ unitMod5Pow (M + 1) ∧ y % 5 = 1 ∧ ¬ (5 ∣ (y - 1) / 5) then 5 * δ ((y - 1) / 5) else 0
/-- Pre-multiplier 5-adic Fourier spectrum on `U_{M+1}^{(5)}`. -/
noncomputable def syracusePreSpectrum5 (M : ℕ) (δ : ℕ → ℝ) (m' : ℕ) : ℂ :=
  (1 / ((4 * 5 ^ M : ℕ) : ℂ)) * ∑ y ∈ unitMod5Pow (M + 1), (syracusePhysicalLift5 M δ y : ℂ) * starRingEnd ℂ (chi5Pow (M + 1) m' y)
/-- Affine (`+1`-shifted) 5-adic multiplicative autocorrelation on `H_{M+1}^{(5)}`. -/
noncomputable def affineAutocorr5 (M : ℕ) (δ : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ w ∈ unitMod5Pow M, if ((t * w + (t - 1) / 5) % 5 ^ M) ∈ unitMod5Pow M then δ w * δ ((t * w + (t - 1) / 5) % 5 ^ M) else 0
/-- Primitive 5-adic pre-multiplier spectral kurtosis `κ_{2,pre}^{(5)}(M+1)`. -/
noncomputable def kurtosisPre2_5 (M : ℕ) (δ : ℕ → ℝ) : ℝ :=
  ((16 * 5 ^ (M - 1) : ℕ) : ℝ) * (∑ m' ∈ primModes5Pow (M + 1), ‖syracusePreSpectrum5 M δ m'‖ ^ 4) / (∑ m' ∈ primModes5Pow (M + 1), ‖syracusePreSpectrum5 M δ m'‖ ^ 2) ^ 2

/-! ## Section 2: Structural Helpers -/

private lemma pow5_pred_mul (M : ℕ) (hM : 1 ≤ M) : 5 * 5 ^ (M - 1) = 5 ^ M := by
  cases M with | zero => omega | succ k => simp [pow_succ, mul_comm]
private lemma mem_subH5Pow_iff {M t : ℕ} : t ∈ subH5Pow M ↔ t < 5 ^ (M + 1) ∧ t % 5 = 1 := by simp [subH5Pow]
private lemma mem_subH5Pow_unit {M t : ℕ} (ht : t ∈ subH5Pow M) : t ∈ unitMod5Pow (M + 1) := by
  rw [mem_subH5Pow_iff] at ht; exact mem_unitMod5Pow_iff.mpr ⟨ht.1, by omega⟩
private lemma mul_mod_mem_unit5 {M t y : ℕ} (hM : 1 ≤ M) (ht : t ∈ unitMod5Pow M) (hy : y ∈ unitMod5Pow M) :
    (t * y) % 5 ^ M ∈ unitMod5Pow M :=
  mem_unitMod5Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), ndvd5_mod hM (ndvd5_mul (mem_unitMod5Pow_iff.mp ht).2 (mem_unitMod5Pow_iff.mp hy).2)⟩
private lemma lift5_mem_unit {M w : ℕ} (hw : w ∈ unitMod5Pow M) : 5 * w + 1 ∈ unitMod5Pow (M + 1) :=
  mem_unitMod5Pow_iff.mpr ⟨by have := (mem_unitMod5Pow_iff.mp hw).1; rw [pow_succ]; omega, by omega⟩
private lemma syracusePhysicalLift5_of_lift {M : ℕ} (δ : ℕ → ℝ) {w : ℕ} (hw : w ∈ unitMod5Pow M) :
    syracusePhysicalLift5 M δ (5 * w + 1) = 5 * δ w := by
  have hw' := mem_unitMod5Pow_iff.mp hw; unfold syracusePhysicalLift5
  rw [ite_eq_left ⟨lift5_mem_unit hw, by omega, by simpa [show (5 * w + 1 - 1) / 5 = w by omega] using hw'.2⟩,
    show (5 * w + 1 - 1) / 5 = w by omega]
private lemma syracusePhysicalLift5_eq_zero_of_ne_one {M : ℕ} (δ : ℕ → ℝ) {y : ℕ} (hy : y % 5 ≠ 1) :
    syracusePhysicalLift5 M δ y = 0 := by unfold syracusePhysicalLift5; exact ite_eq_right (fun h => hy h.2.1)
private lemma c_norm_sq_eq5 (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ z * z := by
  simpa [Complex.mul_conj, Complex.normSq_eq_norm_sq] using (Complex.conj_mul' z).symm

/-- Cardinality of `subH5Pow M` is `5^M`. -/
theorem card_subH5Pow (M : ℕ) : (subH5Pow M).card = 5 ^ M := by
  have heq : subH5Pow M = (Finset.range (5 ^ M)).image (fun w => 5 * w + 1) := by
    ext t; simp only [mem_subH5Pow_iff, Finset.mem_range, Finset.mem_image]
    exact ⟨fun ⟨ht, hm⟩ => ⟨t / 5, by have : 5 * 5 ^ M = 5 ^ (M + 1) := by rw [pow_succ]; ring
                                      omega, by omega⟩,
           fun ⟨w, hw, h⟩ => ⟨by rw [pow_succ]; omega, by omega⟩⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]

private lemma sum_unitMod5Pow_fibres {α : Type*} [AddCommMonoid α] (M : ℕ) (hM : 2 ≤ M) (f : ℕ → α) :
    ∑ w ∈ unitMod5Pow M, f w = ∑ w₀ ∈ unitMod5Pow (M - 1), ∑ j ∈ Finset.range 5, f (w₀ + j * 5 ^ (M - 1)) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_nbij (fun p : ℕ × ℕ => p.1 + p.2 * 5 ^ (M - 1))
    (fun ⟨w₀, j⟩ hp => by
      simp only [Finset.mem_product, mem_unitMod5Pow_iff, Finset.mem_range] at hp ⊢
      have h5p := pow5_pred_mul M (by omega)
      have : 5 ∣ j * 5 ^ (M - 1) := dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _
      exact ⟨by nlinarith, by omega⟩)
    (fun ⟨w₁, j₁⟩ hp₁ ⟨w₂, j₂⟩ hp₂ heq => by
      simp only [Finset.mem_coe, Finset.mem_product, mem_unitMod5Pow_iff, Finset.mem_range] at hp₁ hp₂
      have hw_eq : w₁ = w₂ := by
        have hmod := congrArg (· % 5 ^ (M - 1)) heq
        simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₁.1.1, Nat.mod_eq_of_lt hp₂.1.1] using hmod
      subst hw_eq
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right (by positivity) (Nat.add_left_cancel heq)))
    (fun w hw => by
      rw [Finset.mem_coe, mem_unitMod5Pow_iff] at hw
      have h5p := pow5_pred_mul M (by omega); have hpos : 0 < 5 ^ (M - 1) := by positivity
      refine ⟨(w % 5 ^ (M - 1), w / 5 ^ (M - 1)), ?_, by dsimp only; rw [mul_comm]; exact Nat.mod_add_div w _⟩
      simp only [Finset.mem_coe, Finset.mem_product, mem_unitMod5Pow_iff, Finset.mem_range]
      exact ⟨⟨Nat.mod_lt _ hpos, ndvd5_mod (by omega) hw.2⟩,
        by have := Nat.div_mul_le_self w (5 ^ (M - 1)); nlinarith⟩)
    (fun _ _ => rfl)).symm

private lemma sum_lift5_eq_sum_unit {α : Type*} [AddCommMonoid α]
    (M : ℕ) (δ : ℕ → ℝ) (g : ℕ → ℝ → α) (hg0 : ∀ y, g y 0 = 0) :
    ∑ y ∈ unitMod5Pow (M + 1), g y (syracusePhysicalLift5 M δ y) =
      ∑ w ∈ unitMod5Pow M, g (5 * w + 1) (5 * δ w) := by
  have hfilt : ∑ y ∈ unitMod5Pow (M + 1), g y (syracusePhysicalLift5 M δ y) =
      ∑ y ∈ (unitMod5Pow (M + 1)).filter (fun y => y % 5 = 1 ∧ ¬ (5 ∣ (y - 1) / 5)), g y (syracusePhysicalLift5 M δ y) :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => by
      have hn : ¬ (y ∈ unitMod5Pow (M + 1) ∧ y % 5 = 1 ∧ ¬ (5 ∣ (y - 1) / 5)) := fun h => hnot (Finset.mem_filter.mpr ⟨hy, h.2⟩)
      simp [syracusePhysicalLift5, hn, hg0]).symm
  rw [hfilt]
  exact (Finset.sum_nbij (fun w => 5 * w + 1)
    (fun w hw => Finset.mem_filter.mpr ⟨lift5_mem_unit hw, by omega,
      by simpa [show (5 * w + 1 - 1) / 5 = w by omega] using (mem_unitMod5Pow_iff.mp hw).2⟩)
    (fun _ _ _ _ h => by dsimp only at h; omega)
    (fun y hy => by
      simp only [Finset.mem_coe, Finset.mem_filter, mem_unitMod5Pow_iff] at hy
      have hy_lt := hy.1.1; have hy1 := hy.2.1; have h5p : 5 * 5 ^ M = 5 ^ (M + 1) := by rw [pow_succ]; ring
      exact ⟨(y - 1) / 5, Finset.mem_coe.mpr (mem_unitMod5Pow_iff.mpr ⟨by omega, hy.2.2⟩),
        show 5 * ((y - 1) / 5) + 1 = y by omega⟩)
    (fun w hw => congrArg (g (5 * w + 1)) (syracusePhysicalLift5_of_lift δ hw).symm)).symm

private lemma syracusePreSpectrum5_eq_unit_sum (M : ℕ) (hM : 1 ≤ M) (δ : ℕ → ℝ) (m' : ℕ) :
    syracusePreSpectrum5 M δ m' = (1 / ((4 * 5 ^ (M - 1) : ℕ) : ℂ)) *
      ∑ w ∈ unitMod5Pow M, (δ w : ℂ) * starRingEnd ℂ (chi5Pow (M + 1) m' (5 * w + 1)) := by
  unfold syracusePreSpectrum5
  rw [sum_lift5_eq_sum_unit M δ (fun y r => (r : ℂ) * starRingEnd ℂ (chi5Pow (M + 1) m' y)) (fun _ => by simp),
    show ∑ w ∈ unitMod5Pow M, ((5 * δ w : ℝ) : ℂ) * starRingEnd ℂ (chi5Pow (M + 1) m' (5 * w + 1)) =
      (5 : ℂ) * ∑ w ∈ unitMod5Pow M, (δ w : ℂ) * starRingEnd ℂ (chi5Pow (M + 1) m' (5 * w + 1)) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by push_cast; ring, ← mul_assoc]
  congr 1
  have h5p : ((4 * 5 ^ M : ℕ) : ℂ) = 5 * ((4 * 5 ^ (M - 1) : ℕ) : ℂ) := by
    exact_mod_cast (by have := pow5_pred_mul M hM; linarith : 4 * 5 ^ M = 5 * (4 * 5 ^ (M - 1)))
  have hne : ((4 * 5 ^ (M - 1) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 4 * 5 ^ (M - 1)).ne'
  rw [h5p]; field_simp [hne]

private lemma dft_non_prim_zero5 (M : ℕ) (hM : 2 ≤ M) (δ : ℕ → ℝ) (hδ : ZeroFibreSum5 M δ) (k : ℕ) :
    ∑ w ∈ unitMod5Pow M, (δ w : ℂ) * starRingEnd ℂ (chi5Pow M (5 * k) w) = 0 := by
  rw [sum_unitMod5Pow_fibres M hM]; refine Finset.sum_eq_zero fun w₀ hw₀ => ?_
  have hconst : ∀ j ∈ Finset.range 5, chi5Pow M (5 * k) (w₀ + j * 5 ^ (M - 1)) = chi5Pow (M - 1) k w₀ := fun j _ => by
    have hnd : ¬ (5 ∣ w₀ + j * 5 ^ (M - 1)) := by
      have : 5 ∣ j * 5 ^ (M - 1) := dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _
      have := (mem_unitMod5Pow_iff.mp hw₀).2; omega
    have hl := chi5Pow_lift_mul_five (M - 1) k (w₀ + j * 5 ^ (M - 1)) (by omega) hnd
    rw [show M - 1 + 1 = M by omega] at hl
    exact hl.trans (chi5Pow_mod_eq (by omega) hnd (modEq_of_eq_add_mul (k := j) (by ring)))
  rw [Finset.sum_congr rfl fun j hj => by rw [hconst j hj], ← Finset.sum_mul,
    show ∑ j ∈ Finset.range 5, (δ (w₀ + j * 5 ^ (M - 1)) : ℂ) = 0 by exact_mod_cast hδ w₀ hw₀, zero_mul]

/-! ## Section 3: Zero Leakage, Fourfold Symmetry, and Coupling Action -/

/-- Exact vanishing of all non-primitive (`5 ∣ m'`) 5-adic pre-multiplier modes under zero fibre sums. -/
theorem zero_non_primitive_leakage5 (M : ℕ) (hM : 2 ≤ M) (δ : ℕ → ℝ)
    (hδ : ZeroFibreSum5 M δ) (m' : ℕ) (hm' : 5 ∣ m') : syracusePreSpectrum5 M δ m' = 0 := by
  obtain ⟨k, rfl⟩ := hm'
  rw [syracusePreSpectrum5_eq_unit_sum M (by omega) δ (5 * k), sum_unitMod5Pow_fibres M hM]
  suffices h : ∑ w₀ ∈ unitMod5Pow (M - 1), ∑ j ∈ Finset.range 5,
      (δ (w₀ + j * 5 ^ (M - 1)) : ℂ) * starRingEnd ℂ (chi5Pow (M + 1) (5 * k) (5 * (w₀ + j * 5 ^ (M - 1)) + 1)) = 0 by rw [h, mul_zero]
  refine Finset.sum_eq_zero fun w₀ hw₀ => ?_
  have h5p := pow5_pred_mul M (by omega)
  have hconst : ∀ j ∈ Finset.range 5,
      chi5Pow (M + 1) (5 * k) (5 * (w₀ + j * 5 ^ (M - 1)) + 1) = chi5Pow M k (5 * w₀ + 1) := fun j _ =>
    (chi5Pow_lift_mul_five M k _ (by omega) (by omega)).trans
      (chi5Pow_mod_eq (by omega) (by omega) (modEq_of_eq_add_mul (k := j) (by
        calc 5 * (w₀ + j * 5 ^ (M - 1)) + 1 = 5 * w₀ + 1 + (5 * 5 ^ (M - 1)) * j := by ring
          _ = 5 * w₀ + 1 + 5 ^ M * j := by rw [h5p])))
  rw [Finset.sum_congr rfl fun j hj => by rw [hconst j hj], ← Finset.sum_mul,
    show ∑ j ∈ Finset.range 5, (δ (w₀ + j * 5 ^ (M - 1)) : ℂ) = 0 by exact_mod_cast hδ w₀ hw₀, zero_mul]

/-- Exact fourfold quartic-character symmetry `u(m' + 5^M) = u(m')` on `H_{M+1}^{(5)}`. -/
theorem fourfold_symmetry5 (M : ℕ) (hM : 2 ≤ M) (δ : ℕ → ℝ) (m' : ℕ) :
    syracusePreSpectrum5 M δ (m' + 5 ^ M) = syracusePreSpectrum5 M δ m' := by
  rw [syracusePreSpectrum5_eq_unit_sum M (by omega), syracusePreSpectrum5_eq_unit_sum M (by omega)]
  refine congrArg _ (Finset.sum_congr rfl fun w _ => congrArg ((δ w : ℂ) * ·) (congrArg (starRingEnd ℂ) ?_))
  set d := dlog5Pow (M + 1) (5 * w + 1)
  obtain ⟨t, ht⟩ : 4 ∣ d := by
    simpa using (order_two_mod_five_pow 1 (by decide) d).mp <|
      ((two_pow_dlog5Pow (M := M + 1) (w := 5 * w + 1) (by omega) (by omega)).of_dvd
        (dvd_pow_self 5 (by omega))).trans (by change (5 * w + 1) % 5 = 1 % 5; omega)
  have h1 : eZ (4 * 5 ^ M) (((5 ^ M : ℕ) : ℤ) * (d : ℤ)) = 1 :=
    (eZ_eq_one_iff (by positivity) _).mpr ⟨(t : ℤ), by rw [ht]; push_cast; ring⟩
  rw [chi5Pow, chi5Pow, Nat.add_sub_cancel,
    show ((m' + 5 ^ M : ℕ) : ℤ) * (d : ℤ) = (m' : ℤ) * (d : ℤ) + ((5 ^ M : ℕ) : ℤ) * (d : ℤ) by push_cast; ring,
    eZ_add, h1, mul_one]

/-- Equivalence between the physical-lift 5-adic spectrum and applying `syracuseCouplingG5 M 1`. -/
theorem pre_spectrum_eq_coupling_apply5 (M : ℕ) (hM : 2 ≤ M) (δ : ℕ → ℝ)
    (hδ : ZeroFibreSum5 M δ) (m' : ℕ) (_hm' : m' ∈ primModes5Pow (M + 1)) :
    syracusePreSpectrum5 M δ m' = ∑ m ∈ primModes5Pow M, syracuseCouplingG5 M 1 m' m *
      ((1 / ((4 * 5 ^ (M - 1) : ℕ) : ℂ)) * ∑ w ∈ unitMod5Pow M, (δ w : ℂ) * starRingEnd ℂ (chi5Pow M m w)) := by
  set q := 4 * 5 ^ (M - 1); have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < q).ne'
  have hfull : ∑ m ∈ primModes5Pow M, syracuseCouplingG5 M 1 m' m * ((1 / (q : ℂ)) * ∑ w ∈ unitMod5Pow M, (δ w : ℂ) * starRingEnd ℂ (chi5Pow M m w)) =
      ∑ m ∈ Finset.range q, syracuseCouplingG5 M 1 m' m * ((1 / (q : ℂ)) * ∑ w ∈ unitMod5Pow M, (δ w : ℂ) * starRingEnd ℂ (chi5Pow M m w)) := by
    have hsp := Finset.sum_filter_add_sum_filter_not (s := Finset.range q) (p := fun m => ¬ (5 ∣ m))
      (f := fun m => syracuseCouplingG5 M 1 m' m * ((1 / (q : ℂ)) * ∑ w ∈ unitMod5Pow M, (δ w : ℂ) * starRingEnd ℂ (chi5Pow M m w)))
    have hz : ∑ m ∈ (Finset.range q).filter (fun m => ¬¬ (5 ∣ m)), syracuseCouplingG5 M 1 m' m * ((1 / (q : ℂ)) * ∑ w ∈ unitMod5Pow M, (δ w : ℂ) * starRingEnd ℂ (chi5Pow M m w)) = 0 :=
      Finset.sum_eq_zero fun m hm => by obtain ⟨k, rfl⟩ := not_not.mp (Finset.mem_filter.mp hm).2; rw [dft_non_prim_zero5 M hM δ hδ k, mul_zero, mul_zero]
    rw [hz, add_zero] at hsp; exact hsp
  have harg : ∀ u ∈ unitMod5Pow M, ((5 * (u : ℤ) + 1).emod (5 ^ (M + 1) : ℤ)).toNat = 5 * u + 1 := fun u hu => by
    have hlt : 5 * u + 1 < 5 ^ (M + 1) := by have := (mem_unitMod5Pow_iff.mp hu).1; rw [pow_succ]; omega
    rw [show 5 * (u : ℤ) + 1 = ((5 * u + 1 : ℕ) : ℤ) by push_cast; rfl, nat_emod5_toNat, Nat.mod_eq_of_lt hlt]
  rw [hfull]
  have hexp : ∑ m ∈ Finset.range q, syracuseCouplingG5 M 1 m' m * ((1 / (q : ℂ)) * ∑ w ∈ unitMod5Pow M, (δ w : ℂ) * starRingEnd ℂ (chi5Pow M m w)) =
      (1 / ((q : ℂ) * q)) * ∑ u ∈ unitMod5Pow M, ∑ w ∈ unitMod5Pow M, ((δ w : ℂ) * starRingEnd ℂ (chi5Pow (M + 1) m' (5 * u + 1))) *
        ∑ m ∈ Finset.range q, chi5Pow M m u * starRingEnd ℂ (chi5Pow M m w) := by
    have ht : ∀ m ∈ Finset.range q, syracuseCouplingG5 M 1 m' m * ((1 / (q : ℂ)) * ∑ w ∈ unitMod5Pow M, (δ w : ℂ) * starRingEnd ℂ (chi5Pow M m w)) =
        (1 / ((q : ℂ) * q)) * ∑ u ∈ unitMod5Pow M, ∑ w ∈ unitMod5Pow M, ((δ w : ℂ) * starRingEnd ℂ (chi5Pow (M + 1) m' (5 * u + 1))) * (chi5Pow M m u * starRingEnd ℂ (chi5Pow M m w)) := fun m _ => by
      unfold syracuseCouplingG5
      rw [show (1 / (q : ℂ) * ∑ u ∈ unitMod5Pow M, chi5Pow M m u * starRingEnd ℂ (chi5Pow (M + 1) m' ((5 * (u : ℤ) + 1).emod (5 ^ (M + 1) : ℤ)).toNat)) *
            ((1 / (q : ℂ)) * ∑ w ∈ unitMod5Pow M, (δ w : ℂ) * starRingEnd ℂ (chi5Pow M m w)) =
          (1 / ((q : ℂ) * q)) * ((∑ u ∈ unitMod5Pow M, chi5Pow M m u * starRingEnd ℂ (chi5Pow (M + 1) m' (5 * u + 1))) * (∑ w ∈ unitMod5Pow M, (δ w : ℂ) * starRingEnd ℂ (chi5Pow M m w))) by
        rw [Finset.sum_congr rfl fun u hu => by rw [harg u hu]]; ring, Finset.sum_mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
  rw [hexp, syracusePreSpectrum5_eq_unit_sum M (by omega) δ m']
  have hdiag : ∑ u ∈ unitMod5Pow M, ∑ w ∈ unitMod5Pow M, ((δ w : ℂ) * starRingEnd ℂ (chi5Pow (M + 1) m' (5 * u + 1))) * ∑ m ∈ Finset.range q, chi5Pow M m u * starRingEnd ℂ (chi5Pow M m w) =
      (q : ℂ) * ∑ u ∈ unitMod5Pow M, (δ u : ℂ) * starRingEnd ℂ (chi5Pow (M + 1) m' (5 * u + 1)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu => ?_
    have hq_def : 4 * 5 ^ (M - 1) = q := rfl
    rw [Finset.sum_congr rfl fun w hw => by rw [chi5Pow_point_orthog M u w (by omega) hu hw, hq_def],
      show ∑ w ∈ unitMod5Pow M, ((δ w : ℂ) * starRingEnd ℂ (chi5Pow (M + 1) m' (5 * u + 1))) * (if u = w then (q : ℂ) else 0) =
        ∑ w ∈ unitMod5Pow M, if u = w then ((δ w : ℂ) * starRingEnd ℂ (chi5Pow (M + 1) m' (5 * u + 1))) * (q : ℂ) else 0 from Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp,
      Finset.sum_ite_eq, ite_eq_left hu]; ring
  rw [hdiag]; dsimp only [q] at hq_ne ⊢; field_simp [hq_ne]

/-! ## Section 4: Parseval `L^2` and Plancherel `L^4` Identities -/

private lemma sum_prim_eq_sum_range5 (M : ℕ) (hM : 2 ≤ M) (δ : ℕ → ℝ) (hδ : ZeroFibreSum5 M δ)
    (g : ℂ → ℝ) (hg0 : g 0 = 0) :
    ∑ m' ∈ primModes5Pow (M + 1), g (syracusePreSpectrum5 M δ m') =
      ∑ m' ∈ Finset.range (4 * 5 ^ M), g (syracusePreSpectrum5 M δ m') := by
  have hsp := Finset.sum_filter_add_sum_filter_not (s := Finset.range (4 * 5 ^ M))
    (p := fun m' => ¬ (5 ∣ m')) (f := fun m' => g (syracusePreSpectrum5 M δ m'))
  have hz : ∑ m' ∈ (Finset.range (4 * 5 ^ M)).filter (fun m' => ¬¬ (5 ∣ m')), g (syracusePreSpectrum5 M δ m') = 0 :=
    Finset.sum_eq_zero fun m' hm' => by rw [zero_non_primitive_leakage5 M hM δ hδ m' (not_not.mp (Finset.mem_filter.mp hm').2), hg0]
  unfold primModes5Pow; simp only [Nat.add_sub_cancel]; linarith

private lemma affineAutocorr5_one (M : ℕ) (δ : ℕ → ℝ) :
    affineAutocorr5 M δ 1 = ∑ w ∈ unitMod5Pow M, (δ w) ^ 2 :=
  Finset.sum_congr rfl fun w hw => by simp [Nat.mod_eq_of_lt (mem_unitMod5Pow_iff.mp hw).1, hw, sq]

private lemma lift5_autocorr_eq (M : ℕ) (δ : ℕ → ℝ) (t : ℕ) :
    ∑ y ∈ unitMod5Pow (M + 1), syracusePhysicalLift5 M δ y * syracusePhysicalLift5 M δ ((t * y) % 5 ^ (M + 1)) =
      if t % 5 = 1 then 25 * affineAutocorr5 M δ t else 0 := by
  by_cases h1 : t % 5 = 1
  · rw [ite_eq_left h1, sum_lift5_eq_sum_unit M δ (fun y r => r * syracusePhysicalLift5 M δ ((t * y) % 5 ^ (M + 1))) (fun _ => by simp)]
    unfold affineAutocorr5; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
    set a := t * w + (t - 1) / 5; set w' := a % 5 ^ M
    have hprod : (t * (5 * w + 1)) % 5 ^ (M + 1) = 5 * w' + 1 := by
      have ht_eq : t = 5 * ((t - 1) / 5) + 1 := by omega
      have hlin : t * (5 * w + 1) = 5 * a + 1 := by
        dsimp only [a]; calc t * (5 * w + 1) = 5 * (t * w) + t := by ring
          _ = 5 * (t * w) + (5 * ((t - 1) / 5) + 1) := by rw [← ht_eq]
          _ = 5 * (t * w + (t - 1) / 5) + 1 := by ring
      have ha : 5 * a + 1 = (5 * w' + 1) + (5 ^ M * 5) * (a / 5 ^ M) := by
        have hdm : a = 5 ^ M * (a / 5 ^ M) + w' := (Nat.div_add_mod a (5 ^ M)).symm
        calc 5 * a + 1 = 5 * (5 ^ M * (a / 5 ^ M) + w') + 1 := by rw [← hdm]
          _ = (5 * w' + 1) + (5 ^ M * 5) * (a / 5 ^ M) := by ring
      have hlt : 5 * w' + 1 < 5 ^ M * 5 := by have := Nat.mod_lt a (by positivity : 0 < 5 ^ M); omega
      rw [hlin, pow_succ, ha, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hprod]
    by_cases hw' : w' ∈ unitMod5Pow M
    · rw [ite_eq_left hw', syracusePhysicalLift5_of_lift δ hw']; ring
    · rw [ite_eq_right hw']
      have hz : syracusePhysicalLift5 M δ (5 * w' + 1) = 0 := by
        unfold syracusePhysicalLift5
        exact ite_eq_right fun ⟨_, _, hnd⟩ => hw' <| mem_unitMod5Pow_iff.mpr
          ⟨Nat.mod_lt _ (by positivity), by simpa [show (5 * w' + 1 - 1) / 5 = w' by omega] using hnd⟩
      rw [hz, mul_zero, mul_zero]
  · rw [ite_eq_right h1]; refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy1 : y % 5 = 1
    · have hty : (t * y) % 5 ^ (M + 1) % 5 ≠ 1 := by
        rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 5 (by omega)), Nat.mul_mod, hy1, mul_one, Nat.mod_mod]; exact h1
      rw [syracusePhysicalLift5_eq_zero_of_ne_one δ hty, mul_zero]
    · rw [syracusePhysicalLift5_eq_zero_of_ne_one δ hy1, zero_mul]

private lemma norm_sq_preSpectrum5_fourier (M : ℕ) (δ : ℕ → ℝ) (m' : ℕ) :
    ((‖syracusePreSpectrum5 M δ m'‖ ^ 2 : ℝ) : ℂ) = (1 / ((4 * 5 ^ M : ℕ) : ℂ) ^ 2) *
      ∑ t ∈ subH5Pow M, ((25 * affineAutocorr5 M δ t : ℝ) : ℂ) * chi5Pow (M + 1) m' t := by
  set N := 4 * 5 ^ M; set U := unitMod5Pow (M + 1)
  have hNc : starRingEnd ℂ (1 / (N : ℂ)) = 1 / (N : ℂ) := by rw [map_div₀, map_one, map_natCast]
  rw [c_norm_sq_eq5]; unfold syracusePreSpectrum5
  rw [map_mul, hNc, map_sum,
    show ((1 / (N : ℂ)) * ∑ y₁ ∈ U, starRingEnd ℂ ((syracusePhysicalLift5 M δ y₁ : ℂ) * starRingEnd ℂ (chi5Pow (M + 1) m' y₁))) *
      ((1 / (N : ℂ)) * ∑ y₂ ∈ U, (syracusePhysicalLift5 M δ y₂ : ℂ) * starRingEnd ℂ (chi5Pow (M + 1) m' y₂)) =
      (1 / (N : ℂ) ^ 2) * ((∑ y₁ ∈ U, (syracusePhysicalLift5 M δ y₁ : ℂ) * chi5Pow (M + 1) m' y₁) * (∑ y₂ ∈ U, (syracusePhysicalLift5 M δ y₂ : ℂ) * starRingEnd ℂ (chi5Pow (M + 1) m' y₂))) by
      rw [Finset.sum_congr rfl fun y _ => by rw [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]]; ring]
  congr 1; rw [Finset.sum_mul_sum, Finset.sum_comm]
  have hreidx : ∀ y₂ ∈ U, ∑ y₁ ∈ U, (syracusePhysicalLift5 M δ y₁ : ℂ) * chi5Pow (M + 1) m' y₁ * ((syracusePhysicalLift5 M δ y₂ : ℂ) * starRingEnd ℂ (chi5Pow (M + 1) m' y₂)) =
      ∑ t ∈ U, ((syracusePhysicalLift5 M δ y₂ * syracusePhysicalLift5 M δ ((t * y₂) % 5 ^ (M + 1)) : ℝ) : ℂ) * chi5Pow (M + 1) m' t := fun y₂ hy₂ => by
    have hy₂' := mem_unitMod5Pow_iff.mp hy₂; obtain ⟨v, hv⟩ := exists_inv5 (a := y₂) (n := M + 1) hy₂'.2
    exact (Finset.sum_nbij (fun t => (t * y₂) % 5 ^ (M + 1))
      (fun t ht => mul_mod_mem_unit5 (by omega) ht hy₂)
      (fun t₁ ht₁ t₂ ht₂ heq => by
        have h1 := mem_unitMod5Pow_iff.mp ht₁; have h2 := mem_unitMod5Pow_iff.mp ht₂
        simpa [Nat.ModEq, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] using Nat.ModEq.cancel_right_of_coprime (cop5pow hy₂'.2).symm heq)
      (fun y₁ hy₁ => by
        have hy₁' := mem_unitMod5Pow_iff.mp hy₁
        refine ⟨(y₁ * v) % 5 ^ (M + 1), Finset.mem_coe.mpr (mem_unitMod5Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), ndvd5_mod (by omega) (ndvd5_mul hy₁'.2 (inv_ndvd5 (by omega) hv))⟩), ?_⟩
        have hc : ((y₁ * v) % 5 ^ (M + 1)) * y₂ ≡ y₁ [MOD 5 ^ (M + 1)] :=
          ((Nat.mod_modEq (y₁ * v) _).mul_right y₂).trans (by rw [mul_assoc, mul_comm v y₂]; simpa using hv.mul_left y₁)
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hy₁'.1] using hc)
      (fun t ht => by
        have ht' := mem_unitMod5Pow_iff.mp ht
        rw [chi5Pow_mod_eq (by omega) (ndvd5_mod (by omega) (ndvd5_mul ht'.2 hy₂'.2)) (Nat.mod_modEq _ _), chi5Pow_mul (by omega) ht'.2 hy₂'.2, Complex.ofReal_mul]
        calc (syracusePhysicalLift5 M δ y₂ : ℂ) * (syracusePhysicalLift5 M δ ((t * y₂) % 5 ^ (M + 1)) : ℂ) * chi5Pow (M + 1) m' t
            = (syracusePhysicalLift5 M δ ((t * y₂) % 5 ^ (M + 1)) : ℂ) * (chi5Pow (M + 1) m' t * (chi5Pow (M + 1) m' y₂ * starRingEnd ℂ (chi5Pow (M + 1) m' y₂))) * (syracusePhysicalLift5 M δ y₂ : ℂ) := by rw [chi5Pow_mul_conj]; ring
          _ = _ := by ring)).symm
  rw [Finset.sum_congr rfl hreidx, Finset.sum_comm, Finset.sum_congr rfl fun t _ => by rw [← Finset.sum_mul, ← Complex.ofReal_sum, lift5_autocorr_eq M δ t]]
  have hsub : U.filter (fun t => t % 5 = 1) = subH5Pow M := by
    ext t; simp only [Finset.mem_filter, mem_unitMod5Pow_iff, mem_subH5Pow_iff, U]
    exact ⟨fun ⟨⟨hlt, _⟩, h1⟩ => ⟨hlt, h1⟩, fun ⟨hlt, h1⟩ => ⟨⟨hlt, by omega⟩, h1⟩⟩
  rw [← hsub, Finset.sum_filter]; exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp

/-- Exact 5-adic Parseval `L^2` and Plancherel `L^4` affine-autocorrelation identities. -/
theorem parseval_l2_and_plancherel_l4_5 (M : ℕ) (hM : 2 ≤ M) (δ : ℕ → ℝ) (hδ : ZeroFibreSum5 M δ) :
    (∑ m' ∈ primModes5Pow (M + 1), ‖syracusePreSpectrum5 M δ m'‖ ^ 2 =
      (25 / ((4 * 5 ^ M : ℕ) : ℝ)) * affineAutocorr5 M δ 1) ∧
    (∑ m' ∈ primModes5Pow (M + 1), ‖syracusePreSpectrum5 M δ m'‖ ^ 4 =
      (625 / ((4 * 5 ^ M : ℕ) : ℝ) ^ 3) * ∑ t ∈ subH5Pow M, (affineAutocorr5 M δ t) ^ 2) := by
  set N := 4 * 5 ^ M; have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < N).ne'
  have h1_mem : 1 ∈ subH5Pow M := mem_subH5Pow_iff.mpr ⟨lt_of_lt_of_le (by norm_num : 1 < 5 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega)), rfl⟩
  refine ⟨?_, ?_⟩
  · rw [sum_prim_eq_sum_range5 M hM δ hδ (fun z => ‖z‖ ^ 2) (by simp)]
    exact_mod_cast (show ((∑ m' ∈ Finset.range N, ‖syracusePreSpectrum5 M δ m'‖ ^ 2 : ℝ) : ℂ) = (((25 / (N : ℝ)) * affineAutocorr5 M δ 1 : ℝ) : ℂ) by
      have hchi : ∀ t ∈ subH5Pow M, ((25 * affineAutocorr5 M δ t : ℝ) : ℂ) * ∑ m' ∈ Finset.range N, chi5Pow (M + 1) m' t =
          if t = 1 then ((25 * affineAutocorr5 M δ t : ℝ) : ℂ) * (N : ℂ) else 0 := fun t ht => by
        have hp := chi5Pow_point_orthog (M + 1) t 1 (by omega) (mem_subH5Pow_unit ht) (mem_subH5Pow_unit h1_mem)
        simp only [Nat.add_sub_cancel, chi5Pow_one (M + 1) _ (by omega), map_one, mul_one] at hp; rw [hp]; split_ifs <;> simp [N]
      rw [Complex.ofReal_sum, Finset.sum_congr rfl fun m' _ => norm_sq_preSpectrum5_fourier M δ m',
        ← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl fun t ht => by rw [← Finset.mul_sum, hchi t ht],
        Finset.sum_ite_eq', ite_eq_left h1_mem]
      rw [show ((4 * 5 ^ M : ℕ) : ℂ) = (N : ℂ) from rfl]; push_cast; field_simp [hN_ne])
  · rw [sum_prim_eq_sum_range5 M hM δ hδ (fun z => ‖z‖ ^ 4) (by simp)]
    exact_mod_cast (show ((∑ m' ∈ Finset.range N, ‖syracusePreSpectrum5 M δ m'‖ ^ 4 : ℝ) : ℂ) =
        (((625 / (N : ℝ) ^ 3) * ∑ t ∈ subH5Pow M, (affineAutocorr5 M δ t) ^ 2 : ℝ) : ℂ) by
      rw [Complex.ofReal_sum]
      have h4 : ∀ m' ∈ Finset.range N, ((‖syracusePreSpectrum5 M δ m'‖ ^ 4 : ℝ) : ℂ) =
          (1 / (N : ℂ) ^ 4) * ∑ t₁ ∈ subH5Pow M, ∑ t₂ ∈ subH5Pow M,
            (((25 * affineAutocorr5 M δ t₁) * (25 * affineAutocorr5 M δ t₂) : ℝ) : ℂ) *
              (chi5Pow (M + 1) m' t₁ * starRingEnd ℂ (chi5Pow (M + 1) m' t₂)) := fun m' _ => by
        have hns := norm_sq_preSpectrum5_fourier M δ m'
        have hnc : ((‖syracusePreSpectrum5 M δ m'‖ ^ 2 : ℝ) : ℂ) = (1 / (N : ℂ) ^ 2) * ∑ t₂ ∈ subH5Pow M,
            ((25 * affineAutocorr5 M δ t₂ : ℝ) : ℂ) * starRingEnd ℂ (chi5Pow (M + 1) m' t₂) := by
          have hc := congrArg (starRingEnd ℂ) hns
          rw [Complex.conj_ofReal, map_mul, show starRingEnd ℂ (1 / (N : ℂ) ^ 2) = 1 / (N : ℂ) ^ 2 by rw [map_div₀, map_one, map_pow, map_natCast], map_sum] at hc
          exact hc.trans (congrArg _ (Finset.sum_congr rfl fun _ _ => by rw [map_mul, Complex.conj_ofReal]))
        have hsq : ((‖syracusePreSpectrum5 M δ m'‖ ^ 4 : ℝ) : ℂ) = ((‖syracusePreSpectrum5 M δ m'‖ ^ 2 : ℝ) : ℂ) * ((‖syracusePreSpectrum5 M δ m'‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        have hmul := congrArg₂ (· * ·) hns hnc; rw [← hsq] at hmul; rw [hmul]
        set S1 := ∑ t₁ ∈ subH5Pow M, ((25 * affineAutocorr5 M δ t₁ : ℝ) : ℂ) * chi5Pow (M + 1) m' t₁
        set S2 := ∑ t₂ ∈ subH5Pow M, ((25 * affineAutocorr5 M δ t₂ : ℝ) : ℂ) * starRingEnd ℂ (chi5Pow (M + 1) m' t₂)
        rw [show (1 / (N : ℂ) ^ 2 * S1) * (1 / (N : ℂ) ^ 2 * S2) = (1 / (N : ℂ) ^ 4) * (S1 * S2) by ring, Finset.sum_mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by push_cast; ring)
      have hmid : ∀ t₁ ∈ subH5Pow M, ∑ m' ∈ Finset.range N, ∑ t₂ ∈ subH5Pow M,
            (((25 * affineAutocorr5 M δ t₁) * (25 * affineAutocorr5 M δ t₂) : ℝ) : ℂ) *
              (chi5Pow (M + 1) m' t₁ * starRingEnd ℂ (chi5Pow (M + 1) m' t₂)) =
          (N : ℂ) * (((25 * affineAutocorr5 M δ t₁) ^ 2 : ℝ) : ℂ) := fun t₁ ht₁ => by
        have hin : ∀ t₂ ∈ subH5Pow M, (((25 * affineAutocorr5 M δ t₁) * (25 * affineAutocorr5 M δ t₂) : ℝ) : ℂ) *
              ∑ m' ∈ Finset.range N, chi5Pow (M + 1) m' t₁ * starRingEnd ℂ (chi5Pow (M + 1) m' t₂) =
            if t₁ = t₂ then (((25 * affineAutocorr5 M δ t₁) * (25 * affineAutocorr5 M δ t₂) : ℝ) : ℂ) * (N : ℂ) else 0 := fun t₂ ht₂ => by
          have hp := chi5Pow_point_orthog (M + 1) t₁ t₂ (by omega) (mem_subH5Pow_unit ht₁) (mem_subH5Pow_unit ht₂)
          simp only [Nat.add_sub_cancel] at hp; rw [hp]; split_ifs <;> simp [N]
        rw [Finset.sum_comm, Finset.sum_congr rfl fun t₂ ht₂ => by rw [← Finset.mul_sum, hin t₂ ht₂], Finset.sum_ite_eq, ite_eq_left ht₁]; push_cast; ring
      rw [Finset.sum_congr rfl h4, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl hmid, ← Finset.mul_sum]
      push_cast; field_simp [hN_ne]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)

/-! ## Section 5: Fibre-Coset Autocorrelation and Kurtosis Formula -/

private lemma affineAutocorr5_coset_shift (M : ℕ) (hM : 2 ≤ M) (δ : ℕ → ℝ) (j : ℕ) :
    affineAutocorr5 M δ (1 + j * 5 ^ M) =
      ∑ w₀ ∈ unitMod5Pow (M - 1), ∑ i ∈ Finset.range 5, δ (w₀ + i * 5 ^ (M - 1)) * δ (w₀ + ((i + j) % 5) * 5 ^ (M - 1)) := by
  have h5p := pow5_pred_mul M (by omega); unfold affineAutocorr5; rw [sum_unitMod5Pow_fibres M hM]
  refine Finset.sum_congr rfl fun w₀ hw₀ => Finset.sum_congr rfl fun i _ => ?_
  have hw₀' := mem_unitMod5Pow_iff.mp hw₀
  have hdiv : ((1 + j * 5 ^ M) - 1) / 5 = j * 5 ^ (M - 1) := by
    rw [Nat.add_sub_cancel_left, show j * 5 ^ M = 5 * (j * 5 ^ (M - 1)) by rw [← h5p]; ring]; exact Nat.mul_div_cancel_left _ (by norm_num)
  have hlt : w₀ + ((i + j) % 5) * 5 ^ (M - 1) < 5 ^ M := by have := Nat.mod_lt (i + j) (by norm_num : 0 < 5); nlinarith [hw₀'.1]
  have hi_eq : (i + j) * 5 ^ (M - 1) = ((i + j) % 5) * 5 ^ (M - 1) + 5 ^ M * ((i + j) / 5) := by
    calc (i + j) * 5 ^ (M - 1) = (5 * ((i + j) / 5) + (i + j) % 5) * 5 ^ (M - 1) := by rw [Nat.div_add_mod]
      _ = ((i + j) % 5) * 5 ^ (M - 1) + (5 * 5 ^ (M - 1)) * ((i + j) / 5) := by ring
      _ = _ := by rw [h5p]
  have hmod : ((1 + j * 5 ^ M) * (w₀ + i * 5 ^ (M - 1)) + ((1 + j * 5 ^ M) - 1) / 5) % 5 ^ M = w₀ + ((i + j) % 5) * 5 ^ (M - 1) := by
    rw [hdiv, show (1 + j * 5 ^ M) * (w₀ + i * 5 ^ (M - 1)) + j * 5 ^ (M - 1) =
      (w₀ + ((i + j) % 5) * 5 ^ (M - 1)) + 5 ^ M * (j * (w₀ + i * 5 ^ (M - 1)) + (i + j) / 5) by linarith,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hmem : w₀ + ((i + j) % 5) * 5 ^ (M - 1) ∈ unitMod5Pow M := mem_unitMod5Pow_iff.mpr
    ⟨hlt, by have : 5 ∣ ((i + j) % 5) * 5 ^ (M - 1) := dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _; omega⟩
  rw [hmod, ite_eq_left hmem]

/-- Exact 5-adic fibre-coset autocorrelation symmetry, sum identity, and kurtosis formulas. -/
theorem fibre_coset_autocorr_and_kurtosis5 (M : ℕ) (hM : 2 ≤ M) (δ : ℕ → ℝ) (hδ : ZeroFibreSum5 M δ) :
    affineAutocorr5 M δ (1 + 4 * 5 ^ M) = affineAutocorr5 M δ (1 + 5 ^ M) ∧
    affineAutocorr5 M δ (1 + 3 * 5 ^ M) = affineAutocorr5 M δ (1 + 2 * 5 ^ M) ∧
    (affineAutocorr5 M δ (1 + 5 ^ M) + affineAutocorr5 M δ (1 + 2 * 5 ^ M) +
      affineAutocorr5 M δ (1 + 3 * 5 ^ M) + affineAutocorr5 M δ (1 + 4 * 5 ^ M) = -affineAutocorr5 M δ 1) ∧
    (0 < affineAutocorr5 M δ 1 →
      kurtosisPre2_5 M δ = (4 / 5) * ∑ t ∈ subH5Pow M, (affineAutocorr5 M δ t / affineAutocorr5 M δ 1) ^ 2 ∧
      1 + (4 / 5) * ∑ t ∈ (subH5Pow M).filter (fun t => t % 5 ^ M ≠ 1),
        (affineAutocorr5 M δ t / affineAutocorr5 M δ 1) ^ 2 ≤ kurtosisPre2_5 M δ) := by
  have h5p := pow5_pred_mul M (by omega)
  have h1s : affineAutocorr5 M δ (1 + 5 ^ M) = affineAutocorr5 M δ (1 + 1 * 5 ^ M) := by rw [one_mul]
  have hs14 : affineAutocorr5 M δ (1 + 4 * 5 ^ M) = affineAutocorr5 M δ (1 + 5 ^ M) := by
    rw [h1s, affineAutocorr5_coset_shift M hM δ 4, affineAutocorr5_coset_shift M hM δ 1]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
  have hs23 : affineAutocorr5 M δ (1 + 3 * 5 ^ M) = affineAutocorr5 M δ (1 + 2 * 5 ^ M) := by
    rw [affineAutocorr5_coset_shift M hM δ 3, affineAutocorr5_coset_shift M hM δ 2]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
  have hsum_neg : affineAutocorr5 M δ (1 + 5 ^ M) + affineAutocorr5 M δ (1 + 2 * 5 ^ M) +
      affineAutocorr5 M δ (1 + 3 * 5 ^ M) + affineAutocorr5 M δ (1 + 4 * 5 ^ M) = -affineAutocorr5 M δ 1 := by
    rw [h1s, affineAutocorr5_coset_shift M hM δ 1, affineAutocorr5_coset_shift M hM δ 2,
      affineAutocorr5_coset_shift M hM δ 3, affineAutocorr5_coset_shift M hM δ 4,
      affineAutocorr5_one M δ, sum_unitMod5Pow_fibres M hM]
    have hcomb : ∑ w₀ ∈ unitMod5Pow (M - 1),
        (∑ i ∈ Finset.range 5, δ (w₀ + i * 5 ^ (M - 1)) * δ (w₀ + ((i + 1) % 5) * 5 ^ (M - 1)) +
         ∑ i ∈ Finset.range 5, δ (w₀ + i * 5 ^ (M - 1)) * δ (w₀ + ((i + 2) % 5) * 5 ^ (M - 1)) +
         ∑ i ∈ Finset.range 5, δ (w₀ + i * 5 ^ (M - 1)) * δ (w₀ + ((i + 3) % 5) * 5 ^ (M - 1)) +
         ∑ i ∈ Finset.range 5, δ (w₀ + i * 5 ^ (M - 1)) * δ (w₀ + ((i + 4) % 5) * 5 ^ (M - 1)) +
         ∑ i ∈ Finset.range 5, (δ (w₀ + i * 5 ^ (M - 1))) ^ 2) = 0 :=
      Finset.sum_eq_zero fun w₀ hw₀ => by
        have h0 := hδ w₀ hw₀
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h0 ⊢
        norm_num at h0 ⊢
        linear_combination (δ w₀ + δ (w₀ + 5 ^ (M - 1)) + δ (w₀ + 2 * 5 ^ (M - 1)) +
          δ (w₀ + 3 * 5 ^ (M - 1)) + δ (w₀ + 4 * 5 ^ (M - 1))) * h0
    simp only [Finset.sum_add_distrib] at hcomb; linarith
  refine ⟨hs14, hs23, hsum_neg, fun hA1 => ?_⟩
  have ⟨hl2, hl4⟩ := parseval_l2_and_plancherel_l4_5 M hM δ hδ
  have hk : kurtosisPre2_5 M δ = (4 / 5) * ∑ t ∈ subH5Pow M, (affineAutocorr5 M δ t / affineAutocorr5 M δ 1) ^ 2 := by
    unfold kurtosisPre2_5; rw [hl2, hl4]
    have h5pos : (0 : ℝ) < (5 : ℝ) ^ (M - 1) := by positivity
    have h5pow : (5 : ℝ) ^ M = 5 * (5 : ℝ) ^ (M - 1) := by exact_mod_cast h5p.symm
    rw [show ∑ t ∈ subH5Pow M, (affineAutocorr5 M δ t / affineAutocorr5 M δ 1) ^ 2 =
        (∑ t ∈ subH5Pow M, (affineAutocorr5 M δ t) ^ 2) / (affineAutocorr5 M δ 1) ^ 2 by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => div_pow _ _ 2]
    push_cast; rw [h5pow]; field_simp [h5pos.ne', hA1.ne']; ring
  refine ⟨hk, ?_⟩; rw [hk]
  set P := 5 ^ M
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := subH5Pow M)
    (p := fun t => t % P = 1) (f := fun t => (affineAutocorr5 M δ t / affineAutocorr5 M δ 1) ^ 2)
  have hP_gt1 : 1 < P := lt_of_lt_of_le (by norm_num : 1 < 5 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hP5 : 5 ^ (M + 1) = P * 5 := by rw [pow_succ]
  have hcoset : (subH5Pow M).filter (fun t => t % P = 1) = ({1, 1 + P, 1 + 2 * P, 1 + 3 * P, 1 + 4 * P} : Finset ℕ) := by
    ext t; simp only [Finset.mem_filter, mem_subH5Pow_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hlt, _⟩, hmod⟩
      have hd : t = P * (t / P) + 1 := by have := (Nat.div_add_mod t P).symm; rw [hmod] at this; exact this
      have hq : t / P < 5 := by rw [hP5, hd] at hlt; by_contra hge; push Not at hge; nlinarith
      match hqv : t / P with
      | 0 => left; rw [hqv] at hd; simpa using hd
      | 1 => right; left; rw [hqv] at hd; omega
      | 2 => right; right; left; rw [hqv] at hd; omega
      | 3 => right; right; right; left; rw [hqv] at hd; omega
      | 4 => right; right; right; right; rw [hqv] at hd; omega
      | n + 5 => omega
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨⟨by rw [hP5]; omega, rfl⟩, Nat.mod_eq_of_lt hP_gt1⟩
      · exact ⟨⟨by rw [hP5]; omega, by have : 5 ∣ P := dvd_pow_self 5 (by omega); omega⟩, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hP_gt1]⟩
      · exact ⟨⟨by rw [hP5]; omega, by have : 5 ∣ 2 * P := dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _; omega⟩, by rw [mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hP_gt1]⟩
      · exact ⟨⟨by rw [hP5]; omega, by have : 5 ∣ 3 * P := dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _; omega⟩, by rw [mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hP_gt1]⟩
      · exact ⟨⟨by rw [hP5]; omega, by have : 5 ∣ 4 * P := dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _; omega⟩, by rw [mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hP_gt1]⟩
  have hcoset_lb : (5 / 4 : ℝ) ≤ ∑ t ∈ (subH5Pow M).filter (fun t => t % P = 1),
      (affineAutocorr5 M δ t / affineAutocorr5 M δ 1) ^ 2 := by
    rw [hcoset, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton]
    have h1 : affineAutocorr5 M δ 1 / affineAutocorr5 M δ 1 = 1 := div_self hA1.ne'
    set r1 := affineAutocorr5 M δ (1 + P) / affineAutocorr5 M δ 1
    set r2 := affineAutocorr5 M δ (1 + 2 * P) / affineAutocorr5 M δ 1
    set r3 := affineAutocorr5 M δ (1 + 3 * P) / affineAutocorr5 M δ 1
    set r4 := affineAutocorr5 M δ (1 + 4 * P) / affineAutocorr5 M δ 1
    have hrsum : r1 + r2 + r3 + r4 = -1 := by
      dsimp only [r1, r2, r3, r4]; rw [← add_div, ← add_div, ← add_div, hsum_neg, neg_div, div_self hA1.ne']
    have hcs : (r1 + r2 + r3 + r4) ^ 2 ≤ 4 * (r1 ^ 2 + r2 ^ 2 + r3 ^ 2 + r4 ^ 2) := by
      nlinarith [sq_nonneg (r1 - r2), sq_nonneg (r1 - r3), sq_nonneg (r1 - r4), sq_nonneg (r2 - r3), sq_nonneg (r2 - r4), sq_nonneg (r3 - r4)]
    rw [h1, hrsum] at *; linarith
  linarith

/-! ## Section 6: Exact Real-Cone Pullback Kurtosis Blowup -/

private lemma sum_subH5_chi_eval (M : ℕ) (hM : 2 ≤ M) (k : ℤ) :
    ∑ w ∈ unitMod5Pow M, eZ (4 * 5 ^ M) (k * (dlog5Pow (M + 1) (5 * w + 1) : ℤ)) =
      (if ((5 ^ M : ℕ) : ℤ) ∣ k then ((5 ^ M : ℕ) : ℂ) else 0) -
      (if ((5 ^ (M - 1) : ℕ) : ℤ) ∣ k then ((5 ^ (M - 1) : ℕ) : ℂ) else 0) := by
  have hsum_d : ∀ (r : ℕ) (hr : 1 ≤ r) (hrM : r ≤ M),
      ∑ y ∈ (unitMod5Pow (M + 1)).filter (fun y => y % 5 ^ r = 1), eZ (4 * 5 ^ M) (k * (dlog5Pow (M + 1) y : ℤ)) =
      if ((5 ^ (M + 1 - r) : ℕ) : ℤ) ∣ k then ((5 ^ (M + 1 - r) : ℕ) : ℂ) else 0 := by
    intro r hr hrM; set d := 4 * 5 ^ (r - 1); set s := 5 ^ (M + 1 - r)
    have hds : d * s = 4 * 5 ^ M := by dsimp only [d, s]; rw [mul_assoc, ← pow_add]; congr 2; omega
    have hnb : ∑ t ∈ Finset.range s, eZ s (k * (t : ℤ)) =
        ∑ y ∈ (unitMod5Pow (M + 1)).filter (fun y => y % 5 ^ r = 1), eZ (4 * 5 ^ M) (k * (dlog5Pow (M + 1) y : ℤ)) :=
      Finset.sum_nbij (fun t => 2 ^ (d * t) % 5 ^ (M + 1))
        (fun t _ => by
          have hnd : ¬ (5 ∣ 2 ^ (d * t)) := fun h => by have := (by norm_num : Nat.Prime 5).dvd_of_dvd_pow h; omega
          refine Finset.mem_filter.mpr ⟨mem_unitMod5Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), ndvd5_mod (by omega) hnd⟩, ?_⟩
          rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 5 (by omega))]
          have hord := (order_two_mod_five_pow r hr (d * t)).mpr (dvd_mul_right d t); change 2 ^ (d * t) % 5 ^ r = 1 % 5 ^ r at hord
          rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le (by norm_num : 1 < 5 ^ 1) (Nat.pow_le_pow_right (by norm_num) hr))] at hord)
        (fun t₁ ht₁ t₂ ht₂ heq => by
          simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
          have hord := (two_pow_modEq_iff_order5_dvd (M + 1) (by omega) (d * t₁) (d * t₂)).mp heq; rw [Nat.add_sub_cancel, ← hds] at hord
          simpa [Nat.ModEq, Nat.mod_eq_of_lt ht₁, Nat.mod_eq_of_lt ht₂] using modEq_mul_left_cancel (by positivity : 0 < d) hord)
        (fun y hy => by
          simp only [Finset.mem_coe, Finset.mem_filter, mem_unitMod5Pow_iff] at hy
          have hlt := dlog5Pow_lt (by omega : 1 ≤ M + 1) hy.1.2; rw [Nat.add_sub_cancel, ← hds] at hlt
          have h2 : 2 ^ dlog5Pow (M + 1) y ≡ 1 [MOD 5 ^ r] :=
            ((two_pow_dlog5Pow (by omega : 1 ≤ M + 1) hy.1.2).of_dvd (Nat.pow_dvd_pow 5 (by omega))).trans
              (by change y % 5 ^ r = 1 % 5 ^ r; rw [hy.2]; exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (by norm_num : 1 < 5 ^ 1) (Nat.pow_le_pow_right (by norm_num) hr))).symm)
          obtain ⟨t, ht⟩ := (order_two_mod_five_pow r hr _).mp h2; change dlog5Pow (M + 1) y = d * t at ht
          refine ⟨t, Finset.mem_coe.mpr (Finset.mem_range.mpr (lt_of_mul_lt_mul_left (ht ▸ hlt) (Nat.zero_le d))), ?_⟩
          dsimp only; rw [← ht]; simpa [Nat.ModEq, Nat.mod_eq_of_lt hy.1.1] using two_pow_dlog5Pow (by omega : 1 ≤ M + 1) hy.1.2)
        (fun t ht => by
          have ht' := Finset.mem_range.mp ht
          have hnd : ¬ (5 ∣ 2 ^ (d * t) % 5 ^ (M + 1)) := ndvd5_mod (by omega) fun h => by have := (by norm_num : Nat.Prime 5).dvd_of_dvd_pow h; omega
          have hdl : dlog5Pow (M + 1) (2 ^ (d * t) % 5 ^ (M + 1)) = d * t := by
            have hc := dlog5Pow_eq_of_pow_modEq (by omega : 1 ≤ M + 1) hnd (Nat.mod_modEq _ _).symm
            have h1 := dlog5Pow_lt (by omega : 1 ≤ M + 1) hnd; rw [Nat.add_sub_cancel] at hc h1
            have h2 : d * t < 4 * 5 ^ M := by rw [← hds]; nlinarith
            simpa [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using hc
          rw [hdl, ← hds, mul_comm d s, show k * ((d * t : ℕ) : ℤ) = (d : ℤ) * (k * (t : ℤ)) by push_cast; ring, eZ_div_mul s d (by positivity)])
    rw [← hnb, eZ_geom_sum (by positivity)]
  have hs1 : ∑ y ∈ (unitMod5Pow (M + 1)).filter (fun y => y % 5 = 1), eZ (4 * 5 ^ M) (k * (dlog5Pow (M + 1) y : ℤ)) =
      if ((5 ^ M : ℕ) : ℤ) ∣ k then ((5 ^ M : ℕ) : ℂ) else 0 := by simpa [show M + 1 - 1 = M by omega, pow_one] using hsum_d 1 (by decide) (by omega)
  have hs2 : ∑ y ∈ (unitMod5Pow (M + 1)).filter (fun y => y % 25 = 1), eZ (4 * 5 ^ M) (k * (dlog5Pow (M + 1) y : ℤ)) =
      if ((5 ^ (M - 1) : ℕ) : ℤ) ∣ k then ((5 ^ (M - 1) : ℕ) : ℂ) else 0 := by simpa [show M + 1 - 2 = M - 1 by omega] using hsum_d 2 (by decide) hM
  have hsub : (unitMod5Pow (M + 1)).filter (fun y => y % 25 = 1) ⊆ (unitMod5Pow (M + 1)).filter (fun y => y % 5 = 1) :=
    fun y hy => by simp only [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, by omega⟩
  have hdiff : ∑ y ∈ (unitMod5Pow (M + 1)).filter (fun y => y % 5 = 1) \ (unitMod5Pow (M + 1)).filter (fun y => y % 25 = 1),
      eZ (4 * 5 ^ M) (k * (dlog5Pow (M + 1) y : ℤ)) = ∑ w ∈ unitMod5Pow M, eZ (4 * 5 ^ M) (k * (dlog5Pow (M + 1) (5 * w + 1) : ℤ)) :=
    (Finset.sum_nbij (fun w => 5 * w + 1)
      (fun w hw => Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨lift5_mem_unit hw, by omega⟩,
        fun h25 => (mem_unitMod5Pow_iff.mp hw).2 (by have := (Finset.mem_filter.mp h25).2; omega)⟩)
      (fun _ _ _ _ h => by dsimp only at h; omega)
      (fun y hy => by
        simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter, mem_unitMod5Pow_iff] at hy
        have hy_lt := hy.1.1.1; have hy_nd := hy.1.1.2; have hy1 := hy.1.2; have h5p : 5 * 5 ^ M = 5 ^ (M + 1) := by rw [pow_succ]; ring
        exact ⟨(y - 1) / 5, Finset.mem_coe.mpr (mem_unitMod5Pow_iff.mpr ⟨by omega, fun hd => hy.2 ⟨⟨hy_lt, hy_nd⟩, by omega⟩⟩), show 5 * ((y - 1) / 5) + 1 = y by omega⟩)
      (fun _ _ => rfl)).symm
  rw [← hdiff, Finset.sum_sdiff_eq_sub (f := fun y => eZ (4 * 5 ^ M) (k * (dlog5Pow (M + 1) y : ℤ))) hsub, hs1, hs2]

private lemma pullback5_spec_coeff (M : ℕ) (hM : 2 ≤ M) (k : ℤ) :
    (1 / ((4 * 5 ^ (M - 1) : ℕ) : ℂ)) * (1 / 2 : ℂ) *
      ((if ((5 ^ M : ℕ) : ℤ) ∣ k then ((5 ^ M : ℕ) : ℂ) else 0) -
       (if ((5 ^ (M - 1) : ℕ) : ℤ) ∣ k then ((5 ^ (M - 1) : ℕ) : ℂ) else 0)) =
    ((if ((5 ^ M : ℕ) : ℤ) ∣ k then (1 / 2 : ℝ) else if ((5 ^ (M - 1) : ℕ) : ℤ) ∣ k then -(1 / 8 : ℝ) else 0 : ℝ) : ℂ) := by
  have h5ne : ((5 ^ (M - 1) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 5 ^ (M - 1)).ne'
  have h5pow : ((5 ^ M : ℕ) : ℂ) = 5 * ((5 ^ (M - 1) : ℕ) : ℂ) := by exact_mod_cast (pow5_pred_mul M (by omega)).symm
  by_cases hM_d : ((5 ^ M : ℕ) : ℤ) ∣ k
  · have hMm1_d : ((5 ^ (M - 1) : ℕ) : ℤ) ∣ k := dvd_trans (by exact_mod_cast Nat.pow_dvd_pow 5 (by omega : M - 1 ≤ M)) hM_d
    rw [ite_eq_left hM_d, ite_eq_left hMm1_d, ite_eq_left hM_d, h5pow]; push_cast; field_simp [h5ne]; ring
  · rw [ite_eq_right hM_d, ite_eq_right hM_d, zero_sub]
    by_cases hMm1_d : ((5 ^ (M - 1) : ℕ) : ℤ) ∣ k
    · rw [ite_eq_left hMm1_d, ite_eq_left hMm1_d]; push_cast; field_simp [h5ne]; ring
    · rw [ite_eq_right hMm1_d, ite_eq_right hMm1_d]; simp

private lemma pullback5_moment_eval (M : ℕ) (hM : 2 ≤ M) (f : ℕ → ℝ)
    (hspec : ∀ m' ∈ primModes5Pow (M + 1), f m' =
      (if ((5 ^ M : ℕ) : ℤ) ∣ 1 - (m' : ℤ) then (1 / 2 : ℝ) else if ((5 ^ (M - 1) : ℕ) : ℤ) ∣ 1 - (m' : ℤ) then -(1 / 8 : ℝ) else 0) +
      (if ((5 ^ M : ℕ) : ℤ) ∣ -1 - (m' : ℤ) then (1 / 2 : ℝ) else if ((5 ^ (M - 1) : ℕ) : ℤ) ∣ -1 - (m' : ℤ) then -(1 / 8 : ℝ) else 0))
    (p : ℕ) (hp : 0 < p) :
    ∑ m' ∈ primModes5Pow (M + 1), |f m'| ^ p = 8 * (1 / 2 : ℝ) ^ p + 32 * (1 / 8 : ℝ) ^ p := by
  set s := 5 ^ (M - 1); have h5s : 5 * s = 5 ^ M := pow5_pred_mul M (by omega)
  have hs_ge5 : 5 ≤ s := le_trans (by norm_num : 5 ≤ 5 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hs_dvd5 : 5 ∣ s := dvd_pow_self 5 (by omega)
  have hsdvd : (s : ℤ) ∣ ((5 ^ M : ℕ) : ℤ) := ⟨5, by exact_mod_cast h5s.symm.trans (mul_comm 5 s)⟩
  have hs_ne : (s : ℤ) ≠ 0 := by exact_mod_cast (by positivity : 0 < s).ne'
  set A : Finset ℕ := (Finset.range 20).image (fun k => 1 + k * s)
  set B : Finset ℕ := (Finset.range 20).image (fun k => (k + 1) * s - 1)
  have hA_sub : A ⊆ primModes5Pow (M + 1) := fun m hm => by
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩; have := Finset.mem_range.mp hk
    exact mem_primModes5Pow_iff.mpr ⟨by rw [Nat.add_sub_cancel]; nlinarith, by have : 5 ∣ k * s := dvd_mul_of_dvd_right hs_dvd5 k; omega⟩
  have hB_sub : B ⊆ primModes5Pow (M + 1) := fun m hm => by
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩; have hk' := Finset.mem_range.mp hk
    have hpos : 1 ≤ (k + 1) * s := by nlinarith
    have hle20 : (k + 1) * s ≤ 20 * s := Nat.mul_le_mul_right s (by omega)
    exact mem_primModes5Pow_iff.mpr ⟨by rw [Nat.add_sub_cancel]; omega, by have : 5 ∣ (k + 1) * s := dvd_mul_of_dvd_right hs_dvd5 (k + 1); omega⟩
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun m hmA hmB => by
    rcases Finset.mem_image.mp hmA with ⟨k₁, _, rfl⟩; rcases Finset.mem_image.mp hmB with ⟨k₂, _, heq⟩
    have : 5 ∣ k₁ * s := dvd_mul_of_dvd_right hs_dvd5 k₁; have : 5 ∣ (k₂ + 1) * s := dvd_mul_of_dvd_right hs_dvd5 (k₂ + 1)
    have : 1 ≤ (k₂ + 1) * s := by nlinarith
    omega
  rw [(Finset.sum_subset (Finset.union_subset hA_sub hB_sub) fun m' hm' hnot => by
      have hm_lt := (mem_primModes5Pow_iff.mp hm').1; rw [Nat.add_sub_cancel] at hm_lt
      have hnd1 : ¬ ((s : ℤ) ∣ 1 - (m' : ℤ)) := fun ⟨q, hq⟩ => hnot <| Finset.mem_union_left B <| by
        have : 1 ≤ m' := by have := (mem_primModes5Pow_iff.mp hm').2; omega
        have hq_le : 0 ≤ -q := by nlinarith
        refine Finset.mem_image.mpr ⟨(-q).toNat, Finset.mem_range.mpr ?_, ?_⟩
        · exact_mod_cast lt_of_mul_lt_mul_right (show ((-q).toNat : ℤ) * s < 20 * s by rw [Int.toNat_of_nonneg hq_le]; linarith) (by positivity : (0 : ℤ) ≤ s)
        · exact_mod_cast (show (1 : ℤ) + ((-q).toNat : ℤ) * s = m' by rw [Int.toNat_of_nonneg hq_le]; linarith)
      have hnd2 : ¬ ((s : ℤ) ∣ -1 - (m' : ℤ)) := fun ⟨q, hq⟩ => hnot <| Finset.mem_union_right A <| by
        have hq_pos : 1 ≤ -q := by nlinarith
        refine Finset.mem_image.mpr ⟨(-q - 1).toNat, Finset.mem_range.mpr ?_, ?_⟩
        · have : (-q - 1).toNat + 1 ≤ 20 := by
            exact_mod_cast le_of_mul_le_mul_right (show (((-q - 1).toNat : ℤ) + 1) * s ≤ 20 * s by rw [Int.toNat_of_nonneg (by omega)]; linarith) (by positivity : (0 : ℤ) < s)
          omega
        · have : 1 ≤ ((-q - 1).toNat + 1) * s := by nlinarith
          have : ((((-q - 1).toNat + 1) * s : ℕ) : ℤ) - 1 = (m' : ℤ) := by push_cast; rw [Int.toNat_of_nonneg (by omega)]; linarith
          omega
      rw [hspec m' hm', ite_eq_right (fun hd => hnd1 (dvd_trans hsdvd hd)), ite_eq_right hnd1,
        ite_eq_right (fun hd => hnd2 (dvd_trans hsdvd hd)), ite_eq_right hnd2, add_zero, abs_zero, zero_pow hp.ne']).symm,
    Finset.sum_union hAB_disj,
    Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right (by positivity) (Nat.add_left_cancel h)),
    Finset.sum_image (fun a _ b _ h => by
      have : 1 ≤ (a + 1) * s := by nlinarith
      have : 1 ≤ (b + 1) * s := by nlinarith
      have := Nat.eq_of_mul_eq_mul_right (by positivity) (by omega : (a + 1) * s = (b + 1) * s); omega)]
  have hA : ∀ k ∈ Finset.range 20, |f (1 + k * s)| = if k % 5 = 0 then (1 / 2 : ℝ) else 1 / 8 := fun k hk => by
    have hd1 : (s : ℤ) ∣ 1 - ((1 + k * s : ℕ) : ℤ) := ⟨-(k : ℤ), by push_cast; ring⟩
    have hd1M : ((5 ^ M : ℕ) : ℤ) ∣ 1 - ((1 + k * s : ℕ) : ℤ) ↔ k % 5 = 0 := by
      rw [show ((5 ^ M : ℕ) : ℤ) = (s : ℤ) * 5 by exact_mod_cast h5s.symm.trans (mul_comm 5 s),
        show (1 : ℤ) - ((1 + k * s : ℕ) : ℤ) = (s : ℤ) * (-(k : ℤ)) by push_cast; ring, mul_dvd_mul_iff_left hs_ne]; omega
    have hnd2 : ¬ ((s : ℤ) ∣ -1 - ((1 + k * s : ℕ) : ℤ)) := fun ⟨q, hq⟩ => by
      have := Int.le_of_dvd (by norm_num : (0 : ℤ) < 2) (show (s : ℤ) ∣ 2 from ⟨-(k : ℤ) - q, by push_cast at hq; linarith⟩); omega
    rw [hspec _ (hA_sub (Finset.mem_image.mpr ⟨k, hk, rfl⟩)), ite_eq_right (fun hd => hnd2 (dvd_trans hsdvd hd)), ite_eq_right hnd2, add_zero]
    by_cases hk5 : k % 5 = 0
    · rw [ite_eq_left (hd1M.mpr hk5), ite_eq_left hk5]; norm_num
    · rw [ite_eq_right (mt hd1M.mp hk5), ite_eq_left hd1, ite_eq_right hk5]; norm_num
  have hB : ∀ k ∈ Finset.range 20, |f ((k + 1) * s - 1)| = if (k + 1) % 5 = 0 then (1 / 2 : ℝ) else 1 / 8 := fun k hk => by
    have hcast : (((k + 1) * s - 1 : ℕ) : ℤ) = ((k : ℤ) + 1) * (s : ℤ) - 1 := by rw [Nat.cast_sub (by nlinarith)]; push_cast; rfl
    have hd2 : (s : ℤ) ∣ -1 - (((k + 1) * s - 1 : ℕ) : ℤ) := ⟨-((k : ℤ) + 1), by rw [hcast]; ring⟩
    have hd2M : ((5 ^ M : ℕ) : ℤ) ∣ -1 - (((k + 1) * s - 1 : ℕ) : ℤ) ↔ (k + 1) % 5 = 0 := by
      rw [show ((5 ^ M : ℕ) : ℤ) = (s : ℤ) * 5 by exact_mod_cast h5s.symm.trans (mul_comm 5 s), hcast,
        show (-1 : ℤ) - (((k : ℤ) + 1) * (s : ℤ) - 1) = (s : ℤ) * (-((k : ℤ) + 1)) by ring, mul_dvd_mul_iff_left hs_ne]; omega
    have hnd1 : ¬ ((s : ℤ) ∣ 1 - (((k + 1) * s - 1 : ℕ) : ℤ)) := fun ⟨q, hq⟩ => by
      have := Int.le_of_dvd (by norm_num : (0 : ℤ) < 2) (show (s : ℤ) ∣ 2 from ⟨((k : ℤ) + 1) + q, by rw [hcast] at hq; linarith⟩); omega
    rw [hspec _ (hB_sub (Finset.mem_image.mpr ⟨k, hk, rfl⟩)), ite_eq_right (fun hd => hnd1 (dvd_trans hsdvd hd)), ite_eq_right hnd1, zero_add]
    by_cases hk5 : (k + 1) % 5 = 0
    · rw [ite_eq_left (hd2M.mpr hk5), ite_eq_left hk5]; norm_num
    · rw [ite_eq_right (mt hd2M.mp hk5), ite_eq_left hd2, ite_eq_right hk5]; norm_num
  have hsumA : ∑ k ∈ Finset.range 20, |f (1 + k * s)| ^ p = ∑ k ∈ Finset.range 20, (if k % 5 = 0 then (1 / 2 : ℝ) else 1 / 8) ^ p := Finset.sum_congr rfl fun k hk => by rw [hA k hk]
  have hsumB : ∑ k ∈ Finset.range 20, |f ((k + 1) * s - 1)| ^ p = ∑ k ∈ Finset.range 20, (if (k + 1) % 5 = 0 then (1 / 2 : ℝ) else 1 / 8) ^ p := Finset.sum_congr rfl fun k hk => by rw [hB k hk]
  rw [hsumA, hsumB]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring

private lemma eZ_re_mul_conj5 (q : ℕ) (a b : ℤ) :
    ((eZ q a).re : ℂ) * starRingEnd ℂ (eZ q b) = (1 / 2 : ℂ) * (eZ q (a - b) + eZ q (-a - b)) := by
  have hre : ((eZ q a).re : ℂ) = (1 / 2 : ℂ) * (eZ q a + starRingEnd ℂ (eZ q a)) := by rw [Complex.add_conj]; push_cast; ring
  rw [hre, eZ_conj, eZ_conj, mul_assoc, add_mul, ← eZ_add, ← eZ_add]; simp only [sub_eq_add_neg]

/-- Exact 5-adic real-cone pullback witness achieving `L^2 = 5/2`, `L^4 = 65/128`,
and kurtosis `(13 / 10) * 5^(M - 1)` for all `M ≥ 2`. -/
theorem real_cone_pullback_blowup5 (M : ℕ) (hM : 2 ≤ M) :
    let δ_pull5 : ℕ → ℝ := fun w => (chi5Pow (M + 1) 1 ((5 * w + 1) % 5 ^ (M + 1))).re
    (∀ w, -1 ≤ δ_pull5 w ∧ δ_pull5 w ≤ 1) ∧ ZeroFibreSum5 M δ_pull5 ∧
    0 < affineAutocorr5 M δ_pull5 1 ∧
    (∑ m' ∈ primModes5Pow (M + 1), ‖syracusePreSpectrum5 M δ_pull5 m'‖ ^ 2 = 5 / 2) ∧
    (∑ m' ∈ primModes5Pow (M + 1), ‖syracusePreSpectrum5 M δ_pull5 m'‖ ^ 4 = 65 / 128) ∧
    kurtosisPre2_5 M δ_pull5 = (13 / 10 : ℝ) * (5 : ℝ) ^ (M - 1) := by
  dsimp only; set δ_pull5 : ℕ → ℝ := fun w => (chi5Pow (M + 1) 1 ((5 * w + 1) % 5 ^ (M + 1))).re
  have h5p := pow5_pred_mul M (by omega)
  have hbd : ∀ w, -1 ≤ δ_pull5 w ∧ δ_pull5 w ≤ 1 := fun w => abs_le.mp ((Complex.abs_re_le_norm _).trans (norm_chi5Pow _ _ _).le)
  have hzfs : ZeroFibreSum5 M δ_pull5 := fun w₀ hw₀ => by
    set y₀ := 5 * w₀ + 1; have hy₀_nd : ¬ (5 ∣ y₀) := by omega
    obtain ⟨d, hd⟩ := exists_inv5 (a := y₀) (n := M + 1) hy₀_nd
    obtain ⟨v, hv⟩ := exists_inv5 (a := uCoeff5 (M - 1)) (n := 1) (by have := (sixteen_pow_five_pow_eq (M - 1)).2; omega)
    have hcsum : ∑ j ∈ Finset.range 5, chi5Pow (M + 1) 1 ((5 * (w₀ + j * 5 ^ (M - 1)) + 1) % 5 ^ (M + 1)) = 0 := by
      have hterm : ∀ j ∈ Finset.range 5, chi5Pow (M + 1) 1 ((5 * (w₀ + j * 5 ^ (M - 1)) + 1) % 5 ^ (M + 1)) =
            chi5Pow (M + 1) 1 y₀ * eZ 5 (((v * d : ℕ) : ℤ) * (j : ℤ)) := fun j hj => by
        have hlt_y : 5 * (w₀ + j * 5 ^ (M - 1)) + 1 < 5 ^ (M + 1) := by
          have := Finset.mem_range.mp hj; have := (mem_unitMod5Pow_iff.mp hw₀).1; rw [pow_succ]; nlinarith
        rw [Nat.mod_eq_of_lt hlt_y]
        have hcong : 5 * (w₀ + j * 5 ^ (M - 1)) + 1 ≡ y₀ * (1 + 5 ^ M * (d * j)) [MOD 5 ^ (M + 1)] := by
          rw [show 5 * (w₀ + j * 5 ^ (M - 1)) + 1 = y₀ + 5 ^ M * j by
                dsimp only [y₀]; calc 5 * (w₀ + j * 5 ^ (M - 1)) + 1 = 5 * w₀ + 1 + (5 * 5 ^ (M - 1)) * j := by ring
                  _ = 5 * w₀ + 1 + 5 ^ M * j := by rw [h5p],
            show y₀ * (1 + 5 ^ M * (d * j)) = y₀ + 5 ^ M * ((y₀ * d) * j) by ring]
          have hm' := ((hd.mul_right j).symm.mul_left' (5 ^ M)).of_dvd (dvd_mul_left (5 ^ (M + 1)) (5 ^ M))
          simpa [one_mul] using hm'.add_left y₀
        rw [chi5Pow_mod_eq (by omega) (by omega) hcong, chi5Pow_mul (by omega) hy₀_nd (ndvd5_one_add (by omega))]
        congr 1; refine (chi5Pow_one_add_lin M (M + 1) 1 v (d * j) (by omega) (by omega) (by omega) (by simpa [Nat.add_sub_cancel] using hv)).trans ?_
        rw [show M + 1 - M = 1 by omega, pow_one]; congr 1; push_cast; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, eZ_geom_sum (by norm_num : 0 < 5),
        ite_eq_right fun hd5 => ndvd5_mul (inv_ndvd5 (by decide) hv) (inv_ndvd5 (by omega) hd) (Int.natCast_dvd_natCast.mp hd5), mul_zero]
    simpa [δ_pull5, Complex.re_sum] using congrArg Complex.re hcsum
  let f : ℕ → ℝ := fun m' =>
    (if ((5 ^ M : ℕ) : ℤ) ∣ 1 - (m' : ℤ) then (1 / 2 : ℝ) else if ((5 ^ (M - 1) : ℕ) : ℤ) ∣ 1 - (m' : ℤ) then -(1 / 8 : ℝ) else 0) +
    (if ((5 ^ M : ℕ) : ℤ) ∣ -1 - (m' : ℤ) then (1 / 2 : ℝ) else if ((5 ^ (M - 1) : ℕ) : ℤ) ∣ -1 - (m' : ℤ) then -(1 / 8 : ℝ) else 0)
  have hspec : ∀ m' ∈ primModes5Pow (M + 1), syracusePreSpectrum5 M δ_pull5 m' = (f m' : ℂ) := by
    intro m' _; rw [syracusePreSpectrum5_eq_unit_sum M (by omega) δ_pull5 m']
    have hrew : ∑ w ∈ unitMod5Pow M, (δ_pull5 w : ℂ) * starRingEnd ℂ (chi5Pow (M + 1) m' (5 * w + 1)) = (1 / 2 : ℂ) *
        ((∑ w ∈ unitMod5Pow M, eZ (4 * 5 ^ M) ((1 - (m' : ℤ)) * (dlog5Pow (M + 1) (5 * w + 1) : ℤ))) +
         (∑ w ∈ unitMod5Pow M, eZ (4 * 5 ^ M) ((-1 - (m' : ℤ)) * (dlog5Pow (M + 1) (5 * w + 1) : ℤ)))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun w hw => ?_
      have hlt : 5 * w + 1 < 5 ^ (M + 1) := by have := (mem_unitMod5Pow_iff.mp hw).1; rw [pow_succ]; omega
      dsimp only [δ_pull5]; rw [Nat.mod_eq_of_lt hlt, chi5Pow, chi5Pow, Nat.add_sub_cancel]
      exact (eZ_re_mul_conj5 (4 * 5 ^ M) ((1 : ℕ) * (dlog5Pow (M + 1) (5 * w + 1) : ℤ)) ((m' : ℤ) * (dlog5Pow (M + 1) (5 * w + 1) : ℤ))).trans
        (congrArg ((1 / 2 : ℂ) * ·) (by
          rw [show ((1 : ℕ) : ℤ) * (dlog5Pow (M + 1) (5 * w + 1) : ℤ) - (m' : ℤ) * (dlog5Pow (M + 1) (5 * w + 1) : ℤ) = (1 - (m' : ℤ)) * (dlog5Pow (M + 1) (5 * w + 1) : ℤ) by push_cast; ring,
              show -(((1 : ℕ) : ℤ) * (dlog5Pow (M + 1) (5 * w + 1) : ℤ)) - (m' : ℤ) * (dlog5Pow (M + 1) (5 * w + 1) : ℤ) = (-1 - (m' : ℤ)) * (dlog5Pow (M + 1) (5 * w + 1) : ℤ) by push_cast; ring]))
    rw [hrew, sum_subH5_chi_eval M hM (1 - (m' : ℤ)), sum_subH5_chi_eval M hM (-1 - (m' : ℤ)),
      ← mul_assoc, mul_add, pullback5_spec_coeff M hM (1 - (m' : ℤ)), pullback5_spec_coeff M hM (-1 - (m' : ℤ))]
    dsimp only [f]; push_cast; rfl
  have hnorm : ∀ p : ℕ, 0 < p → ∑ m' ∈ primModes5Pow (M + 1), ‖syracusePreSpectrum5 M δ_pull5 m'‖ ^ p =
      8 * (1 / 2 : ℝ) ^ p + 32 * (1 / 8 : ℝ) ^ p := fun p hp => by
    rw [Finset.sum_congr rfl fun m' hm' => by rw [hspec m' hm', Complex.norm_real, Real.norm_eq_abs]]
    exact pullback5_moment_eval M hM f (fun _ _ => rfl) p hp
  have hL2 : ∑ m' ∈ primModes5Pow (M + 1), ‖syracusePreSpectrum5 M δ_pull5 m'‖ ^ 2 = 5 / 2 := by rw [hnorm 2 (by decide)]; norm_num
  have hL4 : ∑ m' ∈ primModes5Pow (M + 1), ‖syracusePreSpectrum5 M δ_pull5 m'‖ ^ 4 = 65 / 128 := by rw [hnorm 4 (by decide)]; norm_num
  have hA1_pos : 0 < affineAutocorr5 M δ_pull5 1 := by
    have hp := (parseval_l2_and_plancherel_l4_5 M hM δ_pull5 hzfs).1; rw [hL2] at hp
    have hc : 0 < 25 / ((4 * 5 ^ M : ℕ) : ℝ) := by positivity
    nlinarith
  exact ⟨hbd, hzfs, hA1_pos, hL2, hL4, by unfold kurtosisPre2_5; rw [hL2, hL4]; push_cast; ring⟩

end CollatzAnalytic

/- APAF Bioinformatics | SyracusePrimitive5PlancherelBase.lean | Approved | 2026-12-31 -/
