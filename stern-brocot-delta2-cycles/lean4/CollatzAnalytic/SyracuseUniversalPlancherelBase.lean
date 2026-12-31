/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseUniversalCharactersBase
import CollatzAnalytic.SyracuseUniversalHadamardPostnikovBase
import Mathlib.Tactic
/-!
# Syracuse Universal Odd-Prime Plancherel Affine-Autocorrelation Base (`SB #759`)
Lifts the `p = 3` and `p = 5` Plancherel, affine-autocorrelation, and real-cone pullback
theory to every odd prime `p` with `orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)` and `M ≥ 2`.
Exports all 13 declarations in namespace `CollatzAnalytic`:
`subHPPow`, `ZeroFibreSumP`, `syracusePhysicalLiftP`, `syracusePreSpectrumP`, `affineAutocorrP`,
`kurtosisPre2P`, `card_subHPPow`, `zero_non_primitive_leakageP`, `p_sub_one_fold_symmetryP`,
`pre_spectrum_eq_coupling_applyP`, `parseval_l2_and_plancherel_l4P`,
`fibre_coset_autocorr_and_kurtosisP`, and `real_cone_pullback_blowupP`.
Pure finite-sum formalisation in Lean v4.36.0 for Wave 137 (`SB #759`). Makes no claim
that the Collatz conjecture or Wall 3 (`Q1`) is closed.
-/
namespace CollatzAnalytic
open Finset Complex
open scoped BigOperators
/-! ## Section 1: Pillar Definitions -/
/-- The subgroup `H_{M+1}^{(p)} = {t < p^(M+1) : t % p = 1}` of cardinality `p^M`. -/
def subHPPow (p M : ℕ) : Finset ℕ := (Finset.range (p ^ (M + 1))).filter (fun t => t % p = 1)
/-- Zero-fibre-sum condition on `δ` across every mod-`p^(M-1)` unit fibre. -/
def ZeroFibreSumP (p M : ℕ) (δ : ℕ → ℝ) : Prop := ∀ w₀ ∈ unitModPPow p (M - 1), ∑ j ∈ Finset.range p, δ (w₀ + j * p ^ (M - 1)) = 0
/-- Physical lift of `δ` from `U_M^{(p)}` into `U_{M+1}^{(p)}` supported on `{y ≡ 1 (mod p), p ∤ (y - 1) / p}`. -/
noncomputable def syracusePhysicalLiftP (p M : ℕ) (δ : ℕ → ℝ) (y : ℕ) : ℝ :=
  if y ∈ unitModPPow p (M + 1) ∧ y % p = 1 ∧ ¬ (p ∣ (y - 1) / p) then (p : ℝ) * δ ((y - 1) / p) else 0
/-- Pre-multiplier multiplicative Fourier spectrum on `U_{M+1}^{(p)}`. -/
noncomputable def syracusePreSpectrumP (p M : ℕ) (δ : ℕ → ℝ) (m' : ℕ) : ℂ :=
  (1 / (((p - 1) * p ^ M : ℕ) : ℂ)) * ∑ y ∈ unitModPPow p (M + 1), (syracusePhysicalLiftP p M δ y : ℂ) * starRingEnd ℂ (chiPPow p (M + 1) m' y)
/-- Affine (`+1`-shifted) multiplicative autocorrelation on `H_{M+1}^{(p)}`. -/
noncomputable def affineAutocorrP (p M : ℕ) (δ : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ w ∈ unitModPPow p M, if ((t * w + (t - 1) / p) % p ^ M) ∈ unitModPPow p M then δ w * δ ((t * w + (t - 1) / p) % p ^ M) else 0
/-- Primitive pre-multiplier spectral kurtosis `κ_{2,pre}^{(p)}(M+1)`. -/
noncomputable def kurtosisPre2P (p M : ℕ) (δ : ℕ → ℝ) : ℝ :=
  (((p - 1) ^ 2 * p ^ (M - 1) : ℕ) : ℝ) * (∑ m' ∈ primModesPPow p (M + 1), ‖syracusePreSpectrumP p M δ m'‖ ^ 4) / (∑ m' ∈ primModesPPow p (M + 1), ‖syracusePreSpectrumP p M δ m'‖ ^ 2) ^ 2
/-! ## Section 2: Structural Helpers -/
private lemma univPL_pow_pred_mul {p M : ℕ} (hM : 1 ≤ M) : p * p ^ (M - 1) = p ^ M := by
  cases M with | zero => omega | succ k => simp [pow_succ, mul_comm]
private lemma univPL_mem_subHPPow_iff {p M t : ℕ} : t ∈ subHPPow p M ↔ t < p ^ (M + 1) ∧ t % p = 1 := by simp [subHPPow]
private lemma univPL_ndvd_of_mod_one {p t : ℕ} (hp : p.Prime) (ht : t % p = 1) : ¬ (p ∣ t) :=
  fun hd => by have := Nat.dvd_iff_mod_eq_zero.mp hd; have := hp.one_lt; omega
private lemma univPL_ndvd_mul_add_one {p w : ℕ} (hp : p.Prime) : ¬ (p ∣ p * w + 1) :=
  univPL_ndvd_of_mod_one hp (by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp.one_lt])
private lemma univPL_ndvd_add_mul_pow {p w₀ j k : ℕ} (hw₀ : ¬ (p ∣ w₀)) (hk : 1 ≤ k) : ¬ (p ∣ w₀ + j * p ^ k) :=
  fun hd => hw₀ ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) j)).mp hd)
private lemma univPL_mem_subHPPow_unit {p M t : ℕ} (hp : p.Prime) (ht : t ∈ subHPPow p M) : t ∈ unitModPPow p (M + 1) := by
  rw [univPL_mem_subHPPow_iff] at ht; exact (univP_mem_unitModPPow_iff hp).mpr ⟨ht.1, univPL_ndvd_of_mod_one hp ht.2⟩
private lemma univPL_mul_mod_mem_unit {p M t y : ℕ} (hp : p.Prime) (hM : 1 ≤ M)
    (ht : t ∈ unitModPPow p M) (hy : y ∈ unitModPPow p M) : (t * y) % p ^ M ∈ unitModPPow p M :=
  (univP_mem_unitModPPow_iff hp).mpr ⟨Nat.mod_lt _ (pow_pos hp.pos M),
    univP_ndvd_mod hM (univP_ndvd_mul hp ((univP_mem_unitModPPow_iff hp).mp ht).2 ((univP_mem_unitModPPow_iff hp).mp hy).2)⟩
private lemma univPL_lift_mem_unit {p M w : ℕ} (hp : p.Prime) (hw : w ∈ unitModPPow p M) : p * w + 1 ∈ unitModPPow p (M + 1) := by
  have hw_lt := ((univP_mem_unitModPPow_iff hp).mp hw).1
  refine (univP_mem_unitModPPow_iff hp).mpr ⟨?_, univPL_ndvd_mul_add_one hp⟩
  have h1 : p * (w + 1) ≤ p * p ^ M := Nat.mul_le_mul_left p hw_lt
  rw [pow_succ, mul_comm (p ^ M) p]; have := hp.two_le; nlinarith
private lemma univPL_div_mul_add_one {p w : ℕ} (hp : p.Prime) : (p * w + 1 - 1) / p = w := by rw [Nat.add_sub_cancel]; exact Nat.mul_div_right w hp.pos
private lemma univPL_eq_mul_div_sub_one_add_one {p y : ℕ} (hp : p.Prime) (hy : y % p = 1) : p * ((y - 1) / p) + 1 = y := by
  have hdm := Nat.div_add_mod y p
  have hq : p * (y / p) = y - 1 := by omega
  rw [← hq, Nat.mul_div_right _ hp.pos]; omega
private lemma univPL_lift_of {p M : ℕ} (hp : p.Prime) (δ : ℕ → ℝ) {w : ℕ} (hw : w ∈ unitModPPow p M) : syracusePhysicalLiftP p M δ (p * w + 1) = (p : ℝ) * δ w := by
  have hw' := (univP_mem_unitModPPow_iff hp).mp hw; unfold syracusePhysicalLiftP
  rw [ite_eq_left ⟨univPL_lift_mem_unit hp hw, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp.one_lt], by rw [univPL_div_mul_add_one hp]; exact hw'.2⟩, univPL_div_mul_add_one hp]
private lemma univPL_lift_zero {p M : ℕ} (δ : ℕ → ℝ) {y : ℕ} (hy : y % p ≠ 1) : syracusePhysicalLiftP p M δ y = 0 := by unfold syracusePhysicalLiftP; exact ite_eq_right (fun h => hy h.2.1)
private lemma univPL_c_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ z * z := by simpa [Complex.mul_conj, Complex.normSq_eq_norm_sq] using (Complex.conj_mul' z).symm
private lemma univPL_one_lt_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : 1 < p ^ k := lt_of_lt_of_le (by simpa [pow_one] using hp.one_lt) (Nat.pow_le_pow_right hp.pos hk)
private lemma univPL_chiPPow_one {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (M m : ℕ) (hM : 1 ≤ M) : chiPPow p M m 1 = 1 := by
  have hpos : 0 < (p - 1) * p ^ (M - 1) := Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
  have hd : dlogPPow p M 1 ≡ 0 [MOD (p - 1) * p ^ (M - 1)] :=
    univP_dlogPPow_eq_of_pow_modEq hp hp_odd hord hM hp.not_dvd_one (by simp [Nat.ModEq])
  unfold chiPPow; exact (eZ_modEq hpos (by simpa using (Int.natCast_modEq_iff.mpr hd).mul_left (m : ℤ))).trans (by simp [eZ_zero])
private lemma univPL_eZ_re_mul_conj (q : ℕ) (a b : ℤ) :
    ((eZ q a).re : ℂ) * starRingEnd ℂ (eZ q b) = (1 / 2 : ℂ) * (eZ q (a - b) + eZ q (-a - b)) := by
  have hre : ((eZ q a).re : ℂ) = (1 / 2 : ℂ) * (eZ q a + starRingEnd ℂ (eZ q a)) := by rw [Complex.add_conj]; push_cast; ring
  rw [hre, eZ_conj, eZ_conj, mul_assoc, add_mul, ← eZ_add, ← eZ_add]; simp only [sub_eq_add_neg]
/-- Cardinality of `subHPPow p M` is `p^M` for every prime `p`. -/
theorem card_subHPPow (p M : ℕ) (hp : p.Prime) : (subHPPow p M).card = p ^ M := by
  have heq : subHPPow p M = (Finset.range (p ^ M)).image (fun w => p * w + 1) := by
    ext t; simp only [univPL_mem_subHPPow_iff, Finset.mem_range, Finset.mem_image]
    exact ⟨fun ⟨ht, hm⟩ => ⟨t / p, Nat.div_lt_of_lt_mul (by rwa [show p * p ^ M = p ^ (M + 1) by rw [pow_succ]; ring]),
        by have := Nat.div_add_mod t p; omega⟩,
      fun ⟨w, hw, h⟩ => by
        subst h; refine ⟨?_, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp.one_lt]⟩
        have := Nat.mul_le_mul_left p hw; rw [pow_succ, mul_comm (p ^ M) p]; have := hp.two_le; nlinarith⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos (by omega)), Finset.card_range]
private lemma univPL_sum_fibres {α : Type*} [AddCommMonoid α] {p M : ℕ} (hp : p.Prime) (hM : 2 ≤ M) (f : ℕ → α) :
    ∑ w ∈ unitModPPow p M, f w = ∑ w₀ ∈ unitModPPow p (M - 1), ∑ j ∈ Finset.range p, f (w₀ + j * p ^ (M - 1)) := by
  rw [← Finset.sum_product']; refine (Finset.sum_nbij (fun q : ℕ × ℕ => q.1 + q.2 * p ^ (M - 1))
    (fun ⟨w₀, j⟩ hq => by
      simp only [Finset.mem_product, univP_mem_unitModPPow_iff hp, Finset.mem_range] at hq ⊢
      have hpp := univPL_pow_pred_mul (p := p) (by omega : 1 ≤ M)
      exact ⟨calc w₀ + j * p ^ (M - 1) < p ^ (M - 1) + j * p ^ (M - 1) := Nat.add_lt_add_right hq.1.1 _
          _ = (j + 1) * p ^ (M - 1) := by ring
          _ ≤ p * p ^ (M - 1) := Nat.mul_le_mul_right _ hq.2
          _ = p ^ M := hpp, univPL_ndvd_add_mul_pow hq.1.2 (by omega)⟩)
    (fun ⟨w₁, j₁⟩ hq₁ ⟨w₂, j₂⟩ hq₂ heq => by
      simp only [Finset.mem_coe, Finset.mem_product, univP_mem_unitModPPow_iff hp, Finset.mem_range] at hq₁ hq₂
      have hw_eq : w₁ = w₂ := by simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq₁.1.1, Nat.mod_eq_of_lt hq₂.1.1] using congrArg (· % p ^ (M - 1)) heq
      subst hw_eq; exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) (Nat.add_left_cancel heq)))
    (fun w hw => by
      rw [Finset.mem_coe, univP_mem_unitModPPow_iff hp] at hw; have hpp := univPL_pow_pred_mul (p := p) (by omega : 1 ≤ M)
      exact ⟨(w % p ^ (M - 1), w / p ^ (M - 1)), Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨(univP_mem_unitModPPow_iff hp).mpr ⟨Nat.mod_lt _ (pow_pos hp.pos _), univP_ndvd_mod (by omega) hw.2⟩,
         Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [mul_comm, hpp]; exact hw.1))⟩), by dsimp only; rw [mul_comm]; exact Nat.mod_add_div w _⟩)
    (fun _ _ => rfl)).symm
private lemma univPL_sum_lift {α : Type*} [AddCommMonoid α] {p M : ℕ} (hp : p.Prime)
    (δ : ℕ → ℝ) (g : ℕ → ℝ → α) (hg0 : ∀ y, g y 0 = 0) :
    ∑ y ∈ unitModPPow p (M + 1), g y (syracusePhysicalLiftP p M δ y) = ∑ w ∈ unitModPPow p M, g (p * w + 1) ((p : ℝ) * δ w) := by
  have hfilt : ∑ y ∈ unitModPPow p (M + 1), g y (syracusePhysicalLiftP p M δ y) =
      ∑ y ∈ (unitModPPow p (M + 1)).filter (fun y => y % p = 1 ∧ ¬ (p ∣ (y - 1) / p)), g y (syracusePhysicalLiftP p M δ y) :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => by
      have hn : ¬ (y ∈ unitModPPow p (M + 1) ∧ y % p = 1 ∧ ¬ (p ∣ (y - 1) / p)) := fun h => hnot (Finset.mem_filter.mpr ⟨hy, h.2⟩)
      unfold syracusePhysicalLiftP; rw [ite_eq_right hn, hg0]).symm
  rw [hfilt]; exact (Finset.sum_nbij (fun w => p * w + 1)
    (fun w hw => Finset.mem_filter.mpr ⟨univPL_lift_mem_unit hp hw, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp.one_lt],
      by rw [univPL_div_mul_add_one hp]; exact ((univP_mem_unitModPPow_iff hp).mp hw).2⟩)
    (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_right_cancel h))
    (fun y hy => by
      simp only [Finset.mem_coe, Finset.mem_filter, univP_mem_unitModPPow_iff hp] at hy
      have hdiv := univPL_eq_mul_div_sub_one_add_one hp hy.2.1
      have hpp : p * p ^ M = p ^ (M + 1) := by rw [pow_succ]; ring
      exact ⟨(y - 1) / p, Finset.mem_coe.mpr ((univP_mem_unitModPPow_iff hp).mpr
        ⟨lt_of_mul_lt_mul_left (by omega : p * ((y - 1) / p) < p * p ^ M) (Nat.zero_le p), hy.2.2⟩), hdiv⟩)
    (fun w hw => congrArg (g (p * w + 1)) (univPL_lift_of hp δ hw).symm)).symm
private lemma univPL_spec_unit {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M) (δ : ℕ → ℝ) (m' : ℕ) :
    syracusePreSpectrumP p M δ m' = (1 / (((p - 1) * p ^ (M - 1) : ℕ) : ℂ)) *
      ∑ w ∈ unitModPPow p M, (δ w : ℂ) * starRingEnd ℂ (chiPPow p (M + 1) m' (p * w + 1)) := by
  unfold syracusePreSpectrumP
  rw [univPL_sum_lift hp δ (fun y r => (r : ℂ) * starRingEnd ℂ (chiPPow p (M + 1) m' y)) (fun _ => by simp),
      show ∑ w ∈ unitModPPow p M, (((p : ℝ) * δ w : ℝ) : ℂ) * starRingEnd ℂ (chiPPow p (M + 1) m' (p * w + 1)) =
        (p : ℂ) * ∑ w ∈ unitModPPow p M, (δ w : ℂ) * starRingEnd ℂ (chiPPow p (M + 1) m' (p * w + 1)) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by push_cast; ring, ← mul_assoc]
  congr 1
  have hpp : (((p - 1) * p ^ M : ℕ) : ℂ) = (p : ℂ) * (((p - 1) * p ^ (M - 1) : ℕ) : ℂ) := by
    exact_mod_cast (show (p - 1) * p ^ M = p * ((p - 1) * p ^ (M - 1)) by rw [← univPL_pow_pred_mul (p := p) hM]; ring)
  have hne : (((p - 1) * p ^ (M - 1) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)).ne'
  rw [hpp]; field_simp [hne, (Nat.cast_ne_zero.mpr hp.pos.ne' : (p : ℂ) ≠ 0)]
private lemma univPL_dft_non_prim_zero {p M : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 2 ≤ M) (δ : ℕ → ℝ) (hδ : ZeroFibreSumP p M δ) (k : ℕ) :
    ∑ w ∈ unitModPPow p M, (δ w : ℂ) * starRingEnd ℂ (chiPPow p M (p * k) w) = 0 := by
  rw [univPL_sum_fibres hp hM]; refine Finset.sum_eq_zero fun w₀ hw₀ => ?_
  have hconst : ∀ j ∈ Finset.range p, chiPPow p M (p * k) (w₀ + j * p ^ (M - 1)) = chiPPow p (M - 1) k w₀ := fun j _ => by
    have hnd := univPL_ndvd_add_mul_pow ((univP_mem_unitModPPow_iff hp).mp hw₀).2 (j := j) (k := M - 1) (by omega)
    have hl := univP_chiPPow_lift_mul_p hp hp_odd hord (M - 1) k (w₀ + j * p ^ (M - 1)) (by omega) hnd
    rw [show M - 1 + 1 = M by omega] at hl
    exact hl.trans (univP_chiPPow_mod_eq hp hp_odd hord (by omega) hnd (modEq_of_eq_add_mul (k := j) (by ring)))
  rw [Finset.sum_congr rfl fun j hj => by rw [hconst j hj], ← Finset.sum_mul,
    show ∑ j ∈ Finset.range p, (δ (w₀ + j * p ^ (M - 1)) : ℂ) = 0 by exact_mod_cast hδ w₀ hw₀, zero_mul]
/-! ## Section 3: Zero Leakage, `(p - 1)`-Fold Symmetry, and Coupling Action -/
/-- Exact vanishing of all non-primitive (`p ∣ m'`) pre-multiplier modes under zero fibre sums. -/
theorem zero_non_primitive_leakageP {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (M : ℕ) (hM : 2 ≤ M) (δ : ℕ → ℝ) (hδ : ZeroFibreSumP p M δ) (m' : ℕ) (hm' : p ∣ m') : syracusePreSpectrumP p M δ m' = 0 := by
  obtain ⟨k, rfl⟩ := hm'; rw [univPL_spec_unit hp (by omega) δ (p * k), univPL_sum_fibres hp hM]
  suffices h : ∑ w₀ ∈ unitModPPow p (M - 1), ∑ j ∈ Finset.range p, (δ (w₀ + j * p ^ (M - 1)) : ℂ) * starRingEnd ℂ (chiPPow p (M + 1) (p * k) (p * (w₀ + j * p ^ (M - 1)) + 1)) = 0 by rw [h, mul_zero]
  refine Finset.sum_eq_zero fun w₀ hw₀ => ?_; have hpp := univPL_pow_pred_mul (p := p) (by omega : 1 ≤ M)
  have hconst : ∀ j ∈ Finset.range p, chiPPow p (M + 1) (p * k) (p * (w₀ + j * p ^ (M - 1)) + 1) = chiPPow p M k (p * w₀ + 1) := fun j _ =>
    (univP_chiPPow_lift_mul_p hp hp_odd hord M k _ (by omega) (univPL_ndvd_mul_add_one hp)).trans
      (univP_chiPPow_mod_eq hp hp_odd hord (by omega) (univPL_ndvd_mul_add_one hp) (modEq_of_eq_add_mul (k := j) (by rw [← hpp]; ring)))
  rw [Finset.sum_congr rfl fun j hj => by rw [hconst j hj], ← Finset.sum_mul, show ∑ j ∈ Finset.range p, (δ (w₀ + j * p ^ (M - 1)) : ℂ) = 0 by exact_mod_cast hδ w₀ hw₀, zero_mul]
/-- Exact `(p - 1)`-fold symmetry `u(m' + j * p^M) = u(m')` on `H_{M+1}^{(p)}`, unifying 2-fold (`p = 3`) and 4-fold (`p = 5`). -/
theorem p_sub_one_fold_symmetryP {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (M : ℕ) (hM : 2 ≤ M) (δ : ℕ → ℝ) (m' j : ℕ) :
    syracusePreSpectrumP p M δ (m' + j * p ^ M) = syracusePreSpectrumP p M δ m' := by
  rw [univPL_spec_unit hp (by omega), univPL_spec_unit hp (by omega)]
  refine congrArg _ (Finset.sum_congr rfl fun w _ => congrArg ((δ w : ℂ) * ·) (congrArg (starRingEnd ℂ) ?_))
  set d := dlogPPow p (M + 1) (p * w + 1)
  have h1mod : 2 ^ d ≡ 1 [MOD p ^ 1] := by
    rw [pow_one]; refine ((univP_two_pow_dlogPPow hp hp_odd hord (M := M + 1) (w := p * w + 1) (by omega) (univPL_ndvd_mul_add_one hp)).of_dvd (dvd_pow_self p (by omega))).trans ?_
    change (p * w + 1) % p = 1 % p; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp.one_lt]
  obtain ⟨t, ht⟩ : p - 1 ∣ d := by simpa using (order_two_mod_p_pow hp hp_odd hord 1 (by omega) d).mp h1mod
  have he : eZ ((p - 1) * p ^ M) (((j * p ^ M : ℕ) : ℤ) * (d : ℤ)) = 1 :=
    (eZ_eq_one_iff (Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)) _).mpr ⟨(j * t : ℤ), by rw [ht]; push_cast; ring⟩
  rw [chiPPow, chiPPow, Nat.add_sub_cancel, show ((m' + j * p ^ M : ℕ) : ℤ) * (d : ℤ) = (m' : ℤ) * (d : ℤ) + ((j * p ^ M : ℕ) : ℤ) * (d : ℤ) by push_cast; ring, eZ_add, he, mul_one]
/-- Equivalence between the physical-lift spectrum and applying `syracuseCouplingGP p M 1`. -/
theorem pre_spectrum_eq_coupling_applyP {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (M : ℕ) (hM : 2 ≤ M) (δ : ℕ → ℝ)
    (hδ : ZeroFibreSumP p M δ) (m' : ℕ) (_hm' : m' ∈ primModesPPow p (M + 1)) :
    syracusePreSpectrumP p M δ m' = ∑ m ∈ primModesPPow p M, syracuseCouplingGP p M 1 m' m *
      ((1 / (((p - 1) * p ^ (M - 1) : ℕ) : ℂ)) * ∑ w ∈ unitModPPow p M, (δ w : ℂ) * starRingEnd ℂ (chiPPow p M m w)) := by
  set q := (p - 1) * p ^ (M - 1)
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)).ne'
  have hfull : ∑ m ∈ primModesPPow p M, syracuseCouplingGP p M 1 m' m * ((1 / (q : ℂ)) * ∑ w ∈ unitModPPow p M, (δ w : ℂ) * starRingEnd ℂ (chiPPow p M m w)) =
      ∑ m ∈ Finset.range q, syracuseCouplingGP p M 1 m' m * ((1 / (q : ℂ)) * ∑ w ∈ unitModPPow p M, (δ w : ℂ) * starRingEnd ℂ (chiPPow p M m w)) := by
    have hsp := Finset.sum_filter_add_sum_filter_not (s := Finset.range q) (p := fun m => ¬ (p ∣ m))
      (f := fun m => syracuseCouplingGP p M 1 m' m * ((1 / (q : ℂ)) * ∑ w ∈ unitModPPow p M, (δ w : ℂ) * starRingEnd ℂ (chiPPow p M m w)))
    have hz : ∑ m ∈ (Finset.range q).filter (fun m => ¬¬ (p ∣ m)), syracuseCouplingGP p M 1 m' m * ((1 / (q : ℂ)) * ∑ w ∈ unitModPPow p M, (δ w : ℂ) * starRingEnd ℂ (chiPPow p M m w)) = 0 :=
      Finset.sum_eq_zero fun m hm => by obtain ⟨k, rfl⟩ := not_not.mp (Finset.mem_filter.mp hm).2; rw [univPL_dft_non_prim_zero hp hp_odd hord hM δ hδ k, mul_zero, mul_zero]
    rw [hz, add_zero] at hsp; exact hsp
  have harg : ∀ u ∈ unitModPPow p M, ((p * (u : ℤ) + 1).emod (p ^ (M + 1) : ℤ)).toNat = p * u + 1 := fun u hu => by
    rw [show (p : ℤ) * (u : ℤ) + 1 = ((p * u + 1 : ℕ) : ℤ) by push_cast; rfl, univP_nat_emod_toNat, Nat.mod_eq_of_lt ((univP_mem_unitModPPow_iff hp).mp (univPL_lift_mem_unit hp hu)).1]
  rw [hfull]
  have hexp : ∑ m ∈ Finset.range q, syracuseCouplingGP p M 1 m' m * ((1 / (q : ℂ)) * ∑ w ∈ unitModPPow p M, (δ w : ℂ) * starRingEnd ℂ (chiPPow p M m w)) =
      (1 / ((q : ℂ) * q)) * ∑ u ∈ unitModPPow p M, ∑ w ∈ unitModPPow p M, ((δ w : ℂ) * starRingEnd ℂ (chiPPow p (M + 1) m' (p * u + 1))) * ∑ m ∈ Finset.range q, chiPPow p M m u * starRingEnd ℂ (chiPPow p M m w) := by
    have ht : ∀ m ∈ Finset.range q, syracuseCouplingGP p M 1 m' m * ((1 / (q : ℂ)) * ∑ w ∈ unitModPPow p M, (δ w : ℂ) * starRingEnd ℂ (chiPPow p M m w)) =
        (1 / ((q : ℂ) * q)) * ∑ u ∈ unitModPPow p M, ∑ w ∈ unitModPPow p M, ((δ w : ℂ) * starRingEnd ℂ (chiPPow p (M + 1) m' (p * u + 1))) * (chiPPow p M m u * starRingEnd ℂ (chiPPow p M m w)) := fun m _ => by
      unfold syracuseCouplingGP
      rw [show (1 / (q : ℂ) * ∑ u ∈ unitModPPow p M, chiPPow p M m u * starRingEnd ℂ (chiPPow p (M + 1) m' ((p * (u : ℤ) + 1).emod (p ^ (M + 1) : ℤ)).toNat)) * ((1 / (q : ℂ)) * ∑ w ∈ unitModPPow p M, (δ w : ℂ) * starRingEnd ℂ (chiPPow p M m w)) =
          (1 / ((q : ℂ) * q)) * ((∑ u ∈ unitModPPow p M, chiPPow p M m u * starRingEnd ℂ (chiPPow p (M + 1) m' (p * u + 1))) * (∑ w ∈ unitModPPow p M, (δ w : ℂ) * starRingEnd ℂ (chiPPow p M m w))) by
        rw [Finset.sum_congr rfl fun u hu => by rw [harg u hu]]; ring, Finset.sum_mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  rw [hexp, univPL_spec_unit hp (by omega) δ m']
  have hdiag : ∑ u ∈ unitModPPow p M, ∑ w ∈ unitModPPow p M, ((δ w : ℂ) * starRingEnd ℂ (chiPPow p (M + 1) m' (p * u + 1))) * ∑ m ∈ Finset.range q, chiPPow p M m u * starRingEnd ℂ (chiPPow p M m w) =
      (q : ℂ) * ∑ u ∈ unitModPPow p M, (δ u : ℂ) * starRingEnd ℂ (chiPPow p (M + 1) m' (p * u + 1)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_congr rfl fun w hw => congrArg _ (chiPPow_point_orthog hp hp_odd hord M u w (by omega) hu hw),
      show ∑ w ∈ unitModPPow p M, ((δ w : ℂ) * starRingEnd ℂ (chiPPow p (M + 1) m' (p * u + 1))) * (if u = w then (q : ℂ) else 0) =
        ∑ w ∈ unitModPPow p M, if u = w then ((δ w : ℂ) * starRingEnd ℂ (chiPPow p (M + 1) m' (p * u + 1))) * (q : ℂ) else 0 from Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp, Finset.sum_ite_eq, ite_eq_left hu]; ring
  rw [hdiag]; dsimp only [q] at hq_ne ⊢; field_simp [hq_ne]
/-! ## Section 4: Parseval `L²` and Plancherel `L⁴` Identities -/
private lemma univPL_sum_prim_eq_range {p M : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 2 ≤ M) (δ : ℕ → ℝ) (hδ : ZeroFibreSumP p M δ)
    (g : ℂ → ℝ) (hg0 : g 0 = 0) :
    ∑ m' ∈ primModesPPow p (M + 1), g (syracusePreSpectrumP p M δ m') = ∑ m' ∈ Finset.range ((p - 1) * p ^ M), g (syracusePreSpectrumP p M δ m') := by
  have hsp := Finset.sum_filter_add_sum_filter_not (s := Finset.range ((p - 1) * p ^ M)) (p := fun m' => ¬ (p ∣ m')) (f := fun m' => g (syracusePreSpectrumP p M δ m'))
  have hz : ∑ m' ∈ (Finset.range ((p - 1) * p ^ M)).filter (fun m' => ¬¬ (p ∣ m')), g (syracusePreSpectrumP p M δ m') = 0 :=
    Finset.sum_eq_zero fun m' hm' => by rw [zero_non_primitive_leakageP hp hp_odd hord M hM δ hδ m' (not_not.mp (Finset.mem_filter.mp hm').2), hg0]
  unfold primModesPPow; simp only [Nat.add_sub_cancel]; linarith
private lemma univPL_lift_autocorr_eq {p M : ℕ} (hp : p.Prime) (δ : ℕ → ℝ) (t : ℕ) :
    ∑ y ∈ unitModPPow p (M + 1), syracusePhysicalLiftP p M δ y * syracusePhysicalLiftP p M δ ((t * y) % p ^ (M + 1)) =
      if t % p = 1 then (p : ℝ) ^ 2 * affineAutocorrP p M δ t else 0 := by
  by_cases h1 : t % p = 1
  · rw [ite_eq_left h1, univPL_sum_lift hp δ (fun y r => r * syracusePhysicalLiftP p M δ ((t * y) % p ^ (M + 1))) (fun _ => by simp)]
    unfold affineAutocorrP; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
    set a := t * w + (t - 1) / p; set w' := a % p ^ M
    have hprod : (t * (p * w + 1)) % p ^ (M + 1) = p * w' + 1 := by
      have ht_eq := univPL_eq_mul_div_sub_one_add_one hp h1
      have hlin : t * (p * w + 1) = p * a + 1 := by
        dsimp only [a]; calc t * (p * w + 1) = p * (t * w) + t := by ring
          _ = p * (t * w) + (p * ((t - 1) / p) + 1) := by rw [ht_eq]
          _ = p * (t * w + (t - 1) / p) + 1 := by ring
      have ha : p * a + 1 = (p * w' + 1) + (p ^ M * p) * (a / p ^ M) := by
        have hdm := (Nat.div_add_mod a (p ^ M)).symm
        calc p * a + 1 = p * (p ^ M * (a / p ^ M) + w') + 1 := by rw [← hdm]
          _ = (p * w' + 1) + (p ^ M * p) * (a / p ^ M) := by ring
      have hlt : p * w' + 1 < p ^ M * p := by
        have h1' : p * (w' + 1) ≤ p * p ^ M := Nat.mul_le_mul_left p (Nat.mod_lt a (pow_pos hp.pos M))
        rw [mul_comm (p ^ M) p]; have := hp.two_le; nlinarith
      rw [hlin, pow_succ, ha, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hprod]
    by_cases hw' : w' ∈ unitModPPow p M
    · rw [ite_eq_left hw', univPL_lift_of hp δ hw']; ring
    · rw [ite_eq_right hw']
      have hz : syracusePhysicalLiftP p M δ (p * w' + 1) = 0 := by
        unfold syracusePhysicalLiftP
        exact ite_eq_right fun ⟨_, _, hnd⟩ => hw' ((univP_mem_unitModPPow_iff hp).mpr ⟨Nat.mod_lt _ (pow_pos hp.pos M), by rwa [univPL_div_mul_add_one hp] at hnd⟩)
      rw [hz, mul_zero, mul_zero]
  · rw [ite_eq_right h1]; refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy1 : y % p = 1
    · have hty : (t * y) % p ^ (M + 1) % p ≠ 1 := by
        rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega)), Nat.mul_mod, hy1, mul_one, Nat.mod_mod]; exact h1
      rw [univPL_lift_zero δ hty, mul_zero]
    · rw [univPL_lift_zero δ hy1, zero_mul]
private lemma univPL_norm_sq_fourier {p : ℕ} (M : ℕ) (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (δ : ℕ → ℝ) (m' : ℕ) :
    ((‖syracusePreSpectrumP p M δ m'‖ ^ 2 : ℝ) : ℂ) = (1 / (((p - 1) * p ^ M : ℕ) : ℂ) ^ 2) *
      ∑ t ∈ subHPPow p M, (((p : ℝ) ^ 2 * affineAutocorrP p M δ t : ℝ) : ℂ) * chiPPow p (M + 1) m' t := by
  set N := (p - 1) * p ^ M; set U := unitModPPow p (M + 1)
  have hNc : starRingEnd ℂ (1 / (N : ℂ)) = 1 / (N : ℂ) := by rw [map_div₀, map_one, map_natCast]
  rw [univPL_c_norm_sq]; unfold syracusePreSpectrumP
  rw [map_mul, hNc, map_sum,
    show ((1 / (N : ℂ)) * ∑ y₁ ∈ U, starRingEnd ℂ ((syracusePhysicalLiftP p M δ y₁ : ℂ) * starRingEnd ℂ (chiPPow p (M + 1) m' y₁))) *
         ((1 / (N : ℂ)) * ∑ y₂ ∈ U, (syracusePhysicalLiftP p M δ y₂ : ℂ) * starRingEnd ℂ (chiPPow p (M + 1) m' y₂)) =
        (1 / (N : ℂ) ^ 2) * ((∑ y₁ ∈ U, (syracusePhysicalLiftP p M δ y₁ : ℂ) * chiPPow p (M + 1) m' y₁) *
           (∑ y₂ ∈ U, (syracusePhysicalLiftP p M δ y₂ : ℂ) * starRingEnd ℂ (chiPPow p (M + 1) m' y₂))) by
      rw [Finset.sum_congr rfl fun _ _ => by rw [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]]; ring]
  congr 1; rw [Finset.sum_mul_sum, Finset.sum_comm]
  have hreidx : ∀ y₂ ∈ U, ∑ y₁ ∈ U, (syracusePhysicalLiftP p M δ y₁ : ℂ) * chiPPow p (M + 1) m' y₁ *
          ((syracusePhysicalLiftP p M δ y₂ : ℂ) * starRingEnd ℂ (chiPPow p (M + 1) m' y₂)) =
      ∑ t ∈ U, ((syracusePhysicalLiftP p M δ y₂ * syracusePhysicalLiftP p M δ ((t * y₂) % p ^ (M + 1)) : ℝ) : ℂ) * chiPPow p (M + 1) m' t := fun y₂ hy₂ => by
    have hy₂' := (univP_mem_unitModPPow_iff hp).mp hy₂; obtain ⟨v, hv⟩ := univP_exists_inv hp (a := y₂) (n := M + 1) hy₂'.2
    exact (Finset.sum_nbij (fun t => (t * y₂) % p ^ (M + 1)) (fun t ht => univPL_mul_mod_mem_unit hp (by omega) ht hy₂)
      (fun t₁ ht₁ t₂ ht₂ heq => by
        have h1 := (univP_mem_unitModPPow_iff hp).mp ht₁; have h2 := (univP_mem_unitModPPow_iff hp).mp ht₂
        simpa [Nat.ModEq, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] using Nat.ModEq.cancel_right_of_coprime (univP_cop_pow hp hy₂'.2).symm heq)
      (fun y₁ hy₁ => by
        have hy₁' := (univP_mem_unitModPPow_iff hp).mp hy₁
        refine ⟨(y₁ * v) % p ^ (M + 1), Finset.mem_coe.mpr ((univP_mem_unitModPPow_iff hp).mpr
          ⟨Nat.mod_lt _ (pow_pos hp.pos _), univP_ndvd_mod (by omega) (univP_ndvd_mul hp hy₁'.2 (univP_inv_ndvd hp (by omega) hv))⟩), ?_⟩
        have hc : ((y₁ * v) % p ^ (M + 1)) * y₂ ≡ y₁ [MOD p ^ (M + 1)] :=
          ((Nat.mod_modEq (y₁ * v) _).mul_right y₂).trans (by rw [mul_assoc, mul_comm v y₂]; simpa using hv.mul_left y₁)
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hy₁'.1] using hc)
      (fun t ht => by
        have ht' := (univP_mem_unitModPPow_iff hp).mp ht
        rw [univP_chiPPow_mod_eq hp hp_odd hord (by omega) (univP_ndvd_mod (by omega) (univP_ndvd_mul hp ht'.2 hy₂'.2)) (Nat.mod_modEq _ _),
          univP_chiPPow_mul hp hp_odd hord (by omega) ht'.2 hy₂'.2, Complex.ofReal_mul]
        calc (syracusePhysicalLiftP p M δ y₂ : ℂ) * (syracusePhysicalLiftP p M δ ((t * y₂) % p ^ (M + 1)) : ℂ) * chiPPow p (M + 1) m' t
            = (syracusePhysicalLiftP p M δ ((t * y₂) % p ^ (M + 1)) : ℂ) * (chiPPow p (M + 1) m' t * (chiPPow p (M + 1) m' y₂ * starRingEnd ℂ (chiPPow p (M + 1) m' y₂))) * (syracusePhysicalLiftP p M δ y₂ : ℂ) := by rw [univP_chiPPow_mul_conj]; ring
          _ = _ := by ring)).symm
  rw [Finset.sum_congr rfl hreidx, Finset.sum_comm, Finset.sum_congr rfl fun t _ => by rw [← Finset.sum_mul, ← Complex.ofReal_sum, univPL_lift_autocorr_eq hp δ t]]
  have hsub : U.filter (fun t => t % p = 1) = subHPPow p M := by
    ext t; simp only [Finset.mem_filter, univP_mem_unitModPPow_iff hp, univPL_mem_subHPPow_iff, U]
    exact ⟨fun ⟨⟨hlt, _⟩, h1⟩ => ⟨hlt, h1⟩, fun ⟨hlt, h1⟩ => ⟨⟨hlt, univPL_ndvd_of_mod_one hp h1⟩, h1⟩⟩
  rw [← hsub, Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
/-- Exact universal Parseval `L²` and Plancherel `L⁴` affine-autocorrelation identities on `H_{M+1}^{(p)}`. -/
theorem parseval_l2_and_plancherel_l4P {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (M : ℕ) (hM : 2 ≤ M) (δ : ℕ → ℝ) (hδ : ZeroFibreSumP p M δ) :
    (∑ m' ∈ primModesPPow p (M + 1), ‖syracusePreSpectrumP p M δ m'‖ ^ 2 = ((p : ℝ) ^ 2 / (((p - 1) * p ^ M : ℕ) : ℝ)) * affineAutocorrP p M δ 1) ∧
    (∑ m' ∈ primModesPPow p (M + 1), ‖syracusePreSpectrumP p M δ m'‖ ^ 4 = ((p : ℝ) ^ 4 / (((p - 1) * p ^ M : ℕ) : ℝ) ^ 3) * ∑ t ∈ subHPPow p M, (affineAutocorrP p M δ t) ^ 2) := by
  set N := (p - 1) * p ^ M; have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)).ne'
  have h1_mem : 1 ∈ subHPPow p M := univPL_mem_subHPPow_iff.mpr ⟨univPL_one_lt_pow hp (by omega), Nat.mod_eq_of_lt hp.one_lt⟩
  refine ⟨?_, ?_⟩
  · rw [univPL_sum_prim_eq_range hp hp_odd hord hM δ hδ (fun z => ‖z‖ ^ 2) (by simp)]
    exact_mod_cast (show ((∑ m' ∈ Finset.range N, ‖syracusePreSpectrumP p M δ m'‖ ^ 2 : ℝ) : ℂ) = ((((p : ℝ) ^ 2 / (N : ℝ)) * affineAutocorrP p M δ 1 : ℝ) : ℂ) by
      have hchi : ∀ t ∈ subHPPow p M, (((p : ℝ) ^ 2 * affineAutocorrP p M δ t : ℝ) : ℂ) * ∑ m' ∈ Finset.range N, chiPPow p (M + 1) m' t =
          if t = 1 then (((p : ℝ) ^ 2 * affineAutocorrP p M δ t : ℝ) : ℂ) * (N : ℂ) else 0 := fun t ht => by
        have hpo := chiPPow_point_orthog hp hp_odd hord (M + 1) t 1 (by omega) (univPL_mem_subHPPow_unit hp ht) (univPL_mem_subHPPow_unit hp h1_mem)
        simp only [Nat.add_sub_cancel, univPL_chiPPow_one hp hp_odd hord (M + 1) _ (by omega), map_one, mul_one] at hpo
        rw [hpo]; split_ifs <;> simp [N]
      rw [Complex.ofReal_sum, Finset.sum_congr rfl fun m' _ => univPL_norm_sq_fourier M hp hp_odd hord δ m',
        ← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl fun t ht => by rw [← Finset.mul_sum, hchi t ht],
        Finset.sum_ite_eq', ite_eq_left h1_mem, show (((p - 1) * p ^ M : ℕ) : ℂ) = (N : ℂ) from rfl]; push_cast; field_simp [hN_ne])
  · rw [univPL_sum_prim_eq_range hp hp_odd hord hM δ hδ (fun z => ‖z‖ ^ 4) (by simp)]
    exact_mod_cast (show ((∑ m' ∈ Finset.range N, ‖syracusePreSpectrumP p M δ m'‖ ^ 4 : ℝ) : ℂ) =
        ((((p : ℝ) ^ 4 / (N : ℝ) ^ 3) * ∑ t ∈ subHPPow p M, (affineAutocorrP p M δ t) ^ 2 : ℝ) : ℂ) by
      rw [Complex.ofReal_sum]
      have h4 : ∀ m' ∈ Finset.range N, ((‖syracusePreSpectrumP p M δ m'‖ ^ 4 : ℝ) : ℂ) =
          (1 / (N : ℂ) ^ 4) * ∑ t₁ ∈ subHPPow p M, ∑ t₂ ∈ subHPPow p M,
            ((((p : ℝ) ^ 2 * affineAutocorrP p M δ t₁) * ((p : ℝ) ^ 2 * affineAutocorrP p M δ t₂) : ℝ) : ℂ) *
              (chiPPow p (M + 1) m' t₁ * starRingEnd ℂ (chiPPow p (M + 1) m' t₂)) := fun m' _ => by
        have hns := univPL_norm_sq_fourier M hp hp_odd hord δ m'
        have hnc : ((‖syracusePreSpectrumP p M δ m'‖ ^ 2 : ℝ) : ℂ) = (1 / (N : ℂ) ^ 2) * ∑ t₂ ∈ subHPPow p M,
            (((p : ℝ) ^ 2 * affineAutocorrP p M δ t₂ : ℝ) : ℂ) * starRingEnd ℂ (chiPPow p (M + 1) m' t₂) := by
          have hc := congrArg (starRingEnd ℂ) hns
          rw [Complex.conj_ofReal, map_mul, show starRingEnd ℂ (1 / (N : ℂ) ^ 2) = 1 / (N : ℂ) ^ 2 by rw [map_div₀, map_one, map_pow, map_natCast], map_sum] at hc
          exact hc.trans (congrArg _ (Finset.sum_congr rfl fun _ _ => by rw [map_mul, Complex.conj_ofReal]))
        have hmul := congrArg₂ (· * ·) hns hnc
        rw [show ((‖syracusePreSpectrumP p M δ m'‖ ^ 2 : ℝ) : ℂ) * ((‖syracusePreSpectrumP p M δ m'‖ ^ 2 : ℝ) : ℂ) = ((‖syracusePreSpectrumP p M δ m'‖ ^ 4 : ℝ) : ℂ) by push_cast; ring] at hmul
        rw [hmul]; set S1 := ∑ t₁ ∈ subHPPow p M, (((p : ℝ) ^ 2 * affineAutocorrP p M δ t₁ : ℝ) : ℂ) * chiPPow p (M + 1) m' t₁
        set S2 := ∑ t₂ ∈ subHPPow p M, (((p : ℝ) ^ 2 * affineAutocorrP p M δ t₂ : ℝ) : ℂ) * starRingEnd ℂ (chiPPow p (M + 1) m' t₂)
        rw [show (1 / (N : ℂ) ^ 2 * S1) * (1 / (N : ℂ) ^ 2 * S2) = (1 / (N : ℂ) ^ 4) * (S1 * S2) by ring, Finset.sum_mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by push_cast; ring)
      have hmid : ∀ t₁ ∈ subHPPow p M, ∑ m' ∈ Finset.range N, ∑ t₂ ∈ subHPPow p M,
            ((((p : ℝ) ^ 2 * affineAutocorrP p M δ t₁) * ((p : ℝ) ^ 2 * affineAutocorrP p M δ t₂) : ℝ) : ℂ) *
              (chiPPow p (M + 1) m' t₁ * starRingEnd ℂ (chiPPow p (M + 1) m' t₂)) = (N : ℂ) * ((((p : ℝ) ^ 2 * affineAutocorrP p M δ t₁) ^ 2 : ℝ) : ℂ) := fun t₁ ht₁ => by
        have hin : ∀ t₂ ∈ subHPPow p M, ((((p : ℝ) ^ 2 * affineAutocorrP p M δ t₁) * ((p : ℝ) ^ 2 * affineAutocorrP p M δ t₂) : ℝ) : ℂ) *
              ∑ m' ∈ Finset.range N, chiPPow p (M + 1) m' t₁ * starRingEnd ℂ (chiPPow p (M + 1) m' t₂) =
            if t₁ = t₂ then ((((p : ℝ) ^ 2 * affineAutocorrP p M δ t₁) * ((p : ℝ) ^ 2 * affineAutocorrP p M δ t₂) : ℝ) : ℂ) * (N : ℂ) else 0 := fun t₂ ht₂ => by
          have hpo := chiPPow_point_orthog hp hp_odd hord (M + 1) t₁ t₂ (by omega) (univPL_mem_subHPPow_unit hp ht₁) (univPL_mem_subHPPow_unit hp ht₂)
          simp only [Nat.add_sub_cancel] at hpo; rw [hpo]; split_ifs <;> simp [N]
        rw [Finset.sum_comm, Finset.sum_congr rfl fun t₂ ht₂ => by rw [← Finset.mul_sum, hin t₂ ht₂], Finset.sum_ite_eq, ite_eq_left ht₁]; push_cast; ring
      rw [Finset.sum_congr rfl h4, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl hmid, ← Finset.mul_sum]
      push_cast; field_simp [hN_ne]; rw [Finset.mul_sum])
/-! ## Section 5: Fibre-Coset Autocorrelation and Kurtosis Formula -/
private lemma univPL_coset_shift {p M : ℕ} (hp : p.Prime) (hM : 2 ≤ M) (δ : ℕ → ℝ) (j : ℕ) :
    affineAutocorrP p M δ (1 + j * p ^ M) = ∑ w₀ ∈ unitModPPow p (M - 1), ∑ i ∈ Finset.range p,
      δ (w₀ + i * p ^ (M - 1)) * δ (w₀ + ((i + j) % p) * p ^ (M - 1)) := by
  have hpp := univPL_pow_pred_mul (p := p) (by omega : 1 ≤ M); unfold affineAutocorrP; rw [univPL_sum_fibres hp hM]
  refine Finset.sum_congr rfl fun w₀ hw₀ => Finset.sum_congr rfl fun i _ => ?_
  have hw₀' := (univP_mem_unitModPPow_iff hp).mp hw₀
  have hdiv : ((1 + j * p ^ M) - 1) / p = j * p ^ (M - 1) := by
    rw [Nat.add_sub_cancel_left, show j * p ^ M = p * (j * p ^ (M - 1)) by rw [← hpp]; ring]; exact Nat.mul_div_cancel_left _ hp.pos
  have hlt : w₀ + ((i + j) % p) * p ^ (M - 1) < p ^ M :=
    calc w₀ + ((i + j) % p) * p ^ (M - 1) < p ^ (M - 1) + ((i + j) % p) * p ^ (M - 1) := Nat.add_lt_add_right hw₀'.1 _
      _ = ((i + j) % p + 1) * p ^ (M - 1) := by ring
      _ ≤ p * p ^ (M - 1) := Nat.mul_le_mul_right _ (Nat.mod_lt (i + j) hp.pos)
      _ = p ^ M := hpp
  have hi_eq : (i + j) * p ^ (M - 1) = ((i + j) % p) * p ^ (M - 1) + p ^ M * ((i + j) / p) := by
    calc (i + j) * p ^ (M - 1) = (p * ((i + j) / p) + (i + j) % p) * p ^ (M - 1) := by rw [Nat.div_add_mod]
      _ = ((i + j) % p) * p ^ (M - 1) + (p * p ^ (M - 1)) * ((i + j) / p) := by ring
      _ = _ := by rw [hpp]
  have hmod : ((1 + j * p ^ M) * (w₀ + i * p ^ (M - 1)) + ((1 + j * p ^ M) - 1) / p) % p ^ M = w₀ + ((i + j) % p) * p ^ (M - 1) := by
    rw [hdiv, show (1 + j * p ^ M) * (w₀ + i * p ^ (M - 1)) + j * p ^ (M - 1) =
        (w₀ + ((i + j) % p) * p ^ (M - 1)) + p ^ M * (j * (w₀ + i * p ^ (M - 1)) + (i + j) / p) by linarith,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hmod, ite_eq_left ((univP_mem_unitModPPow_iff hp).mpr ⟨hlt, univPL_ndvd_add_mul_pow hw₀'.2 (by omega)⟩)]
/-- Exact universal fibre-coset autocorrelation palindromic symmetry, zero-sum identity,
kurtosis formula, and Cauchy-Schwarz lower bound. -/
theorem fibre_coset_autocorr_and_kurtosisP {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (M : ℕ) (hM : 2 ≤ M) (δ : ℕ → ℝ) (hδ : ZeroFibreSumP p M δ) :
    (∀ j ∈ Finset.Ico 1 p, affineAutocorrP p M δ (1 + (p - j) * p ^ M) = affineAutocorrP p M δ (1 + j * p ^ M)) ∧
    (∑ j ∈ Finset.Ico 1 p, affineAutocorrP p M δ (1 + j * p ^ M) = -affineAutocorrP p M δ 1) ∧
    (0 < affineAutocorrP p M δ 1 →
      kurtosisPre2P p M δ = (((p - 1 : ℕ) : ℝ) / (p : ℝ)) * ∑ t ∈ subHPPow p M, (affineAutocorrP p M δ t / affineAutocorrP p M δ 1) ^ 2 ∧
      1 + (((p - 1 : ℕ) : ℝ) / (p : ℝ)) * ∑ t ∈ (subHPPow p M).filter (fun t => t % p ^ M ≠ 1),
          (affineAutocorrP p M δ t / affineAutocorrP p M δ 1) ^ 2 ≤ kurtosisPre2P p M δ) := by
  have hpp := univPL_pow_pred_mul (p := p) (by omega : 1 ≤ M)
  have hpal : ∀ j ∈ Finset.Ico 1 p, affineAutocorrP p M δ (1 + (p - j) * p ^ M) = affineAutocorrP p M δ (1 + j * p ^ M) := fun j hj => by
    have hj_lt := (Finset.mem_Ico.mp hj).2; rw [univPL_coset_shift hp hM δ (p - j), univPL_coset_shift hp hM δ j]
    refine Finset.sum_congr rfl fun _ _ => (Finset.sum_nbij (fun i => (i + j) % p) (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hp.pos))
      (fun i₁ hi₁ i₂ hi₂ heq => by
        simp only [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] using Nat.ModEq.add_right_cancel' j (show i₁ + j ≡ i₂ + j [MOD p] from heq))
      (fun k hk => by
        rw [Finset.mem_coe, Finset.mem_range] at hk
        refine ⟨(k + (p - j)) % p, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)), ?_⟩
        dsimp only; rw [show ((k + (p - j)) % p + j) % p = (k + (p - j) + j) % p from (Nat.mod_modEq _ _).add_right j,
          show k + (p - j) + j = k + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk])
      (fun i hi => by
        have hi_lt := Finset.mem_range.mp hi
        have hback : ((i + j) % p + (p - j)) % p = i := by
          rw [show ((i + j) % p + (p - j)) % p = (i + j + (p - j)) % p from (Nat.mod_modEq _ _).add_right (p - j),
            show i + j + (p - j) = i + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
        rw [hback, mul_comm])).symm
  have hsum_all : ∑ j ∈ Finset.range p, affineAutocorrP p M δ (1 + j * p ^ M) = 0 := by
    rw [Finset.sum_congr rfl fun j _ => univPL_coset_shift hp hM δ j, Finset.sum_comm]
    refine Finset.sum_eq_zero fun w₀ hw₀ => ?_; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ => ?_; rw [← Finset.mul_sum]
    have hrot : ∑ j ∈ Finset.range p, δ (w₀ + ((i + j) % p) * p ^ (M - 1)) = ∑ k ∈ Finset.range p, δ (w₀ + k * p ^ (M - 1)) :=
      Finset.sum_nbij (fun j => (i + j) % p) (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hp.pos))
        (fun j₁ hj₁ j₂ hj₂ heq => by
          simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
          simpa [Nat.ModEq, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] using Nat.ModEq.add_left_cancel' i (show i + j₁ ≡ i + j₂ [MOD p] from heq))
        (fun k hk => by
          rw [Finset.mem_coe, Finset.mem_range] at hk
          refine ⟨(k + p - i % p) % p, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)), ?_⟩
          dsimp only; have hi_m := Nat.mod_lt i hp.pos
          have heq_lin : i + (k + p - i % p) = k + p * (i / p + 1) := by have hdm := Nat.div_add_mod i p; rw [mul_add, mul_one]; omega
          rw [show (i + (k + p - i % p) % p) % p = (i + (k + p - i % p)) % p from (Nat.mod_modEq _ _).add_left i,
            heq_lin, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]) (fun _ _ => rfl)
    rw [hrot, hδ w₀ hw₀, mul_zero]
  have hsp : Finset.range p = insert 0 (Finset.Ico 1 p) := by ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hsum_neg : ∑ j ∈ Finset.Ico 1 p, affineAutocorrP p M δ (1 + j * p ^ M) = -affineAutocorrP p M δ 1 := by
    rw [hsp, Finset.sum_insert (by simp)] at hsum_all; simp only [zero_mul, add_zero] at hsum_all; linarith
  refine ⟨hpal, hsum_neg, fun hA1 => ?_⟩
  have ⟨hl2, hl4⟩ := parseval_l2_and_plancherel_l4P hp hp_odd hord M hM δ hδ
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by have := hp.two_le; omega)
  have hk : kurtosisPre2P p M δ = (((p - 1 : ℕ) : ℝ) / (p : ℝ)) * ∑ t ∈ subHPPow p M, (affineAutocorrP p M δ t / affineAutocorrP p M δ 1) ^ 2 := by
    unfold kurtosisPre2P; rw [hl2, hl4]
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (M - 1) := by positivity
    have hpow_eq : (p : ℝ) ^ M = (p : ℝ) * (p : ℝ) ^ (M - 1) := by exact_mod_cast hpp.symm
    rw [show ∑ t ∈ subHPPow p M, (affineAutocorrP p M δ t / affineAutocorrP p M δ 1) ^ 2 = (∑ t ∈ subHPPow p M, (affineAutocorrP p M δ t) ^ 2) / (affineAutocorrP p M δ 1) ^ 2 by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => div_pow _ _ 2]
    push_cast; rw [hpow_eq]; field_simp [hp_pos.ne', hpm1_pos.ne', hpow_pos.ne', hA1.ne']
  refine ⟨hk, ?_⟩; rw [hk]
  set P := p ^ M; have hP_gt1 : 1 < P := univPL_one_lt_pow hp (by omega); have hPp : p ^ (M + 1) = P * p := by rw [pow_succ]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := subHPPow p M) (p := fun t => t % P = 1) (f := fun t => (affineAutocorrP p M δ t / affineAutocorrP p M δ 1) ^ 2)
  have hcoset : ∑ t ∈ (subHPPow p M).filter (fun t => t % P = 1), (affineAutocorrP p M δ t / affineAutocorrP p M δ 1) ^ 2 =
      ∑ j ∈ Finset.range p, (affineAutocorrP p M δ (1 + j * P) / affineAutocorrP p M δ 1) ^ 2 :=
    (Finset.sum_nbij (fun j => 1 + j * P)
      (fun j hj => by
        have hj_lt := Finset.mem_range.mp hj
        exact Finset.mem_filter.mpr ⟨univPL_mem_subHPPow_iff.mpr ⟨by rw [hPp]; have := hp.two_le; nlinarith, by
          obtain ⟨q, hq⟩ : p ∣ j * P := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) j
          rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.one_lt]⟩, by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hP_gt1]⟩)
      (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos M) (Nat.add_left_cancel h))
      (fun t ht => by
        simp only [Finset.mem_coe, Finset.mem_filter, univPL_mem_subHPPow_iff] at ht
        have hdm : t = 1 + (t / P) * P := by have := Nat.div_add_mod t P; rw [ht.2] at this; linarith
        exact ⟨t / P, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [← hPp]; exact ht.1.1))), hdm.symm⟩)
      (fun _ _ => rfl)).symm
  have hcs : (∑ j ∈ Finset.Ico 1 p, affineAutocorrP p M δ (1 + j * P) / affineAutocorrP p M δ 1) ^ 2 ≤
      ((Finset.Ico 1 p).card : ℝ) * ∑ j ∈ Finset.Ico 1 p, (affineAutocorrP p M δ (1 + j * P) / affineAutocorrP p M δ 1) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico 1 p) (fun _ => (1 : ℝ)) (fun j => affineAutocorrP p M δ (1 + j * P) / affineAutocorrP p M δ 1)
  have hsum_r : ∑ j ∈ Finset.Ico 1 p, affineAutocorrP p M δ (1 + j * P) / affineAutocorrP p M δ 1 = -1 := by
    rw [← Finset.sum_div, hsum_neg, neg_div, div_self hA1.ne']
  rw [hsum_r, Nat.card_Ico] at hcs
  have hcoset_lb : (p : ℝ) / ((p - 1 : ℕ) : ℝ) ≤ ∑ j ∈ Finset.range p, (affineAutocorrP p M δ (1 + j * P) / affineAutocorrP p M δ 1) ^ 2 := by
    rw [hsp, Finset.sum_insert (by simp)]; simp only [zero_mul, add_zero, div_self hA1.ne', one_pow]
    have htail : 1 / ((p - 1 : ℕ) : ℝ) ≤ ∑ j ∈ Finset.Ico 1 p, (affineAutocorrP p M δ (1 + j * P) / affineAutocorrP p M δ 1) ^ 2 := by rw [div_le_iff₀ hpm1_pos]; nlinarith
    have heq : (p : ℝ) / ((p - 1 : ℕ) : ℝ) = 1 + 1 / ((p - 1 : ℕ) : ℝ) := by field_simp [hpm1_pos.ne']; exact_mod_cast (Nat.sub_add_cancel hp.pos).symm
    linarith
  have hmul_lb : (1 : ℝ) ≤ (((p - 1 : ℕ) : ℝ) / (p : ℝ)) * ∑ t ∈ (subHPPow p M).filter (fun t => t % P = 1), (affineAutocorrP p M δ t / affineAutocorrP p M δ 1) ^ 2 := by
    rw [hcoset]; calc (1 : ℝ) = (((p - 1 : ℕ) : ℝ) / (p : ℝ)) * ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) := by field_simp [hp_pos.ne', hpm1_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hcoset_lb (div_nonneg hpm1_pos.le hp_pos.le)
  rw [← hsplit, mul_add]; linarith
/-! ## Section 6: Exact Real-Cone Pullback Kurtosis Blowup -/
private lemma univPL_sum_subHP_chi {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (M : ℕ) (hM : 2 ≤ M) (k : ℤ) :
    ∑ w ∈ unitModPPow p M, eZ ((p - 1) * p ^ M) (k * (dlogPPow p (M + 1) (p * w + 1) : ℤ)) =
      (if ((p ^ M : ℕ) : ℤ) ∣ k then ((p ^ M : ℕ) : ℂ) else 0) - (if ((p ^ (M - 1) : ℕ) : ℤ) ∣ k then ((p ^ (M - 1) : ℕ) : ℂ) else 0) := by
  have hsum_d : ∀ (r : ℕ), 1 ≤ r → r ≤ M →
      ∑ y ∈ (unitModPPow p (M + 1)).filter (fun y => y % p ^ r = 1), eZ ((p - 1) * p ^ M) (k * (dlogPPow p (M + 1) y : ℤ)) =
      if ((p ^ (M + 1 - r) : ℕ) : ℤ) ∣ k then ((p ^ (M + 1 - r) : ℕ) : ℂ) else 0 := fun r hr hrM => by
    set d := (p - 1) * p ^ (r - 1); set s := p ^ (M + 1 - r)
    have hds : d * s = (p - 1) * p ^ M := by dsimp only [d, s]; rw [mul_assoc, ← pow_add]; congr 2; omega
    have hd_pos : 0 < d := Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
    have hnb : ∑ t ∈ Finset.range s, eZ s (k * (t : ℤ)) =
        ∑ y ∈ (unitModPPow p (M + 1)).filter (fun y => y % p ^ r = 1), eZ ((p - 1) * p ^ M) (k * (dlogPPow p (M + 1) y : ℤ)) :=
      Finset.sum_nbij (fun t => 2 ^ (d * t) % p ^ (M + 1))
        (fun t _ => by
          have hnd : ¬ (p ∣ 2 ^ (d * t)) := fun h => univP_ndvd_two hp hp_odd (hp.dvd_of_dvd_pow h)
          refine Finset.mem_filter.mpr ⟨(univP_mem_unitModPPow_iff hp).mpr ⟨Nat.mod_lt _ (pow_pos hp.pos _), univP_ndvd_mod (by omega) hnd⟩, ?_⟩
          rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega))]
          have hmod := (order_two_mod_p_pow hp hp_odd hord r hr (d * t)).mpr (dvd_mul_right d t)
          change 2 ^ (d * t) % p ^ r = 1 % p ^ r at hmod; rwa [Nat.mod_eq_of_lt (univPL_one_lt_pow hp hr)] at hmod)
        (fun t₁ ht₁ t₂ ht₂ heq => by
          simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
          have hm := (univP_two_pow_modEq_iff_order_dvd hp hp_odd hord (M + 1) (by omega) (d * t₁) (d * t₂)).mp heq
          rw [Nat.add_sub_cancel, ← hds] at hm
          simpa [Nat.ModEq, Nat.mod_eq_of_lt ht₁, Nat.mod_eq_of_lt ht₂] using modEq_mul_left_cancel hd_pos hm)
        (fun y hy => by
          simp only [Finset.mem_coe, Finset.mem_filter, univP_mem_unitModPPow_iff hp] at hy
          have hlt := univP_dlogPPow_lt hp hp_odd hord (by omega : 1 ≤ M + 1) hy.1.2; rw [Nat.add_sub_cancel, ← hds] at hlt
          have h2 : 2 ^ dlogPPow p (M + 1) y ≡ 1 [MOD p ^ r] :=
            ((univP_two_pow_dlogPPow hp hp_odd hord (by omega : 1 ≤ M + 1) hy.1.2).of_dvd (Nat.pow_dvd_pow p (by omega))).trans
              (by change y % p ^ r = 1 % p ^ r; rw [hy.2, Nat.mod_eq_of_lt (univPL_one_lt_pow hp hr)])
          obtain ⟨t, ht⟩ := (order_two_mod_p_pow hp hp_odd hord r hr _).mp h2
          exact ⟨t, Finset.mem_coe.mpr (Finset.mem_range.mpr (lt_of_mul_lt_mul_left (ht ▸ hlt) (Nat.zero_le d))),
            by dsimp only; rw [← ht]; simpa [Nat.ModEq, Nat.mod_eq_of_lt hy.1.1] using univP_two_pow_dlogPPow hp hp_odd hord (by omega : 1 ≤ M + 1) hy.1.2⟩)
        (fun t ht => by
          have ht' := Finset.mem_range.mp ht
          have hnd : ¬ (p ∣ 2 ^ (d * t) % p ^ (M + 1)) := univP_ndvd_mod (by omega) fun h => univP_ndvd_two hp hp_odd (hp.dvd_of_dvd_pow h)
          have hdl : dlogPPow p (M + 1) (2 ^ (d * t) % p ^ (M + 1)) = d * t := by
            have hc := univP_dlogPPow_eq_of_pow_modEq hp hp_odd hord (by omega : 1 ≤ M + 1) hnd (Nat.mod_modEq _ _).symm
            have h1 := univP_dlogPPow_lt hp hp_odd hord (by omega : 1 ≤ M + 1) hnd; rw [Nat.add_sub_cancel] at hc h1
            have h2 : d * t < (p - 1) * p ^ M := by rw [← hds]; exact Nat.mul_lt_mul_of_pos_left ht' hd_pos
            simpa [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using hc
          rw [hdl, ← hds, mul_comm d s, show k * ((d * t : ℕ) : ℤ) = (d : ℤ) * (k * (t : ℤ)) by push_cast; ring, eZ_div_mul s d hd_pos])
    rw [← hnb, eZ_geom_sum (pow_pos hp.pos _)]
  have hs1 : ∑ y ∈ (unitModPPow p (M + 1)).filter (fun y => y % p = 1), eZ ((p - 1) * p ^ M) (k * (dlogPPow p (M + 1) y : ℤ)) =
      if ((p ^ M : ℕ) : ℤ) ∣ k then ((p ^ M : ℕ) : ℂ) else 0 := by simpa [show M + 1 - 1 = M by omega, pow_one] using hsum_d 1 (by omega) (by omega)
  have hs2 : ∑ y ∈ (unitModPPow p (M + 1)).filter (fun y => y % p ^ 2 = 1), eZ ((p - 1) * p ^ M) (k * (dlogPPow p (M + 1) y : ℤ)) =
      if ((p ^ (M - 1) : ℕ) : ℤ) ∣ k then ((p ^ (M - 1) : ℕ) : ℂ) else 0 := by simpa [show M + 1 - 2 = M - 1 by omega] using hsum_d 2 (by omega) hM
  have hsub : (unitModPPow p (M + 1)).filter (fun y => y % p ^ 2 = 1) ⊆ (unitModPPow p (M + 1)).filter (fun y => y % p = 1) := fun y hy => by
    simp only [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, by rw [← Nat.mod_mod_of_dvd y (dvd_pow_self p (by norm_num : 2 ≠ 0)), hy.2, Nat.mod_eq_of_lt hp.one_lt]⟩
  have hdiff : ∑ y ∈ (unitModPPow p (M + 1)).filter (fun y => y % p = 1) \ (unitModPPow p (M + 1)).filter (fun y => y % p ^ 2 = 1),
      eZ ((p - 1) * p ^ M) (k * (dlogPPow p (M + 1) y : ℤ)) = ∑ w ∈ unitModPPow p M, eZ ((p - 1) * p ^ M) (k * (dlogPPow p (M + 1) (p * w + 1) : ℤ)) :=
    (Finset.sum_nbij (fun w => p * w + 1)
      (fun w hw => Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨univPL_lift_mem_unit hp hw, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp.one_lt]⟩,
         fun h2 => ((univP_mem_unitModPPow_iff hp).mp hw).2 <| by
           have hm := (Finset.mem_filter.mp h2).2
           have hd2 : p ^ 2 ∣ p * w := by
             have : p * w + 1 ≡ 1 [MOD p ^ 2] := by change (p * w + 1) % p ^ 2 = 1 % p ^ 2; rw [hm, Nat.mod_eq_of_lt (univPL_one_lt_pow hp (by norm_num : 1 ≤ 2))]
             simpa using (Nat.modEq_iff_dvd' (Nat.le_add_left 1 _)).mp this.symm
           rw [pow_two] at hd2; exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hd2⟩)
      (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_right_cancel h))
      (fun y hy => by
        simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter, univP_mem_unitModPPow_iff hp] at hy
        have hdiv := univPL_eq_mul_div_sub_one_add_one hp hy.1.2; have hpp : p * p ^ M = p ^ (M + 1) := by rw [pow_succ]; ring
        exact ⟨(y - 1) / p, Finset.mem_coe.mpr ((univP_mem_unitModPPow_iff hp).mpr
          ⟨lt_of_mul_lt_mul_left (by omega : p * ((y - 1) / p) < p * p ^ M) (Nat.zero_le p),
           fun ⟨q, hq⟩ => hy.2 ⟨hy.1.1, by rw [← hdiv, hq, show p * (p * q) + 1 = 1 + p ^ 2 * q by rw [pow_two]; ring,
             Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (univPL_one_lt_pow hp (by norm_num : 1 ≤ 2))]⟩⟩), hdiv⟩)
      (fun _ _ => rfl)).symm
  rw [← hdiff, Finset.sum_sdiff_eq_sub (f := fun y => eZ ((p - 1) * p ^ M) (k * (dlogPPow p (M + 1) y : ℤ))) hsub, hs1, hs2]
private lemma univPL_pullback_coeff {p M : ℕ} (hp : p.Prime) (hM : 2 ≤ M) (k : ℤ) :
    (1 / (((p - 1) * p ^ (M - 1) : ℕ) : ℂ)) * (1 / 2 : ℂ) * ((if ((p ^ M : ℕ) : ℤ) ∣ k then ((p ^ M : ℕ) : ℂ) else 0) - (if ((p ^ (M - 1) : ℕ) : ℤ) ∣ k then ((p ^ (M - 1) : ℕ) : ℂ) else 0)) =
    ((if ((p ^ M : ℕ) : ℤ) ∣ k then (1 / 2 : ℝ) else if ((p ^ (M - 1) : ℕ) : ℤ) ∣ k then -(1 / (2 * ((p : ℝ) - 1))) else 0 : ℝ) : ℂ) := by
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hsne : ((p ^ (M - 1) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos _).ne'
  have hpm1_ne : ((p : ℂ) - 1) ≠ 0 := by
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    exact_mod_cast (show (p : ℝ) - 1 ≠ 0 by linarith)
  have hpp : ((p ^ M : ℕ) : ℂ) = (p : ℂ) * ((p ^ (M - 1) : ℕ) : ℂ) := by exact_mod_cast (univPL_pow_pred_mul (p := p) (by omega : 1 ≤ M)).symm
  have hcast_pm1 : (((p - 1 : ℕ) : ℕ) : ℂ) = (p : ℂ) - 1 := by rw [Nat.cast_sub hp.pos, Nat.cast_one]
  by_cases hM_d : ((p ^ M : ℕ) : ℤ) ∣ k
  · have hMm1_d : ((p ^ (M - 1) : ℕ) : ℤ) ∣ k := dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (by omega : M - 1 ≤ M)) hM_d
    rw [ite_eq_left hM_d, ite_eq_left hMm1_d, ite_eq_left hM_d, hpp, Nat.cast_mul, hcast_pm1]; push_cast; field_simp [hp_ne, hsne, hpm1_ne]
  · rw [ite_eq_right hM_d, ite_eq_right hM_d, zero_sub]
    by_cases hMm1_d : ((p ^ (M - 1) : ℕ) : ℤ) ∣ k
    · rw [ite_eq_left hMm1_d, ite_eq_left hMm1_d, Nat.cast_mul, hcast_pm1]; push_cast; field_simp [hp_ne, hsne, hpm1_ne]
    · rw [ite_eq_right hMm1_d, ite_eq_right hMm1_d]; simp
private lemma univPL_sum_mod_p_split {p : ℕ} (hp : p.Prime) (c0 c1 : ℝ) (shift : ℕ) (hsh : shift ≤ 1) :
    ∑ k ∈ Finset.range (p * (p - 1)), (if (k + shift) % p = 0 then c0 else c1) = ((p - 1 : ℕ) : ℝ) * c0 + ((p - 1 : ℕ) : ℝ) ^ 2 * c1 := by
  have hcard0 : ((Finset.range (p * (p - 1))).filter (fun k => (k + shift) % p = 0)).card = p - 1 := by
    rcases Nat.eq_zero_or_pos shift with rfl | hpos
    · have heq : (Finset.range (p * (p - 1))).filter (fun k => (k + 0) % p = 0) = (Finset.range (p - 1)).image (fun q => p * q) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, add_zero]
        exact ⟨fun ⟨hk, hm⟩ => let ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hm; ⟨q, lt_of_mul_lt_mul_left (hq ▸ hk) (Nat.zero_le p), hq.symm⟩,
          fun ⟨q, hq, hk⟩ => ⟨hk ▸ Nat.mul_lt_mul_of_pos_left hq hp.pos, hk ▸ Nat.mul_mod_right p q⟩⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h), Finset.card_range]
    · have hs1 : shift = 1 := by omega
      subst hs1
      have heq : (Finset.range (p * (p - 1))).filter (fun k => (k + 1) % p = 0) = (Finset.range (p - 1)).image (fun q => (q + 1) * p - 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        exact ⟨fun ⟨hk, hm⟩ => by
            obtain ⟨q', hq'⟩ := Nat.dvd_of_mod_eq_zero hm; have hqpos : 1 ≤ q' := by by_contra h0; simp [show q' = 0 by omega] at hq'
            have hle : q' * p ≤ (p - 1) * p := by nlinarith
            exact ⟨q' - 1, by have := le_of_mul_le_mul_right hle hp.pos; omega, by rw [Nat.sub_add_cancel hqpos]; rw [mul_comm] at hq'; omega⟩,
          fun ⟨q, hq, hk⟩ => by
            subst hk; have hpos' : 1 ≤ (q + 1) * p := Nat.mul_pos (Nat.succ_pos q) hp.pos; have hle : (q + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
            exact ⟨by rw [mul_comm (p - 1) p] at hle; omega, by rw [Nat.sub_add_cancel hpos', Nat.mul_mod_left]⟩⟩
      rw [heq, Finset.card_image_of_injective _ (fun a b h => by
        have ha : 1 ≤ (a + 1) * p := Nat.mul_pos (Nat.succ_pos a) hp.pos; have hb : 1 ≤ (b + 1) * p := Nat.mul_pos (Nat.succ_pos b) hp.pos
        have := Nat.eq_of_mul_eq_mul_right hp.pos (by omega : (a + 1) * p = (b + 1) * p); omega), Finset.card_range]
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range (p * (p - 1))) (p := fun k => (k + shift) % p = 0); rw [Finset.card_range, hcard0] at hpart
  have hcard1 : ((Finset.range (p * (p - 1))).filter (fun k => ¬ (k + shift) % p = 0)).card = (p - 1) ^ 2 := by
    have : (p - 1) + (p - 1) ^ 2 = p * (p - 1) := by calc (p - 1) + (p - 1) ^ 2 = (p - 1 + 1) * (p - 1) := by ring
      _ = p * (p - 1) := by rw [Nat.sub_add_cancel hp.pos]
    omega
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.range (p * (p - 1))) (p := fun k => (k + shift) % p = 0),
      Finset.sum_congr rfl fun _ hk => ite_eq_left (Finset.mem_filter.mp hk).2, Finset.sum_congr rfl fun _ hk => ite_eq_right (Finset.mem_filter.mp hk).2,
      Finset.sum_const, Finset.sum_const, hcard0, hcard1, nsmul_eq_mul, nsmul_eq_mul]; push_cast; rfl
private lemma univPL_pullback_moment {p M : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 2 ≤ M) (f : ℕ → ℝ)
    (hspec : ∀ m' ∈ primModesPPow p (M + 1), f m' =
      (if ((p ^ M : ℕ) : ℤ) ∣ 1 - (m' : ℤ) then (1 / 2 : ℝ) else if ((p ^ (M - 1) : ℕ) : ℤ) ∣ 1 - (m' : ℤ) then -(1 / (2 * ((p : ℝ) - 1))) else 0) +
      (if ((p ^ M : ℕ) : ℤ) ∣ -1 - (m' : ℤ) then (1 / 2 : ℝ) else if ((p ^ (M - 1) : ℕ) : ℤ) ∣ -1 - (m' : ℤ) then -(1 / (2 * ((p : ℝ) - 1))) else 0))
    (q : ℕ) (hq : 0 < q) :
    ∑ m' ∈ primModesPPow p (M + 1), |f m'| ^ q = 2 * ((p : ℝ) - 1) * (1 / 2 : ℝ) ^ q + 2 * ((p : ℝ) - 1) ^ 2 * (1 / (2 * ((p : ℝ) - 1))) ^ q := by
  set s := p ^ (M - 1); set K := p * (p - 1)
  have hps : p * s = p ^ M := univPL_pow_pred_mul (by omega : 1 ≤ M)
  have hKs : K * s = (p - 1) * p ^ M := by dsimp only [K]; rw [mul_right_comm, hps]; ring
  have hs_dvd : p ∣ s := dvd_pow_self p (by omega); have hsdvd : (s : ℤ) ∣ ((p ^ M : ℕ) : ℤ) := ⟨(p : ℤ), by exact_mod_cast hps.symm.trans (mul_comm p s)⟩
  have hs_pos : 0 < s := pow_pos hp.pos _; have hs_ne : (s : ℤ) ≠ 0 := by exact_mod_cast hs_pos.ne'
  have h3p : 3 ≤ p := by have := hp.two_le; omega
  have h3s : 3 ≤ s := le_trans h3p (by simpa [pow_one] using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ M - 1))
  have hc1_pos : (0 : ℝ) < 1 / (2 * ((p : ℝ) - 1)) := by
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    exact one_div_pos.mpr (by linarith)
  set A : Finset ℕ := (Finset.range K).image (fun k => 1 + k * s); set B : Finset ℕ := (Finset.range K).image (fun k => (k + 1) * s - 1)
  have hA_sub : A ⊆ primModesPPow p (M + 1) := fun m hm => by
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩; have hk' := Finset.mem_range.mp hk
    exact univP_mem_primModesPPow_iff.mpr ⟨by rw [Nat.add_sub_cancel, ← hKs]; have hle : (k + 1) * s ≤ K * s := Nat.mul_le_mul_right s hk'; nlinarith, univPL_ndvd_add_mul_pow hp.not_dvd_one (by omega)⟩
  have hB_sub : B ⊆ primModesPPow p (M + 1) := fun m hm => by
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩; have hk' := Finset.mem_range.mp hk
    have hpos : 1 ≤ (k + 1) * s := Nat.mul_pos (Nat.succ_pos k) hs_pos
    have hle : (k + 1) * s ≤ K * s := Nat.mul_le_mul_right s hk'
    exact univP_mem_primModesPPow_iff.mpr ⟨by rw [Nat.add_sub_cancel, ← hKs]; omega,
      fun hd => hp.not_dvd_one ((Nat.dvd_sub_iff_right hpos (dvd_mul_of_dvd_right hs_dvd (k + 1))).mp hd)⟩
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun m hmA hmB => by
    rcases Finset.mem_image.mp hmA with ⟨k₁, _, rfl⟩; rcases Finset.mem_image.mp hmB with ⟨k₂, _, heq⟩
    have hpos2 : 1 ≤ (k₂ + 1) * s := Nat.mul_pos (Nat.succ_pos k₂) hs_pos; have he : k₁ * s + 2 = (k₂ + 1) * s := by omega
    exact univP_ndvd_two hp hp_odd ((Nat.dvd_add_right (dvd_mul_of_dvd_right hs_dvd k₁)).mp (he ▸ dvd_mul_of_dvd_right hs_dvd (k₂ + 1)))
  rw [(Finset.sum_subset (Finset.union_subset hA_sub hB_sub) fun m' hm' hnot => by
      have hm_lt := (univP_mem_primModesPPow_iff.mp hm').1; rw [Nat.add_sub_cancel, ← hKs] at hm_lt
      have hm_ge1 : 1 ≤ m' := by by_contra h0; exact (univP_mem_primModesPPow_iff.mp hm').2 (by rw [show m' = 0 by omega]; exact dvd_zero p)
      have hnd1 : ¬ ((s : ℤ) ∣ 1 - (m' : ℤ)) := fun ⟨r, hr⟩ => hnot <| Finset.mem_union_left B <| by
        have hr_le : 0 ≤ -r := by nlinarith
        have hm_z : (m' : ℤ) < (K : ℤ) * s := by exact_mod_cast hm_lt
        exact Finset.mem_image.mpr ⟨(-r).toNat, Finset.mem_range.mpr (by
          exact_mod_cast lt_of_mul_lt_mul_right (show ((-r).toNat : ℤ) * s < (K : ℤ) * s by
            rw [Int.toNat_of_nonneg hr_le]; linarith) (by positivity : (0 : ℤ) ≤ s)),
          by exact_mod_cast (show (1 : ℤ) + ((-r).toNat : ℤ) * s = m' by rw [Int.toNat_of_nonneg hr_le]; linarith)⟩
      have hnd2 : ¬ ((s : ℤ) ∣ -1 - (m' : ℤ)) := fun ⟨r, hr⟩ => hnot <| Finset.mem_union_right A <| by
        have hr_pos : 1 ≤ -r := by nlinarith
        have hm_z : (m' : ℤ) < (K : ℤ) * s := by exact_mod_cast hm_lt
        have hle : (-r - 1).toNat + 1 ≤ K := by
          exact_mod_cast le_of_mul_le_mul_right (show (((-r - 1).toNat : ℤ) + 1) * s ≤ (K : ℤ) * s by
            rw [Int.toNat_of_nonneg (by omega)]; linarith) (by positivity : (0 : ℤ) < s)
        have hpos' : 1 ≤ ((-r - 1).toNat + 1) * s := Nat.mul_pos (Nat.succ_pos _) hs_pos
        have hz : ((((-r - 1).toNat + 1) * s : ℕ) : ℤ) - 1 = (m' : ℤ) := by push_cast; rw [Int.toNat_of_nonneg (by omega)]; linarith
        exact Finset.mem_image.mpr ⟨(-r - 1).toNat, Finset.mem_range.mpr (by omega), by omega⟩
      rw [hspec m' hm', ite_eq_right (fun hd => hnd1 (dvd_trans hsdvd hd)), ite_eq_right hnd1, ite_eq_right (fun hd => hnd2 (dvd_trans hsdvd hd)), ite_eq_right hnd2, add_zero, abs_zero, zero_pow hq.ne']).symm,
    Finset.sum_union hAB_disj, Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hs_pos (Nat.add_left_cancel h)),
    Finset.sum_image (fun a _ b _ h => by
      have ha : 1 ≤ (a + 1) * s := Nat.mul_pos (Nat.succ_pos a) hs_pos; have hb : 1 ≤ (b + 1) * s := Nat.mul_pos (Nat.succ_pos b) hs_pos
      have := Nat.eq_of_mul_eq_mul_right hs_pos (by omega : (a + 1) * s = (b + 1) * s); omega)]
  have hsumA : ∑ k ∈ Finset.range K, |f (1 + k * s)| ^ q = ∑ k ∈ Finset.range K, if (k + 0) % p = 0 then (1 / 2 : ℝ) ^ q else (1 / (2 * ((p : ℝ) - 1))) ^ q :=
    Finset.sum_congr rfl fun k hk => by
      have hd1 : (s : ℤ) ∣ 1 - ((1 + k * s : ℕ) : ℤ) := ⟨-(k : ℤ), by push_cast; ring⟩
      have hd1M : ((p ^ M : ℕ) : ℤ) ∣ 1 - ((1 + k * s : ℕ) : ℤ) ↔ (k + 0) % p = 0 := by
        rw [add_zero, show ((p ^ M : ℕ) : ℤ) = (s : ℤ) * (p : ℤ) by exact_mod_cast hps.symm.trans (mul_comm p s),
          show (1 : ℤ) - ((1 + k * s : ℕ) : ℤ) = (s : ℤ) * (-(k : ℤ)) by push_cast; ring, mul_dvd_mul_iff_left hs_ne, dvd_neg, Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]
      have hnd2 : ¬ ((s : ℤ) ∣ -1 - ((1 + k * s : ℕ) : ℤ)) := fun ⟨r, hr⟩ => by
        have := Int.le_of_dvd (by norm_num : (0 : ℤ) < 2) (show (s : ℤ) ∣ 2 from ⟨-(k : ℤ) - r, by push_cast at hr; linarith⟩); omega
      rw [hspec _ (hA_sub (Finset.mem_image.mpr ⟨k, hk, rfl⟩)), ite_eq_right (fun hd => hnd2 (dvd_trans hsdvd hd)), ite_eq_right hnd2, add_zero]
      by_cases hkp : (k + 0) % p = 0 <;> [rw [ite_eq_left (hd1M.mpr hkp), ite_eq_left hkp, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; rw [ite_eq_right (mt hd1M.mp hkp), ite_eq_left hd1, ite_eq_right hkp, abs_neg, abs_of_pos hc1_pos]]
  have hsumB : ∑ k ∈ Finset.range K, |f ((k + 1) * s - 1)| ^ q = ∑ k ∈ Finset.range K, if (k + 1) % p = 0 then (1 / 2 : ℝ) ^ q else (1 / (2 * ((p : ℝ) - 1))) ^ q :=
    Finset.sum_congr rfl fun k hk => by
      have hpos' : 1 ≤ (k + 1) * s := Nat.mul_pos (Nat.succ_pos k) hs_pos; have hcast : (((k + 1) * s - 1 : ℕ) : ℤ) = ((k : ℤ) + 1) * (s : ℤ) - 1 := by rw [Nat.cast_sub hpos']; push_cast; rfl
      have hd2 : (s : ℤ) ∣ -1 - (((k + 1) * s - 1 : ℕ) : ℤ) := ⟨-((k : ℤ) + 1), by rw [hcast]; ring⟩
      have hd2M : ((p ^ M : ℕ) : ℤ) ∣ -1 - (((k + 1) * s - 1 : ℕ) : ℤ) ↔ (k + 1) % p = 0 := by
        rw [show ((p ^ M : ℕ) : ℤ) = (s : ℤ) * (p : ℤ) by exact_mod_cast hps.symm.trans (mul_comm p s), hcast,
          show (-1 : ℤ) - (((k : ℤ) + 1) * (s : ℤ) - 1) = (s : ℤ) * (-((k : ℤ) + 1)) by ring, mul_dvd_mul_iff_left hs_ne, dvd_neg, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]
      have hnd1 : ¬ ((s : ℤ) ∣ 1 - (((k + 1) * s - 1 : ℕ) : ℤ)) := fun ⟨r, hr⟩ => by
        have := Int.le_of_dvd (by norm_num : (0 : ℤ) < 2) (show (s : ℤ) ∣ 2 from ⟨((k : ℤ) + 1) + r, by rw [hcast] at hr; linarith⟩); omega
      rw [hspec _ (hB_sub (Finset.mem_image.mpr ⟨k, hk, rfl⟩)), ite_eq_right (fun hd => hnd1 (dvd_trans hsdvd hd)), ite_eq_right hnd1, zero_add]
      by_cases hkp : (k + 1) % p = 0 <;> [rw [ite_eq_left (hd2M.mpr hkp), ite_eq_left hkp, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; rw [ite_eq_right (mt hd2M.mp hkp), ite_eq_left hd2, ite_eq_right hkp, abs_neg, abs_of_pos hc1_pos]]
  rw [hsumA, hsumB, univPL_sum_mod_p_split hp ((1 / 2 : ℝ) ^ q) ((1 / (2 * ((p : ℝ) - 1))) ^ q) 0 (by omega), univPL_sum_mod_p_split hp ((1 / 2 : ℝ) ^ q) ((1 / (2 * ((p : ℝ) - 1))) ^ q) 1 (by omega), Nat.cast_sub hp.pos, Nat.cast_one]; ring
/-- Exact universal real-cone pullback witness achieving `L² = p / 2`,
`L⁴ = p(p² - 3p + 3) / (8(p - 1)²)`, and kurtosis `((p² - 3p + 3) / (2p)) * p^(M - 1)`
for every Artin-primitive odd prime `p` and every `M ≥ 2`. -/
theorem real_cone_pullback_blowupP {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (M : ℕ) (hM : 2 ≤ M) :
    let δ_pullP : ℕ → ℝ := fun w => (chiPPow p (M + 1) 1 ((p * w + 1) % p ^ (M + 1))).re
    (∀ w, -1 ≤ δ_pullP w ∧ δ_pullP w ≤ 1) ∧ ZeroFibreSumP p M δ_pullP ∧ 0 < affineAutocorrP p M δ_pullP 1 ∧
    (∑ m' ∈ primModesPPow p (M + 1), ‖syracusePreSpectrumP p M δ_pullP m'‖ ^ 2 = (p : ℝ) / 2) ∧
    (∑ m' ∈ primModesPPow p (M + 1), ‖syracusePreSpectrumP p M δ_pullP m'‖ ^ 4 = (p : ℝ) * ((p : ℝ) ^ 2 - 3 * (p : ℝ) + 3) / (8 * ((p : ℝ) - 1) ^ 2)) ∧
    kurtosisPre2P p M δ_pullP = ((p : ℝ) ^ 2 - 3 * (p : ℝ) + 3) / (2 * (p : ℝ)) * (p : ℝ) ^ (M - 1) := by
  dsimp only; set δ_pullP : ℕ → ℝ := fun w => (chiPPow p (M + 1) 1 ((p * w + 1) % p ^ (M + 1))).re
  have hpp := univPL_pow_pred_mul (p := p) (by omega : 1 ≤ M)
  have hbd : ∀ w, -1 ≤ δ_pullP w ∧ δ_pullP w ≤ 1 := fun w => abs_le.mp ((Complex.abs_re_le_norm _).trans (univP_norm_chiPPow _ _ _ _).le)
  have hzfs : ZeroFibreSumP p M δ_pullP := fun w₀ hw₀ => by
    set y₀ := p * w₀ + 1; have hy₀_nd := univPL_ndvd_mul_add_one hp (w := w₀)
    obtain ⟨d, hd⟩ := univP_exists_inv hp (a := y₀) (n := M + 1) hy₀_nd
    obtain ⟨v, hv⟩ := univP_exists_inv hp (a := uCoeffP p (M - 1)) (n := 1) (two_pow_totient_p_pow_eq hp hp_odd hord (M - 1)).2
    have hcsum : ∑ j ∈ Finset.range p, chiPPow p (M + 1) 1 ((p * (w₀ + j * p ^ (M - 1)) + 1) % p ^ (M + 1)) = 0 := by
      have hterm : ∀ j ∈ Finset.range p, chiPPow p (M + 1) 1 ((p * (w₀ + j * p ^ (M - 1)) + 1) % p ^ (M + 1)) =
          chiPPow p (M + 1) 1 y₀ * eZ p (((v * d : ℕ) : ℤ) * (j : ℤ)) := fun j hj => by
        have hw₀_lt := ((univP_mem_unitModPPow_iff hp).mp hw₀).1; have hj_lt := Finset.mem_range.mp hj
        have hlt_y : p * (w₀ + j * p ^ (M - 1)) + 1 < p ^ (M + 1) := by
          have h1 : w₀ + j * p ^ (M - 1) < p ^ M := by have := Nat.mul_le_mul_right (p ^ (M - 1)) hj_lt; nlinarith
          have := Nat.mul_le_mul_left p h1; rw [pow_succ, mul_comm (p ^ M) p]; have := hp.two_le; nlinarith
        rw [Nat.mod_eq_of_lt hlt_y]
        have hcong : p * (w₀ + j * p ^ (M - 1)) + 1 ≡ y₀ * (1 + p ^ M * (d * j)) [MOD p ^ (M + 1)] := by
          rw [show p * (w₀ + j * p ^ (M - 1)) + 1 = y₀ + p ^ M * j by dsimp only [y₀]; rw [← hpp]; ring,
              show y₀ * (1 + p ^ M * (d * j)) = y₀ + p ^ M * ((y₀ * d) * j) by ring]
          simpa [one_mul] using (((hd.mul_right j).symm.mul_left' (p ^ M)).of_dvd (dvd_mul_left (p ^ (M + 1)) (p ^ M))).add_left y₀
        rw [univP_chiPPow_mod_eq hp hp_odd hord (by omega) (univPL_ndvd_mul_add_one hp) hcong,
          univP_chiPPow_mul hp hp_odd hord (by omega) hy₀_nd (univP_ndvd_one_add hp (by omega))]
        congr 1; refine (chiPPow_one_add_lin hp hp_odd hord M (M + 1) 1 v (d * j) (by omega) (by omega) (by omega) (by simpa [Nat.add_sub_cancel] using hv)).trans ?_
        rw [show M + 1 - M = 1 by omega, pow_one]; congr 1; push_cast; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, eZ_geom_sum hp.pos,
        ite_eq_right fun hdp => univP_ndvd_mul hp (univP_inv_ndvd hp (by omega) hv) (univP_inv_ndvd hp (by omega) hd) (Int.natCast_dvd_natCast.mp hdp), mul_zero]
    simpa [δ_pullP, Complex.re_sum] using congrArg Complex.re hcsum
  let f : ℕ → ℝ := fun m' =>
    (if ((p ^ M : ℕ) : ℤ) ∣ 1 - (m' : ℤ) then (1 / 2 : ℝ) else if ((p ^ (M - 1) : ℕ) : ℤ) ∣ 1 - (m' : ℤ) then -(1 / (2 * ((p : ℝ) - 1))) else 0) +
    (if ((p ^ M : ℕ) : ℤ) ∣ -1 - (m' : ℤ) then (1 / 2 : ℝ) else if ((p ^ (M - 1) : ℕ) : ℤ) ∣ -1 - (m' : ℤ) then -(1 / (2 * ((p : ℝ) - 1))) else 0)
  have hspec : ∀ m' ∈ primModesPPow p (M + 1), syracusePreSpectrumP p M δ_pullP m' = (f m' : ℂ) := by
    intro m' _; rw [univPL_spec_unit hp (by omega) δ_pullP m']
    have hrew : ∑ w ∈ unitModPPow p M, (δ_pullP w : ℂ) * starRingEnd ℂ (chiPPow p (M + 1) m' (p * w + 1)) = (1 / 2 : ℂ) *
        ((∑ w ∈ unitModPPow p M, eZ ((p - 1) * p ^ M) ((1 - (m' : ℤ)) * (dlogPPow p (M + 1) (p * w + 1) : ℤ))) +
         (∑ w ∈ unitModPPow p M, eZ ((p - 1) * p ^ M) ((-1 - (m' : ℤ)) * (dlogPPow p (M + 1) (p * w + 1) : ℤ)))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun w hw => ?_
      dsimp only [δ_pullP]; rw [Nat.mod_eq_of_lt ((univP_mem_unitModPPow_iff hp).mp (univPL_lift_mem_unit hp hw)).1, chiPPow, chiPPow, Nat.add_sub_cancel]
      exact (univPL_eZ_re_mul_conj ((p - 1) * p ^ M) ((1 : ℕ) * (dlogPPow p (M + 1) (p * w + 1) : ℤ)) ((m' : ℤ) * (dlogPPow p (M + 1) (p * w + 1) : ℤ))).trans
        (congrArg ((1 / 2 : ℂ) * ·) (by
          rw [show ((1 : ℕ) : ℤ) * (dlogPPow p (M + 1) (p * w + 1) : ℤ) - (m' : ℤ) * (dlogPPow p (M + 1) (p * w + 1) : ℤ) = (1 - (m' : ℤ)) * (dlogPPow p (M + 1) (p * w + 1) : ℤ) by push_cast; ring,
              show -(((1 : ℕ) : ℤ) * (dlogPPow p (M + 1) (p * w + 1) : ℤ)) - (m' : ℤ) * (dlogPPow p (M + 1) (p * w + 1) : ℤ) = (-1 - (m' : ℤ)) * (dlogPPow p (M + 1) (p * w + 1) : ℤ) by push_cast; ring]))
    rw [hrew, univPL_sum_subHP_chi hp hp_odd hord M hM (1 - (m' : ℤ)), univPL_sum_subHP_chi hp hp_odd hord M hM (-1 - (m' : ℤ)),
      ← mul_assoc, mul_add, univPL_pullback_coeff hp hM (1 - (m' : ℤ)), univPL_pullback_coeff hp hM (-1 - (m' : ℤ))]; dsimp only [f]; push_cast; rfl
  have hnorm : ∀ q : ℕ, 0 < q → ∑ m' ∈ primModesPPow p (M + 1), ‖syracusePreSpectrumP p M δ_pullP m'‖ ^ q =
      2 * ((p : ℝ) - 1) * (1 / 2 : ℝ) ^ q + 2 * ((p : ℝ) - 1) ^ 2 * (1 / (2 * ((p : ℝ) - 1))) ^ q := fun q hq => by
    rw [Finset.sum_congr rfl fun m' hm' => by rw [hspec m' hm', Complex.norm_real, Real.norm_eq_abs]]
    exact univPL_pullback_moment hp hp_odd hM f (fun _ _ => rfl) q hq
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpm1_ne : ((p : ℝ) - 1) ≠ 0 := by
    have h1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  have hL2 : ∑ m' ∈ primModesPPow p (M + 1), ‖syracusePreSpectrumP p M δ_pullP m'‖ ^ 2 = (p : ℝ) / 2 := by rw [hnorm 2 (by decide)]; field_simp [hpm1_ne]; ring
  have hL4 : ∑ m' ∈ primModesPPow p (M + 1), ‖syracusePreSpectrumP p M δ_pullP m'‖ ^ 4 = (p : ℝ) * ((p : ℝ) ^ 2 - 3 * (p : ℝ) + 3) / (8 * ((p : ℝ) - 1) ^ 2) := by rw [hnorm 4 (by decide)]; field_simp [hpm1_ne]; ring
  have hA1_pos : 0 < affineAutocorrP p M δ_pullP 1 := by
    have hpa := (parseval_l2_and_plancherel_l4P hp hp_odd hord M hM δ_pullP hzfs).1; rw [hL2] at hpa
    have hc : 0 < (p : ℝ) ^ 2 / (((p - 1) * p ^ M : ℕ) : ℝ) := div_pos (by positivity) (by exact_mod_cast Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _))
    nlinarith
  exact ⟨hbd, hzfs, hA1_pos, hL2, hL4, by unfold kurtosisPre2P; rw [hL2, hL4]; push_cast; rw [Nat.cast_sub hp.pos, Nat.cast_one]; field_simp [hp_pos.ne', hpm1_ne]; ring⟩
end CollatzAnalytic
/- APAF Bioinformatics | SyracuseUniversalPlancherelBase.lean | Approved | 2026-12-31 -/
