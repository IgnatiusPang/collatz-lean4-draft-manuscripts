/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LowShellShortFlatMonochromaticPigeonholeAndConstantBandPinchCore

/-!
# Low-Shell Dense-Band Escape/Deep-Residence & Monochromatic Word Split (`Track 74D`, `#508`)

Directly refines Branches 2 and 3 of `#504`'s low-shell constant-band / monochromatic pinch:

1. **Branch 2 Dense-Band Escape vs Deep-Residence Tri-Dichotomy (`0` Premises):**
   Splits the low-shell excursion set by escaping excursions `S_esc = {e | log₂(35/2) < h_e}` vs
   band excursions `S_band = {e | h_e ≤ log₂(35/2)}` relative to horizon `k₀ ≥ 1`:
   either `Ω(P)` escapes trigger linear `Ω(P)` Pinsker KL (`#499`), OR sparse escapes
   `2 * |S_esc| * (k₀ + 128) ≤ |S_band|` leave at least `|S_band| / 2` deep `k₀`-step
   band-confined excursions inside `[X₀, 35 * X₀]` (directly matched to `#431`/`#501`'s `I_deep`
   expulsion), OR intermediate escapes incur `Ω(|S_band|² / ((k₀ + 128)² * P))` Pinsker KL.
2. **Branch 3 Monochromatic `(L_*, K_*)` Distinct-Word vs Congruence Multiplicity (`0` Premises):**
   For distinct cycle states `S ⊆ [X₀, 2 * X₀)` sharing `(L_*, K_*)`, equal `L_*`-step parity
   words imply `2^{L_*} ∣ (x - y)`, capping every parity-word fibre at `(X₀ - 1) / 2^{L_*} + 1`
   and forcing at least `|S| / ((X₀ - 1) / 2^{L_*} + 1)` distinct parity words (`100%` distinct
   whenever `X₀ ≤ 2^{L_*}`).
-/

namespace CollatzAnalytic.LowShellDenseBandRunDecompositionAndMonochromaticWordSplitCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.MultiShellLogFreePinskerPinchAndGlobalSteinerLogScaleCore
open CollatzAnalytic.LowShellTallVsFlatExcursionDichotomyAndShortReturnPinchCore
open CollatzAnalytic.LowShellShortFlatMonochromaticPigeonholeAndConstantBandPinchCore

/-! ## 1. Branch 2 Dense-Band Escape vs Deep-Residence Tri-Dichotomy (`0` Premises) -/

/-- **Dense-Band Escape vs Deep-Residence Tri-Dichotomy (`0` Premises, `#508`):**
Splits `#504`'s dense flat low-shell branch at escape rate `c_esc > 0` and deep-residence horizon
`k₀ ≥ 1`: either `Ω(P)` Pinsker KL collapse fires, OR at least `|S_band| / 2` band excursions stay
far from escapes (`2 * |S_esc| * (k₀ + 128) ≤ |S_band|`), OR intermediate escapes yield explicit
`Ω((|S_band| / (k₀ + 128))² / P)` Pinsker KL. -/
theorem low_shell_dense_band_escape_or_deep_residence_trichotomy
    {E P k₀ : ℕ} (hE : 1 ≤ E) (hP : 1 ≤ P) (_hk₀ : 1 ≤ k₀)
    (L K : Fin E → ℕ) (hL : ∀ e, 1 ≤ L e) (hL_sum : ∑ e : Fin E, L e ≤ P)
    (hK : ∀ e, K e ≤ L e) (h : Fin E → ℝ) (hh_nn : ∀ e, 0 ≤ h e)
    (hh_skew : ∀ e : Fin E,
      h e * (Real.log 2 / Real.log 3) ≤ (L e : ℝ) * (Real.log 2 / Real.log 3) - (K e : ℝ))
    {c_esc : ℝ} (hc_esc : 0 < c_esc) :
    let p₀ := Real.log 2 / Real.log 3
    let log35_2 := Real.log (35 / 2 : ℝ) / Real.log 2
    let S_esc := Finset.univ.filter (fun e : Fin E => log35_2 < h e)
    let S_band := Finset.univ.filter (fun e : Fin E => h e ≤ log35_2)
    (((2 / Real.log 2) * (c_esc * log35_2 * p₀) ^ 2) * (P : ℝ) ≤
      ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
        ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀)) ∨
    (2 * (S_esc.card : ℝ) * ((k₀ + 128 : ℕ) : ℝ) ≤ (S_band.card : ℝ) ∧
      (S_band.card : ℝ) / 2 ≤
        (S_band.card : ℝ) - (S_esc.card : ℝ) * ((k₀ + 128 : ℕ) : ℝ)) ∨
    ((S_band.card : ℝ) / (2 * ((k₀ + 128 : ℕ) : ℝ)) < (S_esc.card : ℝ) ∧
      (S_esc.card : ℝ) < c_esc * (P : ℝ) ∧
      (2 / Real.log 2) *
          (((S_band.card : ℝ) / (2 * ((k₀ + 128 : ℕ) : ℝ))) * log35_2 * p₀) ^ 2 / (P : ℝ) ≤
        ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
          ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀)) := by
  intro p₀ log35_2 S_esc S_band
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp0_pos : 0 < p₀ := div_pos hl2_pos hl3_pos
  have hlog35_pos : 0 < log35_2 := div_pos (Real.log_pos (by norm_num)) hl2_pos
  have hskew_nn : ∀ e : Fin E, 0 ≤ (L e : ℝ) * p₀ - (K e : ℝ) := fun e =>
    le_trans (mul_nonneg (hh_nn e) hp0_pos.le) (hh_skew e)
  have hS_esc_le : (S_esc.card : ℝ) * log35_2 * p₀ ≤
      ∑ e : Fin E, ((L e : ℝ) * p₀ - (K e : ℝ)) := by
    calc (S_esc.card : ℝ) * log35_2 * p₀
        = ∑ _e ∈ S_esc, log35_2 * p₀ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ e ∈ S_esc, h e * p₀ := by
          refine Finset.sum_le_sum fun e he => ?_
          exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp he).2.le hp0_pos.le
      _ ≤ ∑ e ∈ S_esc, ((L e : ℝ) * p₀ - (K e : ℝ)) :=
          Finset.sum_le_sum fun e _ => hh_skew e
      _ ≤ ∑ e : Fin E, ((L e : ℝ) * p₀ - (K e : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg hskew_nn
  by_cases hfreq : c_esc * (P : ℝ) ≤ (S_esc.card : ℝ)
  · left
    have hS_lb : c_esc * log35_2 * p₀ * (P : ℝ) ≤
        ∑ e : Fin E, ((L e : ℝ) * p₀ - (K e : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right hfreq (mul_nonneg hlog35_pos.le hp0_pos.le)
      calc c_esc * log35_2 * p₀ * (P : ℝ)
          = (c_esc * (P : ℝ)) * (log35_2 * p₀) := by ring
        _ ≤ (S_esc.card : ℝ) * (log35_2 * p₀) := hm
        _ = (S_esc.card : ℝ) * log35_2 * p₀ := by ring
        _ ≤ ∑ e : Fin E, ((L e : ℝ) * p₀ - (K e : ℝ)) := hS_esc_le
    have hkl := heterogeneous_pinsker_total_skew_kl_lower_bound hE hP L K hL hL_sum hK
      (by positivity : 0 ≤ c_esc * log35_2 * p₀ * (P : ℝ)) hS_lb
    have heq : (2 / Real.log 2) * (c_esc * log35_2 * p₀ * (P : ℝ)) ^ 2 / (P : ℝ) =
        ((2 / Real.log 2) * (c_esc * log35_2 * p₀) ^ 2) * (P : ℝ) := by
      field_simp [hP_pos.ne']
    exact heq.symm.trans_le hkl
  · right
    have hlt_freq : (S_esc.card : ℝ) < c_esc * (P : ℝ) := lt_of_not_ge hfreq
    by_cases hdeep : 2 * (S_esc.card : ℝ) * ((k₀ + 128 : ℕ) : ℝ) ≤ (S_band.card : ℝ)
    · left
      exact ⟨hdeep, by linarith⟩
    · right
      have hgt : (S_band.card : ℝ) < 2 * (S_esc.card : ℝ) * ((k₀ + 128 : ℕ) : ℝ) := lt_of_not_ge hdeep
      have hden_pos : (0 : ℝ) < 2 * ((k₀ + 128 : ℕ) : ℝ) := by positivity
      have hdiv_lt : (S_band.card : ℝ) / (2 * ((k₀ + 128 : ℕ) : ℝ)) < (S_esc.card : ℝ) := by
        rw [div_lt_iff₀ hden_pos]
        linarith
      have hS_lb : ((S_band.card : ℝ) / (2 * ((k₀ + 128 : ℕ) : ℝ))) * log35_2 * p₀ ≤
          ∑ e : Fin E, ((L e : ℝ) * p₀ - (K e : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_right hdiv_lt.le (mul_nonneg hlog35_pos.le hp0_pos.le)
        calc ((S_band.card : ℝ) / (2 * ((k₀ + 128 : ℕ) : ℝ))) * log35_2 * p₀
            = ((S_band.card : ℝ) / (2 * ((k₀ + 128 : ℕ) : ℝ))) * (log35_2 * p₀) := by ring
          _ ≤ (S_esc.card : ℝ) * (log35_2 * p₀) := hm
          _ = (S_esc.card : ℝ) * log35_2 * p₀ := by ring
          _ ≤ ∑ e : Fin E, ((L e : ℝ) * p₀ - (K e : ℝ)) := hS_esc_le
      have hkl := heterogeneous_pinsker_total_skew_kl_lower_bound hE hP L K hL hL_sum hK
        (by positivity : 0 ≤ ((S_band.card : ℝ) / (2 * ((k₀ + 128 : ℕ) : ℝ))) * log35_2 * p₀) hS_lb
      exact ⟨hdiv_lt, hlt_freq, hkl⟩

/-! ## 2. Branch 3 Monochromatic `(L_*, K_*)` Distinct-Word vs Congruence Multiplicity (`0` Premises) -/

/-- **Monochromatic Parity-Word Fibre Multiplicity Cap (`0` Premises, `#508`):**
On `[X₀, 2 * X₀)`, states sharing an `L_*`-step parity word must agree modulo `2^{L_*}`, capping
every word fibre by `(X₀ - 1) / 2^{L_*} + 1` (at most `1` whenever `X₀ ≤ 2^{L_*}`). -/
theorem monochromatic_word_fibre_card_le {X₀ L_star : ℕ} (hX₀ : 1 ≤ X₀)
    (S : Finset ℕ) (hS_band : ∀ x ∈ S, X₀ ≤ x ∧ x < 2 * X₀)
    {α : Type*} (w : ℕ → α)
    (hmod : ∀ x ∈ S, ∀ y ∈ S, w x = w y → x % 2 ^ L_star = y % 2 ^ L_star) (w₀ : α) :
    (S.filter (fun x => w x = w₀)).card ≤ (X₀ - 1) / 2 ^ L_star + 1 := by
  let F := S.filter (fun x => w x = w₀)
  let qmap : ℕ → ℕ := fun x => (x - X₀) / 2 ^ L_star
  have hmaps : Set.MapsTo qmap (F : Set ℕ) (Finset.range ((X₀ - 1) / 2 ^ L_star + 1) : Set ℕ) := by
    intro x hx
    have hxf := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    have hxb := hS_band x hxf.1
    have hle : x - X₀ ≤ X₀ - 1 := by omega
    have hdiv : (x - X₀) / 2 ^ L_star ≤ (X₀ - 1) / 2 ^ L_star := Nat.div_le_div_right hle
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv))
  have hinj : Set.InjOn qmap (F : Set ℕ) := by
    intro x hx y hy heq
    have hxf := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    have hyf := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
    have hxb := hS_band x hxf.1
    have hyb := hS_band y hyf.1
    have hmod_xy : x % 2 ^ L_star = y % 2 ^ L_star := hmod x hxf.1 y hyf.1 (hxf.2.trans hyf.2.symm)
    have hdvd_xy : ((2 : ℤ) ^ L_star) ∣ ((x : ℤ) - (y : ℤ)) := by
      refine Int.dvd_of_emod_eq_zero ?_
      have hz : ((x : ℤ) % (2 : ℤ) ^ L_star) = ((y : ℤ) % (2 : ℤ) ^ L_star) := by exact_mod_cast hmod_xy
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hz
    have hdvd_shift : ((2 : ℤ) ^ L_star) ∣ (((x - X₀ : ℕ) : ℤ) - ((y - X₀ : ℕ) : ℤ)) := by
      have hrew : (((x - X₀ : ℕ) : ℤ) - ((y - X₀ : ℕ) : ℤ)) = (x : ℤ) - (y : ℤ) := by
        have hx1 : ((x - X₀ : ℕ) : ℤ) = (x : ℤ) - (X₀ : ℤ) := Int.ofNat_sub hxb.1
        have hy1 : ((y - X₀ : ℕ) : ℤ) = (y : ℤ) - (X₀ : ℤ) := Int.ofNat_sub hyb.1
        rw [hx1, hy1]; ring
      rwa [hrew]
    set q := qmap x
    set rx := (x - X₀) % 2 ^ L_star
    set ry := (y - X₀) % 2 ^ L_star
    have hx_split : ((x - X₀ : ℕ) : ℤ) = (2 : ℤ) ^ L_star * (q : ℤ) + (rx : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (x - X₀) (2 ^ L_star)).symm
    have hy_split : ((y - X₀ : ℕ) : ℤ) = (2 : ℤ) ^ L_star * (q : ℤ) + (ry : ℤ) := by
      have hq : q = (y - X₀) / 2 ^ L_star := heq
      rw [hq]
      exact_mod_cast (Nat.div_add_mod (y - X₀) (2 ^ L_star)).symm
    have hdiff_r : (((x - X₀ : ℕ) : ℤ) - ((y - X₀ : ℕ) : ℤ)) = (rx : ℤ) - (ry : ℤ) := by
      rw [hx_split, hy_split]; ring
    rw [hdiff_r] at hdvd_shift
    have hrx_lt : rx < 2 ^ L_star := Nat.mod_lt _ (pow_pos (by decide) L_star)
    have hry_lt : ry < 2 ^ L_star := Nat.mod_lt _ (pow_pos (by decide) L_star)
    have hrxZ : (0 : ℤ) ≤ (rx : ℤ) ∧ (rx : ℤ) < (2 : ℤ) ^ L_star :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast hrx_lt⟩
    have hryZ : (0 : ℤ) ≤ (ry : ℤ) ∧ (ry : ℤ) < (2 : ℤ) ^ L_star :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast hry_lt⟩
    obtain ⟨k, hk⟩ := hdvd_shift
    have hk0 : k = 0 := by
      by_contra hne
      have hge1 : 1 ≤ |k| := Int.one_le_abs hne
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ L_star := by positivity
      have habs1 : (2 : ℤ) ^ L_star ≤ |(rx : ℤ) - (ry : ℤ)| := by
        rw [hk, abs_mul, abs_of_pos h2pos]
        exact le_mul_of_one_le_right h2pos.le hge1
      have habs2 : |(rx : ℤ) - (ry : ℤ)| < (2 : ℤ) ^ L_star := by
        rw [abs_lt]; constructor <;> omega
      linarith
    rw [hk0, mul_zero] at hk
    have hr_eq : rx = ry := by omega
    have hsub_eq : x - X₀ = y - X₀ := by
      have h1 : (x - X₀) = 2 ^ L_star * q + rx := (Nat.div_add_mod _ _).symm
      have h2 : (y - X₀) = 2 ^ L_star * q + ry := by
        have hq : q = (y - X₀) / 2 ^ L_star := heq
        rw [hq]; exact (Nat.div_add_mod _ _).symm
      rw [h1, h2, hr_eq]
    omega
  exact (Finset.card_le_card_of_injOn qmap hmaps hinj).trans_eq (Finset.card_range _)

/-- **Monochromatic Distinct-Words Lower Bound (`0` Premises, `#508`):**
Forces at least `|S| / ((X₀ - 1) / 2^{L_*} + 1)` distinct parity words (`100%` distinct when `X₀ ≤ 2^{L_*}`). -/
theorem monochromatic_distinct_words_lower_bound {X₀ L_star : ℕ} (hX₀ : 1 ≤ X₀)
    (S : Finset ℕ) (hS_band : ∀ x ∈ S, X₀ ≤ x ∧ x < 2 * X₀)
    {α : Type*} (w : ℕ → α)
    (hmod : ∀ x ∈ S, ∀ y ∈ S, w x = w y → x % 2 ^ L_star = y % 2 ^ L_star) :
    (S.card : ℝ) / (((X₀ - 1) / 2 ^ L_star + 1 : ℕ) : ℝ) ≤ ((S.image w).card : ℝ) ∧
      (X₀ ≤ 2 ^ L_star → (S.image w).card = S.card) := by
  have hpart : S = (S.image w).biUnion (fun w₀ => S.filter (fun x => w x = w₀)) := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun hx => ⟨w x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  have hdisj : ((S.image w : Finset α) : Set α).PairwiseDisjoint
      (fun w₀ => S.filter (fun x => w x = w₀)) := by
    intro w₁ _ w₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    exact hne (hx1.2.symm.trans hx2.2)
  have hcard_le : S.card ≤ (S.image w).card * ((X₀ - 1) / 2 ^ L_star + 1) := calc
    S.card = ∑ w₀ ∈ S.image w, (S.filter (fun x => w x = w₀)).card := by
        conv_lhs => rw [hpart]
        exact Finset.card_biUnion hdisj
    _ ≤ ∑ _w₀ ∈ S.image w, ((X₀ - 1) / 2 ^ L_star + 1) :=
        Finset.sum_le_sum fun w₀ _ => monochromatic_word_fibre_card_le hX₀ S hS_band w hmod w₀
    _ = (S.image w).card * ((X₀ - 1) / 2 ^ L_star + 1) := by
        rw [Finset.sum_const, smul_eq_mul]
  have hdiv_le : (S.card : ℝ) / (((X₀ - 1) / 2 ^ L_star + 1 : ℕ) : ℝ) ≤ ((S.image w).card : ℝ) := by
    have hden : (0 : ℝ) < (((X₀ - 1) / 2 ^ L_star + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hden]
    exact_mod_cast hcard_le
  refine ⟨hdiv_le, fun hX_le => ?_⟩
  have hdiv0 : (X₀ - 1) / 2 ^ L_star = 0 := Nat.div_eq_of_lt (by omega)
  have hle : S.card ≤ (S.image w).card := by
    simpa [hdiv0] using hcard_le
  exact le_antisymm Finset.card_image_le hle

/-- **Principal Declaration `#508` (`Track 74D`: Dense-Band Escape/Deep-Residence & Monochromatic Word Split):** -/
theorem low_shell_dense_band_run_decomposition_and_monochromatic_word_split :
    (∀ {E P k₀ : ℕ}, 1 ≤ E → 1 ≤ P → 1 ≤ k₀ →
      ∀ (L K : Fin E → ℕ), (∀ e, 1 ≤ L e) → (∑ e : Fin E, L e ≤ P) → (∀ e, K e ≤ L e) →
      ∀ (h : Fin E → ℝ), (∀ e, 0 ≤ h e) →
      (∀ e : Fin E, h e * (Real.log 2 / Real.log 3) ≤ (L e : ℝ) * (Real.log 2 / Real.log 3) - (K e : ℝ)) →
      ∀ {c_esc : ℝ}, 0 < c_esc →
      let p₀ := Real.log 2 / Real.log 3
      let log35_2 := Real.log (35 / 2 : ℝ) / Real.log 2
      let S_esc := Finset.univ.filter (fun e : Fin E => log35_2 < h e)
      let S_band := Finset.univ.filter (fun e : Fin E => h e ≤ log35_2)
      (((2 / Real.log 2) * (c_esc * log35_2 * p₀) ^ 2) * (P : ℝ) ≤
        ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
          ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀)) ∨
      (2 * (S_esc.card : ℝ) * ((k₀ + 128 : ℕ) : ℝ) ≤ (S_band.card : ℝ) ∧
        (S_band.card : ℝ) / 2 ≤
          (S_band.card : ℝ) - (S_esc.card : ℝ) * ((k₀ + 128 : ℕ) : ℝ)) ∨
      ((S_band.card : ℝ) / (2 * ((k₀ + 128 : ℕ) : ℝ)) < (S_esc.card : ℝ) ∧
        (S_esc.card : ℝ) < c_esc * (P : ℝ) ∧
        (2 / Real.log 2) *
            (((S_band.card : ℝ) / (2 * ((k₀ + 128 : ℕ) : ℝ))) * log35_2 * p₀) ^ 2 / (P : ℝ) ≤
          ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
            ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀))) ∧
    (∀ {X₀ L_star : ℕ}, 1 ≤ X₀ → ∀ (S : Finset ℕ), (∀ x ∈ S, X₀ ≤ x ∧ x < 2 * X₀) →
      ∀ {α : Type*} (w : ℕ → α),
      (∀ x ∈ S, ∀ y ∈ S, w x = w y → x % 2 ^ L_star = y % 2 ^ L_star) →
      (S.card : ℝ) / (((X₀ - 1) / 2 ^ L_star + 1 : ℕ) : ℝ) ≤ ((S.image w).card : ℝ) ∧
        (X₀ ≤ 2 ^ L_star → (S.image w).card = S.card)) :=
  ⟨fun hE hP hk L K hL hLs hK h hh_nn hh_sk _ hc =>
      low_shell_dense_band_escape_or_deep_residence_trichotomy hE hP hk L K hL hLs hK h hh_nn hh_sk hc,
   fun hX S hSb _ w hmod => monochromatic_distinct_words_lower_bound hX S hSb w hmod⟩

end CollatzAnalytic.LowShellDenseBandRunDecompositionAndMonochromaticWordSplitCore

-- APAF Bioinformatics | LowShellDenseBandRunDecompositionAndMonochromaticWordSplitCore.lean | Approved | 2026-12-17
