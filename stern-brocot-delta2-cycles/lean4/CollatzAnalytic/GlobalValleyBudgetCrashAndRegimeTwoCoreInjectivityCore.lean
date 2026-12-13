/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GlobalValleyTransitivityAndBudgetCore

/-!
# Regime-2 Core Injectivity, Growing-`D_W` Finiteness, & `F2` Contrast (`Track 44C-II`)

Completes Track 44C on top of `GlobalValleyTransitivityAndBudgetCore`:

1. **`repeated_sixFree_core_forces_poly_xmin_and_regime_two_injectivity`:**
   Uses `same_sixFree_core_arc_two_log_pinch` across the single `nextV`-cycle to show that ANY
   repeated `{2, 3}`-free valley core forces `M_lo < C₉ * V.card * (2 * P)^9` (assuming
   `2 * V.card ≤ M_lo`); contrapositively, in Regime 2 (`max (2 * V.card) ⌈C₉ * V.card * (2 * P)^9⌉ ≤ M_lo`),
   every valley carries a **distinct** `{2, 3}`-free core (`D_W = V.card`).
2. **`growing_core_diversity_effective_finiteness`:**
   Proves the linear-times-exponential `D_W` cap `Nat.log 2 (x_max + 1) < A_grow * (D_W + 1) * 2^D_W`
   over the entire cycle `Fin m`.
3. **`f2_3x_plus_13_dw_lt_v_contrast_witness`:**
   Constructs the certified `F2` (`3x + 13`, `m = 15`, `∀ t, 13 < x t`) cycle exhibiting
   `V.card = 5` and repeated core `1` (`u_0 = 9, u_4 = 3`), yielding `D_W = 4 < 5` with `x_min = 131`.
-/

namespace CollatzAnalytic.GlobalValleyBudgetCrashAndRegimeTwoCoreInjectivityCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ExactDualRValleyIdentityAndMersenneExtinctionCore
open CollatzAnalytic.ValleyCoreCouplingAndAllRSixFreeFinitenessCore
open CollatzAnalytic.MultiValleyCoreDiversityFinitenessAndThreeAdicLTECore
open CollatzAnalytic.GlobalValleyTransitivityAndBudgetCore

/-! ## 1. Repeated-Core Pinch & Regime-2 Core Injectivity -/

/-- **Repeated-Core Pinch & Regime-2 Core Injectivity (`Track 44C`):** -/
theorem repeated_sixFree_core_forces_poly_xmin_and_regime_two_injectivity
    {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a)
    (hgt : ∀ t : Fin m, 1 < x t) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    let C₉ := linear_form_two_log_kappa9_unconditional.choose
    ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
      Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
      (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
        x v + 1 = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + 1 = 3 ^ h v * u v) ∧
      (∀ M_lo : ℕ, (∀ t : Fin m, M_lo ≤ x t) → 2 * V.card ≤ M_lo →
        ((∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧ threeFreeNat (u v₁) = threeFreeNat (u v₂)) →
          (M_lo : ℝ) < C₉ * (V.card : ℝ) * (2 * (P : ℝ)) ^ 9) ∧
        (C₉ * (V.card : ℝ) * (2 * (P : ℝ)) ^ 9 ≤ (M_lo : ℝ) →
          Set.InjOn (fun v => threeFreeNat (u v)) (V : Set (Fin m)) ∧
          (V.image (fun v => threeFreeNat (u v))).card = V.card)) := by
  intro hm V P C₉
  rcases exact_valley_to_valley_coupling_and_dual_harmonic_pinch x a hp hgt with
    ⟨h, d, u, nextV, hbij, hneV, hsum_h, hsum_hd, hv_coupl, _, _, _⟩
  have hcoup : ∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
      x v + 1 = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + 1 = 3 ^ h v * u v := fun v hv => by
    have hs := hv_coupl v hv
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩
  have htrans := gvbc_nextV_transitive_and_distinct x a hp hgt h d u nextV hbij hneV hcoup
  refine ⟨h, d, u, nextV, hbij, hcoup, fun M_lo hMlo h2V => ?_⟩
  have hrep : (∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧ threeFreeNat (u v₁) = threeFreeNat (u v₂)) →
      (M_lo : ℝ) < C₉ * (V.card : ℝ) * (2 * (P : ℝ)) ^ 9 := by
    rintro ⟨v₁, hv₁, v₂, hv₂, hne12, hW⟩
    rcases htrans.2.2 v₁ hv₁ v₂ hv₂ hne12 with ⟨ℓ, hℓ1, hℓ_lt, hℓ_eq⟩
    have hℓ_ltV : ℓ < V.card := hℓ_lt
    have h2ℓ : 2 * ℓ ≤ M_lo := by omega
    have hW' : threeFreeNat (u (nextV^[ℓ] v₁)) = threeFreeNat (u v₁) := by rw [hℓ_eq, hW]
    have hpinch := same_sixFree_core_arc_two_log_pinch x hgt V h d u nextV hbij hcoup
      hv₁ hℓ1 h2ℓ (fun t _ => hMlo _) hW'
    have hC₉_pos : 0 < C₉ := linear_form_two_log_kappa9_unconditional.choose_spec.2.1
    have hinj_y : Set.InjOn (fun t => nextV^[t] v₁) (Finset.range ℓ : Set ℕ) :=
      (htrans.2.1 v₁ hv₁).mono fun t ht =>
        Finset.mem_coe.mpr (Finset.mem_range.mpr ((Finset.mem_range.mp (Finset.mem_coe.mp ht)).trans hℓ_ltV))
    have hmem_v1 : ∀ t : ℕ, nextV^[t] v₁ ∈ V := fun t => by
      induction t with
      | zero => exact hv₁
      | succ s ihs => rw [Function.iterate_succ_apply']; exact hbij.1 ihs
    have himg_sub : (Finset.range ℓ).image (fun t => nextV^[t] v₁) ⊆ V := fun w hw => by
      rcases Finset.mem_image.mp hw with ⟨t, _, rfl⟩; exact hmem_v1 t
    have hHD_le : (∑ t ∈ Finset.range ℓ, h (nextV^[t] v₁)) +
        ∑ t ∈ Finset.range ℓ, d (nextV^[t] v₁) ≤ P := calc
      (∑ t ∈ Finset.range ℓ, h (nextV^[t] v₁)) + ∑ t ∈ Finset.range ℓ, d (nextV^[t] v₁)
          = ∑ t ∈ Finset.range ℓ, (h (nextV^[t] v₁) + d (nextV^[t] v₁)) :=
              Finset.sum_add_distrib.symm
      _ = ∑ w ∈ (Finset.range ℓ).image (fun t => nextV^[t] v₁), (h w + d w) :=
              (Finset.sum_image (f := fun w => h w + d w) fun i hi j hj heq =>
                hinj_y (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) heq).symm
      _ ≤ ∑ w ∈ V, (h w + d w) := Finset.sum_le_sum_of_subset himg_sub
      _ = P := hsum_hd
    have hyℓ_mem : nextV^[ℓ] v₁ ∈ V := by rw [hℓ_eq]; exact hv₂
    have hhℓ_le : h (nextV^[ℓ] v₁) ≤ P := by
      have h1 : h (nextV^[ℓ] v₁) ≤ ∑ w ∈ V, h w :=
        Finset.single_le_sum (f := fun w => h w) (fun _ _ => Nat.zero_le _) hyℓ_mem
      have h2 : ∑ w ∈ V, h w ≤ ∑ w ∈ V, (h w + d w) :=
        Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _
      exact h1.trans (h2.trans_eq hsum_hd)
    let H := ∑ t ∈ Finset.range ℓ, h (nextV^[t] v₁)
    let D := ∑ t ∈ Finset.range ℓ, d (nextV^[t] v₁)
    let A := H + D + h (nextV^[ℓ] v₁) - h (nextV^[0] v₁)
    have hA_le : A ≤ 2 * P := by dsimp [A]; omega
    have hℓ_leR : (ℓ : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hℓ_ltV.le
    have hA_leR : (A : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast hA_le
    have hpow_le : (A : ℝ) ^ 9 ≤ (2 * (P : ℝ)) ^ 9 := pow_le_pow_left₀ (Nat.cast_nonneg A) hA_leR 9
    have hP9_nn : 0 ≤ (2 * (P : ℝ)) ^ 9 := by positivity
    have hrhs_le : C₉ * (ℓ : ℝ) * (A : ℝ) ^ 9 ≤ C₉ * (V.card : ℝ) * (2 * (P : ℝ)) ^ 9 := by
      calc C₉ * (ℓ : ℝ) * (A : ℝ) ^ 9
          ≤ C₉ * (ℓ : ℝ) * (2 * (P : ℝ)) ^ 9 :=
              mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hC₉_pos.le (Nat.cast_nonneg _))
        _ ≤ C₉ * (V.card : ℝ) * (2 * (P : ℝ)) ^ 9 := by
              rw [mul_assoc, mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hℓ_leR hP9_nn) hC₉_pos.le
    exact hpinch.trans_le hrhs_le
  refine ⟨hrep, fun hge => ?_⟩
  have hinj : Set.InjOn (fun v => threeFreeNat (u v)) (V : Set (Fin m)) := by
    intro v₁ hv₁ v₂ hv₂ hW
    by_contra hne12
    have hlt := hrep ⟨v₁, Finset.mem_coe.mp hv₁, v₂, Finset.mem_coe.mp hv₂, hne12, hW⟩
    linarith only [hge, hlt]
  exact ⟨hinj, Finset.card_image_of_injOn hinj⟩

/-! ## 2. Linear-Times-Exponential Growing-`D_W` Effective Finiteness -/

private lemma gvbc_n_pow_19_le_two_pow_half : ∀ n : ℕ, 400 ≤ n → 2 * n ^ 38 ≤ 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
      have h1 : (400 : ℕ) ≤ 2 ^ 9 := by decide
      have h2 : 2 * (400 : ℕ) ^ 38 ≤ 2 * (2 ^ 9) ^ 38 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h1 38)
      have h3 : 2 * (2 ^ 9) ^ 38 = 2 ^ (1 + 9 * 38) := by
        rw [← pow_mul, ← pow_succ', add_comm]
      exact h2.trans (h3 ▸ Nat.pow_le_pow_right (by decide) (by decide : 1 + 9 * 38 ≤ 400))
  | succ k hk ih =>
      have hkR : (400 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hfrac : ((k : ℝ) + 1) / (k : ℝ) ≤ (401 / 400 : ℝ) := by
        rw [div_le_div_iff₀ (by linarith only [hkR]) (by norm_num)]
        linarith only [hkR]
      have hpow : (((k : ℝ) + 1) / (k : ℝ)) ^ 38 ≤ (401 / 400 : ℝ) ^ 38 :=
        pow_le_pow_left₀ (by positivity) hfrac 38
      have h401 : (401 / 400 : ℝ) ^ 38 ≤ 2 := by norm_num
      rw [div_pow, div_le_iff₀ (by positivity)] at hpow
      have hstepN : (k + 1) ^ 38 ≤ 2 * k ^ 38 := by
        exact_mod_cast hpow.trans (mul_le_mul_of_nonneg_right h401 (by positivity))
      calc 2 * (k + 1) ^ 38 ≤ 2 * (2 * k ^ 38) := Nat.mul_le_mul_left 2 hstepN
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by rw [pow_succ']

/-- **Linear-Times-Exponential Growing-`D_W` Effective Finiteness (`Track 44C`):** -/
theorem growing_core_diversity_effective_finiteness :
    ∃ A_grow : ℕ, 1 ≤ A_grow ∧
      ∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a)
        (_hgt : ∀ t : Fin m, 1 < x t),
        let hm := hp.2.2.2.1
        let V := cycleValleys hm a
        ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
          (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
            x v + 1 = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + 1 = 3 ^ h v * u v) ∧
          let D_W := (V.image (fun v => threeFreeNat (u v))).card
          ∀ x_max : ℕ, (∃ t₀ : Fin m, x t₀ = x_max ∧ ∀ t : Fin m, x t ≤ x_max) →
            Nat.log 2 (x_max + 1) < A_grow * (D_W + 1) * 2 ^ D_W := by
  let C₉ := linear_form_two_log_kappa9_unconditional.choose
  let C₉_nat := Nat.ceil C₉ + 1
  let B₀ := max 400 (2 * (Nat.log 2 C₉_nat + 30))
  let A_grow := 2 * (30 + B₀ + 2) + 1
  refine ⟨A_grow, by omega, fun {m} x a hp hgt => ?_⟩
  let hm := hp.2.2.2.1
  let V := cycleValleys hm a
  rcases exact_valley_two_adic_factorisation_and_peak_coupling x a hp hgt with
    ⟨h, d, u, nextV, hbij, hneV, _, _, hv_all, _, _, ⟨v_max, hvmax_mem, hvmax_le, _⟩⟩
  have hcoup : ∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
      x v + 1 = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + 1 = 3 ^ h v * u v := fun v hv => by
    have hs := hv_all v hv
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩
  refine ⟨h, d, u, nextV, hcoup, fun x_max hx_max => ?_⟩
  let D_W := (V.image (fun v => threeFreeNat (u v))).card
  have hDW1 : 1 ≤ D_W :=
    Finset.Nonempty.card_pos ⟨_, Finset.mem_image_of_mem _ hvmax_mem⟩
  let M_max := x v_max
  let K := Nat.log 2 (M_max + 1) + 1
  let Q := (K - 1) / (2 ^ D_W)
  have hQ_lt : Q < 30 * D_W + B₀ := by
    by_contra hQ_ge
    have hQ_ge' : 30 * D_W + B₀ ≤ Q := Nat.le_of_not_lt hQ_ge
    have hpre : ∀ t : ℕ, ∀ v ∈ V, ∃ w ∈ V, nextV^[t] w = v := fun t v hv => by
      induction t generalizing v with
      | zero => exact ⟨v, hv, rfl⟩
      | succ t ih =>
          rcases hbij.2.2 hv with ⟨w', hw', hw'_eq⟩
          rcases ih w' hw' with ⟨w, hw, hw_eq⟩
          exact ⟨w, hw, by rw [Function.iterate_succ_apply', hw_eq, hw'_eq]⟩
    obtain ⟨w₀, hw₀_mem, hw₀_end⟩ := hpre D_W v_max hvmax_mem
    let w : ℕ → Fin m := fun t => nextV^[t] w₀
    have hw_mem : ∀ t : ℕ, w t ∈ V := fun t => by
      induction t with
      | zero => exact hw₀_mem
      | succ s ihs => rw [show w (s + 1) = nextV (w s) from Function.iterate_succ_apply' nextV s w₀]; exact hbij.1 ihs
    have hlt_card : D_W < (Finset.range (D_W + 1)).card := by rw [Finset.card_range]; omega
    obtain ⟨i, hi, j, hj, hij_ne, hW_eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card
      (fun t _ => Finset.mem_image_of_mem _ (hw_mem t))
    rw [Finset.mem_range] at hi hj
    obtain ⟨i', j', hij_lt, hj'_le, hW_eq'⟩ :
        ∃ i' j' : ℕ, i' < j' ∧ j' ≤ D_W ∧ threeFreeNat (u (w i')) = threeFreeNat (u (w j')) := by
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt_ij
      · exact ⟨i, j, hlt, by omega, hW_eq⟩
      · exact ⟨j, i, hgt_ij, by omega, hW_eq.symm⟩
    let ℓ := j' - i'
    have hℓ1 : 1 ≤ ℓ := by omega
    have hℓ_DW : ℓ ≤ D_W := by omega
    have hiter_add : ∀ t : ℕ, nextV^[t] (w i') = w (i' + t) := fun t => by
      dsimp [w]; rw [← Function.iterate_add_apply, Nat.add_comm t i']
    have hW_arc : threeFreeNat (u (nextV^[ℓ] (w i'))) = threeFreeNat (u (w i')) := by
      rw [hiter_add ℓ, show i' + ℓ = j' by omega]; exact hW_eq'.symm
    have hstep_sq : ∀ t : ℕ, ∀ v ∈ V, x (nextV^[t] v) + 1 ≤ (x v + 1) ^ (2 ^ t) := fun t v hv => by
      induction t with
      | zero => simp
      | succ s ih =>
          have hsV : nextV^[s] v ∈ V := by
            clear ih
            induction s with
            | zero => exact hv
            | succ r ihr => rw [Function.iterate_succ_apply']; exact hbij.1 ihr
          have h1 := hcoup (nextV^[s] v) hsV
          have hnxt : x (nextV (nextV^[s] v)) + 1 ≤ (x (nextV^[s] v) + 1) ^ 2 := by
            have h32 : 3 ^ h (nextV^[s] v) ≤ (2 ^ h (nextV^[s] v)) ^ 2 := by
              rw [← pow_mul, mul_comm _ 2, pow_mul]; exact Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) _
            have hx_nxt := hgt (nextV (nextV^[s] v))
            have h2d : 2 ≤ 2 ^ d (nextV^[s] v) := le_trans (by decide : 2 ≤ 2 ^ 1)
              (Nat.pow_le_pow_right (by decide) h1.2.1)
            have hlt_mul : 2 * x (nextV (nextV^[s] v)) ≤
                2 ^ d (nextV^[s] v) * x (nextV (nextV^[s] v)) := Nat.mul_le_mul_right _ h2d
            have h2d_eq : 2 ^ d (nextV^[s] v) * x (nextV (nextV^[s] v)) + 1 =
                3 ^ h (nextV^[s] v) * u (nextV^[s] v) := h1.2.2.2.2.2
            have hsq : 3 ^ h (nextV^[s] v) * u (nextV^[s] v) ≤ (x (nextV^[s] v) + 1) ^ 2 := by
              have hu2 : u (nextV^[s] v) ≤ (u (nextV^[s] v)) ^ 2 := by nlinarith only [h1.2.2.1]
              calc 3 ^ h (nextV^[s] v) * u (nextV^[s] v)
                  ≤ (2 ^ h (nextV^[s] v)) ^ 2 * (u (nextV^[s] v)) ^ 2 := Nat.mul_le_mul h32 hu2
                _ = (2 ^ h (nextV^[s] v) * u (nextV^[s] v)) ^ 2 := by ring
                _ = (x (nextV^[s] v) + 1) ^ 2 := by rw [← h1.2.2.2.2.1]
            omega
          rw [Function.iterate_succ_apply']
          calc x (nextV (nextV^[s] v)) + 1 ≤ (x (nextV^[s] v) + 1) ^ 2 := hnxt
            _ ≤ ((x v + 1) ^ (2 ^ s)) ^ 2 := Nat.pow_le_pow_left ih 2
            _ = (x v + 1) ^ (2 ^ (s + 1)) := by rw [← pow_mul, pow_succ]
    have hMlo_arc : ∀ t : ℕ, t < ℓ → 2 ^ Q - 1 ≤ x (nextV^[t + 1] (w i')) := fun t ht => by
      rw [hiter_add (t + 1)]
      have hsub : i' + (t + 1) ≤ D_W := by omega
      have hiter_end : nextV^[D_W - (i' + (t + 1))] (w (i' + (t + 1))) = v_max := by
        dsimp [w]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hsub]; exact hw₀_end
      have hup : M_max + 1 ≤ (x (w (i' + (t + 1))) + 1) ^ (2 ^ D_W) := by
        have h1 := hstep_sq (D_W - (i' + (t + 1))) (w (i' + (t + 1))) (hw_mem _)
        rw [hiter_end] at h1
        exact h1.trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
      have h2Q_pow : (2 ^ Q) ^ (2 ^ D_W) ≤ M_max + 1 := by
        rw [← pow_mul]
        have hmul : Q * 2 ^ D_W ≤ K - 1 := by rw [mul_comm]; exact Nat.mul_div_le (K - 1) (2 ^ D_W)
        have hK1 : 2 ^ (K - 1) ≤ M_max + 1 := by
          dsimp [K]; simpa using Nat.pow_log_le_self 2 (by omega : M_max + 1 ≠ 0)
        exact (Nat.pow_le_pow_right (by decide) hmul).trans hK1
      have hle2Q := le_of_pow_le_pow_left₀ (by positivity : 2 ^ D_W ≠ 0) (by positivity) (h2Q_pow.trans hup)
      omega
    have h2ℓ_le : 2 * ℓ ≤ 2 ^ Q - 1 := by
      have h2Q4 : 2 * D_W + 4 ≤ 2 ^ Q :=
        le_trans (by omega) (Nat.lt_pow_self (by decide : 1 < 2)).le
      omega
    have hpinch := same_sixFree_core_arc_two_log_pinch x hgt V h d u nextV hbij hcoup
      (hw_mem i') hℓ1 h2ℓ_le hMlo_arc hW_arc
    have hK_ub : K ≤ (Q + 2) * 2 ^ D_W := by
      have hdiv : K - 1 < (Q + 1) * 2 ^ D_W := by
        rw [mul_comm]; exact Nat.lt_mul_div_succ (K - 1) (pow_pos (by decide) D_W)
      have h2D1 : 1 ≤ 2 ^ D_W := Nat.one_le_pow D_W 2 (by decide)
      have hmul_eq : (Q + 1) * 2 ^ D_W + 2 ^ D_W = (Q + 2) * 2 ^ D_W := by ring
      omega
    have h_bnd : ∀ v ∈ V, h v ≤ K ∧ d v ≤ 2 * K := fun v hv => by
      have hsv := hcoup v hv
      have hv_max : x v + 1 ≤ M_max + 1 := Nat.add_le_add_right (hvmax_le v hv) 1
      have hlt2 : M_max + 1 < 2 ^ K := Nat.lt_pow_succ_log_self (by decide) (M_max + 1)
      have h2h_lt : 2 ^ h v < 2 ^ K := by
        have h1 : 2 ^ h v ≤ 2 ^ h v * u v := Nat.le_mul_of_pos_right _ hsv.2.2.1; omega
      have h3K : 3 ^ h v * u v ≤ (x v + 1) ^ 2 := by
        have h13 : 3 ^ h v ≤ (2 ^ h v) ^ 2 := by
          rw [← pow_mul, mul_comm (h v) 2, pow_mul]; exact Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) _
        have hu2 : u v ≤ (u v) ^ 2 := by nlinarith only [hsv.2.2.1]
        calc 3 ^ h v * u v ≤ (2 ^ h v) ^ 2 * (u v) ^ 2 := Nat.mul_le_mul h13 hu2
          _ = (x v + 1) ^ 2 := by rw [hsv.2.2.2.2.1]; ring
      have hsq_lt : (x v + 1) ^ 2 < 2 ^ (2 * K) := by
        calc (x v + 1) ^ 2 < (2 ^ K) ^ 2 := Nat.pow_lt_pow_left (lt_of_le_of_lt hv_max hlt2) (by decide)
          _ = 2 ^ (2 * K) := by rw [← pow_mul, mul_comm K 2]
      have h2d_lt : 2 ^ d v < 2 ^ (2 * K) := by
        have h1 : 2 ^ d v ≤ 2 ^ d v * x (nextV v) := Nat.le_mul_of_pos_right _ (by have := hgt (nextV v); omega)
        omega
      exact ⟨((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2h_lt).le,
        ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2d_lt).le⟩
    have hA_ub : (∑ t ∈ Finset.range ℓ, h (nextV^[t] (w i'))) +
          (∑ t ∈ Finset.range ℓ, d (nextV^[t] (w i'))) + h (nextV^[ℓ] (w i')) - h (nextV^[0] (w i')) ≤
        4 * D_W * (Q + 2) * 2 ^ D_W := by
      have hH : ∑ t ∈ Finset.range ℓ, h (nextV^[t] (w i')) ≤ ℓ * K := calc
        ∑ t ∈ Finset.range ℓ, h (nextV^[t] (w i')) ≤ ∑ _t ∈ Finset.range ℓ, K :=
            Finset.sum_le_sum fun t _ => (h_bnd _ (by rw [hiter_add t]; exact hw_mem _)).1
        _ = ℓ * K := by simp [Finset.sum_const, smul_eq_mul]
      have hD : ∑ t ∈ Finset.range ℓ, d (nextV^[t] (w i')) ≤ ℓ * (2 * K) := calc
        ∑ t ∈ Finset.range ℓ, d (nextV^[t] (w i')) ≤ ∑ _t ∈ Finset.range ℓ, (2 * K) :=
            Finset.sum_le_sum fun t _ => (h_bnd _ (by rw [hiter_add t]; exact hw_mem _)).2
        _ = ℓ * (2 * K) := by simp [Finset.sum_const, smul_eq_mul]
      have hhℓ : h (nextV^[ℓ] (w i')) ≤ K := (h_bnd _ (by rw [hiter_add ℓ]; exact hw_mem _)).1
      have h4K : (∑ t ∈ Finset.range ℓ, h (nextV^[t] (w i'))) +
          (∑ t ∈ Finset.range ℓ, d (nextV^[t] (w i'))) + h (nextV^[ℓ] (w i')) - h (nextV^[0] (w i')) ≤
          4 * D_W * K := by
        have h1 : ℓ * K ≤ D_W * K := Nat.mul_le_mul_right K hℓ_DW
        have h1d : ℓ * (2 * K) ≤ D_W * (2 * K) := Nat.mul_le_mul_right (2 * K) hℓ_DW
        have h2 : K ≤ D_W * K := Nat.le_mul_of_pos_left K hDW1
        calc (∑ t ∈ Finset.range ℓ, h (nextV^[t] (w i'))) +
              (∑ t ∈ Finset.range ℓ, d (nextV^[t] (w i'))) + h (nextV^[ℓ] (w i')) - h (nextV^[0] (w i'))
            ≤ ℓ * K + ℓ * (2 * K) + K := by omega
          _ ≤ D_W * K + D_W * (2 * K) + D_W * K := Nat.add_le_add (Nat.add_le_add h1 h1d) h2
          _ = 4 * D_W * K := by ring
      calc _ ≤ 4 * D_W * K := h4K
        _ ≤ 4 * D_W * ((Q + 2) * 2 ^ D_W) := Nat.mul_le_mul_left _ hK_ub
        _ = 4 * D_W * (Q + 2) * 2 ^ D_W := by ring
    let R_Q := Q - 9 * D_W
    have hRQ_ge : 21 * D_W + B₀ ≤ R_Q := by omega
    have hQ_add2 : Q + 2 ≤ 2 * R_Q := by omega
    have hDW_le_R : D_W ≤ R_Q := by omega
    have hB0_half : 400 ≤ R_Q := by omega
    have hpow19_half : R_Q ^ 19 ≤ 2 ^ (R_Q / 2) := by
      have h38 := gvbc_n_pow_19_le_two_pow_half R_Q hB0_half
      have hR38 : R_Q ^ 38 ≤ (2 ^ (R_Q / 2)) ^ 2 := by
        have hsub : R_Q - 1 ≤ R_Q / 2 * 2 := by omega
        have h2m1 : 2 * 2 ^ (R_Q - 1) = 2 ^ R_Q := by rw [← pow_succ']; congr 1; omega
        have h1 : R_Q ^ 38 ≤ 2 ^ (R_Q - 1) := by omega
        exact h1.trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hsub)
      exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) (by rw [← pow_mul]; exact hR38)
    have hRQ_split : 2 ^ (B₀ / 2) * 2 ^ (R_Q / 2) ≤ 2 ^ R_Q := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega : B₀ / 2 + R_Q / 2 ≤ R_Q)
    have hC9_pow : C₉_nat * 2 ^ 27 + 2 ≤ 2 ^ (B₀ / 2) := by
      have hlog : Nat.log 2 C₉_nat + 30 ≤ B₀ / 2 := by
        have h1 : 2 * (Nat.log 2 C₉_nat + 30) ≤ B₀ := le_max_right _ _; omega
      have hC9_lt : C₉_nat < 2 ^ (Nat.log 2 C₉_nat + 1) := Nat.lt_pow_succ_log_self (by decide) C₉_nat
      have h2_30 : 2 ^ (Nat.log 2 C₉_nat + 28) + 2 ≤ 2 ^ (Nat.log 2 C₉_nat + 30) := by
        have hp : 1 ≤ 2 ^ (Nat.log 2 C₉_nat + 28) := Nat.one_le_pow _ 2 (by decide)
        have h4 : 2 ^ (Nat.log 2 C₉_nat + 30) = 2 ^ (Nat.log 2 C₉_nat + 28) * 4 := by
          rw [show Nat.log 2 C₉_nat + 30 = Nat.log 2 C₉_nat + 28 + 2 by omega, pow_add]; norm_num
        omega
      calc C₉_nat * 2 ^ 27 + 2 ≤ 2 ^ (Nat.log 2 C₉_nat + 1) * 2 ^ 27 + 2 := by gcongr
        _ = 2 ^ (Nat.log 2 C₉_nat + 28) + 2 := by rw [← pow_add]
        _ ≤ 2 ^ (Nat.log 2 C₉_nat + 30) := h2_30
        _ ≤ 2 ^ (B₀ / 2) := Nat.pow_le_pow_right (by decide) hlog
    have hnum_nat : C₉_nat * 2 ^ 27 * R_Q ^ 19 + 1 < 2 ^ R_Q := by
      have hp19 : 1 ≤ R_Q ^ 19 := Nat.one_le_pow 19 R_Q (by omega)
      calc C₉_nat * 2 ^ 27 * R_Q ^ 19 + 1
          < (C₉_nat * 2 ^ 27 + 2) * R_Q ^ 19 := by nlinarith only [hp19]
        _ ≤ 2 ^ (B₀ / 2) * 2 ^ (R_Q / 2) := Nat.mul_le_mul hC9_pow hpow19_half
        _ ≤ 2 ^ R_Q := hRQ_split
    have hcontra_R : C₉ * (ℓ : ℝ) * (4 * (D_W : ℝ) * ((Q + 2 : ℕ) : ℝ) * (2 : ℝ) ^ D_W) ^ 9 ≤
        (2 : ℝ) ^ Q - 1 := by
      have hC9_le : C₉ ≤ (C₉_nat : ℝ) := (Nat.le_ceil C₉).trans (by exact_mod_cast Nat.le_succ _)
      have hpoly_nat : C₉_nat * D_W * (4 * D_W * (Q + 2)) ^ 9 ≤ C₉_nat * 2 ^ 27 * R_Q ^ 19 := by
        calc C₉_nat * D_W * (4 * D_W * (Q + 2)) ^ 9
            ≤ C₉_nat * R_Q * (4 * R_Q * (2 * R_Q)) ^ 9 := by gcongr
          _ = C₉_nat * 2 ^ 27 * R_Q ^ 19 := by ring
      have hpoly_R : (C₉_nat : ℝ) * (D_W : ℝ) * (4 * (D_W : ℝ) * ((Q + 2 : ℕ) : ℝ)) ^ 9 ≤
          ((C₉_nat * 2 ^ 27 * R_Q ^ 19 : ℕ) : ℝ) := by exact_mod_cast hpoly_nat
      have h2Q_eq : (2 : ℝ) ^ Q = (2 : ℝ) ^ R_Q * ((2 : ℝ) ^ D_W) ^ 9 := by
        rw [← pow_mul, ← pow_add, show R_Q + D_W * 9 = Q by omega]
      have h2R_gt : ((C₉_nat * 2 ^ 27 * R_Q ^ 19 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ R_Q := by
        exact_mod_cast hnum_nat.le
      have h2D9_ge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ D_W) ^ 9 :=
        one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      calc C₉ * (ℓ : ℝ) * (4 * (D_W : ℝ) * ((Q + 2 : ℕ) : ℝ) * (2 : ℝ) ^ D_W) ^ 9
          ≤ (C₉_nat : ℝ) * (D_W : ℝ) * (4 * (D_W : ℝ) * ((Q + 2 : ℕ) : ℝ)) ^ 9 * ((2 : ℝ) ^ D_W) ^ 9 := by
              have hℓR : (ℓ : ℝ) ≤ (D_W : ℝ) := by exact_mod_cast hℓ_DW
              have hC9_nn : 0 ≤ C₉ := linear_form_two_log_kappa9_unconditional.choose_spec.2.1.le
              calc C₉ * (ℓ : ℝ) * (4 * (D_W : ℝ) * ((Q + 2 : ℕ) : ℝ) * (2 : ℝ) ^ D_W) ^ 9
                  ≤ (C₉_nat : ℝ) * (D_W : ℝ) * (4 * (D_W : ℝ) * ((Q + 2 : ℕ) : ℝ) * (2 : ℝ) ^ D_W) ^ 9 := by gcongr
                _ = (C₉_nat : ℝ) * (D_W : ℝ) * (4 * (D_W : ℝ) * ((Q + 2 : ℕ) : ℝ)) ^ 9 * ((2 : ℝ) ^ D_W) ^ 9 := by ring
        _ ≤ ((2 : ℝ) ^ R_Q - 1) * ((2 : ℝ) ^ D_W) ^ 9 := by gcongr; linarith only [hpoly_R, h2R_gt]
        _ = (2 : ℝ) ^ Q - ((2 : ℝ) ^ D_W) ^ 9 := by rw [h2Q_eq]; ring
        _ ≤ (2 : ℝ) ^ Q - 1 := by linarith only [h2D9_ge1]
    have hpinch_A : C₉ * (ℓ : ℝ) * ((∑ t ∈ Finset.range ℓ, h (nextV^[t] (w i'))) +
          (∑ t ∈ Finset.range ℓ, d (nextV^[t] (w i'))) + h (nextV^[ℓ] (w i')) - h (nextV^[0] (w i')) : ℕ) ^ 9 ≤
        C₉ * (ℓ : ℝ) * (4 * (D_W : ℝ) * ((Q + 2 : ℕ) : ℝ) * (2 : ℝ) ^ D_W) ^ 9 := by
      have hC9_nn : 0 ≤ C₉ := linear_form_two_log_kappa9_unconditional.choose_spec.2.1.le
      have hA_R : ((∑ t ∈ Finset.range ℓ, h (nextV^[t] (w i'))) +
          (∑ t ∈ Finset.range ℓ, d (nextV^[t] (w i'))) + h (nextV^[ℓ] (w i')) - h (nextV^[0] (w i')) : ℕ) ≤
          4 * (D_W : ℝ) * ((Q + 2 : ℕ) : ℝ) * (2 : ℝ) ^ D_W := by exact_mod_cast hA_ub
      gcongr
    have hMlo_R : ((2 ^ Q - 1 : ℕ) : ℝ) = (2 : ℝ) ^ Q - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow Q 2 (by decide))]; norm_num
    rw [hMlo_R] at hpinch
    linarith only [hpinch, hpinch_A, hcontra_R]
  have hK_lt : K ≤ (30 + B₀ + 2) * (D_W + 1) * 2 ^ D_W := by
    have hdiv : K - 1 < (Q + 1) * 2 ^ D_W := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ (K - 1) (pow_pos (by decide) D_W)
    have hQ1 : Q + 1 ≤ 30 * D_W + B₀ := by omega
    have h1 : (Q + 1) * 2 ^ D_W + 1 ≤ (30 * D_W + B₀ + 1) * 2 ^ D_W := by
      have h2D1 : 1 ≤ 2 ^ D_W := Nat.one_le_pow D_W 2 (by decide)
      nlinarith only [hQ1, h2D1]
    have h2 : 30 * D_W + B₀ + 1 ≤ (30 + B₀ + 2) * (D_W + 1) := by nlinarith only [hDW1]
    calc K ≤ (Q + 1) * 2 ^ D_W + 1 := by omega
      _ ≤ (30 * D_W + B₀ + 1) * 2 ^ D_W := h1
      _ ≤ (30 + B₀ + 2) * (D_W + 1) * 2 ^ D_W := Nat.mul_le_mul_right _ h2
  rcases hx_max with ⟨t₀, hxt0, _⟩
  have hsq_all := gvbc_all_t_le_sq_vmax x a hp hgt v_max hvmax_le hneV t₀
  rw [hxt0] at hsq_all
  have hlt2 : M_max + 1 < 2 ^ K := Nat.lt_pow_succ_log_self (by decide) (M_max + 1)
  have hxm_lt : x_max + 1 < 2 ^ (2 * K) := calc
    x_max + 1 ≤ (M_max + 1) ^ 2 := hsq_all
    _ < (2 ^ K) ^ 2 := Nat.pow_lt_pow_left hlt2 (by decide)
    _ = 2 ^ (2 * K) := by rw [← pow_mul, mul_comm K 2]
  have hlog_lt : Nat.log 2 (x_max + 1) < 2 * K :=
    (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hxm_lt
  have h2K_le : 2 * K ≤ A_grow * (D_W + 1) * 2 ^ D_W := by
    calc 2 * K ≤ 2 * ((30 + B₀ + 2) * (D_W + 1) * 2 ^ D_W) := Nat.mul_le_mul_left 2 hK_lt
      _ = (2 * (30 + B₀ + 2)) * (D_W + 1) * 2 ^ D_W := by ring
      _ ≤ A_grow * (D_W + 1) * 2 ^ D_W := by gcongr; omega
  exact lt_of_lt_of_le hlog_lt h2K_le

/-! ## 3. Certified `Foil F2` (`3x + 13`, `m = 15`) `D_W = 4 < 5 = V.card` Contrast Witness -/

private def f2_13_x : Fin 15 → ℕ :=
  ![131, 203, 311, 473, 179, 275, 419, 635, 959, 1445, 1087, 1637, 1231, 1853, 1393]

private def f2_13_a : Fin 15 → ℕ :=
  ![1, 1, 1, 3, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 5]

private lemma gvbc_threeFreeNat_eq_of_dvd {n k q : ℕ} (hk : 1 ≤ q) (hq3 : q % 3 ≠ 0)
    (heq : n = 3 ^ k * q) : threeFreeNat n = q := by
  have hn : 1 ≤ n := by rw [heq]; exact Nat.mul_pos (pow_pos (by decide) k) hk
  have hsp := threeFreeNat_spec hn
  have htf_3 : threeFreeNat n % 3 ≠ 0 := hsp.2.2.1
  have heq_pow : 3 ^ padicValNat 3 n * threeFreeNat n = 3 ^ k * q := hsp.1.trans heq
  rcases lt_trichotomy (padicValNat 3 n) k with hlt | heq_pk | hgt
  · exfalso
    have heq' : 3 ^ padicValNat 3 n * threeFreeNat n =
        3 ^ padicValNat 3 n * (3 ^ (k - padicValNat 3 n) * q) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]; exact heq_pow
    have hmul := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) (padicValNat 3 n)) heq'
    have h3 : 3 ∣ 3 ^ (k - padicValNat 3 n) := dvd_pow_self 3 (by omega)
    rcases h3 with ⟨t, ht⟩; rw [ht, mul_assoc] at hmul; omega
  · rw [heq_pk] at heq_pow
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) k) heq_pow
  · exfalso
    have heq' : 3 ^ k * (3 ^ (padicValNat 3 n - k) * threeFreeNat n) = 3 ^ k * q := by
      calc 3 ^ k * (3 ^ (padicValNat 3 n - k) * threeFreeNat n)
          = (3 ^ k * 3 ^ (padicValNat 3 n - k)) * threeFreeNat n := by ring
        _ = 3 ^ padicValNat 3 n * threeFreeNat n := by rw [← pow_add, Nat.add_sub_cancel' hgt.le]
        _ = 3 ^ k * q := heq_pow
    have hmul := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) k) heq'
    have h3 : 3 ∣ 3 ^ (padicValNat 3 n - k) := dvd_pow_self 3 (by omega)
    rcases h3 with ⟨t, ht⟩; rw [ht, mul_assoc] at hmul; omega

/-- **Certified `Foil F2` (`3x + 13`, `m = 15`) `D_W < V.card` Contrast Witness (`Track 44C`):** -/
theorem f2_3x_plus_13_dw_lt_v_contrast_witness :
    ∃ (x a : Fin 15 → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 13 15 x a),
      (∀ t : Fin 15, 13 < x t) ∧
      (cycleValleys hp.2.2.2.1 a).card = 5 ∧
      ∃ h d u : Fin 15 → ℕ, ∃ nextV : Fin 15 → Fin 15,
        (∀ v ∈ cycleValleys hp.2.2.2.1 a, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
          x v + 13 = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + 13 = 3 ^ h v * u v) ∧
        ((cycleValleys hp.2.2.2.1 a).image (fun v => threeFreeNat (u v))).card = 4 ∧
        ((cycleValleys hp.2.2.2.1 a).image (fun v => threeFreeNat (u v))).card <
          (cycleValleys hp.2.2.2.1 a).card := by
  have hp : IsPrimitiveAffineSyracuseCycle 13 15 f2_13_x f2_13_a := by
    refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
  have hgt : ∀ t : Fin 15, 13 < f2_13_x t := by decide
  have hV5 : (cycleValleys hp.2.2.2.1 f2_13_a).card = 5 := by
    change (cycleValleys (by decide : 1 ≤ 15) f2_13_a).card = 5; decide
  rcases exact_valley_two_adic_factorisation_and_peak_coupling f2_13_x f2_13_a hp hgt with
    ⟨h, d, u, nextV, _, _, _, _, hv_all, _, _, _⟩
  have hcoup : ∀ v ∈ cycleValleys hp.2.2.2.1 f2_13_a, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
      f2_13_x v + 13 = 2 ^ h v * u v ∧ 2 ^ d v * f2_13_x (nextV v) + 13 = 3 ^ h v * u v := fun v hv => by
    have hs := hv_all v hv
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩
  have hv_mem : (0 : Fin 15) ∈ cycleValleys hp.2.2.2.1 f2_13_a ∧ (4 : Fin 15) ∈ cycleValleys hp.2.2.2.1 f2_13_a ∧
      (10 : Fin 15) ∈ cycleValleys hp.2.2.2.1 f2_13_a ∧ (12 : Fin 15) ∈ cycleValleys hp.2.2.2.1 f2_13_a ∧
      (14 : Fin 15) ∈ cycleValleys hp.2.2.2.1 f2_13_a := by
    change (0 : Fin 15) ∈ cycleValleys (by decide : 1 ≤ 15) f2_13_a ∧
      (4 : Fin 15) ∈ cycleValleys (by decide : 1 ≤ 15) f2_13_a ∧
      (10 : Fin 15) ∈ cycleValleys (by decide : 1 ≤ 15) f2_13_a ∧
      (12 : Fin 15) ∈ cycleValleys (by decide : 1 ≤ 15) f2_13_a ∧
      (14 : Fin 15) ∈ cycleValleys (by decide : 1 ≤ 15) f2_13_a
    decide
  have hV_eq : cycleValleys hp.2.2.2.1 f2_13_a = {0, 4, 10, 12, 14} := by
    change cycleValleys (by decide : 1 ≤ 15) f2_13_a = {0, 4, 10, 12, 14}; decide
  have hu0 : u 0 = 9 := by
    have hs := hcoup 0 hv_mem.1
    have hx0 : f2_13_x 0 + 13 = 2 ^ 4 * 9 := by decide
    exact (gvbc_two_pow_mul_odd_eq hs.2.2.2.1 (by decide) (hs.2.2.2.2.1.symm.trans hx0)).2
  have hu4 : u 4 = 3 := by
    have hs := hcoup 4 hv_mem.2.1
    have hx4 : f2_13_x 4 + 13 = 2 ^ 6 * 3 := by decide
    exact (gvbc_two_pow_mul_odd_eq hs.2.2.2.1 (by decide) (hs.2.2.2.2.1.symm.trans hx4)).2
  have hu10 : u 10 = 275 := by
    have hs := hcoup 10 hv_mem.2.2.1
    have hx10 : f2_13_x 10 + 13 = 2 ^ 2 * 275 := by decide
    exact (gvbc_two_pow_mul_odd_eq hs.2.2.2.1 (by decide) (hs.2.2.2.2.1.symm.trans hx10)).2
  have hu12 : u 12 = 311 := by
    have hs := hcoup 12 hv_mem.2.2.2.1
    have hx12 : f2_13_x 12 + 13 = 2 ^ 2 * 311 := by decide
    exact (gvbc_two_pow_mul_odd_eq hs.2.2.2.1 (by decide) (hs.2.2.2.2.1.symm.trans hx12)).2
  have hu14 : u 14 = 703 := by
    have hs := hcoup 14 hv_mem.2.2.2.2
    have hx14 : f2_13_x 14 + 13 = 2 ^ 1 * 703 := by decide
    exact (gvbc_two_pow_mul_odd_eq hs.2.2.2.1 (by decide) (hs.2.2.2.2.1.symm.trans hx14)).2
  have hw0 : threeFreeNat (u 0) = 1 :=
    gvbc_threeFreeNat_eq_of_dvd (k := 2) (by decide) (by decide) (by rw [hu0]; norm_num)
  have hw4 : threeFreeNat (u 4) = 1 :=
    gvbc_threeFreeNat_eq_of_dvd (k := 1) (by decide) (by decide) (by rw [hu4]; norm_num)
  have hw10 : threeFreeNat (u 10) = 275 :=
    gvbc_threeFreeNat_eq_of_dvd (k := 0) (by decide) (by decide) (by rw [hu10]; norm_num)
  have hw12 : threeFreeNat (u 12) = 311 :=
    gvbc_threeFreeNat_eq_of_dvd (k := 0) (by decide) (by decide) (by rw [hu12]; norm_num)
  have hw14 : threeFreeNat (u 14) = 703 :=
    gvbc_threeFreeNat_eq_of_dvd (k := 0) (by decide) (by decide) (by rw [hu14]; norm_num)
  have himg_eq : (cycleValleys hp.2.2.2.1 f2_13_a).image (fun v => threeFreeNat (u v)) = {1, 275, 311, 703} := by
    rw [hV_eq]
    simp only [Finset.image_insert, Finset.image_singleton, hw0, hw4, hw10, hw12, hw14]
    decide
  have himg4 : ((cycleValleys hp.2.2.2.1 f2_13_a).image (fun v => threeFreeNat (u v))).card = 4 := by
    rw [himg_eq]; decide
  exact ⟨f2_13_x, f2_13_a, hp, hgt, hV5, h, d, u, nextV, hcoup, himg4, by rw [himg4, hV5]; decide⟩

end CollatzAnalytic.GlobalValleyBudgetCrashAndRegimeTwoCoreInjectivityCore

/- APAF Bioinformatics | GlobalValleyBudgetCrashAndRegimeTwoCoreInjectivityCore.lean | Approved | 2026-12-13 -/
