/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CyclicValleyTransitivityAndCarryProductBase

/-!
# Valley Carry-Product, Dual-Arc Inequality, & Infinite `F2` `1`-Circuits (`Campaign 50`, Track 50C)

Formalises Track 50C on top of `CyclicValleyTransitivityAndCarryProductBase`:

1. **`valley_carry_product_and_dual_arc_return_inequality`:**
   Derives the `(h, u)`-eliminated next-valley carry-product identity
   `(2 : ℝ)^P / (3 : ℝ)^m = ∏ v ∈ V, (1 + c * (2^(d v) - 1) / (2^(d v) * x (nextV v) + c))`
   alongside the disjoint dual-arc (`P_up ∪ P_down = V` from `v_min -> v_max -> v_min`)
   zero-error return-arc slope inequality `3^(H_down) * (x v_max + c) < 2^(S_down) * (x v_min + c)`.
2. **`valley_carry_product_dual_arc_and_f2_steiner_separation` (`#368` core):**
   Pairs `c = 1` multi-valley cyclic/dual-arc separation (`2 ≤ V.card` above `M₀`) with the
   minimal `c = 5` witness and an unbounded-`x_min`, unbounded-`m` infinite `F2` `1`-valley
   Steiner circuit family.
-/

namespace CollatzAnalytic.ValleyCarryProductDualArcAndF2SteinerSeparationCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ExactRValleyProductIdentityAndOneCircuitFinitenessCore
open CollatzAnalytic.CyclicValleyTransitivityAndCarryProductBase

/-! ## 1. Exact `(h, u)`-Eliminated Carry-Product Identity & Disjoint Dual-Arc Inequality -/

private lemma vmse_pow3_mod2_local (n : ℕ) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => simp
  | succ t iht => rw [pow_succ, Nat.mul_mod, iht]

private lemma dual_arc_finset_partition_and_telescope {m : ℕ} (nextV : Fin m → Fin m)
    (V : Finset (Fin m)) (hbij : Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)))
    (hcyc : ∀ v₁ ∈ V, ∀ v₂ ∈ V, ∃ j < V.card, (nextV^[j]) v₁ = v₂)
    {v_min v_max : Fin m} (hvmin : v_min ∈ V) (hvmax : v_max ∈ V) (hne : v_min ≠ v_max)
    (f : Fin m → ℝ) (hf_pos : ∀ v ∈ V, 0 < f v) :
    ∃ P_up P_down : Finset (Fin m),
      Disjoint P_up P_down ∧ P_up ∪ P_down = V ∧ P_up.Nonempty ∧ P_down.Nonempty ∧
      ∏ v ∈ P_up, (f (nextV v) / f v) = f v_max / f v_min ∧
      ∏ v ∈ P_down, (f (nextV v) / f v) = f v_min / f v_max := by
  have hiter_mem : ∀ r : ℕ, (nextV^[r]) v_min ∈ V := fun r => by
    induction r with | zero => exact hvmin | succ s ih => rw [Function.iterate_succ_apply']; exact hbij.mapsTo ih
  have himg_all : (Finset.range V.card).image (fun j => (nextV^[j]) v_min) = V := by
    have hsub : ((Finset.range V.card).image fun j => (nextV^[j]) v_min) ⊆ V := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact hiter_mem j
    have hsup : V ⊆ (Finset.range V.card).image (fun j => (nextV^[j]) v_min) := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := hcyc v_min hvmin w hw
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    exact Finset.Subset.antisymm hsub hsup
  have hinj_range : Set.InjOn (fun j => (nextV^[j]) v_min) (Finset.range V.card : Set ℕ) :=
    Finset.card_image_iff.mp (by rw [himg_all, Finset.card_range])
  obtain ⟨k_max, hk_max_lt, hmax_eq⟩ := hcyc v_min hvmin v_max hvmax
  have hk_pos : 0 < k_max := by
    by_contra hk0
    have heq0 : k_max = 0 := by omega
    subst heq0
    exact hne (by simpa using hmax_eq)
  let P_up := (Finset.range k_max).image (fun j => (nextV^[j]) v_min)
  let P_down := (Finset.Ico k_max V.card).image (fun j => (nextV^[j]) v_min)
  have hdisj : Disjoint P_up P_down := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases Finset.mem_image.mp hw1 with ⟨j1, hj1, rfl⟩
    rcases Finset.mem_image.mp hw2 with ⟨j2, hj2, heq⟩
    rw [Finset.mem_range] at hj1; rw [Finset.mem_Ico] at hj2
    have heqj := hinj_range (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hj2.2)) heq.symm
    omega
  have hunion : P_up ∪ P_down = V := by
    rw [← himg_all, ← Finset.image_union, Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le k_max) hk_max_lt.le]
  have hup_ne : P_up.Nonempty := ⟨v_min, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk_pos, rfl⟩⟩
  have hdown_ne : P_down.Nonempty :=
    ⟨v_max, Finset.mem_image.mpr ⟨k_max, Finset.mem_Ico.mpr ⟨le_rfl, hk_max_lt⟩, hmax_eq⟩⟩
  have htele : ∀ a b : ℕ, a ≤ b →
      ∏ j ∈ Finset.Ico a b, (f ((nextV^[j + 1]) v_min) / f ((nextV^[j]) v_min)) =
        f ((nextV^[b]) v_min) / f ((nextV^[a]) v_min) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base =>
        simp [(hf_pos _ (hiter_mem a)).ne']
    | succ k hk ih =>
        rw [Finset.prod_Ico_succ_top hk, ih]
        field_simp [(hf_pos _ (hiter_mem a)).ne', (hf_pos _ (hiter_mem k)).ne']
  have hup_prod : ∏ v ∈ P_up, (f (nextV v) / f v) = f v_max / f v_min := by
    rw [Finset.prod_image fun j1 hj1 j2 hj2 heq =>
      hinj_range (Finset.mem_coe.mpr (Finset.mem_range.mpr (by simp only [Finset.mem_coe, Finset.mem_range] at hj1; omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by simp only [Finset.mem_coe, Finset.mem_range] at hj2; omega))) heq]
    have hstep_eq : ∀ j ∈ Finset.range k_max,
        f (nextV ((nextV^[j]) v_min)) / f ((nextV^[j]) v_min) =
          f ((nextV^[j + 1]) v_min) / f ((nextV^[j]) v_min) := fun j _ => by
      rw [Function.iterate_succ_apply']
    rw [Finset.prod_congr rfl hstep_eq, Finset.range_eq_Ico, htele 0 k_max (Nat.zero_le _),
      Function.iterate_zero_apply, hmax_eq]
  have hper_top : (nextV^[V.card]) v_min = v_min := by
    have heq_img : (Finset.range V.card).image (fun j => (nextV^[j + 1]) v_min) = V := by
      have hsub : ((Finset.range V.card).image fun j => (nextV^[j + 1]) v_min) ⊆ V := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        exact hiter_mem (j + 1)
      have hinj1 : Set.InjOn (fun j => (nextV^[j + 1]) v_min) (Finset.range V.card : Set ℕ) := by
        intro j1 hj1 j2 hj2 heq
        have heq' : nextV ((nextV^[j1]) v_min) = nextV ((nextV^[j2]) v_min) := by
          simpa only [Function.iterate_succ_apply'] using heq
        have hm1 : (nextV^[j1]) v_min ∈ V := himg_all ▸ Finset.mem_image_of_mem _ hj1
        have hm2 : (nextV^[j2]) v_min ∈ V := himg_all ▸ Finset.mem_image_of_mem _ hj2
        exact hinj_range hj1 hj2 (hbij.injOn hm1 hm2 heq')
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj1, Finset.card_range])
    have hvmin_in := heq_img.symm ▸ hvmin
    rcases Finset.mem_image.mp hvmin_in with ⟨j, hj, hj_eq⟩
    rw [Finset.mem_range] at hj
    by_cases hj_last : j = V.card - 1
    · rw [hj_last, show V.card - 1 + 1 = V.card by omega] at hj_eq; exact hj_eq
    · exfalso
      have hj_next : j + 1 < V.card := by omega
      have h0 : (nextV^[0]) v_min = (nextV^[j + 1]) v_min := by simpa using hj_eq.symm
      have heq0 := hinj_range (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hj_next)) h0
      omega
  have hdown_prod : ∏ v ∈ P_down, (f (nextV v) / f v) = f v_min / f v_max := by
    rw [Finset.prod_image fun j1 hj1 j2 hj2 heq =>
      hinj_range (Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp hj1).2))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp hj2).2)) heq]
    have hstep_eq : ∀ j ∈ Finset.Ico k_max V.card,
        f (nextV ((nextV^[j]) v_min)) / f ((nextV^[j]) v_min) =
          f ((nextV^[j + 1]) v_min) / f ((nextV^[j]) v_min) := fun j _ => by
      rw [Function.iterate_succ_apply']
    rw [Finset.prod_congr rfl hstep_eq, htele k_max V.card hk_max_lt.le, hper_top, hmax_eq]
  exact ⟨P_up, P_down, hdisj, hunion, hup_ne, hdown_ne, hup_prod, hdown_prod⟩

/-- **Exact `(h, u)`-Eliminated Carry-Product Identity & Disjoint Dual-Arc Return-Arc Inequality (`Track 50C`):**
On any primitive scale-matched `3x + c` cycle (`2 ≤ V.card`), the ratio `2^P / 3^m` factors solely
in `(x, nextV, d)` while partitioning `V = P_up ∪ P_down` into disjoint forward (`v_min -> v_max`)
and return (`v_max -> v_min`) arcs satisfying `3^(H_down) * (x v_max + c) < 2^(S_down) * (x v_min + c)`. -/
theorem valley_carry_product_and_dual_arc_return_inequality
    {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a)
    (hgt : ∀ t : Fin m, c < x t) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    ∃ h d : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
      Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
      (∀ v₁ ∈ V, ∀ v₂ ∈ V, ∃ j < V.card, (nextV^[j]) v₁ = v₂) ∧
      (∀ v ∈ V, 1 ≤ h v ∧ ∃ u₀ : ℕ, u₀ % 2 = 1 ∧ x v + c = 2 ^ h v * u₀) ∧
      (∑ v ∈ V, h v = m) ∧ (∑ v ∈ V, (h v + d v) = P) ∧
      ((2 : ℝ) ^ P / (3 : ℝ) ^ m =
        ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ)))) ∧
      (2 ≤ V.card → ∃ P_up P_down : Finset (Fin m), ∃ v_min ∈ V, ∃ v_max ∈ V,
        Disjoint P_up P_down ∧ P_up ∪ P_down = V ∧ P_up.Nonempty ∧ P_down.Nonempty ∧
        (∀ v ∈ V, x v_min ≤ x v ∧ x v ≤ x v_max) ∧ x v_min < x v_max ∧
        let H_down := ∑ v ∈ P_down, h v
        let S_down := ∑ v ∈ P_down, (h v + d v)
        3 ^ H_down * (x v_max + c) < 2 ^ S_down * (x v_min + c) ∧
        Real.log (((x v_max : ℝ) + (c : ℝ)) / ((x v_min : ℝ) + (c : ℝ))) <
          (S_down : ℝ) * Real.log 2 - (H_down : ℝ) * Real.log 3) := by
  intro hm V P
  rcases primitive_r_valley_exact_product_identity_and_two_pow_m_floor x a hp hgt with
    ⟨h, d, u, nextV, hbij, hsum_h, hsum_hd, hv_spec, _, hprodR, _, _⟩
  have hcyc := valley_nextV_cyclic_transitive x a hp hgt hbij hv_spec
  have hprod_xc_ne : (∏ v ∈ V, ((x v + c : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => by exact_mod_cast (by have := hgt v; omega : x v + c ≠ 0)
  have hfac_eq : ∀ v ∈ V,
      1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ)) =
        1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ)) := by
    intro v hv
    have hu_eq : (2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ) = (3 : ℝ) ^ h v * (u v : ℝ) := by
      exact_mod_cast (hv_spec v hv).2.2.2.2.2.1
    rw [hu_eq]
  have hcarry : (2 : ℝ) ^ P / (3 : ℝ) ^ m =
      ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ))) := by
    have hmul : (2 : ℝ) ^ P =
        (3 : ℝ) ^ m * ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) := by
      have h1 : (2 : ℝ) ^ P * (∏ v ∈ V, ((x v + c : ℕ) : ℝ)) =
          ((3 : ℝ) ^ m * ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ)))) *
            (∏ v ∈ V, ((x v + c : ℕ) : ℝ)) := by linarith only [hprodR]
      exact mul_right_cancel₀ hprod_xc_ne h1
    rw [hmul, mul_div_cancel_left₀ _ (by positivity), Finset.prod_congr rfl hfac_eq]
  refine ⟨h, d, nextV, hbij, hcyc,
    fun v hv => ⟨(hv_spec v hv).1, u v, (hv_spec v hv).2.2.2.1, (hv_spec v hv).2.2.2.2.1⟩,
    hsum_h, hsum_hd, hcarry, fun h2V => ?_⟩
  have hne : V.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v_min, hv_min, hvmin_le⟩ := Finset.exists_min_image V x hne
  obtain ⟨v_max, hv_max, hvmax_ge⟩ := Finset.exists_max_image V x hne
  have hv_ne : v_min ≠ v_max := by
    intro heq
    rcases Finset.one_lt_card.mp h2V with ⟨a1, ha1, a2, ha2, hne'⟩
    have ⟨w, hw, hw_ne⟩ : ∃ w ∈ V, w ≠ v_min := by
      by_cases ha1eq : a1 = v_min
      · exact ⟨a2, ha2, fun heq' => hne' (ha1eq.trans heq'.symm)⟩
      · exact ⟨a1, ha1, ha1eq⟩
    have h1 := hvmin_le w hw
    have h2 := hvmax_ge w hw
    rw [← heq] at h2
    exact hw_ne (hp.2.2.2.2.1 (le_antisymm h2 h1))
  have hxmin_lt_xmax : x v_min < x v_max :=
    lt_of_le_of_ne (hvmin_le v_max hv_max) fun heq => hv_ne (hp.2.2.2.2.1 heq)
  let f : Fin m → ℝ := fun v => (x v : ℝ) + (c : ℝ)
  have hf_pos : ∀ v ∈ V, 0 < f v := fun v _ => by
    dsimp [f]; exact_mod_cast (by have := hgt v; omega : 0 < x v + c)
  obtain ⟨P_up, P_down, hdisj, hunion, hup_ne, hdown_ne, _, hdown_prod⟩ :=
    dual_arc_finset_partition_and_telescope nextV V hbij hcyc hv_min hv_max hv_ne f hf_pos
  have hdown_sub : P_down ⊆ V := hunion ▸ Finset.subset_union_right
  have hstep_R : ∀ v ∈ P_down,
      ((2 : ℝ) ^ (h v + d v) / (3 : ℝ) ^ h v) * (f (nextV v) / f v) =
        1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ)) := fun v hv => by
    have hs := hv_spec v (hdown_sub hv)
    have h1 : (2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ) = (3 : ℝ) ^ h v * (u v : ℝ) := by
      exact_mod_cast hs.2.2.2.2.2.1
    have h2 : f v = (2 : ℝ) ^ h v * (u v : ℝ) := by dsimp [f]; exact_mod_cast hs.2.2.2.2.1
    have hsub : (((2 ^ d v - 1 : ℕ) : ℝ)) = (2 : ℝ) ^ d v - 1 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow (n := d v))]; push_cast; rfl
    have h3 : (2 : ℝ) ^ d v * f (nextV v) = (3 : ℝ) ^ h v * (u v : ℝ) + (c : ℝ) * ((2 : ℝ) ^ d v - 1) := by
      dsimp [f]; rw [← hsub]; exact_mod_cast hs.2.2.2.2.2.2
    have hu_pos : (0 : ℝ) < (u v : ℝ) := by exact_mod_cast hs.2.2.1
    rw [h1, h2, pow_add]
    field_simp [(by positivity : (2 : ℝ) ^ h v ≠ 0), (by positivity : (3 : ℝ) ^ h v ≠ 0), hu_pos.ne']
    linarith only [h3]
  have hlt_one : ∀ v ∈ P_down,
      1 < 1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ)) := fun v hv => by
    have hs := hv_spec v (hdown_sub hv)
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hp.1
    have hd1 : (2 : ℝ) ≤ (2 : ℝ) ^ d v := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs.2.1
    have hden_pos : 0 < (2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ) := by positivity
    have hfrac : 0 < (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ)) :=
      div_pos (mul_pos hc_pos (by linarith only [hd1])) hden_pos
    linarith only [hfrac]
  have hprod_gt1 : 1 < ∏ v ∈ P_down, ((2 : ℝ) ^ (h v + d v) / (3 : ℝ) ^ h v) * (f (nextV v) / f v) := by
    rw [Finset.prod_congr rfl hstep_R]
    have hge1 : ∀ v ∈ P_down, 1 ≤ 1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ)) :=
      fun v hv => (hlt_one v hv).le
    rcases hdown_ne with ⟨w, hw⟩
    rw [← Finset.insert_erase hw, Finset.prod_insert (Finset.mem_erase.not.mpr fun h => h.1 rfl)]
    have her : 1 ≤ ∏ v ∈ P_down.erase w, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ))) :=
      Finset.prod_induction _ (fun y => (1 : ℝ) ≤ y)
        (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
        fun v hv => hge1 v (Finset.mem_of_mem_erase hv)
    nlinarith only [hlt_one w hw, her]
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    hdown_prod] at hprod_gt1
  set H_down := ∑ v ∈ P_down, h v
  set S_down := ∑ v ∈ P_down, (h v + d v)
  have hfma_pos := hf_pos v_max hv_max
  have hfmi_pos := hf_pos v_min hv_min
  have hmul : (3 : ℝ) ^ H_down * f v_max < (2 : ℝ) ^ S_down * f v_min := by
    rw [div_mul_div_comm, one_lt_div (by positivity : (0 : ℝ) < (3 : ℝ) ^ H_down * f v_max)] at hprod_gt1
    linarith only [hprod_gt1]
  have hratio_gt : (f v_max / f v_min) < (2 : ℝ) ^ S_down / (3 : ℝ) ^ H_down := by
    rw [div_lt_div_iff₀ hfmi_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ H_down)]
    linarith only [hmul]
  have hnat_ret : 3 ^ H_down * (x v_max + c) < 2 ^ S_down * (x v_min + c) := by
    have hR : ((3 ^ H_down * (x v_max + c) : ℕ) : ℝ) < ((2 ^ S_down * (x v_min + c) : ℕ) : ℝ) := by
      push_cast; dsimp [f] at hmul; linarith only [hmul]
    exact_mod_cast hR
  have hlog_ret : Real.log (((x v_max : ℝ) + (c : ℝ)) / ((x v_min : ℝ) + (c : ℝ))) <
      (S_down : ℝ) * Real.log 2 - (H_down : ℝ) * Real.log 3 := by
    have hl := Real.log_lt_log (div_pos hfma_pos hfmi_pos) hratio_gt
    have hrhs : Real.log ((2 : ℝ) ^ S_down / (3 : ℝ) ^ H_down) =
        (S_down : ℝ) * Real.log 2 - (H_down : ℝ) * Real.log 3 := by
      rw [Real.log_div (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ (by norm_num)),
        Real.log_pow, Real.log_pow]
    exact hl.trans_eq hrhs
  exact ⟨P_up, P_down, v_min, hv_min, v_max, hv_max, hdisj, hunion, hup_ne, hdown_ne,
    fun v hv => ⟨hvmin_le v hv, hvmax_ge v hv⟩, hxmin_lt_xmax, hnat_ret, hlog_ret⟩

/-! ## 2. Minimal `c = 5` Witness & Infinite `F2` `1`-Valley Steiner Circuit Family (`#368` Core) -/

private lemma dyadic_centre_bounds {h₀ : ℕ} (hh4 : 4 ≤ h₀) :
    ∃ k d : ℕ, h₀ ≤ k ∧ k ≤ h₀ + 1 ∧ 1 ≤ d ∧
      3 ^ k < 2 ^ (k + d) ∧ 2 ^ (k + d) + 2 ^ k < 2 * 3 ^ k := by
  let nh := Nat.log 2 (3 ^ h₀) + 1
  have hlow : 3 ^ h₀ < 2 ^ nh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3 ^ h₀)
  have hhi : 2 ^ nh ≤ 2 * 3 ^ h₀ := by
    have hlog := Nat.pow_log_le_self 2 (pow_ne_zero h₀ (by decide : 3 ≠ 0))
    dsimp [nh]; rw [pow_succ']; exact Nat.mul_le_mul_left 2 hlog
  have h2h_lt : 2 ^ h₀ < 3 ^ h₀ := Nat.pow_lt_pow_left (by decide) (by omega)
  have hnh_gt : h₀ < nh := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_trans h2h_lt hlow)
  by_cases hcase : 2 ^ nh + 2 ^ h₀ < 2 * 3 ^ h₀
  · refine ⟨h₀, nh - h₀, le_rfl, Nat.le_succ _, by omega, ?_, ?_⟩
    · rwa [Nat.add_sub_cancel' hnh_gt.le]
    · rwa [Nat.add_sub_cancel' hnh_gt.le]
  · push Not at hcase
    have h2_3 : ∀ m : ℕ, 4 ≤ m → 2 * 2 ^ m ≤ 3 ^ m := fun m hm4 => by
      induction m, hm4 using Nat.le_induction with
      | base => decide
      | succ r _ ihr => rw [pow_succ', pow_succ' 3 r]; omega
    have h2_3_h0 := h2_3 h₀ hh4
    have h3odd := vmse_pow3_mod2_local h₀
    refine ⟨h₀ + 1, nh - h₀, Nat.le_succ _, le_rfl, by omega, ?_, ?_⟩
    · have hkd : h₀ + 1 + (nh - h₀) = nh + 1 := by omega
      rw [hkd, pow_succ' 2 nh, pow_succ' 3 h₀]; omega
    · have hkd : h₀ + 1 + (nh - h₀) = nh + 1 := by omega
      rw [hkd, pow_succ' 2 nh, pow_succ' 2 h₀, pow_succ' 3 h₀]; omega

/-- **Principal Declaration `#368` Core (`Track 50C`):**
Pairs multi-valley cyclic transitivity, exact `(h, u)`-eliminated carry-product, and disjoint
dual-arc return-arc separation (`2 ≤ V.card` above `M₀` for `c = 1`) with the minimal `c = 5`
witness and an unbounded-`x_min`, unbounded-`m` infinite `F2` `1`-valley Steiner circuit family. -/
theorem valley_carry_product_dual_arc_and_f2_steiner_separation :
    (∃ (M₀ X_inv : ℕ) (C₉ : ℝ), 4 ≤ M₀ ∧ 1 ≤ X_inv ∧ 0 < C₉ ∧
      ∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a),
        (∀ t : Fin m, 1 < x t) → (M₀ ≤ m ∨ ∀ t : Fin m, X_inv ≤ x t) →
        let hm := hp.2.2.2.1
        let V := cycleValleys hm a
        let P := ∑ t : Fin m, a t
        ∃ h d : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
          ∃ P_up P_down : Finset (Fin m), ∃ v_min ∈ V, ∃ v_max ∈ V,
            Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
            (∀ v₁ ∈ V, ∀ v₂ ∈ V, ∃ j < V.card, (nextV^[j]) v₁ = v₂) ∧
            2 ≤ V.card ∧ Disjoint P_up P_down ∧ P_up ∪ P_down = V ∧ P_up.Nonempty ∧ P_down.Nonempty ∧
            2 ≤ h v_min ∧ x v_min % 4 = 3 ∧
            (∀ t : Fin m, x v_min ≤ x t) ∧ (∀ v ∈ V, x v ≤ x v_max) ∧ x v_min < x v_max ∧
            ((x v_min : ℝ) ≤ C₉ * ((V.card : ℝ) * (P : ℝ) ^ 9)) ∧
            ((2 : ℝ) ^ P / (3 : ℝ) ^ m =
              ∏ v ∈ V, (1 + ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + 1))) ∧
            3 ^ (∑ v ∈ P_down, h v) * (x v_max + 1) < 2 ^ (∑ v ∈ P_down, (h v + d v)) * (x v_min + 1) ∧
            Real.log (((x v_max : ℝ) + 1) / ((x v_min : ℝ) + 1)) <
              ((∑ v ∈ P_down, (h v + d v) : ℕ) : ℝ) * Real.log 2 -
                ((∑ v ∈ P_down, h v : ℕ) : ℝ) * Real.log 3) ∧
    (IsPrimitiveAffineSyracuseCycle 5 3 ![19, 31, 49] ![1, 1, 3] ∧
      (∀ t : Fin 3, 5 < ![19, 31, 49] t) ∧
      (cycleValleys (by decide : 1 ≤ 3) ![1, 1, 3]).card = 1) ∧
    (∀ M : ℕ, ∃ (c m : ℕ) (x a : Fin m → ℕ),
      ∃ hp : IsPrimitiveAffineSyracuseCycle c m x a,
        2 ≤ c ∧ (∀ t : Fin m, c < x t) ∧ (∀ t : Fin m, M < x t) ∧ M < m ∧
        (cycleValleys hp.2.2.2.1 a).card = 1) := by
  obtain ⟨M₀, X_inv, C₉, hM0_4, hX_1, hC9_pos, hmulti⟩ := c1_multi_valley_threshold_and_structure
  refine ⟨⟨M₀, X_inv, C₉, hM0_4, hX_1, hC9_pos, fun {m} x a hp hgt hcond => ?_⟩,
    collatz_one_circuit_effective_finiteness_and_f2_contrast.2, fun M => ?_⟩
  · intro hm V P
    rcases hmulti x a hp hgt hcond with
      ⟨_, _, _, _, v_min, hv_min, _, _, h2V, hvmin_le, _, hx_mod4, _, hxb⟩
    rcases valley_carry_product_and_dual_arc_return_inequality x a hp hgt with
      ⟨h, d, nextV, hbij, hcyc, hvu, _, _, hcarry, hdual⟩
    rcases hdual h2V with ⟨P_up, P_down, v_min', hv_min', v_max, hv_max,
      hdisj, hunion, hup_ne, hdown_ne, hmin_max, hxmin_lt_xmax, hnat_ret, hlog_ret⟩
    have hvmin_eq : v_min' = v_min :=
      hp.2.2.2.2.1 (le_antisymm ((hmin_max v_min hv_min).1) (hvmin_le v_min'))
    subst hvmin_eq
    have hh_vmin' : 2 ≤ h v_min' := by
      rcases hvu v_min' hv_min' with ⟨hh1, u₀, hu_odd, hxu⟩
      by_contra hlt2
      have hhv1 : h v_min' = 1 := by omega
      rw [hhv1, pow_one] at hxu
      omega
    exact ⟨h, d, nextV, P_up, P_down, v_min', hv_min', v_max, hv_max, hbij, hcyc, h2V,
      hdisj, hunion, hup_ne, hdown_ne, hh_vmin', hx_mod4, hvmin_le, fun v hv => (hmin_max v hv).2,
      hxmin_lt_xmax, hxb, by simpa only [Nat.cast_one, one_mul] using hcarry, hnat_ret,
      by simpa only [Nat.cast_one] using hlog_ret⟩
  · obtain ⟨M_c1, hM_c1⟩ := collatz_one_circuit_effective_finiteness_and_f2_contrast.1
    let h₀ := max 4 (max M_c1 (max (M + 1) (Nat.log 2 M + 10)))
    obtain ⟨k, d, hk_ge, _, hd1, h3k_lt, h2kd_sum⟩ := @dyadic_centre_bounds h₀ (le_max_left 4 _)
    have hk4 : 4 ≤ k := by dsimp [h₀] at hk_ge; omega
    let C_raw := 2 ^ (k + d) - 3 ^ k
    have hC_pos : 1 ≤ C_raw := by dsimp [C_raw]; omega
    let m := k
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have h2kd_dvd2 : 2 ∣ 2 ^ (k + d) := dvd_pow_self 2 (by omega)
    have hC_odd : C_raw % 2 = 1 := by
      have := Nat.mod_eq_zero_of_dvd h2kd_dvd2
      have := vmse_pow3_mod2_local k
      dsimp [C_raw]; omega
    have hC_mod3 : C_raw % 3 ≠ 0 := fun h3 => by
      have h3_dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
      have h2_mod : 2 ^ (k + d) % 3 = 0 := by
        dsimp [C_raw] at h3; have := Nat.dvd_iff_mod_eq_zero.mp h3_dvd; omega
      exact absurd (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h2_mod)) (by decide)
    let X_seq : ℕ → ℕ := fun t => 3 ^ t * 2 ^ (k - t) * (2 ^ d - 1) - C_raw
    have h2d_ge2 : 2 ≤ 2 ^ d := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hd1)
    have hX0_eq : X_seq 0 = 3 ^ k - 2 ^ k := by
      dsimp [X_seq, C_raw]
      rw [one_mul, Nat.mul_sub_left_distrib, mul_one, ← pow_add]
      have h1 : 2 ^ k ≤ 2 ^ (k + d) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hX0_sum : X_seq 0 + C_raw = 2 ^ k * (2 ^ d - 1) := by
      have h1 : 2 ^ k ≤ 2 ^ (k + d) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
      have h1d : 1 ≤ 2 ^ d := by omega
      rw [hX0_eq]; dsimp [C_raw]; zify [h1, h2.le, h3k_lt.le, h1d]; ring
    have hC_lt_X0 : C_raw < X_seq 0 := by rw [hX0_eq]; dsimp [C_raw]; omega
    have hX_step : ∀ t : ℕ, t + 1 < k → 2 * X_seq (t + 1) = 3 * X_seq t + C_raw := fun t htk => by
      have hge1 : C_raw ≤ 3 ^ (t + 1) * 2 ^ (k - (t + 1)) * (2 ^ d - 1) := by
        have hp23 : 2 ^ (t + 1) ≤ 3 ^ (t + 1) := Nat.pow_le_pow_left (by decide) _
        calc C_raw ≤ 2 ^ k * (2 ^ d - 1) := by rw [← hX0_sum]; omega
          _ = (2 ^ (t + 1) * 2 ^ (k - (t + 1))) * (2 ^ d - 1) := by
                rw [← pow_add, show t + 1 + (k - (t + 1)) = k by omega]
          _ ≤ (3 ^ (t + 1) * 2 ^ (k - (t + 1))) * (2 ^ d - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp23)
      have hge0 : C_raw ≤ 3 ^ t * 2 ^ (k - t) * (2 ^ d - 1) := by
        have hp23 : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by decide) _
        calc C_raw ≤ 2 ^ k * (2 ^ d - 1) := by rw [← hX0_sum]; omega
          _ = (2 ^ t * 2 ^ (k - t)) * (2 ^ d - 1) := by rw [← pow_add, show t + (k - t) = k by omega]
          _ ≤ (3 ^ t * 2 ^ (k - t)) * (2 ^ d - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp23)
      dsimp [X_seq]
      have hsp : 2 ^ (k - t) = 2 * 2 ^ (k - (t + 1)) := by
        rw [← pow_succ', show k - (t + 1) + 1 = k - t by omega]
      have hspz : (2 : ℤ) ^ (k - t) = 2 * (2 : ℤ) ^ (k - (t + 1)) := by exact_mod_cast hsp
      have h3z : (3 : ℤ) ^ (t + 1) = 3 * (3 : ℤ) ^ t := by rw [pow_succ']
      have h1d : 1 ≤ 2 ^ d := by omega
      zify [hge1, hge0, h1d]; rw [h3z, hspz]; ring
    have hX_last : 2 ^ (d + 1) * X_seq 0 = 3 * X_seq (k - 1) + C_raw := by
      have hge0 : C_raw ≤ 3 ^ (k - 1) * 2 ^ (k - (k - 1)) * (2 ^ d - 1) := by
        have hp23 : 2 ^ (k - 1) ≤ 3 ^ (k - 1) := Nat.pow_le_pow_left (by decide) _
        calc C_raw ≤ 2 ^ k * (2 ^ d - 1) := by rw [← hX0_sum]; omega
          _ = (2 ^ (k - 1) * 2 ^ (k - (k - 1))) * (2 ^ d - 1) := by rw [← pow_add, show k - 1 + (k - (k - 1)) = k by omega]
          _ ≤ (3 ^ (k - 1) * 2 ^ (k - (k - 1))) * (2 ^ d - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp23)
      have h2k1 : 2 ^ (k - (k - 1)) = 2 := by rw [show k - (k - 1) = 1 by omega]; decide
      have h3k1 : 3 * 3 ^ (k - 1) = 3 ^ k := by rw [← pow_succ', show k - 1 + 1 = k by omega]
      rw [h2k1] at hge0
      rw [hX0_eq]; dsimp [X_seq]; rw [h2k1]
      have h2k_3k : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) _
      have h1d : 1 ≤ 2 ^ d := by omega
      zify [hge0, h2k_3k, h1d]
      have hC_eq : (C_raw : ℤ) = (2 : ℤ) ^ (k + d) - (3 : ℤ) ^ k := by
        dsimp [C_raw]; zify [h3k_lt.le]
      have h3z : (3 : ℤ) ^ k = 3 * (3 : ℤ) ^ (k - 1) := by exact_mod_cast h3k1.symm
      rw [hC_eq, pow_succ' 2 d, pow_add 2 k d, h3z]
      ring
    have hX_mono : ∀ t : ℕ, t < k → C_raw < X_seq t ∧ (∀ s : ℕ, s < t → X_seq s < X_seq t) := by
      intro t htk
      induction t with
      | zero => exact ⟨hC_lt_X0, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
      | succ r ih =>
          rcases ih (by omega) with ⟨hCr, hprev⟩
          have hst := hX_step r htk
          have hlt_r : X_seq r < X_seq (r + 1) := by omega
          exact ⟨lt_trans hCr hlt_r, fun s hs => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs' | rfl
            · exact (hprev s hs').trans hlt_r
            · exact hlt_r⟩
    have hX_odd : ∀ t : ℕ, t < k → X_seq t % 2 = 1 := fun t htk => by
      have hgt0 := (hX_mono t htk).1
      dsimp [X_seq] at hgt0 ⊢
      have h2dvd : 2 ∣ 3 ^ t * 2 ^ (k - t) * (2 ^ d - 1) := by
        rw [show k - t = (k - t - 1) + 1 by omega, pow_succ']
        exact ⟨3 ^ t * 2 ^ (k - t - 1) * (2 ^ d - 1), by ring⟩
      have h2m := Nat.mod_eq_zero_of_dvd h2dvd
      omega
    let g := Nat.gcd (X_seq 0) C_raw
    have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_right _ hC_pos
    have hg_odd : g % 2 = 1 := by
      rcases Nat.gcd_dvd_right (X_seq 0) C_raw with ⟨q, hq⟩
      have h2 := congrArg (· % 2) hq; rw [Nat.mul_mod, hC_odd] at h2
      rcases Nat.mod_two_eq_zero_or_one g with hg0 | hg1'
      · rw [hg0, zero_mul, Nat.zero_mod] at h2; omega
      · exact hg1'
    have hg_dvd : ∀ t : ℕ, t < k → g ∣ X_seq t := fun t htk => by
      induction t with
      | zero => exact Nat.gcd_dvd_left _ _
      | succ s ih =>
          have hd_rhs : g ∣ 3 * X_seq s + C_raw :=
            dvd_add (dvd_mul_of_dvd_right (ih (by omega)) 3) (Nat.gcd_dvd_right _ _)
          rw [← hX_step s htk] at hd_rhs
          exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hg_odd)).dvd_of_dvd_mul_left hd_rhs
    let c := C_raw / g
    let x : Fin m → ℕ := fun t => X_seq t.1 / g
    let a : Fin m → ℕ := fun t => if t.1 + 1 < k then 1 else d + 1
    have hgx : ∀ t : Fin m, g * x t = X_seq t.1 := fun t => Nat.mul_div_cancel' (hg_dvd t.1 t.2)
    have hgc : g * c = C_raw := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hc1 : 1 ≤ c := Nat.div_pos (Nat.le_of_dvd hC_pos (Nat.gcd_dvd_right _ _)) hg1
    have hcodd : c % 2 = 1 := by have h2 := congrArg (· % 2) hgc; rw [Nat.mul_mod, hg_odd] at h2; omega
    have hcmod3 : c % 3 ≠ 0 := fun h3 => hC_mod3 (by rw [← hgc, Nat.mul_mod, h3]; simp)
    have hxinj : Function.Injective x := fun i j hij => by
      by_contra hne
      have hneq_nat : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hneq_nat with hlt | hgt'
      · have := (hX_mono j.1 j.2).2 i.1 hlt; have heq := congrArg (g * ·) hij; rw [hgx i, hgx j] at heq; omega
      · have := (hX_mono i.1 i.2).2 j.1 hgt'; have heq := congrArg (g * ·) hij; rw [hgx i, hgx j] at heq; omega
    have hstep : ∀ t : Fin m, 2 ^ a t * x ⟨(t.1 + 1) % m, Nat.mod_lt _ hm1⟩ = 3 * x t + c := fun t => by
      have hmul : g * (2 ^ a t * x ⟨(t.1 + 1) % m, Nat.mod_lt _ hm1⟩) = g * (3 * x t + c) := calc
        g * (2 ^ a t * x ⟨(t.1 + 1) % m, Nat.mod_lt _ hm1⟩)
            = 2 ^ a t * (g * x ⟨(t.1 + 1) % m, Nat.mod_lt _ hm1⟩) := by ring
          _ = 2 ^ a t * X_seq ((t.1 + 1) % m) := by rw [hgx]
          _ = 3 * X_seq t.1 + C_raw := by
              by_cases hlt : t.1 + 1 < k
              · have ha1 : a t = 1 := by dsimp [a]; split_ifs; rfl
                rw [ha1, pow_one, Nat.mod_eq_of_lt (by dsimp [m]; omega)]; exact hX_step t.1 hlt
              · have htk : t.1 = k - 1 := by have := t.2; dsimp [m] at this; omega
                have ha2 : a t = d + 1 := by dsimp [a]; split_ifs; rfl
                have hmod0 : (t.1 + 1) % m = 0 := by rw [htk]; dsimp [m]; rw [show k - 1 + 1 = k by omega, Nat.mod_self]
                rw [ha2, hmod0, htk]; exact hX_last
          _ = g * (3 * x t + c) := by rw [← hgx t, ← hgc]; ring
      exact Nat.eq_of_mul_eq_mul_left hg1 hmul
    have hxodd : ∀ t : Fin m, x t % 2 = 1 := fun t => by
      have := hX_odd t.1 t.2; rw [← hgx t, Nat.mul_mod, hg_odd] at this; omega
    have hxmod3 : ∀ t : Fin m, x t % 3 ≠ 0 := fun ⟨t, ht⟩ ht3 => by
      have hprev : ∃ s : Fin m, (s.1 + 1) % m = t := by
        by_cases ht0 : t = 0
        · exact ⟨⟨k - 1, by dsimp [m]; omega⟩, by dsimp [m]; rw [ht0, show k - 1 + 1 = k by omega, Nat.mod_self]⟩
        · exact ⟨⟨t - 1, by dsimp [m]; omega⟩, by dsimp; rw [show t - 1 + 1 = t by omega]; exact Nat.mod_eq_of_lt ht⟩
      rcases hprev with ⟨s, hs⟩
      have hst := hstep s
      rw [show (⟨(s.1 + 1) % m, Nat.mod_lt _ hm1⟩ : Fin m) = ⟨t, ht⟩ from Fin.ext hs] at hst
      have hlhs : (2 ^ a s * x ⟨t, ht⟩) % 3 = 0 := by rw [Nat.mul_mod, ht3]; simp
      omega
    have hcop0 : Nat.Coprime (x ⟨0, hm1⟩) c := by dsimp [x, c]; exact Nat.coprime_div_gcd_div_gcd hg1
    have hcop : ∀ t : Fin m, Nat.Coprime (x t) c := fun t => by
      by_contra hnc
      obtain ⟨p, hp_pr, hpx, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      have hp2 : p ≠ 2 := fun hp2 => by
        subst hp2; have := Nat.mod_eq_zero_of_dvd hpx; have := hxodd t; omega
      have hcop2 : Nat.Coprime p 2 := hp_pr.coprime_iff_not_dvd.mpr fun hd2 =>
        hp2 (((Nat.dvd_prime Nat.prime_two).mp hd2).resolve_left hp_pr.ne_one)
      have hdvd_up : ∀ i : ℕ, ∀ hi : t.1 + i < k, p ∣ x ⟨t.1 + i, by dsimp [m]; exact hi⟩ := fun i => by
        induction i with
        | zero => intro _; simpa using hpx
        | succ r ihr =>
            intro hlt
            have hst := hstep ⟨t.1 + r, by dsimp [m]; omega⟩
            have hnxt : (⟨(t.1 + r + 1) % m, Nat.mod_lt _ hm1⟩ : Fin m) = ⟨t.1 + (r + 1), by dsimp [m]; omega⟩ :=
              Fin.ext (Nat.mod_eq_of_lt (by dsimp [m]; omega))
            rw [hnxt] at hst
            have hp_prev : p ∣ x ⟨t.1 + r, by dsimp [m]; omega⟩ := ihr (by omega)
            have hrhs : p ∣ 2 ^ a ⟨t.1 + r, by dsimp [m]; omega⟩ * x ⟨t.1 + (r + 1), by dsimp [m]; omega⟩ := by
              rw [hst]; exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd hp_prev 3) hpc
            exact (hcop2.pow_right _).dvd_of_dvd_mul_left hrhs
      have hpk := hdvd_up (k - 1 - t.1) (by omega)
      have hpk' : p ∣ x ⟨k - 1, by dsimp [m]; omega⟩ := by
        rwa [show (⟨t.1 + (k - 1 - t.1), by dsimp [m]; omega⟩ : Fin m) = ⟨k - 1, by dsimp [m]; omega⟩ from
          Fin.ext (by dsimp; omega)] at hpk
      have hstk := hstep ⟨k - 1, by dsimp [m]; omega⟩
      have hnxt0 : (⟨(k - 1 + 1) % m, Nat.mod_lt _ hm1⟩ : Fin m) = ⟨0, hm1⟩ :=
        Fin.ext (by dsimp [m]; rw [show k - 1 + 1 = k by omega, Nat.mod_self])
      rw [hnxt0] at hstk
      have hrhs0 : p ∣ 2 ^ a ⟨k - 1, by dsimp [m]; omega⟩ * x ⟨0, hm1⟩ := by
        rw [hstk]; exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd hpk' 3) hpc
      have hpx0 : p ∣ x ⟨0, hm1⟩ := (hcop2.pow_right _).dvd_of_dvd_mul_left hrhs0
      have h1 := Nat.dvd_gcd hpx0 hpc
      rw [Nat.coprime_iff_gcd_eq_one.mp hcop0] at h1
      exact Nat.not_le.mpr hp_pr.two_le (Nat.le_of_dvd Nat.zero_lt_one h1)
    have ha1 : ∀ t : Fin m, 1 ≤ a t := fun t => by dsimp [a]; split_ifs <;> omega
    have hp : IsPrimitiveAffineSyracuseCycle c m x a :=
      ⟨hc1, hcodd, hcmod3, hm1, hxinj, fun t => ⟨ha1 t, hxodd t, hxmod3 t, hcop t⟩, hstep⟩
    have hV1 : (cycleValleys hm1 a).card = 1 := by
      have heq : cycleValleys hm1 a = {⟨0, hm1⟩} := by
        ext t
        simp only [cycleValleys, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro ht2
          by_contra ht0
          have ht_pos : 0 < t.1 := Nat.pos_of_ne_zero (fun h => ht0 (Fin.ext h))
          have hmod : (t.1 + m - 1) % m = t.1 - 1 := by
            rw [show t.1 + m - 1 = t.1 - 1 + m by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
          have ha_prev : a ⟨(t.1 + m - 1) % m, Nat.mod_lt _ hm1⟩ = 1 := by
            dsimp [a]; split_ifs with hlt; rfl; exfalso; apply hlt; dsimp at *; rw [hmod]; omega
          rw [ha_prev] at ht2; omega
        · rintro rfl
          have hmod : (0 + m - 1) % m = k - 1 := by
            dsimp [m]; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          have ha_prev : a ⟨(0 + m - 1) % m, Nat.mod_lt _ hm1⟩ = d + 1 := by
            dsimp [a]; split_ifs with hlt; exfalso; dsimp at *; rw [hmod] at hlt; omega; rfl
          rw [ha_prev]; omega
      rw [heq, Finset.card_singleton]
    have hc_lt_x : ∀ t : Fin m, c < x t := fun t => by
      have h0 : c < x ⟨0, hm1⟩ := by
        have : g * c < g * x ⟨0, hm1⟩ := by rw [hgc, hgx]; exact hC_lt_X0
        exact Nat.lt_of_mul_lt_mul_left this
      by_cases ht0 : t.1 = 0
      · rwa [show t = ⟨0, hm1⟩ from Fin.ext ht0]
      · have hle : x ⟨0, hm1⟩ < x t := by
          have : g * x ⟨0, hm1⟩ < g * x t := by
            rw [hgx, hgx]; exact (hX_mono t.1 t.2).2 0 (Nat.pos_of_ne_zero ht0)
          exact Nat.lt_of_mul_lt_mul_left this
        exact lt_trans h0 hle
    have hx_gt1 : ∀ t : Fin m, 1 < x t := fun t => lt_of_le_of_lt hc1 (hc_lt_x t)
    have hc2 : 2 ≤ c := by
      by_contra hlt2
      have hce1 : c = 1 := by omega
      have hp1 : IsPrimitiveAffineSyracuseCycle 1 m x a := hce1 ▸ hp
      have hm_lt := hM_c1 m hm1 x a hp1 hx_gt1 hV1
      have : M_c1 ≤ m := by dsimp [m]; dsimp [h₀] at hk_ge; omega
      omega
    have h2k_dvd : 2 ^ k ∣ x ⟨0, hm1⟩ + c := by
      have hgx_sum : g * (x ⟨0, hm1⟩ + c) = 2 ^ k * (2 ^ d - 1) := by rw [mul_add, hgx, hgc, hX0_sum]
      exact (Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hg_odd))).dvd_of_dvd_mul_left
        ⟨2 ^ d - 1, hgx_sum⟩
    have h2k_le : 2 ^ k ≤ x ⟨0, hm1⟩ + c :=
      Nat.le_of_dvd (by have := hc_lt_x ⟨0, hm1⟩; omega) h2k_dvd
    have hx0_gt_2k1 : 2 ^ (k - 1) < x ⟨0, hm1⟩ := by
      have hc0 := hc_lt_x ⟨0, hm1⟩
      have h2k_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', show k - 1 + 1 = k by omega]
      omega
    have hM_lt_2k1 : M < 2 ^ (k - 1) := by
      have hl := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
      have hle : Nat.log 2 M + 1 ≤ k - 1 := by dsimp [h₀] at hk_ge; omega
      exact lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) hle)
    have hM_lt_x : ∀ t : Fin m, M < x t := fun t => by
      have hx0_lt := lt_trans hM_lt_2k1 hx0_gt_2k1
      by_cases ht0 : t.1 = 0
      · rwa [show t = ⟨0, hm1⟩ from Fin.ext ht0]
      · have hle : x ⟨0, hm1⟩ < x t := by
          have : g * x ⟨0, hm1⟩ < g * x t := by
            rw [hgx, hgx]; exact (hX_mono t.1 t.2).2 0 (Nat.pos_of_ne_zero ht0)
          exact Nat.lt_of_mul_lt_mul_left this
        exact lt_trans hx0_lt hle
    have hM_lt_m : M < m := by
      have : M + 1 ≤ k := by dsimp [h₀] at hk_ge; omega
      dsimp [m]; omega
    exact ⟨c, m, x, a, hp, hc2, hc_lt_x, hM_lt_x, hM_lt_m, hV1⟩

end CollatzAnalytic.ValleyCarryProductDualArcAndF2SteinerSeparationCore

-- APAF Bioinformatics | ValleyCarryProductDualArcAndF2SteinerSeparationCore.lean | Approved | 2026-12-13
