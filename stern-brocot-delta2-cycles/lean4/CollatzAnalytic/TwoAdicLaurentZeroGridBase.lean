/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PadicTwoLogParamBound

/-!
# Rectangular Laurent Zero Grid & Pure-Integer `2`-Adic Matrix (`#605` Base A2)

Reuses `PadicTwoLogParamBound` (`BivPoly`, `degX`, `evalXY`, `P_shift`, `not_dvd_P_shift`,
`resultant_natDegree_le`, `linearIndependent_exists_nonvanishing_minor`, `binomPoly`) to prove:
1. Rectangular `[0, L₁] × [0, L₂]` bivariate zero estimate `rectGridZeroSet_card_le` with
   base-`e` injectivity of `i + j * e` (`L₁ < e`).
2. Pure-integer `twoAdicLaurentMatrix e b r K R rows` and `exists_nonvanishing_twoAdic_minor`.
-/

namespace CollatzAnalytic.TwoAdicLaurentZeroGridBase

noncomputable section

open scoped BigOperators Classical
open Polynomial Matrix
open CollatzAnalytic.PadicTwoLogUnconditional

/-! ## 1. Rectangular `[0, L₁] × [0, L₂]` Bivariate Zero Estimate -/

/-- Zero set of `P : BivPoly` on the rectangular grid `(i, j) ∈ [0, L₁] × [0, L₂]` at
`(i + j * e, u₁^i * u₂^j)`. -/
noncomputable def rectGridZeroSet (L₁ L₂ e : ℕ) (u₁ u₂ : ℚ) (P : BivPoly) : Finset (ℕ × ℕ) :=
  ((Finset.range (L₁ + 1)) ×ˢ (Finset.range (L₂ + 1))).filter fun ij =>
    evalXY P ((ij.1 + ij.2 * e : ℕ) : ℚ) (u₁ ^ ij.1 * u₂ ^ ij.2) = 0

/-- Base-`e` injectivity of `(i, j) ↦ i + j * e` on `[0, L₁] × [0, L₂]` when `L₁ < e`. -/
lemma xPt_rect_injOn {L₁ L₂ e : ℕ} (hLe : L₁ < e) :
    Set.InjOn (fun ij : ℕ × ℕ => ((ij.1 + ij.2 * e : ℕ) : ℚ))
      ↑((Finset.range (L₁ + 1)) ×ˢ (Finset.range (L₂ + 1))) := by
  intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
  have hi1 : i₁ < e := by
    have := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp h1)).1; omega
  have hi2 : i₂ < e := by
    have := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp h2)).1; omega
  have hn : i₁ + j₁ * e = i₂ + j₂ * e := by exact_mod_cast (show ((i₁ + j₁ * e : ℕ) : ℚ) = ((i₂ + j₂ * e : ℕ) : ℚ) from heq)
  have hj : j₁ = j₂ := by
    have h1' : (i₁ + j₁ * e) / e = j₁ := by
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi1, zero_add]
    have h2' : (i₂ + j₂ * e) / e = j₂ := by
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi2, zero_add]
    rw [← h1', ← h2', hn]
  subst hj
  exact Prod.ext (by omega) rfl

/-- Rectangular grid zero bound. -/
def rectZeroBound (L₁ L₂ k r : ℕ) : ℕ :=
  k + 2 * r + Nat.sqrt (8 * (L₁ + 1) * (L₂ + 1) * k * r)

/-- Subadditivity of `rectZeroBound` under polynomial multiplication (AM-GM). -/
lemma rectZeroBound_add_le (L₁ L₂ k₁ k₂ r₁ r₂ : ℕ) :
    rectZeroBound L₁ L₂ k₁ r₁ + rectZeroBound L₁ L₂ k₂ r₂ ≤
      rectZeroBound L₁ L₂ (k₁ + k₂) (r₁ + r₂) := by
  dsimp only [rectZeroBound]
  have hsqrt : Nat.sqrt (8 * (L₁ + 1) * (L₂ + 1) * k₁ * r₁) +
      Nat.sqrt (8 * (L₁ + 1) * (L₂ + 1) * k₂ * r₂) ≤
      Nat.sqrt (8 * (L₁ + 1) * (L₂ + 1) * (k₁ + k₂) * (r₁ + r₂)) := by
    refine Nat.le_sqrt.mpr ?_
    set A := 8 * (L₁ + 1) * (L₂ + 1)
    set s₁ := Nat.sqrt (A * k₁ * r₁)
    set s₂ := Nat.sqrt (A * k₂ * r₂)
    have hs1 : s₁ ^ 2 ≤ A * k₁ * r₁ := Nat.sqrt_le' _
    have hs2 : s₂ ^ 2 ≤ A * k₂ * r₂ := Nat.sqrt_le' _
    have hcross : (2 * s₁ * s₂) ^ 2 ≤ (A * (k₁ * r₂ + k₂ * r₁)) ^ 2 := by
      calc (2 * s₁ * s₂) ^ 2 = 4 * s₁ ^ 2 * s₂ ^ 2 := by ring
        _ ≤ 4 * (A * k₁ * r₁) * (A * k₂ * r₂) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hs1) hs2
        _ = A ^ 2 * (4 * (k₁ * r₂) * (k₂ * r₁)) := by ring
        _ ≤ A ^ 2 * (k₁ * r₂ + k₂ * r₁) ^ 2 := by
            refine Nat.mul_le_mul_left _ ?_; zify
            nlinarith [sq_nonneg ((k₁ : ℤ) * r₂ - k₂ * r₁)]
        _ = (A * (k₁ * r₂ + k₂ * r₁)) ^ 2 := by ring
    have hcross' : 2 * s₁ * s₂ ≤ A * (k₁ * r₂ + k₂ * r₁) :=
      (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hcross
    calc (s₁ + s₂) * (s₁ + s₂) = s₁ ^ 2 + s₂ ^ 2 + 2 * s₁ * s₂ := by ring
      _ ≤ A * k₁ * r₁ + A * k₂ * r₂ + A * (k₁ * r₂ + k₂ * r₁) := by omega
      _ = A * (k₁ + k₂) * (r₁ + r₂) := by ring
  omega

private lemma card_rectGrid_le_of_xRoot {L₁ L₂ e : ℕ} (hLe : L₁ < e)
    {g : ℚ[X]} (hg : g ≠ 0) :
    (((Finset.range (L₁ + 1)) ×ˢ (Finset.range (L₂ + 1))).filter fun ij =>
      g.eval ((ij.1 + ij.2 * e : ℕ) : ℚ) = 0).card ≤ g.natDegree := by
  set S := ((Finset.range (L₁ + 1)) ×ˢ (Finset.range (L₂ + 1))).filter fun ij =>
    g.eval ((ij.1 + ij.2 * e : ℕ) : ℚ) = 0
  let f : ℕ × ℕ → ℚ := fun ij => ((ij.1 + ij.2 * e : ℕ) : ℚ)
  have hinj : Set.InjOn f ↑S := (xPt_rect_injOn hLe).mono fun _ hij => (Finset.mem_filter.mp hij).1
  have hsub : Finset.image f S ⊆ g.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨ij, hij, rfl⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots hg).mpr (Finset.mem_filter.mp hij).2)
  have h1 := (Finset.card_image_of_injOn hinj).symm
  have h2 := Finset.card_le_card hsub
  have h3 := Multiset.toFinset_card_le g.roots
  have h4 := Polynomial.card_roots' g
  omega

/-- Rectangular `[0, L₁] × [0, L₂]` bivariate zero estimate for arbitrary positive
multiplicatively independent `u₁, u₂ : ℚ`. -/
lemma rectGridZeroSet_card_le {L₁ L₂ e : ℕ} {u₁ u₂ : ℚ}
    (hu1_pos : 0 < u₁) (hu2_pos : 0 < u₂)
    (hy_inj : Function.Injective (fun ab : ℕ × ℕ => u₁ ^ ab.1 * u₂ ^ ab.2))
    (hLe : L₁ < e) :
    ∀ n : ℕ, ∀ P : BivPoly, P ≠ 0 → degX P + P.natDegree ≤ n →
      (rectGridZeroSet L₁ L₂ e u₁ u₂ P).card ≤ rectZeroBound L₁ L₂ (degX P) P.natDegree := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hP_ne hdeg_sum
    by_cases hr0 : P.natDegree = 0
    · obtain ⟨g, hg⟩ := natDegree_eq_zero.mp hr0
      have hg_ne : g ≠ 0 := fun h => hP_ne (by rw [← hg, h, C_0])
      have hset : rectGridZeroSet L₁ L₂ e u₁ u₂ P =
          ((Finset.range (L₁ + 1)) ×ˢ (Finset.range (L₂ + 1))).filter fun ij =>
            g.eval ((ij.1 + ij.2 * e : ℕ) : ℚ) = 0 := by
        ext ij; simp [rectGridZeroSet, ← hg, evalXY_C]
      rw [hset]
      have hle := card_rectGrid_le_of_xRoot (L₂ := L₂) hLe hg_ne
      rw [← hg, degX_C, natDegree_C]; dsimp only [rectZeroBound]; omega
    · by_cases hk0 : degX P = 0
      · let Q : ℚ[X] := P.map (evalRingHom 0)
        have hQ_ne : Q ≠ 0 := by
          intro hQ0; apply hP_ne; ext m
          have hm : (P.coeff m).natDegree = 0 :=
            Nat.eq_zero_of_le_zero (hk0 ▸ coeff_natDegree_le_degX P m)
          obtain ⟨q, hq⟩ := natDegree_eq_zero.mp hm
          have hqm : Q.coeff m = 0 := by rw [hQ0, coeff_zero]
          simp only [Q, coeff_map, coe_evalRingHom] at hqm
          rw [← hq] at hqm ⊢; simp at hqm; simp [hqm]
        have hsub : (rectGridZeroSet L₁ L₂ e u₁ u₂ P).image (fun ij => u₁ ^ ij.1 * u₂ ^ ij.2) ⊆
            Q.roots.toFinset := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨ij, hij, rfl⟩
          rw [Multiset.mem_toFinset, mem_roots hQ_ne, IsRoot.def]
          have hev := (Finset.mem_filter.mp hij).2
          rw [evalXY_degX_zero hk0] at hev; exact hev
        have hc1 := (Finset.card_image_of_injOn (fun a _ b _ h => hy_inj h)
          (s := rectGridZeroSet L₁ L₂ e u₁ u₂ P)).symm
        have hc2 := Finset.card_le_card hsub
        have hc3 := Multiset.toFinset_card_le Q.roots
        have hc4 := Polynomial.card_roots' Q
        have hc5 : Q.natDegree ≤ P.natDegree := natDegree_map_le
        rw [hk0]; dsimp only [rectZeroBound]; simp only [mul_zero, zero_mul, Nat.sqrt_zero, add_zero]
        omega
      · have hk_pos : 1 ≤ degX P := Nat.pos_of_ne_zero hk0
        have hr_pos : 1 ≤ P.natDegree := Nat.pos_of_ne_zero hr0
        by_cases hP0 : P.coeff 0 = 0
        · obtain ⟨P', hP'⟩ := X_dvd_iff.mpr hP0
          have hP'_ne : P' ≠ 0 := fun h => hP_ne (by rw [hP', h, mul_zero])
          have hdegY : P.natDegree = P'.natDegree + 1 := by rw [hP', natDegree_X_mul hP'_ne]
          have hdegX : degX P = degX P' := by rw [hP', degX_X_mul]
          have hsub : rectGridZeroSet L₁ L₂ e u₁ u₂ P ⊆ rectGridZeroSet L₁ L₂ e u₁ u₂ P' := by
            intro ij hij
            rw [rectGridZeroSet, Finset.mem_filter] at hij ⊢
            refine ⟨hij.1, ?_⟩
            have hmul := hij.2; rw [hP', evalXY_mul, evalXY_X] at hmul
            exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
          have hih := ih (degX P' + P'.natDegree) (by omega) P' hP'_ne le_rfl
          have hle_zb : rectZeroBound L₁ L₂ (degX P') P'.natDegree ≤
              rectZeroBound L₁ L₂ (degX P) P.natDegree := by
            rw [hdegX, hdegY]; dsimp only [rectZeroBound]
            have hsq := Nat.sqrt_le_sqrt
              (Nat.mul_le_mul_left (8 * (L₁ + 1) * (L₂ + 1) * degX P') (Nat.le_succ P'.natDegree))
            exact Nat.add_le_add (by omega) hsq
          exact (Finset.card_le_card hsub).trans (hih.trans hle_zb)
        · by_cases hcont_deg : 0 < P.content.natDegree
          · have hc_ne : P.content ≠ 0 := content_eq_zero_iff.not.mpr hP_ne
            have hpp_ne : P.primPart ≠ 0 := P.primPart_ne_zero
            have hdecomp := P.eq_C_content_mul_primPart
            have hdegY : P.natDegree = P.primPart.natDegree := P.natDegree_primPart.symm
            have hdegX : degX P = P.content.natDegree + degX P.primPart := by
              conv_lhs => rw [hdecomp]
              rw [degX_mul (C_ne_zero.mpr hc_ne) hpp_ne, degX_C]
            have hsub : rectGridZeroSet L₁ L₂ e u₁ u₂ P ⊆
                (((Finset.range (L₁ + 1)) ×ˢ (Finset.range (L₂ + 1))).filter fun ij =>
                  P.content.eval ((ij.1 + ij.2 * e : ℕ) : ℚ) = 0) ∪
                  rectGridZeroSet L₁ L₂ e u₁ u₂ P.primPart := by
              intro ij hij
              rw [rectGridZeroSet, Finset.mem_filter] at hij
              rw [Finset.mem_union, Finset.mem_filter, rectGridZeroSet, Finset.mem_filter]
              have hmul := hij.2; conv_lhs at hmul => rw [hdecomp]
              rw [evalXY_mul, evalXY_C] at hmul
              exact (mul_eq_zero.mp hmul).imp (fun h => ⟨hij.1, h⟩) (fun h => ⟨hij.1, h⟩)
            have hc1 := card_rectGrid_le_of_xRoot (L₂ := L₂) hLe hc_ne
            have hih := ih (degX P.primPart + P.primPart.natDegree) (by omega) P.primPart hpp_ne le_rfl
            have hle_zb : P.content.natDegree + rectZeroBound L₁ L₂ (degX P.primPart) P.primPart.natDegree ≤
                rectZeroBound L₁ L₂ (degX P) P.natDegree := by
              rw [hdegX, hdegY]; dsimp only [rectZeroBound]
              have hsq : Nat.sqrt (8 * (L₁ + 1) * (L₂ + 1) * degX P.primPart * P.primPart.natDegree) ≤
                  Nat.sqrt (8 * (L₁ + 1) * (L₂ + 1) * (P.content.natDegree + degX P.primPart) * P.primPart.natDegree) :=
                Nat.sqrt_le_sqrt (Nat.mul_le_mul_right P.primPart.natDegree
                  (Nat.mul_le_mul_left (8 * (L₁ + 1) * (L₂ + 1)) (Nat.le_add_left _ _)))
              omega
            exact (Finset.card_le_card hsub).trans
              ((Finset.card_union_le _ _).trans ((Nat.add_le_add hc1 hih).trans hle_zb))
          · have hP_prim : P.IsPrimitive := by
              have hc_ne : P.content ≠ 0 := content_eq_zero_iff.not.mpr hP_ne
              obtain ⟨q, hq⟩ := natDegree_eq_zero.mp (by omega : P.content.natDegree = 0)
              have hq_ne : q ≠ 0 := fun h => hc_ne (by rw [← hq, h, C_0])
              have hu : IsUnit P.content := by rw [← hq]; exact isUnit_C.mpr hq_ne.isUnit
              rw [isPrimitive_iff_isUnit_of_C_dvd]
              exact fun r hr => isUnit_of_dvd_unit (dvd_content_iff_C_dvd.mpr hr) hu
            let P_rat : Polynomial (RatFunc ℚ) := P.map (algebraMap ℚ[X] (RatFunc ℚ))
            by_cases hIrr : Irreducible P_rat
            · set Z := rectGridZeroSet L₁ L₂ e u₁ u₂ P
              by_contra hbig; push Not at hbig
              set N_z := 8 * (L₁ + 1) * (L₂ + 1) * degX P * P.natDegree
              have hZ_ge : Nat.sqrt N_z + 2 ≤ Z.card := by
                change degX P + 2 * P.natDegree + Nat.sqrt N_z < Z.card at hbig; omega
              have hZ_prod_gt : N_z < Z.card * (Z.card - 1) := by
                have hsq_lt : N_z < (Nat.sqrt N_z + 1) ^ 2 := by
                  simpa [sq] using Nat.lt_succ_sqrt N_z
                have h1 : Nat.sqrt N_z + 1 ≤ Z.card - 1 := by omega
                have h2 : Nat.sqrt N_z + 1 ≤ Z.card := by omega
                have h3 : (Nat.sqrt N_z + 1) ^ 2 ≤ Z.card * (Z.card - 1) := by
                  rw [sq]; exact Nat.mul_le_mul h2 h1
                exact lt_of_lt_of_le hsq_lt h3
              let shifts : Finset (ℤ × ℤ) :=
                (Finset.Icc (-(L₁ : ℤ)) L₁ ×ˢ Finset.Icc (-(L₂ : ℤ)) L₂).erase (0, 0)
              let diffMap : (ℕ × ℕ) × (ℕ × ℕ) → ℤ × ℤ :=
                fun pp => ((pp.2.1 : ℤ) - pp.1.1, (pp.2.2 : ℤ) - pp.1.2)
              have hmaps : ∀ pp ∈ Z.offDiag, diffMap pp ∈ shifts := by
                intro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hpp
                rw [Finset.mem_offDiag] at hpp; dsimp only at hpp
                have hp1 := Finset.mem_product.mp (Finset.mem_filter.mp hpp.1).1
                have hp2 := Finset.mem_product.mp (Finset.mem_filter.mp hpp.2.1).1
                simp only [Finset.mem_range] at hp1 hp2
                have hx1 : (x₁ : ℤ) ≤ L₁ := by exact_mod_cast (show x₁ ≤ L₁ by omega)
                have hy1 : (y₁ : ℤ) ≤ L₂ := by exact_mod_cast (show y₁ ≤ L₂ by omega)
                have hx2 : (x₂ : ℤ) ≤ L₁ := by exact_mod_cast (show x₂ ≤ L₁ by omega)
                have hy2 : (y₂ : ℤ) ≤ L₂ := by exact_mod_cast (show y₂ ≤ L₂ by omega)
                rw [Finset.mem_erase]
                dsimp only [diffMap]
                refine ⟨?_, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                  Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
                intro heq
                have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
                have hx_eq : x₁ = x₂ := by omega
                have hy_eq : y₁ = y₂ := by omega
                exact hpp.2.2 (Prod.ext hx_eq hy_eq)
              have hshifts_card : shifts.card ≤ 4 * (L₁ + 1) * (L₂ + 1) := by
                have hle := Finset.card_le_card (Finset.erase_subset (0, 0)
                  (Finset.Icc (-(L₁ : ℤ)) L₁ ×ˢ Finset.Icc (-(L₂ : ℤ)) L₂))
                rw [Finset.card_product, Int.card_Icc, Int.card_Icc] at hle
                have h1 : ((L₁ : ℤ) + 1 - -(L₁ : ℤ)).toNat = 2 * L₁ + 1 := by omega
                have h2 : ((L₂ : ℤ) + 1 - -(L₂ : ℤ)).toNat = 2 * L₂ + 1 := by omega
                rw [h1, h2] at hle; nlinarith
              have hfiber_bound : ∀ ab ∈ shifts,
                  (Z.offDiag.filter fun pp => diffMap pp = ab).card ≤ 2 * degX P * P.natDegree := by
                intro ab hab
                have hab_ne : ab ≠ (0, 0) := (Finset.mem_erase.mp hab).1
                let Δ : ℚ := (ab.1 : ℚ) + (ab.2 : ℚ) * e
                let lam : ℚ := u₁ ^ ab.1 * u₂ ^ ab.2
                have hlam_pos : 0 < lam := by positivity
                have hlam_ne : lam ≠ 1 := by
                  intro hlam1
                  have hsplit : ∀ (u : ℚ) (z : ℤ), 0 < u →
                      u ^ z = u ^ z.toNat * (u ^ (-z).toNat)⁻¹ := fun u z hu => by
                    rcases le_or_gt 0 z with hz | hz
                    · rw [show (-z).toNat = 0 by omega, pow_zero, inv_one, mul_one,
                        ← zpow_natCast, Int.toNat_of_nonneg hz]
                    · rw [show z.toNat = 0 by omega, pow_zero, one_mul,
                        ← zpow_natCast, show ((-z).toNat : ℤ) = -z by omega, _root_.zpow_neg, inv_inv]
                  have heq_pos : u₁ ^ ab.1.toNat * u₂ ^ ab.2.toNat =
                      u₁ ^ (-ab.1).toNat * u₂ ^ (-ab.2).toNat := by
                    dsimp only [lam] at hlam1
                    rw [hsplit u₁ ab.1 hu1_pos, hsplit u₂ ab.2 hu2_pos] at hlam1
                    have hu1p : u₁ ^ (-ab.1).toNat ≠ 0 := by positivity
                    have hu2p : u₂ ^ (-ab.2).toNat ≠ 0 := by positivity
                    field_simp [hu1p, hu2p] at hlam1; exact hlam1
                  have hinj_eq := hy_inj (a₁ := (ab.1.toNat, ab.2.toNat))
                    (a₂ := ((-ab.1).toNat, (-ab.2).toNat)) heq_pos
                  exact hab_ne (Prod.ext (by have := (Prod.mk.inj hinj_eq).1; omega)
                    (by have := (Prod.mk.inj hinj_eq).2; omega))
                let Q := P_shift P Δ lam
                have hnot_dvd : ¬ (P ∣ Q) := not_dvd_P_shift P hr_pos hP0 Δ lam hlam_pos hlam_ne
                let Q_rat : Polynomial (RatFunc ℚ) := Q.map (algebraMap ℚ[X] (RatFunc ℚ))
                have hnot_dvd_rat : ¬ (P_rat ∣ Q_rat) := by
                  rwa [← IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map (RatFunc ℚ) hP_prim]
                have hres_rat_ne : Polynomial.resultant P_rat Q_rat ≠ 0 :=
                  Polynomial.resultant_ne_zero P_rat Q_rat (hIrr.coprime_iff_not_dvd.mpr hnot_dvd_rat)
                have hres_ne : Polynomial.resultant P Q ≠ 0 := by
                  intro h0; apply hres_rat_ne
                  have hinj_alg := FaithfulSMul.algebraMap_injective ℚ[X] (RatFunc ℚ)
                  change Polynomial.resultant P_rat Q_rat P_rat.natDegree Q_rat.natDegree = 0
                  rw [natDegree_map_eq_of_injective hinj_alg P,
                    natDegree_map_eq_of_injective hinj_alg Q,
                    Polynomial.resultant_map_map, h0, map_zero]
                have hres_deg : (Polynomial.resultant P Q).natDegree ≤ 2 * degX P * P.natDegree := by
                  have hd := resultant_natDegree_le P Q
                  have h1 := P_shift_natDegree_le P Δ lam
                  have h2 := degX_P_shift_le P Δ lam
                  rw [max_eq_left h2] at hd; nlinarith
                obtain ⟨A_res, B_res, _, _, hres_eq⟩ :=
                  Polynomial.exists_mul_add_mul_eq_C_resultant P Q le_rfl le_rfl (Or.inl (by omega))
                let fib := Z.offDiag.filter fun pp => diffMap pp = ab
                have hinj_fib : Set.InjOn (fun pp : (ℕ × ℕ) × (ℕ × ℕ) => pp.1) ↑fib := by
                  intro ⟨a₁, b₁⟩ ha1 ⟨a₂, b₂⟩ ha2 heq1; dsimp at heq1; subst heq1
                  have hda := (Finset.mem_filter.mp (Finset.mem_coe.mp ha1)).2
                  have hdb := (Finset.mem_filter.mp (Finset.mem_coe.mp ha2)).2
                  dsimp only [diffMap] at hda hdb
                  have h1 := (Prod.mk.inj (hda.trans hdb.symm)).1
                  have h2 := (Prod.mk.inj (hda.trans hdb.symm)).2
                  have hf1 : b₁.1 = b₂.1 := by omega
                  have hf2 : b₁.2 = b₂.2 := by omega
                  exact Prod.ext rfl (Prod.ext hf1 hf2)
                have hfib_sub : fib.image (fun pp => pp.1) ⊆
                    ((Finset.range (L₁ + 1)) ×ˢ (Finset.range (L₂ + 1))).filter fun ij =>
                      (Polynomial.resultant P Q).eval ((ij.1 + ij.2 * e : ℕ) : ℚ) = 0 := by
                  intro p₁ hp1
                  rcases Finset.mem_image.mp hp1 with ⟨⟨p₁', p₂'⟩, hmem, rfl⟩
                  have hmem' := Finset.mem_filter.mp hmem
                  have hp1_Z := Finset.mem_filter.mp (Finset.mem_offDiag.mp hmem'.1).1
                  have hp2_Z := Finset.mem_filter.mp (Finset.mem_offDiag.mp hmem'.1).2.1
                  rw [Finset.mem_filter]; refine ⟨hp1_Z.1, ?_⟩
                  have hdiff := hmem'.2; dsimp only [diffMap] at hdiff
                  have hx_sh : ((p₁'.1 + p₁'.2 * e : ℕ) : ℚ) + Δ = ((p₂'.1 + p₂'.2 * e : ℕ) : ℚ) := by
                    have ha1 : (ab.1 : ℚ) = (p₂'.1 : ℚ) - p₁'.1 := by
                      exact_mod_cast (Prod.mk.inj hdiff).1.symm
                    have ha2 : (ab.2 : ℚ) = (p₂'.2 : ℚ) - p₁'.2 := by
                      exact_mod_cast (Prod.mk.inj hdiff).2.symm
                    dsimp only [Δ]; rw [ha1, ha2]; push_cast; ring
                  have hy_sh : lam * (u₁ ^ p₁'.1 * u₂ ^ p₁'.2) = u₁ ^ p₂'.1 * u₂ ^ p₂'.2 := by
                    have ha1 : ab.1 = (p₂'.1 : ℤ) - p₁'.1 := (Prod.mk.inj hdiff).1.symm
                    have ha2 : ab.2 = (p₂'.2 : ℤ) - p₁'.2 := (Prod.mk.inj hdiff).2.symm
                    dsimp only [lam]; rw [ha1, ha2, ← zpow_natCast u₁ p₁'.1,
                      ← zpow_natCast u₂ p₁'.2, ← zpow_natCast u₁ p₂'.1, ← zpow_natCast u₂ p₂'.2]
                    calc (u₁ ^ ((p₂'.1 : ℤ) - p₁'.1) * u₂ ^ ((p₂'.2 : ℤ) - p₁'.2)) *
                            (u₁ ^ (p₁'.1 : ℤ) * u₂ ^ (p₁'.2 : ℤ))
                        = (u₁ ^ ((p₂'.1 : ℤ) - p₁'.1) * u₁ ^ (p₁'.1 : ℤ)) *
                            (u₂ ^ ((p₂'.2 : ℤ) - p₁'.2) * u₂ ^ (p₁'.2 : ℤ)) := by ring
                      _ = u₁ ^ (p₂'.1 : ℤ) * u₂ ^ (p₂'.2 : ℤ) := by
                            rw [← zpow_add₀ hu1_pos.ne', ← zpow_add₀ hu2_pos.ne']; ring_nf
                  have hQ1 : evalXY Q ((p₁'.1 + p₁'.2 * e : ℕ) : ℚ) (u₁ ^ p₁'.1 * u₂ ^ p₁'.2) = 0 := by
                    dsimp only [Q]; rw [evalXY_P_shift, hx_sh, hy_sh]; exact hp2_Z.2
                  have hev := congrArg (fun F =>
                    evalXY F ((p₁'.1 + p₁'.2 * e : ℕ) : ℚ) (u₁ ^ p₁'.1 * u₂ ^ p₁'.2)) hres_eq
                  rw [evalXY_add, evalXY_mul, evalXY_mul, evalXY_C, hp1_Z.2, hQ1,
                    zero_mul, zero_mul, add_zero] at hev
                  exact hev.symm
                exact ((Finset.card_image_of_injOn hinj_fib).symm ▸ Finset.card_le_card hfib_sub).trans
                  ((card_rectGrid_le_of_xRoot (L₂ := L₂) hLe hres_ne).trans hres_deg)
              have hcard_off : Z.offDiag.card = Z.card * (Z.card - 1) := by
                rw [Finset.offDiag_card]
                calc Z.card * Z.card - Z.card = Z.card * Z.card - Z.card * 1 := by rw [mul_one]
                  _ = Z.card * (Z.card - 1) := (Nat.mul_sub_left_distrib _ _ _).symm
              have hsum_eq : Z.offDiag.card =
                  ∑ ab ∈ shifts, (Z.offDiag.filter fun pp => diffMap pp = ab).card := by
                rw [← Finset.card_biUnion]
                · congr 1; ext pp
                  simp only [Finset.mem_biUnion, Finset.mem_filter]
                  exact ⟨fun h => ⟨diffMap pp, hmaps pp h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
                · intro ab₁ _ ab₂ _ hne
                  exact Finset.disjoint_left.mpr fun pp h1 h2 =>
                    hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
              have hfin : Z.card * (Z.card - 1) ≤ N_z := by
                rw [← hcard_off, hsum_eq]
                calc ∑ ab ∈ shifts, (Z.offDiag.filter fun pp => diffMap pp = ab).card
                    ≤ shifts.card * (2 * degX P * P.natDegree) := by
                        simpa [smul_eq_mul] using Finset.sum_le_sum hfiber_bound
                  _ ≤ (4 * (L₁ + 1) * (L₂ + 1)) * (2 * degX P * P.natDegree) :=
                        Nat.mul_le_mul_right _ hshifts_card
                  _ = N_z := by dsimp only [N_z]; ring
              omega
            · have hnot_irr : ¬ Irreducible P := by
                rwa [IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ) hP_prim]
              have hnot_unit : ¬ IsUnit P := by
                rintro ⟨u, hu⟩
                have hd := congrArg natDegree u.mul_inv
                rw [natDegree_mul u.ne_zero u⁻¹.ne_zero, natDegree_one, hu] at hd; omega
              have hdecomp : ∃ A B : BivPoly, P = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
                by_contra hnone; push Not at hnone
                exact hnot_irr ⟨hnot_unit, fun a b hab => by
                  by_contra hboth; rw [not_or] at hboth
                  exact hboth.2 (hnone a b hab hboth.1)⟩
              obtain ⟨A, B, hAB, hAnu, hBnu⟩ := hdecomp
              have hA_ne : A ≠ 0 := fun h => hP_ne (by rw [hAB, h, zero_mul])
              have hB_ne : B ≠ 0 := fun h => hP_ne (by rw [hAB, h, mul_zero])
              have hA_prim : A.IsPrimitive := isPrimitive_of_dvd hP_prim ⟨B, hAB⟩
              have hB_prim : B.IsPrimitive := isPrimitive_of_dvd hP_prim ⟨A, by rw [hAB, mul_comm]⟩
              have hA_degY : 1 ≤ A.natDegree := by
                by_contra h0
                obtain ⟨g, hg⟩ := natDegree_eq_zero.mp (by omega : A.natDegree = 0)
                have hgu : IsUnit g := isPrimitive_iff_isUnit_of_C_dvd.mp (hg ▸ hA_prim) g dvd_rfl
                exact hAnu (by rw [← hg]; exact IsUnit.map C hgu)
              have hB_degY : 1 ≤ B.natDegree := by
                by_contra h0
                obtain ⟨g, hg⟩ := natDegree_eq_zero.mp (by omega : B.natDegree = 0)
                have hgu : IsUnit g := isPrimitive_iff_isUnit_of_C_dvd.mp (hg ▸ hB_prim) g dvd_rfl
                exact hBnu (by rw [← hg]; exact IsUnit.map C hgu)
              have hdegY_add : P.natDegree = A.natDegree + B.natDegree := by
                rw [hAB, natDegree_mul hA_ne hB_ne]
              have hdegX_add : degX P = degX A + degX B := by
                rw [hAB, degX_mul hA_ne hB_ne]
              have hsub : rectGridZeroSet L₁ L₂ e u₁ u₂ P ⊆
                  rectGridZeroSet L₁ L₂ e u₁ u₂ A ∪ rectGridZeroSet L₁ L₂ e u₁ u₂ B := by
                intro ij hij
                rw [rectGridZeroSet, Finset.mem_filter] at hij
                rw [Finset.mem_union, rectGridZeroSet, Finset.mem_filter,
                  rectGridZeroSet, Finset.mem_filter]
                have hmul := hij.2; rw [hAB, evalXY_mul] at hmul
                exact (mul_eq_zero.mp hmul).imp (fun h => ⟨hij.1, h⟩) (fun h => ⟨hij.1, h⟩)
              have ihA := ih (degX A + A.natDegree) (by omega) A hA_ne le_rfl
              have ihB := ih (degX B + B.natDegree) (by omega) B hB_ne le_rfl
              have hzb := rectZeroBound_add_le L₁ L₂ (degX A) (degX B) A.natDegree B.natDegree
              rw [← hdegX_add, ← hdegY_add] at hzb
              exact (Finset.card_le_card hsub).trans
                ((Finset.card_union_le _ _).trans ((Nat.add_le_add ihA ihB).trans hzb))

/-! ## 2. Pure-Integer `2`-Adic Laurent Matrix & Non-Vanishing Minor -/

/-- Denominator-free pure-integer `(K * R) × (K * R)` `2`-adic Laurent interpolation matrix. -/
def twoAdicLaurentMatrix (e : ℕ) (b r : ℤ) (K R : ℕ) (rows : Fin (K * R) → ℕ × ℕ) :
    Matrix (Fin (K * R)) (Fin (K * R)) ℤ :=
  Matrix.of fun idx col =>
    let ij := rows idx
    let k := col.val / R
    let s := col.val % R
    (Nat.choose (ij.1 + ij.2 * e) k : ℤ) * 9 ^ (ij.1 * s) *
      (r ^ 2) ^ (ij.2 * s) * (b ^ 2) ^ (ij.2 * (R - 1 - s))

/-- Existence of a non-vanishing minor of `twoAdicLaurentMatrix` inside `[0, L₁] × [0, L₂]`. -/
lemma exists_nonvanishing_twoAdic_minor {e K R L₁ L₂ : ℕ} {b r : ℤ}
    (hb0 : b ≠ 0) (hr0 : r ≠ 0) (hLe : L₁ < e) (hK : 1 ≤ K) (hR : 2 ≤ R)
    (hy_inj : Function.Injective
      (fun ab : ℕ × ℕ => (9 : ℚ) ^ ab.1 * (((r : ℚ) ^ 2) / ((b : ℚ) ^ 2)) ^ ab.2))
    (hgrid_big : rectZeroBound L₁ L₂ (K - 1) (R - 1) < (L₁ + 1) * (L₂ + 1)) :
    ∃ rows : Fin (K * R) → ℕ × ℕ,
      (∀ idx, (rows idx).1 ≤ L₁ ∧ (rows idx).2 ≤ L₂) ∧
      (twoAdicLaurentMatrix e b r K R rows).det ≠ 0 := by
  let Grid := (Finset.range (L₁ + 1)) ×ˢ (Finset.range (L₂ + 1))
  let α := {ij : ℕ × ℕ // ij ∈ Grid}
  let u₁ : ℚ := 9
  let u₂ : ℚ := (r : ℚ) ^ 2 / (b : ℚ) ^ 2
  have hu1_pos : (0 : ℚ) < u₁ := by positivity
  have hu2_pos : (0 : ℚ) < u₂ := by positivity
  have hR_pos : 0 < R := by omega
  let colsFn : Fin (K * R) → α → ℚ := fun col ij =>
    (((ij.1.1 + ij.1.2 * e).choose (col.val / R) : ℕ) : ℚ) *
      (u₁ ^ ij.1.1 * u₂ ^ ij.1.2) ^ (col.val % R)
  by_cases hlin : LinearIndependent ℚ colsFn
  · obtain ⟨rows_sub, hrows_det⟩ := linearIndependent_exists_nonvanishing_minor (K * R) colsFn hlin
    let rows : Fin (K * R) → ℕ × ℕ := fun idx => (rows_sub idx).1
    refine ⟨rows, fun idx => ?_, fun hdet0 => hrows_det ?_⟩
    · have hm := Finset.mem_product.mp (rows_sub idx).2
      simp only [Finset.mem_range] at hm
      dsimp only [rows]
      exact ⟨Nat.lt_succ_iff.mp hm.1, Nat.lt_succ_iff.mp hm.2⟩
    · let dRow : Fin (K * R) → ℚ := fun idx => ((b : ℚ) ^ 2) ^ ((rows idx).2 * (R - 1))
      have hd_ne : ∀ idx, dRow idx ≠ 0 := fun _ => by positivity
      have hscale : (twoAdicLaurentMatrix e b r K R rows).map (Int.castRingHom ℚ) =
          Matrix.diagonal dRow * Matrix.of (fun idx col => colsFn col (rows_sub idx)) := by
        ext idx col
        have hs_lt : col.val % R < R := Nat.mod_lt col.val hR_pos
        simp only [Matrix.map_apply, Int.coe_castRingHom, twoAdicLaurentMatrix, Matrix.of_apply,
          Matrix.diagonal_mul, dRow, colsFn, u₁, u₂, rows]
        push_cast
        have hpow_u2 : ((r : ℚ) ^ 2 / (b : ℚ) ^ 2) ^ ((rows_sub idx).1.2 * (col.val % R)) =
            ((r : ℚ) ^ 2) ^ ((rows_sub idx).1.2 * (col.val % R)) /
              ((b : ℚ) ^ 2) ^ ((rows_sub idx).1.2 * (col.val % R)) := div_pow _ _ _
        have hsplit : (rows_sub idx).1.2 * (R - 1) =
            (rows_sub idx).1.2 * (col.val % R) + (rows_sub idx).1.2 * (R - 1 - col.val % R) := by
          rw [← mul_add]; congr 1; omega
        rw [mul_pow, ← pow_mul (9 : ℚ), ← pow_mul ((r : ℚ) ^ 2 / (b : ℚ) ^ 2), hpow_u2, hsplit, pow_add]
        have hbn : ((b : ℚ) ^ 2) ^ ((rows_sub idx).1.2 * (col.val % R)) ≠ 0 := by positivity
        field_simp [hbn]
      have hdet_q : ((twoAdicLaurentMatrix e b r K R rows).map (Int.castRingHom ℚ)).det = 0 := by
        change ((Int.castRingHom ℚ).mapMatrix _).det = 0
        rw [← RingHom.map_det, hdet0, map_zero]
      rw [hscale, Matrix.det_mul, Matrix.det_diagonal] at hdet_q
      exact (mul_eq_zero.mp hdet_q).resolve_left (Finset.prod_ne_zero_iff.mpr fun i _ => hd_ne i)
  · exfalso
    rw [Fintype.not_linearIndependent_iff] at hlin
    rcases hlin with ⟨c, hsum, col₀, hc0⟩
    let cKR : ℕ → ℕ → ℚ := fun k s =>
      if h : k < K ∧ s < R then c ⟨k * R + s, by nlinarith⟩ else 0
    let P : BivPoly := ∑ s ∈ Finset.range R,
      C (∑ k ∈ Finset.range K, C (cKR k s) * binomPoly k) * (X : BivPoly) ^ s
    have hP_coeff : ∀ s < R, P.coeff s = ∑ k ∈ Finset.range K, C (cKR k s) * binomPoly k := by
      intro s hs; dsimp only [P]; rw [poly_sum_coeff]
      simp only [coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single s]
      · simp
      · intro a _ has; simp [has.symm]
      · intro hm; exact False.elim (hm (Finset.mem_range.mpr hs))
    have hP_ne : P ≠ 0 := by
      let s₀ := col₀.val % R; let k₀ := col₀.val / R
      have hs0 : s₀ < R := Nat.mod_lt col₀.val hR_pos
      have hk0 : k₀ < K := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq col₀.isLt (Nat.mul_comm K R))
      have hcKR0 : cKR k₀ s₀ ≠ 0 := by
        dsimp only [cKR]; split_ifs with hkr
        · have : (⟨k₀ * R + s₀, by nlinarith⟩ : Fin (K * R)) = col₀ := by
            ext; dsimp only [k₀, s₀]; rw [mul_comm, Nat.div_add_mod]
          simpa [this] using hc0
        · exact False.elim (hkr ⟨hk0, hs0⟩)
      let Sk := (Finset.range K).filter fun k => cKR k s₀ ≠ 0
      have hSk_ne : Sk.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk0, hcKR0⟩⟩
      let kmax := Sk.max' hSk_ne
      have hkmax_spec := Finset.mem_filter.mp (Finset.max'_mem Sk hSk_ne)
      have hcoeff_top : (P.coeff s₀).coeff kmax ≠ 0 := by
        rw [hP_coeff s₀ hs0, poly_sum_coeff, Finset.sum_eq_single kmax]
        · rw [coeff_C_mul, binomPoly_coeff_self]
          exact mul_ne_zero hkmax_spec.2 (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero kmax)))
        · intro k hk hkne; rw [coeff_C_mul]
          rcases lt_or_gt_of_ne hkne with hlt | hgt
          · rw [coeff_eq_zero_of_natDegree_lt (by rw [binomPoly_natDegree]; exact hlt), mul_zero]
          · have hck0 : cKR k s₀ = 0 := by
              by_contra hne
              have := Finset.le_max' Sk k (Finset.mem_filter.mpr ⟨hk, hne⟩); omega
            rw [hck0, zero_mul]
        · intro hm; exact False.elim (hm hkmax_spec.1)
      intro hP0; exact hcoeff_top (by rw [hP0, coeff_zero, coeff_zero])
    have hP_degY : P.natDegree ≤ R - 1 := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun s hs => ?_
      dsimp only [P]; rw [poly_sum_coeff]
      refine Finset.sum_eq_zero fun a ha => ?_
      simp only [coeff_C_mul_X_pow]
      have : a ≠ s := by have := Finset.mem_range.mp ha; omega
      simp [this.symm]
    have hP_degX : degX P ≤ K - 1 := by
      refine Finset.sup_le fun s _ => ?_
      by_cases hs : s < R
      · rw [hP_coeff s hs]
        refine (natDegree_sum_le _ _).trans (Finset.sup_le fun k hk => ?_)
        refine natDegree_mul_le.trans ?_
        rw [natDegree_C, zero_add, binomPoly_natDegree]
        have := Finset.mem_range.mp hk; omega
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), natDegree_zero]; exact Nat.zero_le _
    have hzero_all : (rectGridZeroSet L₁ L₂ e u₁ u₂ P).card = (L₁ + 1) * (L₂ + 1) := by
      have heq_grid : rectGridZeroSet L₁ L₂ e u₁ u₂ P = Grid := by
        ext ij
        refine ⟨fun h => (Finset.mem_filter.mp h).1, fun hij => Finset.mem_filter.mpr ⟨hij, ?_⟩⟩
        have hsum_ij := congrFun hsum ⟨ij, hij⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum_ij
        have hev_sum : ∀ (t : Finset ℕ) (f : ℕ → BivPoly) (x y : ℚ),
            evalXY (∑ m ∈ t, f m) x y = ∑ m ∈ t, evalXY (f m) x y := fun t f x y => by
          simp only [evalXY, Polynomial.map_sum]
          change (evalRingHom y) (∑ m ∈ t, (f m).map (evalRingHom x)) = _
          rw [map_sum]; rfl
        dsimp only [P]; rw [hev_sum]
        have hterm : ∀ s ∈ Finset.range R,
            evalXY (C (∑ k ∈ Finset.range K, C (cKR k s) * binomPoly k) * (X : BivPoly) ^ s)
              ((ij.1 + ij.2 * e : ℕ) : ℚ) (u₁ ^ ij.1 * u₂ ^ ij.2) =
            ∑ k ∈ Finset.range K, cKR k s *
              (((ij.1 + ij.2 * e).choose k : ℕ) : ℚ) * (u₁ ^ ij.1 * u₂ ^ ij.2) ^ s := by
          intro s _; rw [evalXY_mul, evalXY_C, show evalXY ((X : BivPoly) ^ s) _ _ =
            (u₁ ^ ij.1 * u₂ ^ ij.2) ^ s by simp [evalXY]]
          change (evalRingHom _) (∑ k ∈ Finset.range K, C (cKR k s) * binomPoly k) * _ = _
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          change (C (cKR k s) * binomPoly k).eval _ * _ = _
          rw [eval_mul, eval_C, eval_binomPoly_nat, mul_assoc]
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        have hbij : (∑ k ∈ Finset.range K, ∑ s ∈ Finset.range R,
            cKR k s * (((ij.1 + ij.2 * e).choose k : ℕ) : ℚ) * (u₁ ^ ij.1 * u₂ ^ ij.2) ^ s) =
            ∑ col : Fin (K * R), c col * colsFn col ⟨ij, hij⟩ := by
          rw [← Fin.sum_univ_eq_sum_range,
            ← Finset.sum_congr rfl fun k _ => Fin.sum_univ_eq_sum_range _ R, ← Finset.sum_product']
          refine Finset.sum_bij (fun (ks : Fin K × Fin R) _ =>
              (⟨ks.1.val * R + ks.2.val, by have := ks.1.isLt; have := ks.2.isLt; nlinarith⟩ : Fin (K * R)))
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro ⟨k₁, s₁⟩ _ ⟨k₂, s₂⟩ _ heq
            have hv := congrArg Fin.val heq; dsimp at hv
            have hk_eq : k₁ = k₂ := Fin.ext (by
              by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> nlinarith [s₁.isLt, s₂.isLt])
            have hs_eq : s₁ = s₂ := Fin.ext (by
              have : k₁.val = k₂.val := congrArg Fin.val hk_eq; nlinarith [s₁.isLt, s₂.isLt])
            exact Prod.ext hk_eq hs_eq
          · intro col _
            refine ⟨(⟨col.val / R, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq col.isLt (Nat.mul_comm K R))⟩,
              ⟨col.val % R, Nat.mod_lt col.val hR_pos⟩), Finset.mem_univ _, ?_⟩
            ext; dsimp; rw [mul_comm, Nat.div_add_mod]
          · intro ⟨k, s⟩ _
            have hdiv : (k.val * R + s.val) / R = k.val := by
              rw [add_comm, Nat.mul_comm k.val R, Nat.add_mul_div_left _ _ hR_pos,
                Nat.div_eq_of_lt s.isLt, zero_add]
            have hmod : (k.val * R + s.val) % R = s.val := by
              rw [add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
            dsimp only [cKR, colsFn]
            have hks : k.val < K ∧ s.val < R := ⟨k.isLt, s.isLt⟩
            simp only [hks, and_self, ↓reduceDIte, hdiv, hmod]; ring
        rw [hbij]; exact hsum_ij
      rw [heq_grid]; simp [Grid]
    have hbd := rectGridZeroSet_card_le (L₁ := L₁) (L₂ := L₂) (e := e)
      hu1_pos hu2_pos hy_inj hLe (degX P + P.natDegree) P hP_ne le_rfl
    have hmono : rectZeroBound L₁ L₂ (degX P) P.natDegree ≤ rectZeroBound L₁ L₂ (K - 1) (R - 1) := by
      dsimp only [rectZeroBound]
      have hsq : Nat.sqrt (8 * (L₁ + 1) * (L₂ + 1) * degX P * P.natDegree) ≤
          Nat.sqrt (8 * (L₁ + 1) * (L₂ + 1) * (K - 1) * (R - 1)) :=
        Nat.sqrt_le_sqrt (by
          rw [mul_assoc (8 * (L₁ + 1) * (L₂ + 1)), mul_assoc (8 * (L₁ + 1) * (L₂ + 1))]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hP_degX hP_degY))
      omega
    omega

end

end CollatzAnalytic.TwoAdicLaurentZeroGridBase

/- APAF Bioinformatics | TwoAdicLaurentZeroGridBase.lean | Approved | 2026-12-20 -/
