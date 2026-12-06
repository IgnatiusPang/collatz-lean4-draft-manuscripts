/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PadicMultilinearValLower

namespace CollatzAnalytic.PadicTwoLogUnconditional

open scoped BigOperators Classical
open Polynomial Matrix
open CollatzLean
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.PadicPrimeGrowth
open CollatzAnalytic.MultiPrimeTransferExclusion
open CollatzAnalytic.SturmianDiscrepancyCycles

/-! ### 4(b) Bivariate Polynomial Algebra in `Q[X][Y]` -/

abbrev BivPoly := Polynomial ℚ[X]

lemma poly_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (lcoeff R n) f s

noncomputable def degX (P : BivPoly) : ℕ :=
  P.support.sup fun m => (P.coeff m).natDegree

private lemma coeff_natDegree_le_degX (P : BivPoly) (m : ℕ) :
    (P.coeff m).natDegree ≤ degX P := by
  by_cases hm : m ∈ P.support
  · exact Finset.le_sup (f := fun k => (P.coeff k).natDegree) hm
  · rw [notMem_support_iff.mp hm, natDegree_zero]
    exact Nat.zero_le _

private lemma degX_zero : degX 0 = 0 := by simp [degX]

private lemma degX_C (g : ℚ[X]) : degX (C g) = g.natDegree := by
  by_cases hg : g = 0
  · simp [hg, degX]
  · simp [degX, Polynomial.support_C hg]

private lemma degX_X : degX (X : BivPoly) = 0 := by
  simp [degX, Polynomial.support_X]

private lemma degX_add_le (A B : BivPoly) : degX (A + B) ≤ max (degX A) (degX B) := by
  refine Finset.sup_le fun m _ => ?_
  rw [coeff_add]
  exact le_trans (natDegree_add_le _ _) (max_le_max (coeff_natDegree_le_degX A m) (coeff_natDegree_le_degX B m))

private lemma degX_sum_le {ι : Type*} (s : Finset ι) (f : ι → BivPoly) (D : ℕ)
    (hf : ∀ x ∈ s, degX (f x) ≤ D) : degX (∑ x ∈ s, f x) ≤ D := by
  induction s using Finset.induction with
  | empty => simp [degX_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (degX_add_le _ _) (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private lemma degX_mul_le (A B : BivPoly) : degX (A * B) ≤ degX A + degX B := by
  refine Finset.sup_le fun m _ => ?_
  rw [coeff_mul]
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun ij _ => ?_)
  exact le_trans natDegree_mul_le (Nat.add_le_add (coeff_natDegree_le_degX A ij.1)
    (coeff_natDegree_le_degX B ij.2))

private lemma degX_mul {A B : BivPoly} (hA : A ≠ 0) (hB : B ≠ 0) :
    degX (A * B) = degX A + degX B := by
  refine le_antisymm (degX_mul_le A B) ?_
  by_cases hsum0 : degX A + degX B = 0
  · omega
  have hAsupp : A.support.Nonempty := Polynomial.support_nonempty.mpr hA
  have hBsupp : B.support.Nonempty := Polynomial.support_nonempty.mpr hB
  obtain ⟨mA₀, hmA₀_mem, hmA₀_eq⟩ := Finset.exists_mem_eq_sup A.support hAsupp (fun m => (A.coeff m).natDegree)
  obtain ⟨mB₀, hmB₀_mem, hmB₀_eq⟩ := Finset.exists_mem_eq_sup B.support hBsupp (fun m => (B.coeff m).natDegree)
  let SA := A.support.filter fun m => (A.coeff m).natDegree = degX A
  let SB := B.support.filter fun m => (B.coeff m).natDegree = degX B
  have hSA_ne : SA.Nonempty := ⟨mA₀, Finset.mem_filter.mpr ⟨hmA₀_mem, hmA₀_eq.symm⟩⟩
  have hSB_ne : SB.Nonempty := ⟨mB₀, Finset.mem_filter.mpr ⟨hmB₀_mem, hmB₀_eq.symm⟩⟩
  obtain ⟨mA, hmA_mem, hmA_max⟩ := SA.exists_max_image id hSA_ne
  obtain ⟨mB, hmB_mem, hmB_max⟩ := SB.exists_max_image id hSB_ne
  have hmA_spec := Finset.mem_filter.mp hmA_mem
  have hmB_spec := Finset.mem_filter.mp hmB_mem
  have hmain_deg : (A.coeff mA * B.coeff mB).natDegree = degX A + degX B := by
    rw [natDegree_mul (mem_support_iff.mp hmA_spec.1) (mem_support_iff.mp hmB_spec.1),
      hmA_spec.2, hmB_spec.2]
  have hsplit : (A * B).coeff (mA + mB) = A.coeff mA * B.coeff mB +
      ∑ ij ∈ (Finset.antidiagonal (mA + mB)).erase (mA, mB), A.coeff ij.1 * B.coeff ij.2 := by
    let term : ℕ × ℕ → ℚ[X] := fun ij => A.coeff ij.1 * B.coeff ij.2
    have hmem_diag : (mA, mB) ∈ Finset.antidiagonal (mA + mB) :=
      Finset.mem_antidiagonal.mpr (rfl : mA + mB = mA + mB)
    have hsplit0 := Finset.add_sum_erase (Finset.antidiagonal (mA + mB)) term hmem_diag
    rw [coeff_mul]
    exact hsplit0.symm
  have htail_lt : (∑ ij ∈ (Finset.antidiagonal (mA + mB)).erase (mA, mB),
      A.coeff ij.1 * B.coeff ij.2).natDegree < degX A + degX B := by
    refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (Nat.pos_of_ne_zero hsum0)).mpr fun ij hij => ?_
    dsimp only [Function.comp_apply]
    have hmem := Finset.mem_erase.mp hij
    have hsum_ij : ij.1 + ij.2 = mA + mB := Finset.mem_antidiagonal.mp hmem.2
    have hgt_branch : mA < ij.1 ∨ mB < ij.2 := by
      by_contra hle
      push Not at hle
      have : ij = (mA, mB) := Prod.ext (by omega) (by omega)
      exact hmem.1 this
    rcases hgt_branch with hAgt | hBgt
    · by_cases h0 : A.coeff ij.1 = 0
      · rw [h0, zero_mul, natDegree_zero]; exact Nat.pos_of_ne_zero hsum0
      · have hnotSA : ij.1 ∉ SA := fun hmem_SA => by
          have := hmA_max ij.1 hmem_SA
          dsimp only [id] at this
          omega
        have hltA : (A.coeff ij.1).natDegree < degX A := by
          have hleA := coeff_natDegree_le_degX A ij.1
          have hneA : (A.coeff ij.1).natDegree ≠ degX A := fun heq =>
            hnotSA (Finset.mem_filter.mpr ⟨mem_support_iff.mpr h0, heq⟩)
          omega
        exact lt_of_le_of_lt natDegree_mul_le (Nat.add_lt_add_of_lt_of_le hltA (coeff_natDegree_le_degX B ij.2))
    · by_cases h0 : B.coeff ij.2 = 0
      · rw [h0, mul_zero, natDegree_zero]; exact Nat.pos_of_ne_zero hsum0
      · have hnotSB : ij.2 ∉ SB := fun hmem_SB => by
          have := hmB_max ij.2 hmem_SB
          dsimp only [id] at this
          omega
        have hltB : (B.coeff ij.2).natDegree < degX B := by
          have hleB := coeff_natDegree_le_degX B ij.2
          have hneB : (B.coeff ij.2).natDegree ≠ degX B := fun heq =>
            hnotSB (Finset.mem_filter.mpr ⟨mem_support_iff.mpr h0, heq⟩)
          omega
        exact lt_of_le_of_lt natDegree_mul_le (Nat.add_lt_add_of_le_of_lt (coeff_natDegree_le_degX A ij.1) hltB)
  have hcoeff_deg : ((A * B).coeff (mA + mB)).natDegree = degX A + degX B := by
    rw [hsplit, natDegree_add_eq_left_of_natDegree_lt (by rw [hmain_deg]; exact htail_lt), hmain_deg]
  exact hcoeff_deg ▸ coeff_natDegree_le_degX (A * B) (mA + mB)

private lemma degX_X_mul (P : BivPoly) : degX (X * P) = degX P := by
  by_cases hP : P = 0
  · simp [hP, degX_zero]
  · rw [degX_mul X_ne_zero hP, degX_X, zero_add]

noncomputable def evalXY (P : BivPoly) (x y : ℚ) : ℚ :=
  (P.map (evalRingHom x)).eval y

lemma evalXY_C (g : ℚ[X]) (x y : ℚ) : evalXY (C g) x y = g.eval x := by
  simp [evalXY]

private lemma evalXY_X (x y : ℚ) : evalXY (X : BivPoly) x y = y := by
  simp [evalXY]

private lemma evalXY_add (A B : BivPoly) (x y : ℚ) :
    evalXY (A + B) x y = evalXY A x y + evalXY B x y := by
  simp [evalXY, Polynomial.map_add, eval_add]

lemma evalXY_mul (A B : BivPoly) (x y : ℚ) :
    evalXY (A * B) x y = evalXY A x y * evalXY B x y := by
  simp [evalXY, Polynomial.map_mul, eval_mul]

private lemma evalXY_degX_zero {P : BivPoly} (h0 : degX P = 0) (x y : ℚ) :
    evalXY P x y = (P.map (evalRingHom 0)).eval y := by
  have hmap : P.map (evalRingHom x) = P.map (evalRingHom 0) := by
    ext m
    simp only [coeff_map, coe_evalRingHom]
    have hm : (P.coeff m).natDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ coeff_natDegree_le_degX P m)
    obtain ⟨q, hq⟩ := natDegree_eq_zero.mp hm
    rw [← hq, eval_C, eval_C]
  rw [evalXY, hmap]

private noncomputable def P_shift (P : BivPoly) (Δ lam : ℚ) : BivPoly :=
  ∑ m ∈ P.support, C ((P.coeff m).comp (X + C Δ) * C (lam ^ m)) * X ^ m

private lemma coeff_P_shift (P : BivPoly) (Δ lam : ℚ) (m : ℕ) :
    (P_shift P Δ lam).coeff m = (P.coeff m).comp (X + C Δ) * C (lam ^ m) := by
  by_cases hm : m ∈ P.support
  · dsimp only [P_shift]
    rw [poly_sum_coeff, Finset.sum_eq_single m]
    · rw [coeff_C_mul_X_pow]
      split_ifs with h
      · rfl
      · exact False.elim (h rfl)
    · intro b _ hbm
      rw [coeff_C_mul_X_pow]
      split_ifs with h
      · exact False.elim (hbm h.symm)
      · rfl
    · intro habs; exact False.elim (habs hm)
  · have hpm : P.coeff m = 0 := notMem_support_iff.mp hm
    rw [hpm, zero_comp, zero_mul]
    dsimp only [P_shift]
    rw [poly_sum_coeff]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbm : b ≠ m := fun h => hm (h ▸ hb)
    rw [coeff_C_mul_X_pow]
    split_ifs with h
    · exact False.elim (hbm h.symm)
    · rfl

private lemma P_shift_natDegree_le (P : BivPoly) (Δ lam : ℚ) :
    (P_shift P Δ lam).natDegree ≤ P.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  rw [coeff_P_shift, coeff_eq_zero_of_natDegree_lt hm, zero_comp, zero_mul]

private lemma degX_P_shift_le (P : BivPoly) (Δ lam : ℚ) :
    degX (P_shift P Δ lam) ≤ degX P := by
  refine Finset.sup_le fun m _ => ?_
  rw [coeff_P_shift]
  refine le_trans natDegree_mul_le ?_
  rw [natDegree_C, add_zero]
  refine le_trans natDegree_comp_le ?_
  rw [natDegree_X_add_C, mul_one]
  exact coeff_natDegree_le_degX P m

private lemma evalXY_P_shift (P : BivPoly) (Δ lam x y : ℚ) :
    evalXY (P_shift P Δ lam) x y = evalXY P (x + Δ) (lam * y) := by
  have hev_sum : ∀ (s : Finset ℕ) (f : ℕ → BivPoly) (u v : ℚ),
      evalXY (∑ m ∈ s, f m) u v = ∑ m ∈ s, evalXY (f m) u v := by
    intro s f u v
    simp only [evalXY, Polynomial.map_sum]
    change (evalRingHom v) (∑ m ∈ s, (f m).map (evalRingHom u)) = _
    rw [map_sum]
    rfl
  dsimp only [P_shift]
  rw [hev_sum]
  conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
  rw [hev_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [evalXY_mul, evalXY_C, evalXY_mul, evalXY_C]
  have hX1 : evalXY ((X : BivPoly) ^ m) x y = y ^ m := by simp [evalXY]
  have hX2 : evalXY ((X : BivPoly) ^ m) (x + Δ) (lam * y) = (lam * y) ^ m := by simp [evalXY]
  rw [hX1, hX2, eval_mul, eval_comp, eval_add, eval_X, eval_C, eval_C, mul_pow]
  ring

private lemma not_dvd_P_shift (P : BivPoly) (hP_deg : 1 ≤ P.natDegree) (hP0 : P.coeff 0 ≠ 0)
    (Δ lam : ℚ) (hlam_pos : 0 < lam) (hlam_ne : lam ≠ 1) :
    ¬ (P ∣ P_shift P Δ lam) := by
  rintro ⟨c, hQ⟩
  have hP_ne : P ≠ 0 := fun h => by rw [h, natDegree_zero] at hP_deg; omega
  have hP_top_ne : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hP_ne
  have hcomp_ne : ∀ f : ℚ[X], f ≠ 0 → f.comp (X + C Δ) ≠ 0 := fun f hf h0_c => by
    have hinv : (f.comp (X + C Δ)).comp (X - C Δ) = f := by rw [comp_assoc]; simp
    rw [h0_c, zero_comp] at hinv
    exact hf hinv.symm
  have hcomp_deg : ∀ f : ℚ[X], (f.comp (X + C Δ)).natDegree = f.natDegree := fun f => by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have hcomp_lc : ∀ f : ℚ[X], (f.comp (X + C Δ)).leadingCoeff = f.leadingCoeff := fun f => by
    rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),
      (monic_X_add_C Δ).leadingCoeff, one_pow, mul_one]
  have hPs_top_ne : (P_shift P Δ lam).coeff P.natDegree ≠ 0 := by
    rw [coeff_P_shift]
    exact mul_ne_zero (hcomp_ne _ hP_top_ne) (C_ne_zero.mpr (pow_ne_zero _ hlam_pos.ne'))
  have hPs_ne : P_shift P Δ lam ≠ 0 := fun h => hPs_top_ne (by rw [h, coeff_zero])
  have hPs_deg : (P_shift P Δ lam).natDegree = P.natDegree :=
    le_antisymm (P_shift_natDegree_le P Δ lam) (le_natDegree_of_ne_zero hPs_top_ne)
  have hc_ne : c ≠ 0 := fun h => hPs_ne (by rw [hQ, h, mul_zero])
  have hc_deg0 : c.natDegree = 0 := by
    have hd := congrArg natDegree hQ
    rw [hPs_deg, natDegree_mul hP_ne hc_ne] at hd
    omega
  obtain ⟨q, hq⟩ := natDegree_eq_zero.mp hc_deg0
  rw [← hq] at hQ
  have hq_ne : q ≠ 0 := fun h => hc_ne (by rw [← hq, h, C_0])
  have hcoeff_top : (P.coeff P.natDegree).comp (X + C Δ) * C (lam ^ P.natDegree) =
      P.coeff P.natDegree * q := by
    have h := congrArg (fun F : BivPoly => F.coeff P.natDegree) hQ
    rw [coeff_P_shift, coeff_mul_C] at h
    exact h
  have hq_deg0 : q.natDegree = 0 := by
    have hC_ne : C (lam ^ P.natDegree) ≠ 0 := C_ne_zero.mpr (pow_ne_zero _ hlam_pos.ne')
    have hd1 : ((P.coeff P.natDegree).comp (X + C Δ) * C (lam ^ P.natDegree)).natDegree =
        (P.coeff P.natDegree).natDegree := by
      rw [natDegree_mul (hcomp_ne _ hP_top_ne) hC_ne, hcomp_deg, natDegree_C, add_zero]
    have hd2 : (P.coeff P.natDegree * q).natDegree = (P.coeff P.natDegree).natDegree + q.natDegree :=
      natDegree_mul hP_top_ne hq_ne
    rw [hcoeff_top, hd2] at hd1
    omega
  obtain ⟨q₀, hq₀⟩ := natDegree_eq_zero.mp hq_deg0
  rw [← hq₀] at hcoeff_top hQ
  have hq₀_eq : q₀ = lam ^ P.natDegree := by
    have hlc := congrArg leadingCoeff hcoeff_top
    rw [leadingCoeff_mul, leadingCoeff_mul, hcomp_lc, leadingCoeff_C, leadingCoeff_C] at hlc
    exact (mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hP_top_ne) hlc).symm
  have hcoeff_zero : (P.coeff 0).comp (X + C Δ) * C (lam ^ 0) = P.coeff 0 * C (lam ^ P.natDegree) := by
    have h := congrArg (fun F : BivPoly => F.coeff 0) hQ
    rw [coeff_P_shift, coeff_mul_C, hq₀_eq] at h
    exact h
  have hlc0 := congrArg leadingCoeff hcoeff_zero
  rw [leadingCoeff_mul, leadingCoeff_mul, hcomp_lc, pow_zero, leadingCoeff_C, leadingCoeff_C] at hlc0
  have hlam_pow : lam ^ P.natDegree = 1 :=
    (mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hP0) (by simpa using hlc0)).symm
  rcases lt_or_gt_of_ne hlam_ne with hlt1 | hgt1
  · have hpow_lt : lam ^ P.natDegree < 1 := pow_lt_one₀ hlam_pos.le hlt1 (by omega)
    linarith
  · have hpow_gt : 1 < lam ^ P.natDegree := one_lt_pow₀ hgt1 (by omega)
    linarith

private lemma resultant_natDegree_le (P Q : BivPoly) :
    (Polynomial.resultant P Q).natDegree ≤ (P.natDegree + Q.natDegree) * max (degX P) (degX Q) := by
  dsimp only [Polynomial.resultant]
  rw [Matrix.det_apply']
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun σ _ => ?_)
  refine le_trans natDegree_mul_le ?_
  have hsign : (Equiv.Perm.sign σ : ℚ[X]).natDegree = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, zero_add]
  refine le_trans (natDegree_prod_le _ _) ?_
  have hle : ∀ i : Fin (P.natDegree + Q.natDegree),
      ((sylvester P Q P.natDegree Q.natDegree) (σ i) i).natDegree ≤ max (degX P) (degX Q) := by
    intro i
    dsimp only [sylvester, Matrix.of_apply]
    induction i using Fin.addCases with
    | left j₁ =>
      simp only [Fin.addCases_left]
      split_ifs
      · exact le_max_right _ _ |>.trans' (coeff_natDegree_le_degX Q _)
      · simp
    | right j₁ =>
      simp only [Fin.addCases_right]
      split_ifs
      · exact le_max_left _ _ |>.trans' (coeff_natDegree_le_degX P _)
      · simp
  calc ∑ i : Fin (P.natDegree + Q.natDegree),
          ((sylvester P Q P.natDegree Q.natDegree) (σ i) i).natDegree
      ≤ ∑ _i : Fin (P.natDegree + Q.natDegree), max (degX P) (degX Q) :=
        Finset.sum_le_sum fun i _ => hle i
    _ = (P.natDegree + Q.natDegree) * max (degX P) (degX Q) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]


noncomputable def gridZeroSet (L S₀ A₀ : ℕ) (u₁ u₂ : ℚ) (P : BivPoly) : Finset (ℕ × ℕ) :=
  ((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).filter fun ij =>
    evalXY P ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ) (u₁ ^ ij.1 * u₂ ^ ij.2) = 0

private lemma card_gridZeroSet_le_of_xRoot {L S₀ A₀ : ℕ} (hcop : Nat.Coprime S₀ A₀) (hLS : L < S₀)
    {g : ℚ[X]} (hg : g ≠ 0) :
    (((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).filter fun ij =>
      g.eval ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ) = 0).card ≤ g.natDegree := by
  set S := ((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).filter fun ij =>
    g.eval ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ) = 0
  let f : ℕ × ℕ → ℚ := fun ij => ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ)
  have hinj : Set.InjOn f ↑S := (xPt_injOn_grid hcop hLS).mono (by
    intro ij hij; exact (Finset.mem_filter.mp hij).1)
  have hsub : Finset.image f S ⊆ g.roots.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨ij, hij, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hg, IsRoot.def]
    exact (Finset.mem_filter.mp hij).2
  have hcard1 : S.card = (Finset.image f S).card := (Finset.card_image_of_injOn hinj).symm
  have hcard2 : (Finset.image f S).card ≤ g.roots.toFinset.card := Finset.card_le_card hsub
  have hcard3 : g.roots.toFinset.card ≤ g.roots.card := Multiset.toFinset_card_le _
  have hcard4 : g.roots.card ≤ g.natDegree := Polynomial.card_roots' g
  omega

lemma gridZeroSet_bound_strong {L S₀ A₀ p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hcop : Nat.Coprime S₀ A₀) (hLS : L < S₀) (_hA0 : 1 ≤ A₀) :
    ∀ n : ℕ, ∀ P : BivPoly, P ≠ 0 → degX P + P.natDegree ≤ n →
      (gridZeroSet L S₀ A₀ ((2 ^ (p - 1) : ℕ) : ℚ) ((3 ^ (p - 1) : ℕ) : ℚ) P).card ≤
        zeroBound L (degX P) P.natDegree := by
  let u₁ : ℚ := ((2 ^ (p - 1) : ℕ) : ℚ)
  let u₂ : ℚ := ((3 ^ (p - 1) : ℕ) : ℚ)
  have hu1_pos : (0 : ℚ) < u₁ := by positivity
  have hu2_pos : (0 : ℚ) < u₂ := by positivity
  have hy_inj := yPt_inj hp hp5
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hP_ne hdeg_sum
    by_cases hr0 : P.natDegree = 0
    · obtain ⟨g, hg⟩ := natDegree_eq_zero.mp hr0
      have hg_ne : g ≠ 0 := fun h => hP_ne (by rw [← hg, h, C_0])
      have hset : gridZeroSet L S₀ A₀ u₁ u₂ P =
          ((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).filter fun ij =>
            g.eval ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ) = 0 := by
        ext ij
        simp [gridZeroSet, ← hg, evalXY_C]
      rw [hset]
      have hle := card_gridZeroSet_le_of_xRoot hcop hLS hg_ne
      rw [← hg, degX_C, natDegree_C]
      dsimp only [zeroBound]
      omega
    · by_cases hk0 : degX P = 0
      · let Q : ℚ[X] := P.map (evalRingHom 0)
        have hQ_ne : Q ≠ 0 := by
          intro hQ0
          apply hP_ne
          ext m
          have hm : (P.coeff m).natDegree = 0 := Nat.eq_zero_of_le_zero (hk0 ▸ coeff_natDegree_le_degX P m)
          obtain ⟨q, hq⟩ := natDegree_eq_zero.mp hm
          have hqm : (Q.coeff m) = 0 := by rw [hQ0, coeff_zero]
          simp only [Q, coeff_map, coe_evalRingHom] at hqm
          rw [← hq] at hqm ⊢
          simp at hqm
          simp [hqm]
        have hQ_deg : Q.natDegree ≤ P.natDegree := natDegree_map_le
        have hsub : (gridZeroSet L S₀ A₀ u₁ u₂ P).image (fun ij => u₁ ^ ij.1 * u₂ ^ ij.2) ⊆
            Q.roots.toFinset := by
          intro y hy
          rw [Finset.mem_image] at hy
          rcases hy with ⟨ij, hij, rfl⟩
          rw [Multiset.mem_toFinset, mem_roots hQ_ne, IsRoot.def]
          have hev := (Finset.mem_filter.mp hij).2
          rw [evalXY_degX_zero hk0] at hev
          exact hev
        have hinj_on : Set.InjOn (fun ij : ℕ × ℕ => u₁ ^ ij.1 * u₂ ^ ij.2)
            ↑(gridZeroSet L S₀ A₀ u₁ u₂ P) :=
          fun a _ b _ h => hy_inj h
        have hcard1 : (gridZeroSet L S₀ A₀ u₁ u₂ P).card =
            ((gridZeroSet L S₀ A₀ u₁ u₂ P).image (fun ij => u₁ ^ ij.1 * u₂ ^ ij.2)).card :=
          (Finset.card_image_of_injOn hinj_on).symm
        have hcard2 := Finset.card_le_card hsub
        have hcard3 : Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le _
        have hcard4 : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
        rw [hk0]
        dsimp only [zeroBound]
        simp only [mul_zero, zero_mul, Nat.sqrt_zero, add_zero]
        have htotal : (gridZeroSet L S₀ A₀ u₁ u₂ P).card ≤ P.natDegree :=
          le_trans hcard1.le (le_trans hcard2 (le_trans hcard3 (le_trans hcard4 hQ_deg)))
        exact le_trans htotal (by omega)
      · -- Both degX P >= 1 and P.natDegree >= 1
        have hk_pos : 1 ≤ degX P := Nat.pos_of_ne_zero hk0
        have hr_pos : 1 ≤ P.natDegree := Nat.pos_of_ne_zero hr0
        by_cases hP0 : P.coeff 0 = 0
        · -- Strip factor Y (`X` in `BivPoly`)
          have hXdvd : X ∣ P := X_dvd_iff.mpr hP0
          obtain ⟨P', hP'⟩ := hXdvd
          have hP'_ne : P' ≠ 0 := fun h => hP_ne (by rw [hP', h, mul_zero])
          have hP'_degY : P.natDegree = P'.natDegree + 1 := by
            rw [hP', natDegree_X_mul hP'_ne]
          have hP'_degX : degX P = degX P' := by
            rw [hP', degX_X_mul]
          have hsub : gridZeroSet L S₀ A₀ u₁ u₂ P ⊆ gridZeroSet L S₀ A₀ u₁ u₂ P' := by
            intro ij hij
            rw [gridZeroSet, Finset.mem_filter] at hij ⊢
            refine ⟨hij.1, ?_⟩
            have hmul := hij.2
            rw [hP', evalXY_mul, evalXY_X] at hmul
            have hy_ne : u₁ ^ ij.1 * u₂ ^ ij.2 ≠ 0 := by positivity
            exact (mul_eq_zero.mp hmul).resolve_left hy_ne
          have hih := ih (degX P' + P'.natDegree) (by omega) P' hP'_ne le_rfl
          have hle_zb : zeroBound L (degX P') P'.natDegree ≤ zeroBound L (degX P) P.natDegree := by
            rw [hP'_degX, hP'_degY]
            dsimp only [zeroBound]
            have hsq : Nat.sqrt (8 * (L + 1) ^ 2 * degX P' * P'.natDegree) ≤
                Nat.sqrt (8 * (L + 1) ^ 2 * degX P' * (P'.natDegree + 1)) :=
              Nat.sqrt_le_sqrt (Nat.mul_le_mul_left _ (Nat.le_succ _))
            nlinarith
          exact le_trans (Finset.card_le_card hsub) (le_trans hih hle_zb)
        · -- Now P.coeff 0 ≠ 0; check content `P.content`
          by_cases hcont_deg : 0 < P.content.natDegree
          · have hc_ne : P.content ≠ 0 := content_eq_zero_iff.not.mpr hP_ne
            have hpp_ne : P.primPart ≠ 0 := P.primPart_ne_zero
            have hdecomp := P.eq_C_content_mul_primPart
            have hP_degY : P.natDegree = P.primPart.natDegree := P.natDegree_primPart.symm
            have hP_degX : degX P = P.content.natDegree + degX P.primPart := by
              conv_lhs => rw [hdecomp]
              rw [degX_mul (C_ne_zero.mpr hc_ne) hpp_ne, degX_C]
            have hsub : gridZeroSet L S₀ A₀ u₁ u₂ P ⊆
                (((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).filter fun ij =>
                  P.content.eval ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ) = 0) ∪
                  gridZeroSet L S₀ A₀ u₁ u₂ P.primPart := by
              intro ij hij
              rw [gridZeroSet, Finset.mem_filter] at hij
              rw [Finset.mem_union, Finset.mem_filter, gridZeroSet, Finset.mem_filter]
              have hmul := hij.2
              conv_lhs at hmul => rw [hdecomp]
              rw [evalXY_mul, evalXY_C] at hmul
              rcases mul_eq_zero.mp hmul with h1 | h2
              · exact Or.inl ⟨hij.1, h1⟩
              · exact Or.inr ⟨hij.1, h2⟩
            have hc1 := card_gridZeroSet_le_of_xRoot hcop hLS hc_ne
            have hih := ih (degX P.primPart + P.primPart.natDegree) (by omega) P.primPart hpp_ne le_rfl
            have hle_zb : P.content.natDegree + zeroBound L (degX P.primPart) P.primPart.natDegree ≤
                zeroBound L (degX P) P.natDegree := by
              rw [hP_degX, hP_degY]
              dsimp only [zeroBound]
              have hsq : Nat.sqrt (8 * (L + 1) ^ 2 * degX P.primPart * P.primPart.natDegree) ≤
                  Nat.sqrt (8 * (L + 1) ^ 2 * (P.content.natDegree + degX P.primPart) * P.primPart.natDegree) :=
                Nat.sqrt_le_sqrt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))
              omega
            exact le_trans (Finset.card_le_card hsub)
              (le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add hc1 hih) hle_zb))
          · -- P.content.natDegree = 0 -> P is associated to P.primPart, so P.IsPrimitive!
            have hP_prim : P.IsPrimitive := by
              have hc_ne : P.content ≠ 0 := content_eq_zero_iff.not.mpr hP_ne
              have hc_deg0 : P.content.natDegree = 0 := by omega
              obtain ⟨q, hq⟩ := natDegree_eq_zero.mp hc_deg0
              have hq_ne : q ≠ 0 := fun h => hc_ne (by rw [← hq, h, C_0])
              have hu : IsUnit P.content := by
                rw [← hq]; exact isUnit_C.mpr hq_ne.isUnit
              rw [isPrimitive_iff_isUnit_of_C_dvd]
              intro r hr
              have hrc : r ∣ P.content := (dvd_content_iff_C_dvd).mpr hr
              exact isUnit_of_dvd_unit hrc hu
            let P_rat : Polynomial (RatFunc ℚ) := P.map (algebraMap ℚ[X] (RatFunc ℚ))
            by_cases hIrr : Irreducible P_rat
            · -- Irreducible in (RatFunc Q)[Y]: use Resultant + Pigeonhole on offDiag!
              set Z := gridZeroSet L S₀ A₀ u₁ u₂ P
              by_contra hbig
              push Not at hbig
              set N_z := 8 * (L + 1) ^ 2 * degX P * P.natDegree
              have hZ_ge : Nat.sqrt N_z + 2 ≤ Z.card := by
                change degX P + P.natDegree + P.natDegree * (L + 1) + Nat.sqrt N_z < Z.card at hbig
                have h1 : 1 ≤ degX P + P.natDegree + P.natDegree * (L + 1) := by omega
                omega
              have hZ_prod_gt : N_z < Z.card * (Z.card - 1) := by
                have hsq_lt : N_z < (Nat.sqrt N_z + 1) ^ 2 := by
                  simpa [sq] using Nat.lt_succ_sqrt N_z
                have h1 : Nat.sqrt N_z + 1 ≤ Z.card - 1 := by omega
                have h2 : Nat.sqrt N_z + 1 ≤ Z.card := by omega
                nlinarith
              -- Map offDiag pairs (p₁, p₂) to shifts (a, b) in [-L, L]^2 \ {(0,0)}
              let shifts : Finset (ℤ × ℤ) :=
                (Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L).erase (0, 0)
              let diffMap : (ℕ × ℕ) × (ℕ × ℕ) → ℤ × ℤ :=
                fun pp => ((pp.2.1 : ℤ) - pp.1.1, (pp.2.2 : ℤ) - pp.1.2)
              have hmaps : ∀ pp ∈ Z.offDiag, diffMap pp ∈ shifts := by
                intro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hpp
                rw [Finset.mem_offDiag] at hpp
                dsimp only at hpp
                have hp1 := Finset.mem_product.mp (Finset.mem_filter.mp hpp.1).1
                have hp2 := Finset.mem_product.mp (Finset.mem_filter.mp hpp.2.1).1
                simp only [Finset.mem_range] at hp1 hp2
                have hp1_1 : (x₁ : ℤ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp hp1.1
                have hp1_2 : (y₁ : ℤ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp hp1.2
                have hp2_1 : (x₂ : ℤ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp hp2.1
                have hp2_2 : (y₂ : ℤ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp hp2.2
                rw [Finset.mem_erase]
                dsimp only [diffMap]
                refine ⟨?_, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                  Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
                intro heq
                have h1 : (x₂ : ℤ) - x₁ = 0 := by simpa [diffMap] using (Prod.mk.inj heq).1
                have h2 : (y₂ : ℤ) - y₁ = 0 := by simpa [diffMap] using (Prod.mk.inj heq).2
                exact hpp.2.2 (Prod.ext (by omega) (by omega))
              have hshifts_card : shifts.card ≤ 4 * (L + 1) ^ 2 := by
                have hsub : shifts ⊆ Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L :=
                  Finset.erase_subset _ _
                have hle := Finset.card_le_card hsub
                rw [Finset.card_product, Int.card_Icc] at hle
                have hcc : ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 := by omega
                rw [hcc] at hle
                nlinarith
              have hfiber_bound : ∀ ab ∈ shifts,
                  (Z.offDiag.filter fun pp => diffMap pp = ab).card ≤ 2 * degX P * P.natDegree := by
                intro ab hab
                have hab_ne : ab ≠ (0, 0) := (Finset.mem_erase.mp hab).1
                let Δ : ℚ := (ab.1 : ℚ) * A₀ + (ab.2 : ℚ) * S₀
                let lam : ℚ := u₁ ^ ab.1 * u₂ ^ ab.2
                have hlam_pos : 0 < lam := by positivity
                have hlam_ne : lam ≠ 1 := by
                  intro hlam1
                  have hnum : (2 : ℤ) ^ 0 = 1 := rfl
                  -- Separate positive and negative exponents via zpow in Q -> Nat equality!
                  have heq_pos : u₁ ^ ab.1.toNat * u₂ ^ ab.2.toNat =
                      u₁ ^ (-ab.1).toNat * u₂ ^ (-ab.2).toNat := by
                    have h1 : u₁ ^ ab.1 = u₁ ^ (ab.1.toNat : ℤ) * (u₁ ^ ((-ab.1).toNat : ℤ))⁻¹ := by
                      rcases le_or_gt 0 ab.1 with h | h
                      · have : ((-ab.1).toNat : ℤ) = 0 := by omega
                        rw [this, zpow_zero, inv_one, mul_one, Int.toNat_of_nonneg h]
                      · have h1' : (ab.1.toNat : ℤ) = 0 := by omega
                        have h2' : ((-ab.1).toNat : ℤ) = -ab.1 := by omega
                        rw [h1', zpow_zero, one_mul, h2', _root_.zpow_neg, inv_inv]
                    have h2 : u₂ ^ ab.2 = u₂ ^ (ab.2.toNat : ℤ) * (u₂ ^ ((-ab.2).toNat : ℤ))⁻¹ := by
                      rcases le_or_gt 0 ab.2 with h | h
                      · have : ((-ab.2).toNat : ℤ) = 0 := by omega
                        rw [this, zpow_zero, inv_one, mul_one, Int.toNat_of_nonneg h]
                      · have h1' : (ab.2.toNat : ℤ) = 0 := by omega
                        have h2' : ((-ab.2).toNat : ℤ) = -ab.2 := by omega
                        rw [h1', zpow_zero, one_mul, h2', _root_.zpow_neg, inv_inv]
                    dsimp [lam] at hlam1
                    rw [h1, h2] at hlam1
                    have hu1_pos_p : u₁ ^ (-ab.1).toNat ≠ 0 := by positivity
                    have hu2_pos_p : u₂ ^ (-ab.2).toNat ≠ 0 := by positivity
                    rw [zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast] at hlam1
                    field_simp [hu1_pos_p, hu2_pos_p] at hlam1
                    exact hlam1
                  dsimp only [u₁, u₂] at heq_pos
                  have hinj_eq := hy_inj (a₁ := (ab.1.toNat, ab.2.toNat))
                    (a₂ := ((-ab.1).toNat, (-ab.2).toNat)) heq_pos
                  have h1 : ab.1 = 0 := by
                    have := (Prod.mk.inj hinj_eq).1
                    omega
                  have h2 : ab.2 = 0 := by
                    have := (Prod.mk.inj hinj_eq).2
                    omega
                  exact hab_ne (Prod.ext h1 h2)
                let Q := P_shift P Δ lam
                have hnot_dvd : ¬ (P ∣ Q) := not_dvd_P_shift P hr_pos hP0 Δ lam hlam_pos hlam_ne
                let Q_rat : Polynomial (RatFunc ℚ) := Q.map (algebraMap ℚ[X] (RatFunc ℚ))
                have hnot_dvd_rat : ¬ (P_rat ∣ Q_rat) := by
                  rwa [← IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map (RatFunc ℚ) hP_prim]
                have hcop_rat : IsCoprime P_rat Q_rat :=
                  hIrr.coprime_iff_not_dvd.mpr hnot_dvd_rat
                have hres_rat_ne : Polynomial.resultant P_rat Q_rat ≠ 0 :=
                  Polynomial.resultant_ne_zero P_rat Q_rat hcop_rat
                have hres_ne : Polynomial.resultant P Q ≠ 0 := by
                  intro h0
                  apply hres_rat_ne
                  have hinj_alg : Function.Injective (algebraMap ℚ[X] (RatFunc ℚ)) :=
                    FaithfulSMul.algebraMap_injective ℚ[X] (RatFunc ℚ)
                  have h1 : P_rat.natDegree = P.natDegree := natDegree_map_eq_of_injective hinj_alg P
                  have h2 : Q_rat.natDegree = Q.natDegree := natDegree_map_eq_of_injective hinj_alg Q
                  change Polynomial.resultant P_rat Q_rat P_rat.natDegree Q_rat.natDegree = 0
                  rw [h1, h2]
                  dsimp [P_rat, Q_rat]
                  rw [Polynomial.resultant_map_map, h0, map_zero]
                have hres_deg : (Polynomial.resultant P Q).natDegree ≤ 2 * degX P * P.natDegree := by
                  have hd := resultant_natDegree_le P Q
                  have hQ_degY : Q.natDegree ≤ P.natDegree := P_shift_natDegree_le P Δ lam
                  have hQ_degX : degX Q ≤ degX P := degX_P_shift_le P Δ lam
                  have hmax : max (degX P) (degX Q) = degX P := max_eq_left hQ_degX
                  rw [hmax] at hd
                  nlinarith
                -- Every pp ∈ fiber gives xPt pp.1 as a root of resultant P Q!
                have hbez_res := Polynomial.exists_mul_add_mul_eq_C_resultant P Q le_rfl le_rfl (Or.inl (by omega))
                rcases hbez_res with ⟨A_res, B_res, _, _, hres_eq⟩
                let fib := Z.offDiag.filter fun pp => diffMap pp = ab
                have hinj_fib : Set.InjOn (fun pp : (ℕ × ℕ) × (ℕ × ℕ) => pp.1) ↑fib := by
                  intro ⟨a₁, b₁⟩ ha1 ⟨a₂, b₂⟩ ha2 heq1
                  dsimp at heq1
                  subst heq1
                  have hda := (Finset.mem_filter.mp (Finset.mem_coe.mp ha1)).2
                  have hdb := (Finset.mem_filter.mp (Finset.mem_coe.mp ha2)).2
                  dsimp [diffMap] at hda hdb
                  have h1 : (b₁.1 : ℤ) - a₁.1 = (b₂.1 : ℤ) - a₁.1 := (Prod.mk.inj (hda.trans hdb.symm)).1
                  have h2 : (b₁.2 : ℤ) - a₁.2 = (b₂.2 : ℤ) - a₁.2 := (Prod.mk.inj (hda.trans hdb.symm)).2
                  have hb_eq : b₁ = b₂ := Prod.ext (by omega) (by omega)
                  exact Prod.ext rfl hb_eq
                have hfib_sub : fib.image (fun pp => pp.1) ⊆
                    ((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).filter fun ij =>
                      (Polynomial.resultant P Q).eval ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ) = 0 := by
                  intro p₁ hp1
                  rw [Finset.mem_image] at hp1
                  rcases hp1 with ⟨⟨p₁', p₂'⟩, hmem, rfl⟩
                  have hmem' := Finset.mem_filter.mp hmem
                  have hp1_Z := Finset.mem_filter.mp (Finset.mem_offDiag.mp hmem'.1).1
                  have hp2_Z := Finset.mem_filter.mp (Finset.mem_offDiag.mp hmem'.1).2.1
                  rw [Finset.mem_filter]
                  refine ⟨hp1_Z.1, ?_⟩
                  have hx_shift : ((p₁'.1 * A₀ + p₁'.2 * S₀ : ℕ) : ℚ) + Δ =
                      ((p₂'.1 * A₀ + p₂'.2 * S₀ : ℕ) : ℚ) := by
                    have hdiff := hmem'.2
                    dsimp [diffMap] at hdiff
                    have ha1 : (ab.1 : ℚ) = (p₂'.1 : ℚ) - p₁'.1 := by
                      exact_mod_cast (Prod.mk.inj hdiff).1.symm
                    have ha2 : (ab.2 : ℚ) = (p₂'.2 : ℚ) - p₁'.2 := by
                      exact_mod_cast (Prod.mk.inj hdiff).2.symm
                    dsimp [Δ]; rw [ha1, ha2]; push_cast; ring
                  have hy_shift : lam * (u₁ ^ p₁'.1 * u₂ ^ p₁'.2) = u₁ ^ p₂'.1 * u₂ ^ p₂'.2 := by
                    have hdiff := hmem'.2
                    dsimp [diffMap] at hdiff
                    have ha1 : ab.1 = (p₂'.1 : ℤ) - p₁'.1 := (Prod.mk.inj hdiff).1.symm
                    have ha2 : ab.2 = (p₂'.2 : ℤ) - p₁'.2 := (Prod.mk.inj hdiff).2.symm
                    dsimp [lam]; rw [ha1, ha2]
                    rw [← zpow_natCast u₁ p₁'.1, ← zpow_natCast u₂ p₁'.2,
                      ← zpow_natCast u₁ p₂'.1, ← zpow_natCast u₂ p₂'.2]
                    calc (u₁ ^ ((p₂'.1 : ℤ) - p₁'.1) * u₂ ^ ((p₂'.2 : ℤ) - p₁'.2)) * (u₁ ^ (p₁'.1 : ℤ) * u₂ ^ (p₁'.2 : ℤ))
                        = (u₁ ^ ((p₂'.1 : ℤ) - p₁'.1) * u₁ ^ (p₁'.1 : ℤ)) * (u₂ ^ ((p₂'.2 : ℤ) - p₁'.2) * u₂ ^ (p₁'.2 : ℤ)) := by ring
                      _ = u₁ ^ (((p₂'.1 : ℤ) - p₁'.1) + p₁'.1) * u₂ ^ (((p₂'.2 : ℤ) - p₁'.2) + p₁'.2) := by
                          rw [← zpow_add₀ hu1_pos.ne', ← zpow_add₀ hu2_pos.ne']
                      _ = u₁ ^ (p₂'.1 : ℤ) * u₂ ^ (p₂'.2 : ℤ) := by ring_nf
                  have hP1 : evalXY P ((p₁'.1 * A₀ + p₁'.2 * S₀ : ℕ) : ℚ) (u₁ ^ p₁'.1 * u₂ ^ p₁'.2) = 0 :=
                    hp1_Z.2
                  have hQ1 : evalXY Q ((p₁'.1 * A₀ + p₁'.2 * S₀ : ℕ) : ℚ) (u₁ ^ p₁'.1 * u₂ ^ p₁'.2) = 0 := by
                    dsimp [Q]; rw [evalXY_P_shift, hx_shift, hy_shift]; exact hp2_Z.2
                  have hev_res := congrArg (fun F => evalXY F ((p₁'.1 * A₀ + p₁'.2 * S₀ : ℕ) : ℚ) (u₁ ^ p₁'.1 * u₂ ^ p₁'.2)) hres_eq
                  rw [evalXY_add, evalXY_mul, evalXY_mul, evalXY_C, hP1, hQ1, zero_mul, zero_mul, add_zero] at hev_res
                  exact hev_res.symm
                have hcard_fib : fib.card = (fib.image (fun pp => pp.1)).card :=
                  (Finset.card_image_of_injOn hinj_fib).symm
                have hcard_root := card_gridZeroSet_le_of_xRoot hcop hLS hres_ne
                exact le_trans (hcard_fib ▸ Finset.card_le_card hfib_sub) (le_trans hcard_root hres_deg)
              -- Sum fiber sizes over shifts to contradict N_z < Z.card * (Z.card - 1)
              have hcard_off : Z.offDiag.card = Z.card * (Z.card - 1) := by
                rw [Finset.offDiag_card]
                calc Z.card * Z.card - Z.card = Z.card * Z.card - Z.card * 1 := by rw [mul_one]
                  _ = Z.card * (Z.card - 1) := (Nat.mul_sub_left_distrib Z.card Z.card 1).symm
              have hsum_eq : Z.offDiag.card = ∑ ab ∈ shifts, (Z.offDiag.filter fun pp => diffMap pp = ab).card := by
                rw [← Finset.card_biUnion]
                · congr 1
                  ext pp
                  simp only [Finset.mem_biUnion, Finset.mem_filter]
                  constructor
                  · intro hpp; exact ⟨diffMap pp, hmaps pp hpp, hpp, rfl⟩
                  · rintro ⟨_, _, hpp, _⟩; exact hpp
                · intro ab₁ _ ab₂ _ hne
                  exact Finset.disjoint_left.mpr fun pp h1 h2 =>
                    hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
              have hsum_le : Z.offDiag.card ≤ shifts.card * (2 * degX P * P.natDegree) := by
                rw [hsum_eq]
                calc ∑ ab ∈ shifts, (Z.offDiag.filter fun pp => diffMap pp = ab).card
                    ≤ ∑ _ab ∈ shifts, (2 * degX P * P.natDegree) := Finset.sum_le_sum hfiber_bound
                  _ = shifts.card * (2 * degX P * P.natDegree) := by simp [smul_eq_mul]
              have hfin : Z.card * (Z.card - 1) ≤ N_z := by
                calc Z.card * (Z.card - 1) = Z.offDiag.card := hcard_off.symm
                  _ ≤ shifts.card * (2 * degX P * P.natDegree) := hsum_le
                  _ ≤ (4 * (L + 1) ^ 2) * (2 * degX P * P.natDegree) := Nat.mul_le_mul_right _ hshifts_card
                  _ = N_z := by dsimp [N_z]; ring
              omega
            · -- Reducible case: P = A * B with 1 <= A.natDegree, 1 <= B.natDegree
              have hnot_irr : ¬ Irreducible P := by
                rwa [IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ) hP_prim]
              have hnot_unit : ¬ IsUnit P := by
                intro hu
                rcases hu with ⟨u, hu⟩
                have hmul1 : (u : BivPoly) * ((u⁻¹ : (BivPoly)ˣ) : BivPoly) = 1 := u.mul_inv
                have hu_ne : (u : BivPoly) ≠ 0 := u.ne_zero
                have hui_ne : ((u⁻¹ : (BivPoly)ˣ) : BivPoly) ≠ 0 := u⁻¹.ne_zero
                have hd := congrArg natDegree hmul1
                rw [natDegree_mul hu_ne hui_ne, natDegree_one, hu] at hd
                omega
              have hdecomp_exists : ∃ A B : BivPoly, P = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
                by_contra hnone
                push Not at hnone
                exact hnot_irr ⟨hnot_unit, fun a b hab => by
                  by_contra hboth
                  rw [not_or] at hboth
                  exact hboth.2 (hnone a b hab hboth.1)⟩
              rcases hdecomp_exists with ⟨A, B, hAB, hAnu, hBnu⟩
              have hA_ne : A ≠ 0 := fun h => hP_ne (by rw [hAB, h, zero_mul])
              have hB_ne : B ≠ 0 := fun h => hP_ne (by rw [hAB, h, mul_zero])
              have hA_prim : A.IsPrimitive := isPrimitive_of_dvd hP_prim ⟨B, hAB⟩
              have hB_prim : B.IsPrimitive := isPrimitive_of_dvd hP_prim ⟨A, by rw [hAB, mul_comm]⟩
              have hA_degY : 1 ≤ A.natDegree := by
                by_contra h0
                have hdeg0 : A.natDegree = 0 := by omega
                obtain ⟨g, hg⟩ := natDegree_eq_zero.mp hdeg0
                have hg_prim : (C g).IsPrimitive := hg ▸ hA_prim
                have hg_unit : IsUnit g := isPrimitive_iff_isUnit_of_C_dvd.mp hg_prim g dvd_rfl
                exact hAnu (by rw [← hg]; exact IsUnit.map C hg_unit)
              have hB_degY : 1 ≤ B.natDegree := by
                by_contra h0
                have hdeg0 : B.natDegree = 0 := by omega
                obtain ⟨g, hg⟩ := natDegree_eq_zero.mp hdeg0
                have hg_prim : (C g).IsPrimitive := hg ▸ hB_prim
                have hg_unit : IsUnit g := isPrimitive_iff_isUnit_of_C_dvd.mp hg_prim g dvd_rfl
                exact hBnu (by rw [← hg]; exact IsUnit.map C hg_unit)
              have hdegY_add : P.natDegree = A.natDegree + B.natDegree := by
                rw [hAB, natDegree_mul hA_ne hB_ne]
              have hdegX_add : degX P = degX A + degX B := by
                rw [hAB, degX_mul hA_ne hB_ne]
              have hsub : gridZeroSet L S₀ A₀ u₁ u₂ P ⊆
                  gridZeroSet L S₀ A₀ u₁ u₂ A ∪ gridZeroSet L S₀ A₀ u₁ u₂ B := by
                intro ij hij
                rw [gridZeroSet, Finset.mem_filter] at hij
                rw [Finset.mem_union, gridZeroSet, Finset.mem_filter, gridZeroSet, Finset.mem_filter]
                have hmul := hij.2
                rw [hAB, evalXY_mul] at hmul
                rcases mul_eq_zero.mp hmul with h1 | h2
                · exact Or.inl ⟨hij.1, h1⟩
                · exact Or.inr ⟨hij.1, h2⟩
              have ihA := ih (degX A + A.natDegree) (by omega) A hA_ne le_rfl
              have ihB := ih (degX B + B.natDegree) (by omega) B hB_ne le_rfl
              have hzb := zeroBound_add_le L (degX A) (degX B) A.natDegree B.natDegree
              rw [← hdegX_add, ← hdegY_add] at hzb
              exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add ihA ihB) hzb))


end CollatzAnalytic.PadicTwoLogUnconditional
