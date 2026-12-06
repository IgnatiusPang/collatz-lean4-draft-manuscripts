/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import InvariantFilterSoundness.NewmanQuotientCycleRigidity

/-!
# Szegő–Mahler Polynomial Core & Multi-Root Resultant (`SzegoMahlerPolyCore`)

Core definitions (`charPolyZ`, `charPolyC`, `smythConstant`) and Theorems 1–3
(`szego_vieta_mahler_inner_outer_balance`, `szego_lsb_msb_dual_arc_coupling`,
`szego_multiroot_resultant_norm_identity`).
-/

namespace InvariantFilterSoundness

open scoped BigOperators
open Polynomial Real Complex MeasureTheory

/-- Integer characteristic polynomial `P_{S,m}(X) = X^S - (X + 1)^m ∈ ℤ[X]`. -/
noncomputable def charPolyZ (S m : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ S - (Polynomial.X + 1) ^ m

/-- Complexification of `charPolyZ S m` over `ℂ[X]`. -/
noncomputable def charPolyC (S m : ℕ) : Polynomial ℂ :=
  (charPolyZ S m).map (Int.castRingHom ℂ)

/-- Smyth constant `μ_Smyth = (2π)⁻¹ ∫₀^{2π} log⁺ ‖e^{iθ} + 1‖ dθ ≈ 0.3230659`. -/
noncomputable def smythConstant : ℝ :=
  Real.circleAverage (fun z : ℂ => Real.posLog ‖z + 1‖) 0 1

lemma charPolyC_eq (S m : ℕ) :
    charPolyC S m = Polynomial.X ^ S - (Polynomial.X + 1) ^ m := by
  unfold charPolyC charPolyZ
  simp

private lemma charPolyC_monic {S m : ℕ} (hmS : m < S) :
    (charPolyC S m).Monic := by
  rw [charPolyC_eq]
  have h1 : (Polynomial.X + 1 : Polynomial ℂ).natDegree ≤ 1 := by
    calc (Polynomial.X + 1 : Polynomial ℂ).natDegree
        ≤ max (Polynomial.X : Polynomial ℂ).natDegree (1 : Polynomial ℂ).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ = 1 := by simp
  have h2 : ((Polynomial.X + 1 : Polynomial ℂ) ^ m).natDegree ≤ m := by
    calc ((Polynomial.X + 1 : Polynomial ℂ) ^ m).natDegree
        ≤ m * (Polynomial.X + 1 : Polynomial ℂ).natDegree := Polynomial.natDegree_pow_le
      _ ≤ m * 1 := Nat.mul_le_mul_left m h1
      _ = m := mul_one m
  exact Polynomial.monic_X_pow_sub (by
    rcases eq_or_ne ((Polynomial.X + 1 : Polynomial ℂ) ^ m) 0 with h0 | hne
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe S
    · rw [Polynomial.degree_eq_natDegree hne]
      exact WithBot.coe_lt_coe.mpr (lt_of_le_of_lt h2 hmS))

lemma charPolyC_ne_zero {S m : ℕ} (hmS : m < S) : charPolyC S m ≠ 0 :=
  (charPolyC_monic hmS).ne_zero

lemma charPolyC_natDegree {S m : ℕ} (hmS : m < S) : (charPolyC S m).natDegree = S := by
  rw [charPolyC_eq]
  have h1 : (Polynomial.X + 1 : Polynomial ℂ).natDegree ≤ 1 := by
    calc (Polynomial.X + 1 : Polynomial ℂ).natDegree
        ≤ max (Polynomial.X : Polynomial ℂ).natDegree (1 : Polynomial ℂ).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ = 1 := by simp
  have h2 : ((Polynomial.X + 1 : Polynomial ℂ) ^ m).natDegree ≤ m := by
    calc ((Polynomial.X + 1 : Polynomial ℂ) ^ m).natDegree
        ≤ m * (Polynomial.X + 1 : Polynomial ℂ).natDegree := Polynomial.natDegree_pow_le
      _ ≤ m * 1 := Nat.mul_le_mul_left m h1
      _ = m := mul_one m
  have hdeg : ((Polynomial.X + 1 : Polynomial ℂ) ^ m).degree < (Polynomial.X ^ S : Polynomial ℂ).degree := by
    rw [Polynomial.degree_X_pow]
    rcases eq_or_ne ((Polynomial.X + 1 : Polynomial ℂ) ^ m) 0 with h0 | hne
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe S
    · rw [Polynomial.degree_eq_natDegree hne]
      exact WithBot.coe_lt_coe.mpr (lt_of_le_of_lt h2 hmS)
  have hsub_deg : (Polynomial.X ^ S - (Polynomial.X + 1 : Polynomial ℂ) ^ m).degree =
      ((S : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg, Polynomial.degree_X_pow]
  exact Polynomial.natDegree_eq_of_degree_eq_some hsub_deg

private lemma multiset_norm_prod (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

private lemma charPolyC_eq_prod_roots {S m : ℕ} (hmS : m < S) :
    charPolyC S m = ((charPolyC S m).roots.map (fun α : ℂ => Polynomial.X - Polynomial.C α)).prod := by
  have hmon : (charPolyC S m).Monic := charPolyC_monic hmS
  have hsp := (IsAlgClosed.splits (charPolyC S m)).eq_prod_roots
  rw [hmon.leadingCoeff, Polynomial.C_1, one_mul] at hsp
  exact hsp

/-- **Theorem 1 (Szegő–Vieta–Mahler Inner–Outer Root Balance):**
For every `1 ≤ m < S`, the complex roots `R = (charPolyC S m).roots` are `S` distinct complex
numbers satisfying exact Vieta-Mahler product identities `∏ ‖α‖ = 1`, `∏ ‖α + 1‖ = 1`, and
`∏ (2 - α) = 2^S - 3^m`; whenever `3^m < 2^S`, both inner (`‖α‖ < 1`) and outer (`1 < ‖α‖`)
root sets are non-empty and satisfy exact inner/outer logarithmic Mahler balance. -/
theorem szego_vieta_mahler_inner_outer_balance {S m : ℕ} (hm : 1 ≤ m) (hmS : m < S) :
    let R := (charPolyC S m).roots
    R.card = S ∧
    R.Nodup ∧
    (R.map (fun α : ℂ => ‖α‖)).prod = 1 ∧
    (R.map (fun α : ℂ => ‖α + 1‖)).prod = 1 ∧
    (R.map (fun α : ℂ => (2 : ℂ) - α)).prod = (2 : ℂ) ^ S - (3 : ℂ) ^ m ∧
    (3 ^ m < 2 ^ S →
      (∃ α ∈ R, 1 < ‖α‖) ∧
      (∃ α ∈ R, 0 < ‖α‖ ∧ ‖α‖ < 1) ∧
      ((R.filter (fun α => 1 < ‖α‖)).map (fun α => Real.log ‖α‖)).sum =
        ((R.filter (fun α => ‖α‖ < 1)).map (fun α => Real.log (‖α‖⁻¹))).sum) := by
  intro R
  have hcard : R.card = S := by
    rw [← charPolyC_natDegree hmS]
    exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits (charPolyC S m))
  have hnodup : R.Nodup := by
    have hsep : (charPolyC S m).Separable := by
      rw [Polynomial.separable_def]
      let g := EuclideanDomain.gcd (charPolyC S m) (Polynomial.derivative (charPolyC S m))
      have hg_dvd_p : g ∣ charPolyC S m := EuclideanDomain.gcd_dvd_left _ _
      have hg_dvd_dp : g ∣ Polynomial.derivative (charPolyC S m) := EuclideanDomain.gcd_dvd_right _ _
      have hg_ne0 : g ≠ 0 := fun h0 => charPolyC_ne_zero hmS (zero_dvd_iff.mp (h0 ▸ hg_dvd_p))
      by_cases hdeg0 : g.natDegree = 0
      · have hgC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have hc0 : g.coeff 0 ≠ 0 := fun h0 => hg_ne0 (by rw [hgC, h0, Polynomial.C_0])
        have hbez := EuclideanDomain.gcd_eq_gcd_ab (charPolyC S m) (Polynomial.derivative (charPolyC S m))
        rw [← show g = EuclideanDomain.gcd (charPolyC S m) (Polynomial.derivative (charPolyC S m)) from rfl,
          hgC] at hbez
        refine ⟨Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA (charPolyC S m)
            (Polynomial.derivative (charPolyC S m)),
          Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB (charPolyC S m)
            (Polynomial.derivative (charPolyC S m)), ?_⟩
        calc Polynomial.C (g.coeff 0)⁻¹ *
                EuclideanDomain.gcdA (charPolyC S m) (Polynomial.derivative (charPolyC S m)) *
                charPolyC S m +
              Polynomial.C (g.coeff 0)⁻¹ *
                EuclideanDomain.gcdB (charPolyC S m) (Polynomial.derivative (charPolyC S m)) *
                Polynomial.derivative (charPolyC S m)
            = Polynomial.C (g.coeff 0)⁻¹ *
                (charPolyC S m *
                  EuclideanDomain.gcdA (charPolyC S m) (Polynomial.derivative (charPolyC S m)) +
                Polynomial.derivative (charPolyC S m) *
                  EuclideanDomain.gcdB (charPolyC S m) (Polynomial.derivative (charPolyC S m))) := by
              ring
          _ = Polynomial.C (g.coeff 0)⁻¹ * Polynomial.C (g.coeff 0) := by rw [← hbez]
          _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      · exfalso
        have hdeg_pos : g.degree ≠ 0 := by
          intro h0
          exact hdeg0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0))
        obtain ⟨α, hroot_g⟩ := IsAlgClosed.exists_root g hdeg_pos
        have hdvd_g : Polynomial.X - Polynomial.C α ∣ g := Polynomial.dvd_iff_isRoot.mpr hroot_g
        have hroot : (charPolyC S m).IsRoot α :=
          Polynomial.dvd_iff_isRoot.mp (dvd_trans hdvd_g hg_dvd_p)
        have hderiv : (Polynomial.derivative (charPolyC S m)).IsRoot α :=
          Polynomial.dvd_iff_isRoot.mp (dvd_trans hdvd_g hg_dvd_dp)
        have hroot_eq : α ^ S = (α + 1) ^ m := by
          rw [charPolyC_eq] at hroot
          simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_add, Polynomial.eval_one] at hroot
          exact sub_eq_zero.mp hroot
        have hd : Polynomial.derivative (charPolyC S m) =
            Polynomial.C (S : ℂ) * Polynomial.X ^ (S - 1) -
              Polynomial.C (m : ℂ) * (Polynomial.X + 1) ^ (m - 1) := by
          rw [charPolyC_eq, Polynomial.derivative_sub, Polynomial.derivative_X_pow]
          have hm1 : m = (m - 1) + 1 := by omega
          conv_lhs => rhs; rw [hm1, Polynomial.derivative_pow]
          have hd1 : Polynomial.derivative (Polynomial.X + 1 : Polynomial ℂ) = 1 := by simp
          rw [hd1, mul_one, ← hm1]
        rw [hd] at hderiv
        simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one] at hderiv
        exact (power_split_strict_lt_and_characteristic_poly_separable hm hmS).2
          α hroot_eq (sub_eq_zero.mp hderiv)
    exact Polynomial.nodup_roots hsep
  have hfac := charPolyC_eq_prod_roots hmS
  have heval0 : (charPolyC S m).eval 0 = -1 := by
    rw [charPolyC_eq]
    simp [zero_pow (by omega : S ≠ 0)]
  have heval_m1 : (charPolyC S m).eval (-1) = (-1 : ℂ) ^ S := by
    rw [charPolyC_eq]
    simp [zero_pow (by omega : m ≠ 0)]
  have heval2 : (charPolyC S m).eval 2 = (2 : ℂ) ^ S - (3 : ℂ) ^ m := by
    rw [charPolyC_eq]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_one]
    norm_num
  have hprod0 : (R.map (fun α : ℂ => -α)).prod = -1 := by
    have h := congrArg (Polynomial.eval (0 : ℂ)) hfac
    rw [heval0, Polynomial.eval_multiset_prod, Multiset.map_map] at h
    simpa [Function.comp_def] using h.symm
  have hprod_m1 : (R.map (fun α : ℂ => -(α + 1))).prod = (-1 : ℂ) ^ S := by
    have h := congrArg (Polynomial.eval (-1 : ℂ)) hfac
    rw [heval_m1, Polynomial.eval_multiset_prod, Multiset.map_map] at h
    simpa [Function.comp_def, show ∀ α : ℂ, (-1 : ℂ) - α = -(α + 1) by intro α; ring] using h.symm
  have hprod2 : (R.map (fun α : ℂ => (2 : ℂ) - α)).prod = (2 : ℂ) ^ S - (3 : ℂ) ^ m := by
    have h := congrArg (Polynomial.eval (2 : ℂ)) hfac
    rw [heval2, Polynomial.eval_multiset_prod, Multiset.map_map] at h
    simpa [Function.comp_def] using h.symm
  have hnorm0 : (R.map (fun α : ℂ => ‖α‖)).prod = 1 := by
    have hn := congrArg norm hprod0
    rw [norm_neg, norm_one, multiset_norm_prod, Multiset.map_map] at hn
    simpa [Function.comp_def, norm_neg] using hn
  have hnorm1 : (R.map (fun α : ℂ => ‖α + 1‖)).prod = 1 := by
    have hn := congrArg norm hprod_m1
    rw [norm_pow, norm_neg, norm_one, one_pow, multiset_norm_prod, Multiset.map_map] at hn
    have hcon : R.map (norm ∘ fun α : ℂ => -(α + 1)) = R.map (fun α : ℂ => ‖α + 1‖) :=
      Multiset.map_congr rfl (fun α _ => norm_neg (α + 1))
    rw [hcon] at hn
    exact hn
  refine ⟨hcard, hnodup, hnorm0, hnorm1, hprod2, ?_⟩
  intro hgt
  obtain ⟨_, ρ, hρ1, _, hρ_eq⟩ := perron_frobenius_characteristic_root_unique hm hgt
  have hρ_mem : (ρ : ℂ) ∈ R := by
    rw [Polynomial.mem_roots (charPolyC_ne_zero hmS), Polynomial.IsRoot, charPolyC_eq]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_one]
    exact_mod_cast sub_eq_zero.mpr hρ_eq
  have houter : ∃ α ∈ R, 1 < ‖α‖ := by
    refine ⟨(ρ : ℂ), hρ_mem, ?_⟩
    rw [Complex.norm_of_nonneg (by linarith)]
    exact hρ1
  have hα_ne0 : ∀ α ∈ R, α ≠ 0 := by
    intro α hα rfl
    rw [Polynomial.mem_roots (charPolyC_ne_zero hmS), Polynomial.IsRoot, charPolyC_eq] at hα
    simp [zero_pow (by omega : S ≠ 0)] at hα
  have hinner : ∃ α ∈ R, 0 < ‖α‖ ∧ ‖α‖ < 1 := by
    by_contra hno
    push Not at hno
    have hge1 : ∀ α ∈ R, 1 ≤ ‖α‖ := fun α hα =>
      hno α hα (norm_pos_iff.mpr (hα_ne0 α hα))
    have hρ_strict : 1 < ‖(ρ : ℂ)‖ := by
      rw [Complex.norm_of_nonneg (by linarith)]; exact hρ1
    have hsplit : R = (ρ : ℂ) ::ₘ R.erase (ρ : ℂ) := (Multiset.cons_erase hρ_mem).symm
    have hprod_split : (R.map (fun α : ℂ => ‖α‖)).prod =
        ‖(ρ : ℂ)‖ * ((R.erase (ρ : ℂ)).map (fun α : ℂ => ‖α‖)).prod := by
      conv_lhs => rw [hsplit]
      simp
    have hrest_ge1 : 1 ≤ ((R.erase (ρ : ℂ)).map (fun α : ℂ => ‖α‖)).prod := by
      apply Multiset.one_le_prod
      intro x hx
      rw [Multiset.mem_map] at hx
      rcases hx with ⟨α, hα, rfl⟩
      exact hge1 α (Multiset.mem_of_mem_erase hα)
    have hgt1 : 1 < (R.map (fun α : ℂ => ‖α‖)).prod := by
      rw [hprod_split]
      nlinarith
    linarith
  have hlog_sum : (R.map (fun α : ℂ => Real.log ‖α‖)).sum = 0 := by
    have hpos_mem : ∀ x ∈ R.map (fun α : ℂ => ‖α‖), x ≠ 0 := by
      intro x hx
      rw [Multiset.mem_map] at hx
      rcases hx with ⟨α, hα, rfl⟩
      exact norm_ne_zero_iff.mpr (hα_ne0 α hα)
    have hl := Real.log_multiset_prod hpos_mem
    rw [hnorm0, Real.log_one, Multiset.map_map] at hl
    simpa [Function.comp_def] using hl.symm
  have hsum_pos : ((R.filter (fun α => 1 < ‖α‖)).map (fun α => Real.log ‖α‖)).sum =
      (R.map (fun α => if 1 < ‖α‖ then Real.log ‖α‖ else 0)).sum := by
    induction R using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.filter_cons]
      by_cases ha : 1 < ‖a‖ <;> simp [ha, ih]
  have hsum_neg : ((R.filter (fun α => ‖α‖ < 1)).map (fun α => Real.log (‖α‖⁻¹))).sum =
      -(R.map (fun α => if ‖α‖ < 1 then -Real.log (‖α‖⁻¹) else 0)).sum := by
    induction R using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.filter_cons, Multiset.map_cons, Multiset.sum_cons]
      by_cases ha : ‖a‖ < 1
      · simp only [ha, ↓reduceIte, Multiset.singleton_add, Multiset.map_cons, Multiset.sum_cons, ih]
        ring
      · simp only [ha, ↓reduceIte, zero_add, ih]
  have htri : ∀ α : ℂ, Real.log ‖α‖ =
      (if 1 < ‖α‖ then Real.log ‖α‖ else 0) +
      (if ‖α‖ < 1 then -Real.log (‖α‖⁻¹) else 0) := by
    intro α
    rcases lt_trichotomy ‖α‖ 1 with hlt | heq | hgt'
    · have hnot : ¬ (1 < ‖α‖) := by linarith
      simp [hlt, hnot, Real.log_inv]
    · simp [heq]
    · have hnot : ¬ (‖α‖ < 1) := by linarith
      simp [hgt', hnot]
  have hpart :
      (R.map (fun α : ℂ => Real.log ‖α‖)).sum =
        ((R.filter (fun α => 1 < ‖α‖)).map (fun α => Real.log ‖α‖)).sum -
        ((R.filter (fun α => ‖α‖ < 1)).map (fun α => Real.log (‖α‖⁻¹))).sum := by
    rw [hsum_pos, hsum_neg, sub_neg_eq_add, ← Multiset.sum_map_add]
    congr 1
    exact Multiset.map_congr rfl (fun α _ => htri α)
  rw [hpart] at hlog_sum
  exact ⟨houter, hinner, sub_eq_zero.mp hlog_sum⟩

private lemma binPoly_mod_two_pow_decomp (n B : ℕ) :
    binPoly n = binPoly (n % 2 ^ B) + Polynomial.X ^ B * binPoly (n / 2 ^ B) := by
  induction B generalizing n with
  | zero => simp [Nat.mod_one]
  | succ B ih =>
    rw [binPoly_step_decomp n]
    have hm2 : n % 2 ^ (B + 1) = n % 2 + 2 * ((n / 2) % 2 ^ B) := by
      have hmod2 := Nat.mod_lt n (by decide : 0 < 2)
      have hmodB := Nat.mod_lt (n / 2) (by positivity : 0 < 2 ^ B)
      have h1 : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      have h2 : n / 2 = 2 ^ B * ((n / 2) / 2 ^ B) + (n / 2) % 2 ^ B :=
        (Nat.div_add_mod (n / 2) (2 ^ B)).symm
      have hdiv : n = (n % 2 + 2 * ((n / 2) % 2 ^ B)) + 2 ^ (B + 1) * ((n / 2) / 2 ^ B) := by
        rw [pow_succ']
        calc n = 2 * (2 ^ B * ((n / 2) / 2 ^ B) + (n / 2) % 2 ^ B) + n % 2 := by rw [← h2]; exact h1
          _ = (n % 2 + 2 * ((n / 2) % 2 ^ B)) + 2 * 2 ^ B * ((n / 2) / 2 ^ B) := by ring
      have hlt : n % 2 + 2 * ((n / 2) % 2 ^ B) < 2 ^ (B + 1) := by
        rw [pow_succ']
        omega
      conv_lhs => rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hd2 : n / 2 ^ (B + 1) = (n / 2) / 2 ^ B := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have hb_mod : binPoly (n % 2 ^ (B + 1)) =
        Polynomial.C ((n % 2 : ℕ) : ℤ) + Polynomial.X * binPoly ((n / 2) % 2 ^ B) := by
      rw [hm2]
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · rw [h0, zero_add, binPoly_two_mul]
        simp
      · rw [h1, add_comm 1 _, binPoly_two_mul_add_one]
        simp
    rw [hb_mod, hd2, ih (n / 2), pow_succ']
    ring

private lemma geom_partial_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, r ^ j ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hmul : (∑ j ∈ Finset.range N, r ^ j) * (1 - r) = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  have hle : (∑ j ∈ Finset.range N, r ^ j) * (1 - r) ≤ 1 := by linarith
  exact (le_div_iff₀ h1r).mpr hle

private lemma coeff_binPoly_eq_zero_of_lt {n m : ℕ} (hnm : n < 2 ^ m) :
    (binPoly n).coeff m = 0 := by
  induction m generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp at hnm; exact hnm
    subst hn0; simp
  | succ m ih =>
    rw [binPoly_step_decomp n]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, zero_add]
    exact ih (by rw [pow_succ'] at hnm; omega)

private lemma coeff_binPoly_eq_one_of_shell {n i : ℕ} (hlo : 2 ^ i ≤ n) (hhi : n < 2 ^ (i + 1)) :
    (binPoly n).coeff i = 1 := by
  induction i generalizing n with
  | zero =>
    have hn1 : n = 1 := by norm_num at hlo hhi; omega
    subst hn1
    have hb1 : binPoly 1 = 1 := by simpa using binPoly_two_mul_add_one 0
    simp [hb1]
  | succ i ih =>
    rw [binPoly_step_decomp n]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, zero_add]
    apply ih
    · rw [pow_succ'] at hlo; omega
    · rw [show i + 1 + 1 = (i + 1) + 1 by ring, pow_succ'] at hhi; omega

/-- **Theorem 2 (Szegő LSB–MSB Dual-Arc Coupling):**
Inside the inner Szegő disc `‖z‖ < 1`, the `2`-adic polynomial remainder obeys
`‖f_n(z) - f_{n mod 2^B}(z)‖ ≤ ‖z‖^B / (1 - ‖z‖)`; on the outer branch `ρ > 1`, `f_n(ρ)` is
Archimedean-localised inside `[ρ^(L₂(n)-1), (ρ^{L₂(n)} - 1) / (ρ - 1)]`. -/
theorem szego_lsb_msb_dual_arc_coupling (n B : ℕ) :
    (∀ z : ℂ, ‖z‖ < 1 →
      ‖Polynomial.aeval z (binPoly n) - Polynomial.aeval z (binPoly (n % 2 ^ B))‖ ≤
        ‖z‖ ^ B / (1 - ‖z‖)) ∧
    (∀ ρ : ℝ, 1 ≤ n → 1 < ρ →
      ρ ^ (bitLength2 n - 1) ≤ Polynomial.aeval ρ (binPoly n) ∧
      Polynomial.aeval ρ (binPoly n) ≤ (ρ ^ bitLength2 n - 1) / (ρ - 1)) := by
  constructor
  · intro z hz1
    have hdec := binPoly_mod_two_pow_decomp n B
    have hsub : Polynomial.aeval z (binPoly n) - Polynomial.aeval z (binPoly (n % 2 ^ B)) =
        z ^ B * Polynomial.aeval z (binPoly (n / 2 ^ B)) := by
      have hmap := congrArg (Polynomial.aeval z) hdec
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_X] at hmap
      linear_combination hmap
    rw [hsub, norm_mul, norm_pow]
    set q := binPoly (n / 2 ^ B)
    have hpoly_sum : Polynomial.aeval z q =
        ∑ i ∈ Finset.range (q.natDegree + 1), ((q.coeff i : ℤ) : ℂ) * z ^ i := by
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_congr rfl]
      intro i _
      simp [Algebra.smul_def, mul_comm]
    have hnorm_q : ‖Polynomial.aeval z q‖ ≤ ∑ i ∈ Finset.range (q.natDegree + 1), ‖z‖ ^ i := by
      rw [hpoly_sum]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum ?_)
      intro i _
      rw [norm_mul, norm_pow]
      rcases (binPoly_coeff_zero_or_one_and_evals (n / 2 ^ B)).1 i with h0 | h1
      · rw [h0]; simp
      · rw [h1]; simp
    have hgeom := geom_partial_sum_le_inv (norm_nonneg z) hz1 (q.natDegree + 1)
    calc ‖z‖ ^ B * ‖Polynomial.aeval z q‖
        ≤ ‖z‖ ^ B * (1 / (1 - ‖z‖)) :=
          mul_le_mul_of_nonneg_left (le_trans hnorm_q hgeom) (pow_nonneg (norm_nonneg z) B)
      _ = ‖z‖ ^ B / (1 - ‖z‖) := by ring
  · intro ρ hn hρ1
    set L := bitLength2 n
    have hL_pos : 1 ≤ L := bitLength2_pos_of_ne_zero (by omega)
    obtain ⟨hn_lo, hn_hi⟩ := bitLength2_bounds hn
    have hbin_ne : binPoly n ≠ 0 := by
      intro h0
      have h2 := congrArg (Polynomial.eval 2) h0
      rw [(binPoly_coeff_zero_or_one_and_evals n).2.1, Polynomial.eval_zero] at h2
      omega
    have hdeg_lt : (binPoly n).degree < (L : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hmL
      exact coeff_binPoly_eq_zero_of_lt (lt_of_lt_of_le hn_hi (Nat.pow_le_pow_right (by decide) hmL))
    have hdeg : (binPoly n).natDegree < L :=
      (Polynomial.natDegree_lt_iff_degree_lt hbin_ne).mpr hdeg_lt
    have hpoly_eval : Polynomial.aeval ρ (binPoly n) =
        ∑ i ∈ Finset.range L, ((binPoly n).coeff i : ℝ) * ρ ^ i := by
      have hsu : (binPoly n).support ⊆ Finset.range L := by
        intro i hi
        rw [Finset.mem_range]
        exact lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp i hi) hdeg
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
      rw [← Finset.sum_subset hsu (fun i _ hi => by
        rw [Polynomial.notMem_support_iff.mp hi]
        simp)]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp
    have hcoeff_top : (binPoly n).coeff (L - 1) = 1 :=
      coeff_binPoly_eq_one_of_shell hn_lo (by rwa [show L - 1 + 1 = L by omega])
    have hcoeff_nonneg : ∀ i, 0 ≤ ((binPoly n).coeff i : ℝ) := by
      intro i
      rcases (binPoly_coeff_zero_or_one_and_evals n).1 i with h | h <;> simp [h]
    have hcoeff_le1 : ∀ i, ((binPoly n).coeff i : ℝ) ≤ 1 := by
      intro i
      rcases (binPoly_coeff_zero_or_one_and_evals n).1 i with h | h <;> simp [h]
    have hρ_nn : 0 ≤ ρ := by linarith
    constructor
    · rw [hpoly_eval]
      have hmem : L - 1 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
      have hterm := Finset.single_le_sum (fun i _ =>
        mul_nonneg (hcoeff_nonneg i) (pow_nonneg hρ_nn i)) hmem
      simpa [hcoeff_top] using hterm
    · rw [hpoly_eval]
      have hsum_le : ∑ i ∈ Finset.range L, ((binPoly n).coeff i : ℝ) * ρ ^ i ≤
          ∑ i ∈ Finset.range L, ρ ^ i := by
        refine Finset.sum_le_sum ?_
        intro i _
        calc ((binPoly n).coeff i : ℝ) * ρ ^ i ≤ 1 * ρ ^ i :=
              mul_le_mul_of_nonneg_right (hcoeff_le1 i) (pow_nonneg (by linarith) i)
          _ = ρ ^ i := one_mul _
      have hgeom : (∑ i ∈ Finset.range L, ρ ^ i) = (ρ ^ L - 1) / (ρ - 1) := by
        have hρsub : ρ - 1 ≠ 0 := by linarith
        have hmul : (∑ i ∈ Finset.range L, ρ ^ i) * (ρ - 1) = ρ ^ L - 1 := by
          induction L with
          | zero => simp
          | succ L' ih' => rw [Finset.sum_range_succ, add_mul, ih']; ring
        exact (eq_div_iff hρsub).mpr hmul
      linarith

/-- **Theorem 3 (Global Multi-Root Resultant Product Identity):**
For any halving word `k : ℕ → ℕ` (`1 ≤ m`, `m < S := ∑_{j < m} k j`) and polynomial solution
`((X + 1)^m - X^S) * Φ + B_Ω = (2 - X) * Q`, taking the resultant product over all `S` complex roots
`R = (charPolyC S m).roots` yields `(2^S - 3^m) * ∏_{α ∈ R} Q(α) = ∏_{α ∈ R} B_Ω(α)`. -/
theorem szego_multiroot_resultant_norm_identity {m : ℕ} (hm : 1 ≤ m) (k : ℕ → ℕ)
    (_hk : ∀ t < m, 1 ≤ k t) (hmS : m < ∑ j ∈ Finset.range m, k j) (Φ Q : Polynomial ℤ) :
    let P := fun t => ∑ j ∈ Finset.range t, k j
    let S := P m
    let B_poly : Polynomial ℤ :=
      ∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t
    let R := (charPolyC S m).roots
    ((Polynomial.X + 1) ^ m - Polynomial.X ^ S) * Φ + B_poly = (2 - Polynomial.X) * Q →
      ((2 : ℂ) ^ S - (3 : ℂ) ^ m) * (R.map (fun α => Polynomial.aeval α Q)).prod =
        (R.map (fun α => Polynomial.aeval α B_poly)).prod := by
  intro P S B_poly R hid
  have hroot_eq : ∀ α ∈ R, (2 - α) * Polynomial.aeval α Q = Polynomial.aeval α B_poly := by
    intro α hα
    rw [Polynomial.mem_roots (charPolyC_ne_zero hmS), Polynomial.IsRoot, charPolyC_eq] at hα
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_one] at hα
    have hα_flip : (α + 1) ^ m - α ^ S = 0 := by linear_combination -hα
    have hev := congrArg (Polynomial.aeval α) hid
    simp only [map_add, map_mul, map_sub, map_pow, Polynomial.aeval_X, map_one,
      map_ofNat] at hev
    rw [hα_flip, zero_mul, zero_add] at hev
    exact hev.symm
  have hprod_eq : (R.map (fun α => (2 - α) * Polynomial.aeval α Q)).prod =
      (R.map (fun α => Polynomial.aeval α B_poly)).prod := by
    congr 1
    exact Multiset.map_congr rfl hroot_eq
  have hsplit : (R.map (fun α => (2 - α) * Polynomial.aeval α Q)).prod =
      (R.map (fun α : ℂ => (2 : ℂ) - α)).prod *
        (R.map (fun α => Polynomial.aeval α Q)).prod := by
    induction R using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, ih]
      ring
  have hv := (szego_vieta_mahler_inner_outer_balance hm hmS).2.2.2.2.1
  rw [hsplit, hv] at hprod_eq
  exact hprod_eq

end InvariantFilterSoundness
