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
# Szegő–Mahler Characteristic Sparsity & Dual-Arc Coupling (`SzegoMahlerSparsity`)

Formalises Pillar 1 and Track A (`J. Number Theory` / `Mathematika` standalone Mahler-measure track)
for the family `P_{S,m}(X) = X^S - (X + 1)^m`:

1. `szego_vieta_mahler_inner_outer_balance`: exact complex root count/squarefreeness, Vieta-Mahler
   moduli products `∏ |α_j| = 1`, `∏ |α_j + 1| = 1`, `∏ (2 - α_j) = 2^S - 3^m`, non-emptiness of
   outer (`> 1`) and inner (`< 1`) roots when `3^m < 2^S`, and exact Jensen-Mahler inner/outer log balance.
2. `szego_lsb_msb_dual_arc_coupling`: exponential `2`-adic LSB series truncation inside `‖z‖ < 1`
   coupled with Archimedean MSB localisation at any Perron root `ρ > 1`.
3. `szego_multiroot_resultant_norm_identity`: global `S`-root resultant product linking `(2^S - 3^m)`
   to the characteristic roots of `Q_Ω` and `B_Ω`.
4. `smyth_mahler_measure_and_littlewood_sparsity_bound`: Landau `ℓ²` root-product lower bound +
   uniform `S`-independent Smyth-Clausen exponential sparsity law `M(P_{S,m}) ≥ c₀^(1/2) * exp(μ_Smyth * m)`
   with `8 / 5 < exp(2 * μ_Smyth)` forcing exponential support size on every height-`1` Littlewood multiple.
5. `littlewood_multiple_perron_degree_floor`: Perron-Frobenius degree lower bound
   `(2 - ρ) * ρ^(deg + 2) > 1` blocking bounded-degree Littlewood quotients near `ρ ≥ φ`.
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

private lemma circleIntegrable_posLog_norm_add_one :
    CircleIntegrable (fun z : ℂ => Real.posLog ‖z + 1‖) 0 1 := by
  rw [CircleIntegrable]
  have hcont : Continuous (fun θ : ℝ => Real.posLog ‖circleMap 0 1 θ + 1‖) := by
    fun_prop
  exact hcont.intervalIntegrable 0 (2 * Real.pi)

private lemma charPolyC_logMahler_upper {S m : ℕ} (_hmS : m < S) :
    (charPolyC S m).logMahlerMeasure ≤ Real.log 2 + (m : ℝ) * smythConstant := by
  rw [Polynomial.logMahlerMeasure_def]
  have hle_pt : ∀ z ∈ Metric.sphere (0 : ℂ) |1|,
      Real.log ‖(charPolyC S m).eval z‖ ≤ Real.log 2 + (m : ℝ) * Real.posLog ‖z + 1‖ := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right, abs_one] at hz
    have hbd : ‖(charPolyC S m).eval z‖ ≤ 2 * (max 1 ‖z + 1‖) ^ m := by
      rw [charPolyC_eq]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_one]
      calc ‖z ^ S - (z + 1) ^ m‖ ≤ ‖z ^ S‖ + ‖(z + 1) ^ m‖ := norm_sub_le _ _
        _ = 1 + ‖z + 1‖ ^ m := by rw [norm_pow, hz, one_pow, norm_pow]
        _ ≤ (max 1 ‖z + 1‖) ^ m + (max 1 ‖z + 1‖) ^ m := by
          gcongr
          · exact one_le_pow₀ (le_max_left 1 _)
          · exact le_max_right 1 _
        _ = 2 * (max 1 ‖z + 1‖) ^ m := by ring
    by_cases h0 : (charPolyC S m).eval z = 0
    · rw [h0, norm_zero, Real.log_zero]
      exact add_nonneg (Real.log_nonneg (by norm_num))
        (mul_nonneg (Nat.cast_nonneg m) (Real.posLog_nonneg))
    · have hpos : 0 < ‖(charPolyC S m).eval z‖ := norm_pos_iff.mpr h0
      have hmax_pos : 0 < max 1 ‖z + 1‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      calc Real.log ‖(charPolyC S m).eval z‖
          ≤ Real.log (2 * (max 1 ‖z + 1‖) ^ m) := Real.log_le_log hpos hbd
        _ = Real.log 2 + (m : ℝ) * Real.log (max 1 ‖z + 1‖) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        _ = Real.log 2 + (m : ℝ) * Real.posLog ‖z + 1‖ := by
          rw [Real.posLog_eq_log_max_one (norm_nonneg _)]
  have hint_l : CircleIntegrable (fun z : ℂ => Real.log ‖(charPolyC S m).eval z‖) 0 1 := by
    unfold CircleIntegrable
    exact (charPolyC S m).intervalIntegrable_mahlerMeasure
  have hint_sm : CircleIntegrable (fun z : ℂ => (m : ℝ) * Real.posLog ‖z + 1‖) 0 1 := by
    unfold CircleIntegrable
    have hci : IntervalIntegrable (fun θ => Real.posLog ‖circleMap 0 1 θ + 1‖) volume 0 (2 * Real.pi) :=
      circleIntegrable_posLog_norm_add_one
    exact hci.const_mul (m : ℝ)
  have hint_r : CircleIntegrable (fun z : ℂ => Real.log 2 + (m : ℝ) * Real.posLog ‖z + 1‖) 0 1 :=
    (circleIntegrable_const (Real.log 2) 0 1).add hint_sm
  have hmono := Real.circleAverage_mono hint_l hint_r hle_pt
  refine hmono.trans_eq ?_
  have hadd := Real.circleAverage_fun_add (circleIntegrable_const (Real.log 2) 0 1) hint_sm
  have hsm : Real.circleAverage (fun z : ℂ => (m : ℝ) * Real.posLog ‖z + 1‖) 0 1 =
      (m : ℝ) * smythConstant := by
    unfold smythConstant
    rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul,
      intervalIntegral.integral_const_mul]
    ring
  calc Real.circleAverage (fun z : ℂ => Real.log 2 + (m : ℝ) * Real.posLog ‖z + 1‖) 0 1
      = Real.circleAverage (fun _ : ℂ => Real.log 2) 0 1 +
          Real.circleAverage (fun z : ℂ => (m : ℝ) * Real.posLog ‖z + 1‖) 0 1 := hadd
    _ = Real.log 2 + (m : ℝ) * smythConstant := by
        rw [Real.circleAverage_const, hsm]

private lemma unit_circle_norm_add_one_sq {z : ℂ} (hz : ‖z‖ = 1) :
    ((‖z + 1‖ ^ 2 : ℝ) : ℂ) = z⁻¹ * (z + 1) ^ 2 := by
  have hz_ne0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hstar : star z = z⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    have hm : z * star z = ↑(Complex.normSq z) := Complex.mul_conj z
    rw [hm, Complex.normSq_eq_norm_sq, hz, one_pow]
    simp
  have hns : ((‖z + 1‖ ^ 2 : ℝ) : ℂ) = (z + 1) * star (z + 1) := by
    have hm := Complex.mul_conj (z + 1)
    rw [Complex.normSq_eq_norm_sq] at hm
    exact hm.symm
  rw [hns, star_add, star_one, hstar]
  field_simp [hz_ne0]
  ring

private lemma unit_circle_sub_char_bound {S m : ℕ} {z : ℂ} (hz : ‖z‖ = 1) :
    ‖((Polynomial.X + 1 : Polynomial ℂ) ^ (2 * m) - Polynomial.X ^ m).eval z‖ ≤
      ‖(charPolyC S m).eval z‖ * (2 * (max 1 ‖z + 1‖) ^ m) := by
  have hz_ne0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hnorm_sq : ((‖z + 1‖ ^ 2 : ℝ) : ℂ) = z⁻¹ * (z + 1) ^ 2 := unit_circle_norm_add_one_sq hz
  have hpow2m : ((‖z + 1‖ ^ (2 * m) : ℝ) : ℂ) = (z⁻¹) ^ m * (z + 1) ^ (2 * m) := by
    calc ((‖z + 1‖ ^ (2 * m) : ℝ) : ℂ)
        = (((‖z + 1‖ ^ 2 : ℝ) ^ m : ℝ) : ℂ) := by rw [← pow_mul, mul_comm 2 m]
      _ = ((‖z + 1‖ ^ 2 : ℝ) : ℂ) ^ m := by push_cast; rfl
      _ = (z⁻¹ * (z + 1) ^ 2) ^ m := by rw [hnorm_sq]
      _ = (z⁻¹) ^ m * (z + 1) ^ (2 * m) := by rw [mul_pow, ← pow_mul, mul_comm 2 m]
  have hid_eq : (z + 1) ^ (2 * m) - z ^ m = z ^ m * (((‖z + 1‖ ^ (2 * m) : ℝ) : ℂ) - 1) := by
    rw [hpow2m]
    have hinv : z ^ m * (z⁻¹) ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz_ne0, one_pow]
    calc (z + 1) ^ (2 * m) - z ^ m
        = (z ^ m * (z⁻¹) ^ m) * (z + 1) ^ (2 * m) - z ^ m := by rw [hinv, one_mul]
      _ = z ^ m * ((z⁻¹) ^ m * (z + 1) ^ (2 * m) - 1) := by ring
  have hnorm_exact : ‖(z + 1) ^ (2 * m) - z ^ m‖ = |‖z + 1‖ ^ (2 * m) - 1| := by
    rw [hid_eq, norm_mul, norm_pow, hz, one_pow, one_mul]
    exact_mod_cast Complex.norm_real (‖z + 1‖ ^ (2 * m) - 1)
  have hdiff_sq : |‖z + 1‖ ^ (2 * m) - 1| = |‖z + 1‖ ^ m - 1| * (‖z + 1‖ ^ m + 1) := by
    have hp : 0 ≤ ‖z + 1‖ ^ m + 1 := by positivity
    rw [show ‖z + 1‖ ^ (2 * m) - 1 = (‖z + 1‖ ^ m - 1) * (‖z + 1‖ ^ m + 1) by
      rw [mul_comm 2 m, pow_mul]; ring, abs_mul, abs_of_nonneg hp]
  have htri : |‖z + 1‖ ^ m - 1| ≤ ‖z ^ S - (z + 1) ^ m‖ := by
    have habs : |‖(z + 1) ^ m‖ - ‖z ^ S‖| ≤ ‖(z + 1) ^ m - z ^ S‖ :=
      abs_norm_sub_norm_le ((z + 1) ^ m) (z ^ S)
    rw [norm_pow, norm_pow, hz, one_pow, norm_sub_rev] at habs
    exact habs
  have hfac2 : ‖z + 1‖ ^ m + 1 ≤ 2 * (max 1 ‖z + 1‖) ^ m := by
    calc ‖z + 1‖ ^ m + 1 ≤ (max 1 ‖z + 1‖) ^ m + (max 1 ‖z + 1‖) ^ m := by
          gcongr
          · exact le_max_right 1 _
          · exact one_le_pow₀ (le_max_left 1 _)
      _ = 2 * (max 1 ‖z + 1‖) ^ m := by ring
  rw [charPolyC_eq]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]
  rw [hnorm_exact, hdiff_sq]
  exact mul_le_mul htri hfac2 (by positivity) (norm_nonneg _)

private lemma logMahler_char_lower_via_sym {S m : ℕ} (hm : 1 ≤ m) (hmS : m < S) :
    ((Polynomial.X + 1 : Polynomial ℂ) ^ (2 * m) - Polynomial.X ^ m).logMahlerMeasure ≤
      (charPolyC S m).logMahlerMeasure + Real.log 2 + (m : ℝ) * smythConstant := by
  let Q : Polynomial ℂ := (Polynomial.X + 1) ^ (2 * m) - Polynomial.X ^ m
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (-1 : ℂ)) h0
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_zero, neg_add_cancel] at hev
    rw [zero_pow (by omega : 2 * m ≠ 0), zero_sub, neg_eq_zero] at hev
    exact pow_ne_zero m (by norm_num) hev
  rw [Polynomial.logMahlerMeasure_def, Polynomial.logMahlerMeasure_def]
  have hf_sum_int : IntervalIntegrable
      (fun θ : ℝ => Real.log ‖(charPolyC S m).eval (circleMap 0 1 θ)‖ + Real.log 2 +
        (m : ℝ) * Real.posLog ‖circleMap 0 1 θ + 1‖) volume 0 (2 * Real.pi) := by
    have h1 : IntervalIntegrable (fun θ => Real.log ‖(charPolyC S m).eval (circleMap 0 1 θ)‖)
        volume 0 (2 * Real.pi) := (charPolyC S m).intervalIntegrable_mahlerMeasure
    have h2 : IntervalIntegrable (fun _ : ℝ => Real.log 2) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have h3 : IntervalIntegrable (fun θ => (m : ℝ) * Real.posLog ‖circleMap 0 1 θ + 1‖)
        volume 0 (2 * Real.pi) := by
      have hci : IntervalIntegrable (fun θ => Real.posLog ‖circleMap 0 1 θ + 1‖)
          volume 0 (2 * Real.pi) := circleIntegrable_posLog_norm_add_one
      exact hci.const_mul (m : ℝ)
    exact (h1.add h2).add h3
  have hae : ∀ᵐ θ : ℝ ∂volume.restrict (Set.uIoc 0 (2 * Real.pi)),
      Real.log ‖Q.eval (circleMap 0 1 θ)‖ ≤
        Real.log ‖(charPolyC S m).eval (circleMap 0 1 θ)‖ + Real.log 2 +
          (m : ℝ) * Real.posLog ‖circleMap 0 1 θ + 1‖ := by
    have hnz_P : ∀ᵐ θ : ℝ ∂volume.restrict (Set.uIoc 0 (2 * Real.pi)),
        0 < ‖(charPolyC S m).eval (circleMap 0 1 θ)‖ := by
      rw [ae_restrict_iff' measurableSet_uIoc]
      refine Set.Finite.measure_zero ?_ _
      simp only [norm_pos_iff, ne_eq, Set.compl_ofPred, Classical.not_imp, Decidable.not_not]
      refine Set.Finite.of_finite_image (f := circleMap 0 1)
        ((charPolyC S m).roots.finite_toSet.subset ?_) ?_
      · rintro z ⟨θ, ⟨_, hev⟩, rfl⟩
        exact (Polynomial.mem_roots (charPolyC_ne_zero hmS)).mpr hev
      · rw [Set.ofPred_and]
        exact (injOn_circleMap_of_abs_sub_le one_ne_zero (by simp)).mono Set.inter_subset_left
    have hnz_Q : ∀ᵐ θ : ℝ ∂volume.restrict (Set.uIoc 0 (2 * Real.pi)),
        0 < ‖Q.eval (circleMap 0 1 θ)‖ := by
      rw [ae_restrict_iff' measurableSet_uIoc]
      refine Set.Finite.measure_zero ?_ _
      simp only [norm_pos_iff, ne_eq, Set.compl_ofPred, Classical.not_imp, Decidable.not_not]
      refine Set.Finite.of_finite_image (f := circleMap 0 1)
        (Q.roots.finite_toSet.subset ?_) ?_
      · rintro z ⟨θ, ⟨_, hev⟩, rfl⟩
        exact (Polynomial.mem_roots hQ_ne).mpr hev
      · rw [Set.ofPred_and]
        exact (injOn_circleMap_of_abs_sub_le one_ne_zero (by simp)).mono Set.inter_subset_left
    filter_upwards [hnz_P, hnz_Q] with θ hθ_P hθ_Q
    have hnorm1 : ‖circleMap 0 1 θ‖ = 1 := by simp
    have hbd := unit_circle_sub_char_bound (S := S) (m := m) hnorm1
    have hmax_pos : 0 < max 1 ‖circleMap 0 1 θ + 1‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    calc Real.log ‖Q.eval (circleMap 0 1 θ)‖
        ≤ Real.log (‖(charPolyC S m).eval (circleMap 0 1 θ)‖ *
            (2 * (max 1 ‖circleMap 0 1 θ + 1‖) ^ m)) :=
          Real.log_le_log hθ_Q hbd
      _ = Real.log ‖(charPolyC S m).eval (circleMap 0 1 θ)‖ + Real.log 2 +
            (m : ℝ) * Real.posLog ‖circleMap 0 1 θ + 1‖ := by
          rw [Real.log_mul hθ_P.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.posLog_eq_log_max_one (norm_nonneg _)]
          ring
  have hae_icc : ∀ᵐ θ : ℝ ∂volume.restrict (Set.Icc 0 (2 * Real.pi)),
      Real.log ‖Q.eval (circleMap 0 1 θ)‖ ≤
        Real.log ‖(charPolyC S m).eval (circleMap 0 1 θ)‖ + Real.log 2 +
          (m : ℝ) * Real.posLog ‖circleMap 0 1 θ + 1‖ := by
    rw [ae_restrict_iff' measurableSet_uIoc] at hae
    rw [ae_restrict_iff' measurableSet_Icc]
    have hzero : volume ({(0 : ℝ)} : Set ℝ) = 0 := volume_singleton
    have hnz0 : ∀ᵐ θ : ℝ ∂volume, θ ≠ 0 := ae_iff.mpr (by simp [hzero])
    filter_upwards [hae, hnz0] with θ hθ hθ0 hmem
    apply hθ
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm hθ0), hmem.2⟩
  rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul]
  have hpi_inv : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_ae_restrict (by positivity) Q.intervalIntegrable_mahlerMeasure hf_sum_int hae_icc)
    hpi_inv) (le_of_eq ?_)
  have hrew_int : ∫ θ in (0 : ℝ)..2 * Real.pi,
      (Real.log ‖(charPolyC S m).eval (circleMap 0 1 θ)‖ + Real.log 2 +
        (m : ℝ) * Real.posLog ‖circleMap 0 1 θ + 1‖) =
      (∫ θ in (0 : ℝ)..2 * Real.pi, Real.log ‖(charPolyC S m).eval (circleMap 0 1 θ)‖) +
        ((∫ _θ in (0 : ℝ)..2 * Real.pi, Real.log 2) +
          (m : ℝ) * ∫ θ in (0 : ℝ)..2 * Real.pi, Real.posLog ‖circleMap 0 1 θ + 1‖) := by
    have hadd1 : IntervalIntegrable (fun θ => Real.log ‖(charPolyC S m).eval (circleMap 0 1 θ)‖)
        volume 0 (2 * Real.pi) := (charPolyC S m).intervalIntegrable_mahlerMeasure
    have hadd2 : IntervalIntegrable (fun _ : ℝ => Real.log 2) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have hadd3 : IntervalIntegrable (fun θ => (m : ℝ) * Real.posLog ‖circleMap 0 1 θ + 1‖)
        volume 0 (2 * Real.pi) := by
      have hci : IntervalIntegrable (fun θ => Real.posLog ‖circleMap 0 1 θ + 1‖)
          volume 0 (2 * Real.pi) := circleIntegrable_posLog_norm_add_one
      exact hci.const_mul (m : ℝ)
    simp_rw [add_assoc]
    rw [intervalIntegral.integral_add hadd1 (hadd2.add hadd3),
      intervalIntegral.integral_add hadd2 hadd3,
      intervalIntegral.integral_const_mul]
  rw [hrew_int, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have h2pi_ne : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  unfold smythConstant
  rw [Real.circleAverage_def, smul_eq_mul]
  field_simp [h2pi_ne]
  ring

private lemma roots_of_unity_prod_sym_X {m : ℕ} (hm : 1 ≤ m) :
    ((Polynomial.X + 1 : Polynomial ℂ) ^ (2 * m) - Polynomial.X ^ m) =
      ∏ r ∈ Finset.range m,
        ((Polynomial.X + 1 : Polynomial ℂ) ^ 2 -
          Polynomial.C (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ))) * Polynomial.X) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζ_pow : ζ ^ m = 1 := by
    rw [← Complex.exp_nat_mul]
    have hmul : (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hm_ne]
    rw [hmul, Complex.exp_two_pi_mul_I]
  have hζ_prim : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m (by omega : m ≠ 0)
  have hsplit_X : (Polynomial.X : Polynomial ℂ) ^ m - 1 =
      ∏ r ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ r)) := by
    have hroots : ((Polynomial.X : Polynomial ℂ) ^ m - 1).roots =
        (Finset.range m).val.map (fun r => ζ ^ r) := by
      have hne : (Polynomial.X : Polynomial ℂ) ^ m - 1 ≠ 0 := by
        intro h0
        have hev := congrArg (Polynomial.eval 0) h0
        simp [zero_pow (by omega : m ≠ 0)] at hev
      have hsub : ((Finset.range m).val.map (fun r => ζ ^ r)) ≤
          ((Polynomial.X : Polynomial ℂ) ^ m - 1).roots := by
        rw [Multiset.le_iff_subset]
        · intro w hw
          rw [Multiset.mem_map] at hw
          rcases hw with ⟨r, _, rfl⟩
          rw [Polynomial.mem_roots hne, Polynomial.IsRoot]
          simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
          rw [← pow_mul, mul_comm r m, pow_mul, hζ_pow, one_pow, sub_self]
        · rw [Multiset.nodup_map_iff_inj_on (Finset.range m).nodup]
          intro a ha b hb hab
          have ha' : a < m := Finset.mem_range.mp (Finset.mem_val.mp ha)
          have hb' : b < m := Finset.mem_range.mp (Finset.mem_val.mp hb)
          exact hζ_prim.pow_inj ha' hb' hab
      have hcard_le : ((Polynomial.X : Polynomial ℂ) ^ m - 1).roots.card ≤ m := by
        have hd : ((Polynomial.X : Polynomial ℂ) ^ m - 1).natDegree ≤ m := by
          simpa using Polynomial.natDegree_sub_le (Polynomial.X ^ m : Polynomial ℂ) 1
        exact le_trans (Polynomial.card_roots' _) hd
      exact (Multiset.eq_of_le_of_card_le hsub (by simpa using hcard_le)).symm
    have hmon : ((Polynomial.X : Polynomial ℂ) ^ m - 1).Monic :=
      Polynomial.monic_X_pow_sub_C 1 (by omega)
    have hsp := (IsAlgClosed.splits ((Polynomial.X : Polynomial ℂ) ^ m - 1)).eq_prod_roots
    rw [hmon.leadingCoeff, Polynomial.C_1, one_mul, hroots, Multiset.map_map] at hsp
    simpa [Finset.prod_eq_multiset_prod, Function.comp_def] using hsp
  apply Polynomial.funext
  intro z
  have hpow_m : ∀ r : ℕ, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ)) = ζ ^ r := by
    intro r
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C, hpow_m]
  by_cases hz0 : z = 0
  · subst hz0
    simp [zero_pow (by omega : m ≠ 0)]
  · have hev := congrArg (Polynomial.eval ((z + 1) ^ 2 / z)) hsplit_X
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at hev
    calc (z + 1) ^ (2 * m) - z ^ m
        = z ^ m * (((z + 1) ^ 2 / z) ^ m - 1) := by
          rw [div_pow, ← pow_mul, mul_comm 2 m, mul_sub, mul_one,
            mul_div_cancel₀ _ (pow_ne_zero m hz0)]
      _ = z ^ m * ∏ r ∈ Finset.range m, ((z + 1) ^ 2 / z - ζ ^ r) := by rw [hev]
      _ = (∏ _r ∈ Finset.range m, z) * ∏ r ∈ Finset.range m, ((z + 1) ^ 2 / z - ζ ^ r) := by
          rw [Finset.prod_const, Finset.card_range]
      _ = ∏ r ∈ Finset.range m, (z * ((z + 1) ^ 2 / z - ζ ^ r)) := by
          rw [← Finset.prod_mul_distrib]
      _ = ∏ r ∈ Finset.range m, ((z + 1) ^ 2 - ζ ^ r * z) := by
          refine Finset.prod_congr rfl ?_
          intro r _
          rw [mul_sub, mul_div_cancel₀ _ hz0]
          ring

private noncomputable def quadFactor (φ : ℝ) : Polynomial ℂ :=
  (Polynomial.X + 1) ^ 2 - Polynomial.C (Complex.exp (Complex.I * φ)) * Polynomial.X

private lemma quadFactor_ne_zero (φ : ℝ) : quadFactor φ ≠ 0 := by
  intro h0
  have hev := congrArg (Polynomial.eval 0) h0
  simp [quadFactor] at hev

private lemma quadFactor_monic (φ : ℝ) : (quadFactor φ).Monic := by
  unfold quadFactor
  have h1 : ((Polynomial.X + 1 : Polynomial ℂ) ^ 2 -
      Polynomial.C (Complex.exp (Complex.I * φ)) * Polynomial.X) =
      Polynomial.X ^ 2 +
        (Polynomial.C (2 - Complex.exp (Complex.I * φ)) * Polynomial.X + 1) := by
    simp only [Polynomial.C_sub, Polynomial.C_ofNat]
    ring
  rw [h1]
  apply Polynomial.monic_X_pow_add
  have hdeg : (Polynomial.C (2 - Complex.exp (Complex.I * φ)) * Polynomial.X + 1 : Polynomial ℂ).degree < 2 := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (by norm_num))
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    exact lt_of_le_of_lt (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le) (by norm_num)
  simpa using hdeg

private lemma quadFactor_mahlerMeasure_formula (φ : ℝ) :
    (quadFactor φ).mahlerMeasure + ((quadFactor φ).mahlerMeasure)⁻¹ =
      (1 + Real.sqrt (17 - 8 * Real.cos φ)) / 2 := by
  have hdeg2 : (quadFactor φ).roots.card = 2 := by
    have hd : (quadFactor φ).natDegree = 2 := by
      have h1 : quadFactor φ = Polynomial.X ^ 2 +
          (Polynomial.C (2 - Complex.exp (Complex.I * φ)) * Polynomial.X + 1) := by
        unfold quadFactor; simp only [Polynomial.C_sub, Polynomial.C_ofNat]; ring
      rw [h1]
      have hdeg : (Polynomial.C (2 - Complex.exp (Complex.I * φ)) * Polynomial.X + 1 : Polynomial ℂ).degree <
          (Polynomial.X ^ 2 : Polynomial ℂ).degree := by
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (by norm_num))
        exact lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
          (lt_of_le_of_lt (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le) (by norm_num))
      exact Polynomial.natDegree_eq_of_degree_eq_some
        (by rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg, Polynomial.degree_X_pow])
    rw [← hd]
    exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits (quadFactor φ))
  obtain ⟨r1, r2, hr⟩ := Multiset.card_eq_two.mp hdeg2
  have hfac := (IsAlgClosed.splits (quadFactor φ)).eq_prod_roots
  rw [(quadFactor_monic φ).leadingCoeff, Polynomial.C_1, one_mul, hr] at hfac
  have hcoeff_id : quadFactor φ =
      Polynomial.X ^ 2 + Polynomial.C (2 - Complex.exp (Complex.I * φ)) * Polynomial.X + 1 := by
    unfold quadFactor; simp only [Polynomial.C_sub, Polynomial.C_ofNat]; ring
  have hprod_fac : (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) =
      Polynomial.X ^ 2 + Polynomial.C (-(r1 + r2)) * Polynomial.X + Polynomial.C (r1 * r2) := by
    simp only [Polynomial.C_neg, Polynomial.C_add, Polynomial.C_mul]
    ring
  have hfac2 : quadFactor φ = (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) := by
    rw [hfac]
    simp [Multiset.insert_eq_cons]
  have hev0 := congrArg (Polynomial.eval (0 : ℂ)) hfac2
  have hevm1 := congrArg (Polynomial.eval (-1 : ℂ)) hfac2
  have hprod_r : r1 * r2 = 1 := by
    have hq0 : (quadFactor φ).eval 0 = 1 := by simp [quadFactor]
    rw [hq0] at hev0
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub, neg_mul_neg] at hev0
    exact hev0.symm
  have hsum_r : r1 + r2 = -(2 - Complex.exp (Complex.I * φ)) := by
    have hqm1 : (quadFactor φ).eval (-1) = Complex.exp (Complex.I * φ) := by
      simp [quadFactor]
    rw [hqm1] at hevm1
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hevm1
    have hexp : (-1 - r1) * (-1 - r2) = 1 + (r1 + r2) + r1 * r2 := by ring
    rw [hexp, hprod_r] at hevm1
    linear_combination -hevm1
  have hnorm_prod : ‖r1‖ * ‖r2‖ = 1 := by
    rw [← norm_mul, hprod_r, norm_one]
  have hR_eq : (quadFactor φ).mahlerMeasure = max ‖r1‖ ‖r2‖ := by
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (quadFactor_monic φ).leadingCoeff,
      norm_one, one_mul, hr]
    have hmap_prod :
        (({r1, r2} : Multiset ℂ).map (fun r => max 1 ‖r‖)).prod = max 1 ‖r1‖ * max 1 ‖r2‖ := by
      simp [Multiset.insert_eq_cons]
    rw [hmap_prod]
    have hr1_ne : ‖r1‖ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hnorm_prod; norm_num at hnorm_prod
    have hr2_ne : ‖r2‖ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hnorm_prod; norm_num at hnorm_prod
    rcases le_total ‖r1‖ 1 with hr1_le | hr1_ge
    · have hr2_ge : 1 ≤ ‖r2‖ := by
        calc (1 : ℝ) = ‖r1‖ * ‖r2‖ := hnorm_prod.symm
          _ ≤ 1 * ‖r2‖ := mul_le_mul_of_nonneg_right hr1_le (norm_nonneg _)
          _ = ‖r2‖ := one_mul _
      rw [max_eq_left hr1_le, max_eq_right hr2_ge, one_mul, max_eq_right (le_trans hr1_le hr2_ge)]
    · have hr2_le : ‖r2‖ ≤ 1 := by
        by_contra hlt
        have h12 : 1 < ‖r2‖ := lt_of_not_ge hlt
        have : 1 < ‖r1‖ * ‖r2‖ := lt_of_lt_of_le h12 (by
          simpa using mul_le_mul_of_nonneg_right hr1_ge (norm_nonneg r2))
        linarith [hnorm_prod]
      rw [max_eq_right hr1_ge, max_eq_left hr2_le, mul_one, max_eq_left (le_trans hr2_le hr1_ge)]
  set R := (quadFactor φ).mahlerMeasure
  have hR_ge1 : 1 ≤ R := (quadFactor φ).one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by
    rw [(quadFactor_monic φ).leadingCoeff, norm_one])
  have hR_inv_eq : R * R⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hsq_sum : R ^ 2 + R⁻¹ ^ 2 = ‖r1‖ ^ 2 + ‖r2‖ ^ 2 := by
    rw [hR_eq]
    rcases le_total ‖r1‖ ‖r2‖ with h12 | h21
    · rw [max_eq_right h12]
      have h1_inv : ‖r1‖ = ‖r2‖⁻¹ := eq_inv_of_mul_eq_one_left hnorm_prod
      rw [h1_inv]; ring
    · rw [max_eq_left h21]
      have h2_inv : ‖r2‖ = ‖r1‖⁻¹ := eq_inv_of_mul_eq_one_right hnorm_prod
      rw [h2_inv]
  have hpar : 2 * (‖r1‖ ^ 2 + ‖r2‖ ^ 2) = ‖r1 + r2‖ ^ 2 + ‖r1 - r2‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  have hns_sum : ‖r1 + r2‖ ^ 2 = 5 - 4 * Real.cos φ := by
    rw [hsum_r, norm_neg, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat]
    have hre : (Complex.exp (Complex.I * φ)).re = Real.cos φ := by
      rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    have him : (Complex.exp (Complex.I * φ)).im = Real.sin φ := by
      rw [mul_comm, Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    have hcs := Real.cos_sq_add_sin_sq φ
    nlinarith
  have hns_diff : ‖r1 - r2‖ ^ 2 = Real.sqrt (17 - 8 * Real.cos φ) := by
    have hsq_d : (r1 - r2) ^ 2 = Complex.exp (Complex.I * φ) * (Complex.exp (Complex.I * φ) - 4) := by
      calc (r1 - r2) ^ 2 = (r1 + r2) ^ 2 - 4 * (r1 * r2) := by ring
        _ = (-(2 - Complex.exp (Complex.I * φ))) ^ 2 - 4 * 1 := by rw [hsum_r, hprod_r]
        _ = Complex.exp (Complex.I * φ) * (Complex.exp (Complex.I * φ) - 4) := by ring
    have hnd : ‖r1 - r2‖ ^ 2 = ‖Complex.exp (Complex.I * φ) - 4‖ := by
      rw [← norm_pow, hsq_d, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hnorm_e4 : ‖Complex.exp (Complex.I * φ) - 4‖ ^ 2 = 17 - 8 * Real.cos φ := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat]
      have hre : (Complex.exp (Complex.I * φ)).re = Real.cos φ := by
        rw [mul_comm, Complex.exp_ofReal_mul_I_re]
      have him : (Complex.exp (Complex.I * φ)).im = Real.sin φ := by
        rw [mul_comm, Complex.exp_ofReal_mul_I_im]
      rw [hre, him]
      have hcs := Real.cos_sq_add_sin_sq φ
      nlinarith
    rw [hnd, ← Real.sqrt_sq (norm_nonneg _), hnorm_e4]
  have hsq_lhs : (R + R⁻¹) ^ 2 = ((1 + Real.sqrt (17 - 8 * Real.cos φ)) / 2) ^ 2 := by
    have h17 : 0 ≤ 17 - 8 * Real.cos φ := by linarith [Real.cos_le_one φ]
    have hsq_rt : Real.sqrt (17 - 8 * Real.cos φ) ^ 2 = 17 - 8 * Real.cos φ := Real.sq_sqrt h17
    calc (R + R⁻¹) ^ 2 = (R ^ 2 + R⁻¹ ^ 2) + 2 * (R * R⁻¹) := by ring
      _ = (‖r1‖ ^ 2 + ‖r2‖ ^ 2) + 2 * 1 := by rw [hsq_sum, hR_inv_eq]
      _ = (5 - 4 * Real.cos φ + Real.sqrt (17 - 8 * Real.cos φ)) / 2 + 2 := by
          linarith [hpar, hns_sum, hns_diff]
      _ = (1 + 2 * Real.sqrt (17 - 8 * Real.cos φ) + Real.sqrt (17 - 8 * Real.cos φ) ^ 2) / 4 := by
          rw [hsq_rt]; ring
      _ = ((1 + Real.sqrt (17 - 8 * Real.cos φ)) / 2) ^ 2 := by ring
  have hpos1 : 0 ≤ R + R⁻¹ := by positivity
  have hpos2 : 0 ≤ (1 + Real.sqrt (17 - 8 * Real.cos φ)) / 2 := by positivity
  nlinarith

private lemma quadFactor_logMahler_bounds (φ : ℝ) :
    0 ≤ (quadFactor φ).logMahlerMeasure ∧
    (quadFactor φ).logMahlerMeasure ≤ Real.log 3 := by
  have hge1 : 1 ≤ (quadFactor φ).mahlerMeasure :=
    (quadFactor φ).one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by
      rw [(quadFactor_monic φ).leadingCoeff, norm_one])
  have hform := quadFactor_mahlerMeasure_formula φ
  have hcos : -1 ≤ Real.cos φ := Real.neg_one_le_cos φ
  have hsqrt : Real.sqrt (17 - 8 * Real.cos φ) ≤ 5 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · linarith
  have hle3 : (quadFactor φ).mahlerMeasure ≤ 3 := by
    have hsum_le : (quadFactor φ).mahlerMeasure + ((quadFactor φ).mahlerMeasure)⁻¹ ≤ 3 := by
      linarith
    have hinv_pos : 0 < ((quadFactor φ).mahlerMeasure)⁻¹ := by positivity
    linarith
  rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
  exact ⟨Real.log_nonneg hge1, Real.log_le_log (by linarith) hle3⟩

private lemma quadFactor_logMahler_sym_props :
    MonotoneOn (fun φ => (quadFactor φ).logMahlerMeasure) (Set.Icc 0 Real.pi) ∧
    (∀ φ : ℝ, (quadFactor (2 * Real.pi - φ)).logMahlerMeasure = (quadFactor φ).logMahlerMeasure) ∧
    (∀ φ : ℝ, (quadFactor (φ + 2 * Real.pi)).logMahlerMeasure = (quadFactor φ).logMahlerMeasure) := by
  have heq_of_cos : ∀ a b : ℝ, Real.cos a = Real.cos b →
      (quadFactor a).logMahlerMeasure = (quadFactor b).logMahlerMeasure := by
    intro a b hcab
    have fa := quadFactor_mahlerMeasure_formula a
    have fb := quadFactor_mahlerMeasure_formula b
    set R1 := (quadFactor a).mahlerMeasure
    set R2 := (quadFactor b).mahlerMeasure
    have hR1 : 1 ≤ R1 := (quadFactor a).one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by
      rw [(quadFactor_monic a).leadingCoeff, norm_one])
    have hR2 : 1 ≤ R2 := (quadFactor b).one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by
      rw [(quadFactor_monic b).leadingCoeff, norm_one])
    have hsum_eq : R1 + R1⁻¹ = R2 + R2⁻¹ := by rw [fa, fb, hcab]
    have hdiff : (R1 - R2) * (R1 * R2 - 1) = 0 := by
      have hmul := congrArg (· * (R1 * R2)) hsum_eq
      have h1ne : R1 ≠ 0 := by linarith
      have h2ne : R2 ≠ 0 := by linarith
      calc (R1 - R2) * (R1 * R2 - 1)
          = (R1 + R1⁻¹) * (R1 * R2) - (R2 + R2⁻¹) * (R1 * R2) := by
            field_simp [h1ne, h2ne]; ring
        _ = 0 := sub_eq_zero.mpr hmul
    have hR_eq : R1 = R2 := by
      rcases mul_eq_zero.mp hdiff with h0 | h1
      · exact sub_eq_zero.mp h0
      · have : R1 * R2 = 1 := sub_eq_zero.mp h1
        nlinarith
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
      Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
    exact congrArg Real.log hR_eq
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb hab
    have fa := quadFactor_mahlerMeasure_formula a
    have fb := quadFactor_mahlerMeasure_formula b
    set R1 := (quadFactor a).mahlerMeasure
    set R2 := (quadFactor b).mahlerMeasure
    have hR1 : 1 ≤ R1 := (quadFactor a).one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by
      rw [(quadFactor_monic a).leadingCoeff, norm_one])
    have hR2 : 1 ≤ R2 := (quadFactor b).one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by
      rw [(quadFactor_monic b).leadingCoeff, norm_one])
    have hcos_le : Real.cos b ≤ Real.cos a := Real.strictAntiOn_cos.antitoneOn ha hb hab
    have hsum_le : R1 + R1⁻¹ ≤ R2 + R2⁻¹ := by
      rw [fa, fb]
      gcongr
    have hR_le : R1 ≤ R2 := by
      by_contra hlt
      have h21 : R2 < R1 := lt_of_not_ge hlt
      have hdiff_pos : 0 < R1 - R2 := sub_pos.mpr h21
      have hprod_pos : 0 < R1 * R2 - 1 := by nlinarith
      have hdiff_mul : 0 < (R1 - R2) * (R1 * R2 - 1) := mul_pos hdiff_pos hprod_pos
      have h1ne : R1 ≠ 0 := by linarith
      have h2ne : R2 ≠ 0 := by linarith
      have hid : (R1 - R2) * (R1 * R2 - 1) = ((R1 + R1⁻¹) - (R2 + R2⁻¹)) * (R1 * R2) := by
        field_simp [h1ne, h2ne]; ring
      rw [hid] at hdiff_mul
      have : 0 < (R1 + R1⁻¹) - (R2 + R2⁻¹) := (mul_pos_iff_of_pos_right (by positivity)).mp hdiff_mul
      linarith
    dsimp only
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
      Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
    exact Real.log_le_log (by linarith) hR_le
  · intro φ
    apply heq_of_cos
    rw [Real.cos_two_pi_sub]
  · intro φ
    apply heq_of_cos
    rw [Real.cos_add_two_pi]

private lemma log_sin_abs_intervalIntegrable_two_pi :
    IntervalIntegrable (fun φ : ℝ => |Real.log (|Real.sin φ|)|) volume 0 (2 * Real.pi) := by
  have h0_pi : IntervalIntegrable (fun φ : ℝ => |Real.log (|Real.sin φ|)|) volume 0 Real.pi := by
    refine (intervalIntegrable_log_sin.congr_ae ?_).abs
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with φ hφ
    rw [Set.uIoc_of_le Real.pi_pos.le] at hφ
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1.le hφ.2)]
    rfl
  have hpi_2pi : IntervalIntegrable (fun φ : ℝ => |Real.log (|Real.sin φ|)|) volume Real.pi (2 * Real.pi) := by
    have hsh := h0_pi.comp_add_right (-Real.pi)
    have hsin_eq : ∀ x : ℝ, |Real.sin (x + -Real.pi)| = |Real.sin x| := by
      intro x
      rw [← sub_eq_add_neg, Real.sin_sub_pi, abs_neg]
    have hfun_eq : (fun x : ℝ => |Real.log (|Real.sin (x + -Real.pi)|)|) =
        (fun x : ℝ => |Real.log (|Real.sin x|)|) := by
      ext x; rw [hsin_eq x]
    rw [hfun_eq] at hsh
    convert hsh using 1 <;> ring
  exact h0_pi.trans hpi_2pi

private lemma quadFactor_circleAverage_eq_two_smyth :
    Real.circleAverage (fun w : ℂ => ((Polynomial.X + 1 : Polynomial ℂ) ^ 2 -
      Polynomial.C w * Polynomial.X).logMahlerMeasure) 0 1 = 2 * smythConstant := by
  let F : ℝ × ℝ → ℝ := fun p =>
    Real.log ‖(circleMap 0 1 p.2 + 1) ^ 2 - circleMap 0 1 p.1 * circleMap 0 1 p.2‖
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        ‖(circleMap 0 1 p.2 + 1) ^ 2 - circleMap 0 1 p.1 * circleMap 0 1 p.2‖) := by
      fun_prop
    exact (Real.measurable_log.comp hcont.measurable).aestronglyMeasurable
  have hF_bound : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ),
      ‖F p‖ ≤ Real.log 5 + |Real.log (|Real.sin p.1|)| := by
    have hsin_nz : ∀ᵐ φ : ℝ ∂μ, Real.sin φ ≠ 0 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hfin : Set.Finite {φ ∈ Set.Ioc 0 (2 * Real.pi) | Real.sin φ = 0} := by
        refine (Set.Finite.union (Set.finite_singleton Real.pi) (Set.finite_singleton (2 * Real.pi))).subset ?_
        intro φ ⟨hφ, hsin⟩
        rw [Real.sin_eq_zero_iff] at hsin
        rcases hsin with ⟨k, hk⟩
        have hk_pos : 0 < k := by
          by_contra hk0
          have hk_le : k ≤ 0 := by omega
          have hkr : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk_le
          have : (k : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hkr Real.pi_pos.le
          linarith [hφ.1]
        have hk_le2 : k ≤ 2 := by
          by_contra hk3
          have hk_ge : 3 ≤ k := by omega
          have hkr : (3 : ℝ) ≤ k := by exact_mod_cast hk_ge
          have : 3 * Real.pi ≤ (k : ℝ) * Real.pi := mul_le_mul_of_nonneg_right hkr Real.pi_pos.le
          linarith [hφ.2, Real.pi_pos]
        interval_cases k
        · left; push_cast at hk; exact Set.mem_singleton_iff.mpr (by linarith)
        · right; push_cast at hk; exact Set.mem_singleton_iff.mpr (by linarith)
      refine Filter.mem_of_superset (measure_eq_zero_iff_ae_notMem.mp (hfin.measure_zero volume)) ?_
      intro φ hnot hmem
      exact fun hs => hnot ⟨hmem, hs⟩
    have hprod_nz := (MeasureTheory.Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hsin_nz
    filter_upwards [hprod_nz] with p hp
    rcases p with ⟨φ, θ⟩
    dsimp only at hp
    have hsin_pos : 0 < |Real.sin φ| := abs_pos.mpr hp
    set z : ℂ := circleMap 0 1 θ
    set w : ℂ := circleMap 0 1 φ
    have hz1 : ‖z‖ = 1 := by simp [z]
    have hzw_ne0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hA_eq : z⁻¹ * (z + 1) ^ 2 = ((‖z + 1‖ ^ 2 : ℝ) : ℂ) :=
      (unit_circle_norm_add_one_sq hz1).symm
    have hnorm_rw : ‖(z + 1) ^ 2 - w * z‖ = ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ := by
      calc ‖(z + 1) ^ 2 - w * z‖ = ‖(-z) * (w - z⁻¹ * (z + 1) ^ 2)‖ := by
            congr 1; field_simp [hzw_ne0]; ring
        _ = ‖-z‖ * ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ := by rw [norm_mul, hA_eq]
        _ = ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ := by rw [norm_neg, hz1, one_mul]
    have hlo : |Real.sin φ| ≤ ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ := by
      have him : (w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)).im = Real.sin φ := by
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
        simp [w, circleMap]
      rw [← him]
      exact Complex.abs_im_le_norm _
    have hhi : ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ ≤ 5 := by
      have hz1_le : ‖z + 1‖ ≤ 2 := by
        calc ‖z + 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_add_le z 1
          _ = 2 := by rw [hz1, norm_one]; norm_num
      calc ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖
          ≤ ‖w‖ + ‖((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = 1 + ‖z + 1‖ ^ 2 := by
          rw [show ‖w‖ = 1 by simp [w], Complex.norm_of_nonneg (sq_nonneg _)]
        _ ≤ 1 + 2 ^ 2 := by gcongr
        _ = 5 := by norm_num
    rw [show F (φ, θ) = Real.log ‖(z + 1) ^ 2 - w * z‖ from rfl, hnorm_rw, Real.norm_eq_abs]
    rw [abs_le]
    constructor
    · have hlog_lo : Real.log |Real.sin φ| ≤ Real.log ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ :=
        Real.log_le_log hsin_pos hlo
      have hlog5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
      linarith [neg_abs_le (Real.log (|Real.sin φ|))]
    · have hlog_hi : Real.log ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ ≤ Real.log 5 :=
        Real.log_le_log (lt_of_lt_of_le hsin_pos hlo) hhi
      linarith [abs_nonneg (Real.log (|Real.sin φ|))]
  have hg_dom : Integrable (fun p : ℝ × ℝ => Real.log 5 + |Real.log (|Real.sin p.1|)|) (μ.prod μ) := by
    have h1d : Integrable (fun φ : ℝ => Real.log 5 + |Real.log (|Real.sin φ|)|) μ := by
      have hadd := (intervalIntegrable_const (c := Real.log 5) (μ := volume) (a := 0) (b := 2 * Real.pi)).add
        log_sin_abs_intervalIntegrable_two_pi
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)] at hadd
      exact hadd
    have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) μ := by
      have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (2 * Real.pi) :=
        intervalIntegrable_const
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)] at hc
    simpa [mul_one] using h1d.mul_prod hconst
  have hF_int : Integrable F (μ.prod μ) := hg_dom.mono' hF_meas hF_bound
  have hswap := MeasureTheory.integral_integral_swap (μ := μ) (ν := μ) (f := fun φ θ => F (φ, θ)) hF_int
  have houter_l :
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi,
        ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, F (φ, θ)) =
      Real.circleAverage (fun w : ℂ => ((Polynomial.X + 1 : Polynomial ℂ) ^ 2 -
        Polynomial.C w * Polynomial.X).logMahlerMeasure) 0 1 := by
    rw [Real.circleAverage_def, smul_eq_mul]
    refine congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr ?_)
    intro φ _
    dsimp only
    rw [Polynomial.logMahlerMeasure_def, Real.circleAverage_def, smul_eq_mul]
    refine congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr ?_)
    intro θ _
    simp [F]
  have houter_r :
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, F (φ, θ)) =
      2 * smythConstant := by
    have hinner : ∀ θ : ℝ,
        (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, F (φ, θ) =
          2 * Real.posLog ‖circleMap 0 1 θ + 1‖ := by
      intro θ
      set z : ℂ := circleMap 0 1 θ
      have hz1 : ‖z‖ = 1 := by simp [z]
      have hz_ne0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hA_eq : z⁻¹ * (z + 1) ^ 2 = ((‖z + 1‖ ^ 2 : ℝ) : ℂ) :=
        (unit_circle_norm_add_one_sq hz1).symm
      have hcongr : ∫ φ in (0 : ℝ)..2 * Real.pi, F (φ, θ) =
          ∫ φ in (0 : ℝ)..2 * Real.pi, Real.log ‖circleMap 0 1 φ - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ := by
        refine intervalIntegral.integral_congr ?_
        intro φ _
        set w := circleMap 0 1 φ
        have hnorm_rw : ‖(z + 1) ^ 2 - w * z‖ = ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ := by
          calc ‖(z + 1) ^ 2 - w * z‖ = ‖(-z) * (w - z⁻¹ * (z + 1) ^ 2)‖ := by
                congr 1; field_simp [hz_ne0]; ring
            _ = ‖-z‖ * ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ := by rw [norm_mul, hA_eq]
            _ = ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ := by rw [norm_neg, hz1, one_mul]
        exact congrArg Real.log hnorm_rw
      rw [hcongr]
      have hca : (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi,
          Real.log ‖circleMap 0 1 φ - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ =
          Real.circleAverage (fun w => Real.log ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖) 0 1 := by
        rw [Real.circleAverage_def, smul_eq_mul]
      rw [hca, circleAverage_log_norm_sub_const_eq_posLog,
        Complex.norm_of_nonneg (sq_nonneg _), Real.posLog_pow]
      simp [z]
    simp_rw [hinner]
    unfold smythConstant
    rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_const_mul]
    ring
  rw [← houter_l, ← houter_r]
  have h2pi_sq :
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi,
        ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, F (φ, θ)) =
      (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ *
        ∫ φ in Set.Ioc 0 (2 * Real.pi), ∫ θ in Set.Ioc 0 (2 * Real.pi), F (φ, θ) := by
    simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    ring
  have h2pi_sq_r :
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, F (φ, θ)) =
      (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ *
        ∫ θ in Set.Ioc 0 (2 * Real.pi), ∫ φ in Set.Ioc 0 (2 * Real.pi), F (φ, θ) := by
    simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    ring
  rw [h2pi_sq, h2pi_sq_r]
  exact congrArg (((2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹) * ·) hswap

private lemma mon_riemann_sum_err {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℝ}
    (hmono : MonotoneOn g (Set.Icc 0 Real.pi))
    (hsym : ∀ φ, g (2 * Real.pi - φ) = g φ)
    (hbd : ∀ φ, 0 ≤ g φ ∧ g φ ≤ Real.log 3)
    (hint : IntervalIntegrable g volume 0 (2 * Real.pi)) :
    |(∑ r ∈ Finset.range m, g (2 * Real.pi * (r : ℝ) / (m : ℝ))) -
        (m : ℝ) * ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, g φ)| ≤
      3 * Real.log 3 := by
  let h : ℝ := 2 * Real.pi / (m : ℝ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hh_pos : 0 < h := by positivity
  have hmh : (m : ℝ) * h = 2 * Real.pi := by dsimp [h]; field_simp [hm_pos.ne']
  have hr_eq : ∀ r : ℕ, 2 * Real.pi * (r : ℝ) / (m : ℝ) = (r : ℝ) * h := by
    intro r; dsimp [h]; ring
  simp_rw [hr_eq]
  have hsplit_int : ∫ φ in (0 : ℝ)..2 * Real.pi, g φ =
      ∑ r ∈ Finset.range m, ∫ φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g φ := by
    have hsum : ∑ r ∈ Finset.range m, ∫ φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g φ =
        ∫ φ in (0 : ℝ) * h..(m : ℝ) * h, g φ := by
      exact intervalIntegral.sum_integral_adjacent_intervals (fun k hk =>
        hint.mono_set (by
          have hk_le : (k + 1 : ℝ) ≤ m := by exact_mod_cast hk
          have hkr : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
          have hmr : (0 : ℝ) ≤ 2 * Real.pi := by positivity
          rw [Set.uIcc_of_le hkr, Set.uIcc_of_le hmr]
          refine Set.Icc_subset_Icc (by positivity) ?_
          calc ((k + 1 : ℕ) : ℝ) * h = (k + 1 : ℝ) * h := by push_cast; rfl
            _ ≤ (m : ℝ) * h := mul_le_mul_of_nonneg_right hk_le hh_pos.le
            _ = 2 * Real.pi := hmh))
    simpa [hmh] using hsum.symm
  have hant : AntitoneOn g (Set.Icc Real.pi (2 * Real.pi)) := by
    intro a ha b hb hab
    have ha' : 2 * Real.pi - a ∈ Set.Icc 0 Real.pi := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have hb' : 2 * Real.pi - b ∈ Set.Icc 0 Real.pi := ⟨by linarith [hb.2], by linarith [hb.1]⟩
    rw [← hsym a, ← hsym b]
    exact hmono hb' ha' (by linarith)
  have hpt : ∀ r ∈ Finset.range m,
      |h * g ((r : ℝ) * h) - ∫ φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g φ| ≤
        if 2 * (r + 1) ≤ m then
          h * (g (((r + 1 : ℕ) : ℝ) * h) - g ((r : ℝ) * h))
        else if m ≤ 2 * r then
          h * (g ((r : ℝ) * h) - g (((r + 1 : ℕ) : ℝ) * h))
        else h * Real.log 3 := by
    intro r hr
    have hr_lt : r < m := Finset.mem_range.mp hr
    have hle_ab : (r : ℝ) * h ≤ ((r + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
    have hint_r : IntervalIntegrable g volume ((r : ℝ) * h) (((r + 1 : ℕ) : ℝ) * h) :=
      hint.mono_set (by
        rw [Set.uIcc_of_le hle_ab, Set.uIcc_of_le (by positivity)]
        refine Set.Icc_subset_Icc (by positivity) ?_
        have hk_le : (r + 1 : ℝ) ≤ m := by exact_mod_cast hr_lt
        calc ((r + 1 : ℕ) : ℝ) * h = (r + 1 : ℝ) * h := by push_cast; rfl
          _ ≤ (m : ℝ) * h := mul_le_mul_of_nonneg_right hk_le hh_pos.le
          _ = 2 * Real.pi := hmh)
    have hlen : ((r + 1 : ℕ) : ℝ) * h - (r : ℝ) * h = h := by push_cast; ring
    by_cases h1 : 2 * (r + 1) ≤ m
    · simp only [h1, ↓reduceIte]
      have hb_pi : ((r + 1 : ℕ) : ℝ) * h ≤ Real.pi := by
        have hk2 : (2 * (r + 1) : ℝ) ≤ m := by exact_mod_cast h1
        have : ((r + 1 : ℕ) : ℝ) * h = ((2 * (r + 1) : ℝ) / m) * Real.pi := by
          dsimp [h]; push_cast; ring
        rw [this]
        exact mul_le_of_le_one_left Real.pi_pos.le ((div_le_one hm_pos).mpr hk2)
      have ha_nn : 0 ≤ (r : ℝ) * h := by positivity
      have hlo : h * g ((r : ℝ) * h) ≤ ∫ φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g φ := by
        have hconst : h * g ((r : ℝ) * h) = ∫ _φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g ((r : ℝ) * h) := by
          rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
        rw [hconst]
        apply intervalIntegral.integral_mono_on hle_ab intervalIntegrable_const hint_r
        intro φ hφ
        exact hmono ⟨ha_nn, le_trans hle_ab hb_pi⟩ ⟨le_trans ha_nn hφ.1, le_trans hφ.2 hb_pi⟩ hφ.1
      have hhi : ∫ φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g φ ≤ h * g (((r + 1 : ℕ) : ℝ) * h) := by
        have hconst : h * g (((r + 1 : ℕ) : ℝ) * h) =
            ∫ _φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g (((r + 1 : ℕ) : ℝ) * h) := by
          rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
        rw [hconst]
        apply intervalIntegral.integral_mono_on hle_ab hint_r intervalIntegrable_const
        intro φ hφ
        exact hmono ⟨le_trans ha_nn hφ.1, le_trans hφ.2 hb_pi⟩ ⟨le_trans ha_nn hle_ab, hb_pi⟩ hφ.2
      rw [abs_of_nonpos (by linarith), neg_sub]
      linarith
    · simp only [h1, ↓reduceIte]
      by_cases h2 : m ≤ 2 * r
      · simp only [h2, ↓reduceIte]
        have ha_pi : Real.pi ≤ (r : ℝ) * h := by
          have hk2 : (m : ℝ) ≤ 2 * r := by exact_mod_cast h2
          have : (r : ℝ) * h = ((2 * (r : ℝ)) / m) * Real.pi := by dsimp [h]; ring
          rw [this]
          exact le_mul_of_one_le_left Real.pi_pos.le ((one_le_div hm_pos).mpr hk2)
        have hb_2pi : ((r + 1 : ℕ) : ℝ) * h ≤ 2 * Real.pi := by
          have hk_le : (r + 1 : ℝ) ≤ m := by exact_mod_cast hr_lt
          calc ((r + 1 : ℕ) : ℝ) * h = (r + 1 : ℝ) * h := by push_cast; rfl
            _ ≤ (m : ℝ) * h := mul_le_mul_of_nonneg_right hk_le hh_pos.le
            _ = 2 * Real.pi := hmh
        have hlo : h * g (((r + 1 : ℕ) : ℝ) * h) ≤ ∫ φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g φ := by
          have hconst : h * g (((r + 1 : ℕ) : ℝ) * h) =
              ∫ _φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g (((r + 1 : ℕ) : ℝ) * h) := by
            rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
          rw [hconst]
          apply intervalIntegral.integral_mono_on hle_ab intervalIntegrable_const hint_r
          intro φ hφ
          exact hant ⟨le_trans ha_pi hφ.1, le_trans hφ.2 hb_2pi⟩ ⟨le_trans ha_pi hle_ab, hb_2pi⟩ hφ.2
        have hhi : ∫ φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g φ ≤ h * g ((r : ℝ) * h) := by
          have hconst : h * g ((r : ℝ) * h) =
              ∫ _φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g ((r : ℝ) * h) := by
            rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
          rw [hconst]
          apply intervalIntegral.integral_mono_on hle_ab hint_r intervalIntegrable_const
          intro φ hφ
          exact hant ⟨ha_pi, le_trans hle_ab hb_2pi⟩ ⟨le_trans ha_pi hφ.1, le_trans hφ.2 hb_2pi⟩ hφ.1
        rw [abs_of_nonneg (by linarith)]
        linarith
      · simp only [h2, ↓reduceIte]
        have h0g : 0 ≤ h * g ((r : ℝ) * h) := mul_nonneg hh_pos.le (hbd _).1
        have hgb : h * g ((r : ℝ) * h) ≤ h * Real.log 3 := mul_le_mul_of_nonneg_left (hbd _).2 hh_pos.le
        have hint_lo : 0 ≤ ∫ φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g φ :=
          intervalIntegral.integral_nonneg hle_ab (fun φ _ => (hbd φ).1)
        have hint_hi : ∫ φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g φ ≤ h * Real.log 3 := by
          have hconst : h * Real.log 3 = ∫ _φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, Real.log 3 := by
            rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
          rw [hconst]
          exact intervalIntegral.integral_mono_on hle_ab hint_r intervalIntegrable_const (fun φ _ => (hbd φ).2)
        rw [abs_le]
        constructor <;> linarith
  have hsum_err :
      h * |(∑ r ∈ Finset.range m, g ((r : ℝ) * h)) -
          (m : ℝ) * ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, g φ)| ≤
        3 * (h * Real.log 3) := by
    have hrew_diff :
        h * ((∑ r ∈ Finset.range m, g ((r : ℝ) * h)) -
            (m : ℝ) * ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, g φ)) =
          ∑ r ∈ Finset.range m, (h * g ((r : ℝ) * h) -
            ∫ φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g φ) := by
      rw [hsplit_int, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
      congr 1
      dsimp [h]
      field_simp [hm_pos.ne', Real.pi_ne_zero]
    have h_abs_eq :
        h * |(∑ r ∈ Finset.range m, g ((r : ℝ) * h)) -
            (m : ℝ) * ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, g φ)| =
          |h * ((∑ r ∈ Finset.range m, g ((r : ℝ) * h)) -
            (m : ℝ) * ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, g φ))| := by
      rw [abs_mul, abs_of_pos hh_pos]
    rw [h_abs_eq, hrew_diff]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum hpt) ?_
    let k1 : ℕ := m / 2
    let k2 : ℕ := (m + 1) / 2
    have h_le1 : ∑ r ∈ Finset.range k1, h * (g (((r + 1 : ℕ) : ℝ) * h) - g ((r : ℝ) * h)) =
        h * (g ((k1 : ℝ) * h) - g 0) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun r => g ((r : ℝ) * h))]
      simp
    have hk2_le : k2 ≤ m := by omega
    have h_le2 : ∑ r ∈ Finset.Ico k2 m, h * (g ((r : ℝ) * h) - g (((r + 1 : ℕ) : ℝ) * h)) =
        h * (g ((k2 : ℝ) * h) - g ((m : ℝ) * h)) := by
      rw [← Finset.mul_sum, Finset.sum_Ico_eq_sub _ hk2_le,
        Finset.sum_range_sub' (fun r => g ((r : ℝ) * h)) m,
        Finset.sum_range_sub' (fun r => g ((r : ℝ) * h)) k2]
      ring
    have hsum_A : ∑ r ∈ Finset.range m,
        (if 2 * (r + 1) ≤ m then h * (g (((r + 1 : ℕ) : ℝ) * h) - g ((r : ℝ) * h)) else 0) ≤
        h * Real.log 3 := by
      have hrew : ∑ r ∈ Finset.range m,
          (if 2 * (r + 1) ≤ m then h * (g (((r + 1 : ℕ) : ℝ) * h) - g ((r : ℝ) * h)) else 0) =
          ∑ r ∈ Finset.range k1, h * (g (((r + 1 : ℕ) : ℝ) * h) - g ((r : ℝ) * h)) := by
        rw [← Finset.sum_filter]
        congr 1
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, k1]
        omega
      rw [hrew, h_le1]
      nlinarith [(hbd ((k1 : ℝ) * h)).2, (hbd 0).1]
    have hsum_B : ∑ r ∈ Finset.range m,
        (if ¬ (2 * (r + 1) ≤ m) ∧ m ≤ 2 * r then
          h * (g ((r : ℝ) * h) - g (((r + 1 : ℕ) : ℝ) * h)) else 0) ≤
        h * Real.log 3 := by
      have hrew : ∑ r ∈ Finset.range m,
          (if ¬ (2 * (r + 1) ≤ m) ∧ m ≤ 2 * r then
            h * (g ((r : ℝ) * h) - g (((r + 1 : ℕ) : ℝ) * h)) else 0) =
          ∑ r ∈ Finset.Ico k2 m, h * (g ((r : ℝ) * h) - g (((r + 1 : ℕ) : ℝ) * h)) := by
        rw [← Finset.sum_filter]
        congr 1
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, k2]
        omega
      rw [hrew, h_le2]
      nlinarith [(hbd ((k2 : ℝ) * h)).2, (hbd ((m : ℝ) * h)).1]
    have hsum_C : ∑ r ∈ Finset.range m,
        (if ¬ (2 * (r + 1) ≤ m) ∧ ¬ (m ≤ 2 * r) then h * Real.log 3 else 0) ≤
        h * Real.log 3 := by
      have hfilt : (Finset.range m).filter (fun r => ¬ (2 * (r + 1) ≤ m) ∧ ¬ (m ≤ 2 * r)) ⊆
          { (m - 1) / 2 } := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton] at hr ⊢
        omega
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.range m).filter (fun r => ¬ (2 * (r + 1) ≤ m) ∧ ¬ (m ≤ 2 * r))).card ≤ 1 :=
        le_trans (Finset.card_le_card hfilt) (by simp)
      have hcardR : (((Finset.range m).filter
          (fun r => ¬ (2 * (r + 1) ≤ m) ∧ ¬ (m ≤ 2 * r))).card : ℝ) ≤ 1 := by exact_mod_cast hcard
      have hlog3 : 0 ≤ h * Real.log 3 := mul_nonneg hh_pos.le (Real.log_nonneg (by norm_num))
      nlinarith
    have hsum_pt :
        ∑ r ∈ Finset.range m,
          (if 2 * (r + 1) ≤ m then h * (g (((r + 1 : ℕ) : ℝ) * h) - g ((r : ℝ) * h))
          else if m ≤ 2 * r then h * (g ((r : ℝ) * h) - g (((r + 1 : ℕ) : ℝ) * h))
          else h * Real.log 3) =
        (∑ r ∈ Finset.range m,
          if 2 * (r + 1) ≤ m then h * (g (((r + 1 : ℕ) : ℝ) * h) - g ((r : ℝ) * h)) else 0) +
        (∑ r ∈ Finset.range m,
          if ¬ (2 * (r + 1) ≤ m) ∧ m ≤ 2 * r then
            h * (g ((r : ℝ) * h) - g (((r + 1 : ℕ) : ℝ) * h)) else 0) +
        (∑ r ∈ Finset.range m,
          if ¬ (2 * (r + 1) ≤ m) ∧ ¬ (m ≤ 2 * r) then h * Real.log 3 else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro r _
      by_cases ha : 2 * (r + 1) ≤ m <;> by_cases hb : m ≤ 2 * r <;> simp [ha, hb]
    rw [hsum_pt]
    linarith
  have hmul_c : h * |(∑ r ∈ Finset.range m, g ((r : ℝ) * h)) -
      (m : ℝ) * ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, g φ)| ≤ h * (3 * Real.log 3) := by
    linarith
  exact (mul_le_mul_iff_of_pos_left hh_pos).mp hmul_c

private lemma smythConstant_lower_bound :
    Real.log (8 / 5) < 2 * smythConstant := by
  have hint : CircleIntegrable (fun z : ℂ => Real.posLog ‖z + 1‖) 0 1 :=
    circleIntegrable_posLog_norm_add_one
  have hint_fn : IntervalIntegrable (fun θ : ℝ => Real.posLog ‖circleMap 0 1 θ + 1‖) volume 0 (2 * Real.pi) :=
    hint
  have hnonneg : ∀ θ : ℝ, 0 ≤ Real.posLog ‖circleMap 0 1 θ + 1‖ := fun _ => Real.posLog_nonneg
  have hnorm_sq : ∀ θ : ℝ, ‖circleMap 0 1 θ + 1‖ ^ 2 = 2 + 2 * Real.cos θ := by
    intro θ
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [circleMap, zero_add, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      add_zero, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, one_mul, zero_mul, sub_zero]
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith
  have hpi3_pos : (0 : ℝ) ≤ Real.pi / 3 := by positivity
  have hpi3_pi2 : Real.pi / 3 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hpi2_3pi2 : Real.pi / 2 ≤ 3 * Real.pi / 2 := by linarith [Real.pi_pos]
  have h3pi2_5pi3 : 3 * Real.pi / 2 ≤ 5 * Real.pi / 3 := by linarith [Real.pi_pos]
  have h5pi3_2pi : 5 * Real.pi / 3 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hsub_int : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 2 * Real.pi →
      IntervalIntegrable (fun θ : ℝ => Real.posLog ‖circleMap 0 1 θ + 1‖) volume a b := by
    intro a b ha hab hb
    exact hint_fn.mono_set (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by positivity)]
      exact Set.Icc_subset_Icc ha hb)
  have hsym_pt : ∀ θ : ℝ, Real.posLog ‖circleMap 0 1 (2 * Real.pi - θ) + 1‖ =
      Real.posLog ‖circleMap 0 1 θ + 1‖ := by
    intro θ
    have hnorm_sym : ‖circleMap 0 1 (2 * Real.pi - θ) + 1‖ = ‖circleMap 0 1 θ + 1‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm_sq, hnorm_sq, Real.cos_two_pi_sub]
    rw [hnorm_sym]
  have hlb_pi3 : (Real.pi / 3) * (Real.log 3 / 2) ≤
      ∫ θ in (0 : ℝ)..Real.pi / 3, Real.posLog ‖circleMap 0 1 θ + 1‖ := by
    have hconst : (Real.pi / 3) * (Real.log 3 / 2) =
        ∫ _θ in (0 : ℝ)..Real.pi / 3, (Real.log 3 / 2) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [hconst]
    apply intervalIntegral.integral_mono_on hpi3_pos intervalIntegrable_const
      (hsub_int 0 (Real.pi / 3) le_rfl hpi3_pos (by linarith [Real.pi_pos]))
    intro θ hθ
    have hcos_ge : 1 / 2 ≤ Real.cos θ := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hθ.1, by linarith [hθ.2]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ.2
    have hns_ge : 3 ≤ ‖circleMap 0 1 θ + 1‖ ^ 2 := by rw [hnorm_sq]; linarith
    have hlog_ge : Real.log 3 ≤ 2 * Real.posLog ‖circleMap 0 1 θ + 1‖ := by
      have hp : Real.posLog (‖circleMap 0 1 θ + 1‖ ^ 2) = 2 * Real.posLog ‖circleMap 0 1 θ + 1‖ := by
        simp [Real.posLog_pow]
      rw [← hp, Real.posLog_eq_log_max_one (sq_nonneg _)]
      exact Real.log_le_log (by norm_num) (le_trans hns_ge (le_max_right 1 _))
    linarith
  have hlb_pi2 : (Real.pi / 6) * (Real.log 2 / 2) ≤
      ∫ θ in (Real.pi / 3)..Real.pi / 2, Real.posLog ‖circleMap 0 1 θ + 1‖ := by
    have hlen : Real.pi / 2 - Real.pi / 3 = Real.pi / 6 := by ring
    have hconst : (Real.pi / 6) * (Real.log 2 / 2) =
        ∫ _θ in (Real.pi / 3)..Real.pi / 2, (Real.log 2 / 2) := by
      rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
    rw [hconst]
    apply intervalIntegral.integral_mono_on hpi3_pi2 intervalIntegrable_const
      (hsub_int (Real.pi / 3) (Real.pi / 2) hpi3_pos hpi3_pi2 (by linarith [Real.pi_pos]))
    intro θ hθ
    have hcos_ge : 0 ≤ Real.cos θ := by
      rw [← Real.cos_pi_div_two]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ.2
    have hns_ge : 2 ≤ ‖circleMap 0 1 θ + 1‖ ^ 2 := by rw [hnorm_sq]; linarith
    have hlog_ge : Real.log 2 ≤ 2 * Real.posLog ‖circleMap 0 1 θ + 1‖ := by
      have hp : Real.posLog (‖circleMap 0 1 θ + 1‖ ^ 2) = 2 * Real.posLog ‖circleMap 0 1 θ + 1‖ := by
        simp [Real.posLog_pow]
      rw [← hp, Real.posLog_eq_log_max_one (sq_nonneg _)]
      exact Real.log_le_log (by norm_num) (le_trans hns_ge (le_max_right 1 _))
    linarith
  have hsym_int1 : ∫ θ in (5 * Real.pi / 3)..2 * Real.pi, Real.posLog ‖circleMap 0 1 θ + 1‖ =
      ∫ θ in (0 : ℝ)..Real.pi / 3, Real.posLog ‖circleMap 0 1 θ + 1‖ := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u => Real.posLog ‖circleMap 0 1 u + 1‖) (2 * Real.pi) (a := 0) (b := Real.pi / 3)
    simp_rw [hsym_pt] at hcomp
    convert hcomp.symm using 1
    ring_nf
  have hsym_int2 : ∫ θ in (3 * Real.pi / 2)..5 * Real.pi / 3, Real.posLog ‖circleMap 0 1 θ + 1‖ =
      ∫ θ in (Real.pi / 3)..Real.pi / 2, Real.posLog ‖circleMap 0 1 θ + 1‖ := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u => Real.posLog ‖circleMap 0 1 u + 1‖) (2 * Real.pi) (a := Real.pi / 3) (b := Real.pi / 2)
    simp_rw [hsym_pt] at hcomp
    convert hcomp.symm using 1
    ring_nf
  have hmid_nn : 0 ≤ ∫ θ in (Real.pi / 2)..3 * Real.pi / 2, Real.posLog ‖circleMap 0 1 θ + 1‖ :=
    intervalIntegral.integral_nonneg hpi2_3pi2 (fun θ _ => hnonneg θ)
  have hfull :
      (∫ θ in (0 : ℝ)..Real.pi / 3, Real.posLog ‖circleMap 0 1 θ + 1‖) +
      (∫ θ in (Real.pi / 3)..Real.pi / 2, Real.posLog ‖circleMap 0 1 θ + 1‖) +
      (∫ θ in (Real.pi / 2)..3 * Real.pi / 2, Real.posLog ‖circleMap 0 1 θ + 1‖) +
      (∫ θ in (3 * Real.pi / 2)..5 * Real.pi / 3, Real.posLog ‖circleMap 0 1 θ + 1‖) +
      (∫ θ in (5 * Real.pi / 3)..2 * Real.pi, Real.posLog ‖circleMap 0 1 θ + 1‖) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, Real.posLog ‖circleMap 0 1 θ + 1‖ := by
    have hi1 := hsub_int 0 (Real.pi / 3) le_rfl hpi3_pos (by linarith [Real.pi_pos])
    have hi2 := hsub_int (Real.pi / 3) (Real.pi / 2) hpi3_pos hpi3_pi2 (by linarith [Real.pi_pos])
    have hi3 := hsub_int (Real.pi / 2) (3 * Real.pi / 2) (by positivity) hpi2_3pi2 (by linarith [Real.pi_pos])
    have hi4 := hsub_int (3 * Real.pi / 2) (5 * Real.pi / 3) (by positivity) h3pi2_5pi3 h5pi3_2pi
    have hi5 := hsub_int (5 * Real.pi / 3) (2 * Real.pi) (by positivity) h5pi3_2pi le_rfl
    have ha1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have ha2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
    have ha3 := intervalIntegral.integral_add_adjacent_intervals ((hi1.trans hi2).trans hi3) hi4
    have ha4 := intervalIntegral.integral_add_adjacent_intervals (((hi1.trans hi2).trans hi3).trans hi4) hi5
    linarith
  have htotal_lb : Real.pi * (Real.log 3 / 3 + Real.log 2 / 6) ≤
      ∫ θ in (0 : ℝ)..2 * Real.pi, Real.posLog ‖circleMap 0 1 θ + 1‖ := by
    linarith
  have h2smyth : (Real.log 3 / 3 + Real.log 2 / 6) ≤ 2 * smythConstant := by
    unfold smythConstant
    rw [Real.circleAverage_def, smul_eq_mul]
    calc Real.log 3 / 3 + Real.log 2 / 6
        = 2 * ((2 * Real.pi)⁻¹ * (Real.pi * (Real.log 3 / 3 + Real.log 2 / 6))) := by
          field_simp [Real.pi_ne_zero]
      _ ≤ 2 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, Real.posLog ‖circleMap 0 1 θ + 1‖) := by
          gcongr
  have hpow6 : 6 * Real.log (8 / 5) < Real.log 18 := by
    rw [show (6 : ℝ) * Real.log (8 / 5) = ((6 : ℕ) : ℝ) * Real.log (8 / 5) by norm_num, ← Real.log_pow]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hlog18 : Real.log 18 = 2 * Real.log 3 + Real.log 2 := by
    rw [show (18 : ℝ) = 3 ^ 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  linarith

/-- **Theorem 4 (Smyth–Clausen Uniform Exponential Mahler Sparsity of `X^S - (X + 1)^m`):**
Establishes both stages uniformly across all `1 ≤ m < S`:
1. Uniform `S`-independent Smyth-Clausen logarithmic Mahler deviation
   `|log M(X^S - (X + 1)^m) - m * smythConstant| ≤ C₀` (`C₀ = Real.log 2 + 3 * Real.log 3`) and
   strictly exponential base `8 / 5 < exp(2 * smythConstant)`.
2. For every non-zero multiple `H ∈ ℤ[X]` with `(X^S - (X + 1)^m) ∣ H`:
   `c₀ * exp(2 * smythConstant * m) ≤ E₂(H)`, and whenever `H ∈ {-1, 0, 1}[X]` has height `≤ 1`,
   exponential support sparsity `c₀ * exp(2 * smythConstant * m) ≤ H.support.card`. -/
private lemma prod_mahlerMeasure (s : Finset ℕ) (f : ℕ → Polynomial ℂ) :
    (∏ r ∈ s, f r).mahlerMeasure = ∏ r ∈ s, (f r).mahlerMeasure := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.mahlerMeasure_mul, ih]

private lemma quadFactor_eq_circleMap (φ : ℝ) :
    quadFactor φ = (Polynomial.X + 1 : Polynomial ℂ) ^ 2 -
      Polynomial.C (circleMap 0 1 φ) * Polynomial.X := by
  unfold quadFactor
  simp [circleMap, mul_comm Complex.I (φ : ℂ)]

private lemma quadFactor_logMahler_intervalIntegrable :
    IntervalIntegrable (fun φ => (quadFactor φ).logMahlerMeasure) volume 0 (2 * Real.pi) := by
  have hcont_m : Continuous (fun φ : ℝ => (quadFactor φ).mahlerMeasure) := by
    have hform : ∀ φ, (quadFactor φ).mahlerMeasure =
        ((1 + Real.sqrt (17 - 8 * Real.cos φ)) / 2 +
          Real.sqrt (((1 + Real.sqrt (17 - 8 * Real.cos φ)) / 2) ^ 2 - 4)) / 2 := by
      intro φ
      set R := (quadFactor φ).mahlerMeasure
      set K := (1 + Real.sqrt (17 - 8 * Real.cos φ)) / 2
      have hR1 : 1 ≤ R := (quadFactor φ).one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by
        rw [(quadFactor_monic φ).leadingCoeff, norm_one])
      have hf := quadFactor_mahlerMeasure_formula φ
      have hR_quad : (2 * R - K) ^ 2 = K ^ 2 - 4 := by
        have hR0 : R ≠ 0 := by linarith
        have hmul : R ^ 2 - K * R + 1 = 0 := by
          calc R ^ 2 - K * R + 1 = R * (R + R⁻¹ - K) := by field_simp [hR0]; ring
            _ = 0 := by rw [hf, sub_self, mul_zero]
        linarith
      have hpos_diff : 0 ≤ 2 * R - K := by
        dsimp [R, K] at hf ⊢
        have hinv_le1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
        dsimp [R] at hinv_le1
        linarith
      have hsq_rt : 2 * R - K = Real.sqrt (K ^ 2 - 4) := by
        rw [← hR_quad, Real.sqrt_sq hpos_diff]
      linarith
    have hfun : (fun φ => (quadFactor φ).mahlerMeasure) =
        (fun φ => ((1 + Real.sqrt (17 - 8 * Real.cos φ)) / 2 +
          Real.sqrt (((1 + Real.sqrt (17 - 8 * Real.cos φ)) / 2) ^ 2 - 4)) / 2) :=
      funext hform
    rw [hfun]
    fun_prop
  have hcont_log : Continuous (fun φ : ℝ => (quadFactor φ).logMahlerMeasure) := by
    have hfn : (fun φ => (quadFactor φ).logMahlerMeasure) =
        (fun φ => Real.log ((quadFactor φ).mahlerMeasure)) :=
      funext (fun _ => Polynomial.logMahlerMeasure_eq_log_MahlerMeasure)
    rw [hfn]
    exact Continuous.log hcont_m (fun φ =>
      (Polynomial.mahlerMeasure_pos_of_ne_zero (quadFactor_ne_zero φ)).ne')
  exact hcont_log.intervalIntegrable 0 (2 * Real.pi)

private lemma charPolyC_logMahler_dev {S m : ℕ} (hm : 1 ≤ m) (hmS : m < S) :
    |(charPolyC S m).logMahlerMeasure - (m : ℝ) * smythConstant| ≤
      Real.log 2 + 3 * Real.log 3 := by
  let C₀ : ℝ := Real.log 2 + 3 * Real.log 3
  have hupper := charPolyC_logMahler_upper hmS
  have hlower_sym := logMahler_char_lower_via_sym hm hmS
  have hprod_Q := roots_of_unity_prod_sym_X hm
  let Q : Polynomial ℂ := (Polynomial.X + 1) ^ (2 * m) - Polynomial.X ^ m
  have hprod_mahler : Q.logMahlerMeasure =
      ∑ r ∈ Finset.range m, (quadFactor (2 * Real.pi * (r : ℝ) / (m : ℝ))).logMahlerMeasure := by
    have hpr : Q = ∏ r ∈ Finset.range m, quadFactor (2 * Real.pi * (r : ℝ) / (m : ℝ)) := by
      rw [show Q = (Polynomial.X + 1 : Polynomial ℂ) ^ (2 * m) - Polynomial.X ^ m from rfl,
        hprod_Q]
      refine Finset.prod_congr rfl ?_
      intro r _
      unfold quadFactor
      congr 2
      congr 1
      have harg : (2 * Real.pi * (r : ℝ) / (m : ℝ) : ℂ) * Complex.I =
          Complex.I * ↑(2 * Real.pi * (r : ℝ) / (m : ℝ)) := by
        push_cast; ring
      have harg2 : (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ)) =
          Complex.I * ↑(2 * Real.pi * (r : ℝ) / (m : ℝ)) := by
        push_cast; ring
      exact congrArg Complex.exp harg2
    have hm_eq : Q.mahlerMeasure =
        ∏ r ∈ Finset.range m, (quadFactor (2 * Real.pi * (r : ℝ) / (m : ℝ))).mahlerMeasure := by
      rw [hpr]
      exact prod_mahlerMeasure (Finset.range m) (fun r => quadFactor (2 * Real.pi * (r : ℝ) / (m : ℝ)))
    have hl := congrArg Real.log hm_eq
    rw [← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure] at hl
    rw [hl, Real.log_prod]
    · refine Finset.sum_congr rfl ?_
      intro r _
      exact (Polynomial.logMahlerMeasure_eq_log_MahlerMeasure).symm
    · intro r _
      exact (Polynomial.mahlerMeasure_pos_of_ne_zero (quadFactor_ne_zero _)).ne'
  have havg_eq : (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, (quadFactor φ).logMahlerMeasure =
      2 * smythConstant := by
    have hca := quadFactor_circleAverage_eq_two_smyth
    rw [Real.circleAverage_def, smul_eq_mul] at hca
    have hfun : (fun φ => (quadFactor φ).logMahlerMeasure) =
        (fun φ => ((Polynomial.X + 1 : Polynomial ℂ) ^ 2 -
          Polynomial.C (circleMap 0 1 φ) * Polynomial.X).logMahlerMeasure) :=
      funext (fun φ => congrArg Polynomial.logMahlerMeasure (quadFactor_eq_circleMap φ))
    rw [hfun]
    exact hca
  have hriem := havg_eq ▸ mon_riemann_sum_err hm quadFactor_logMahler_sym_props.1
    quadFactor_logMahler_sym_props.2.1 quadFactor_logMahler_bounds quadFactor_logMahler_intervalIntegrable
  rw [← hprod_mahler] at hriem
  have hlo_P : (m : ℝ) * smythConstant - C₀ ≤ (charPolyC S m).logMahlerMeasure := by
    dsimp [C₀]; linarith [hlower_sym, (abs_le.mp hriem).1]
  rw [abs_le]
  constructor <;> linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2),
    Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]

/-- **Theorem 4 (Szegő–Smyth Mahler Measure & Exponential Littlewood Support Sparsity):**
Let `smythConstant` be the radial Mahler measure of `X + 1`:
1. Asymptotic Mahler growth: `|log M(X^S - (X + 1)^m) - m * smythConstant| ≤ C₀` uniformly in
   `1 ≤ m < S`, with `exp(2 * smythConstant) > 8 / 5` (`≈ 1.908145 > 1`).
2. For every non-zero multiple `H ∈ ℤ[X]` with `(X^S - (X + 1)^m) ∣ H`:
   `c₀ * exp(2 * smythConstant * m) ≤ E₂(H)`, and whenever `H ∈ {-1, 0, 1}[X]` has height `≤ 1`,
   exponential support sparsity `c₀ * exp(2 * smythConstant * m) ≤ H.support.card`. -/
theorem smyth_mahler_measure_and_littlewood_sparsity_bound :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧
      (∀ S m : ℕ, 1 ≤ m → m < S →
        |(charPolyC S m).logMahlerMeasure - (m : ℝ) * smythConstant| ≤ C₀) ∧
      ((8 / 5 : ℝ) < Real.exp (2 * smythConstant)) ∧
      (∀ S m : ℕ, ∀ H : Polynomial ℤ, 1 ≤ m → m < S → H ≠ 0 → charPolyZ S m ∣ H →
        c₀ * Real.exp (2 * smythConstant * (m : ℝ)) ≤ (polyEnergy2 H : ℝ) ∧
        ((∀ i : ℕ, |H.coeff i| ≤ 1) →
          c₀ * Real.exp (2 * smythConstant * (m : ℝ)) ≤ (H.support.card : ℝ))) := by
  let C₀ : ℝ := Real.log 2 + 3 * Real.log 3
  let c₀ : ℝ := Real.exp (-2 * C₀)
  refine ⟨c₀, C₀, Real.exp_pos _, (fun S m hm hmS => charPolyC_logMahler_dev hm hmS), ?_, ?_⟩
  · rw [← Real.exp_log (by norm_num : (0 : ℝ) < 8 / 5)]
    exact Real.exp_lt_exp.mpr smythConstant_lower_bound
  · intro S m H hm hmS hH_ne hdvd
    rcases hdvd with ⟨G, hHG⟩
    have hG_ne : G ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hHG
      exact hH_ne hHG
    let HC := H.map (Int.castRingHom ℂ)
    let GC := G.map (Int.castRingHom ℂ)
    have hHC_eq : HC = charPolyC S m * GC := by
      simp [HC, GC, charPolyC, hHG]
    have hG_m1 : 1 ≤ GC.mahlerMeasure :=
      Polynomial.one_le_mahlerMeasure_of_ne_zero hG_ne
    have hm_le_H : (charPolyC S m).mahlerMeasure ≤ HC.mahlerMeasure := by
      rw [hHC_eq, Polynomial.mahlerMeasure_mul]
      calc (charPolyC S m).mahlerMeasure
          = (charPolyC S m).mahlerMeasure * 1 := (mul_one _).symm
        _ ≤ (charPolyC S m).mahlerMeasure * GC.mahlerMeasure :=
            mul_le_mul_of_nonneg_left hG_m1 (Polynomial.mahlerMeasure_nonneg _)
    have hlandau : HC.mahlerMeasure ^ 2 ≤ (polyEnergy2 H : ℝ) := by
      have hls := Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff HC
      have hsq : HC.mahlerMeasure ^ 2 ≤ ∑ i ∈ HC.support, ‖HC.coeff i‖ ^ 2 := by
        calc HC.mahlerMeasure ^ 2
            ≤ (Real.sqrt (∑ i ∈ HC.support, ‖HC.coeff i‖ ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (Polynomial.mahlerMeasure_nonneg _) hls 2
          _ = ∑ i ∈ HC.support, ‖HC.coeff i‖ ^ 2 :=
              Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      have hcast_eq : (∑ i ∈ HC.support, ‖HC.coeff i‖ ^ 2) = (polyEnergy2 H : ℝ) := by
        have hsup : HC.support = H.support := by
          ext i
          simp [HC, Polynomial.mem_support_iff, Polynomial.coeff_map]
        rw [hsup, polyEnergy2]
        push_cast
        refine Finset.sum_congr rfl ?_
        intro i _
        dsimp [HC]
        rw [Polynomial.coeff_map, eq_intCast, Complex.norm_intCast]
        norm_cast
        rw [sq_abs]
      exact hsq.trans_eq hcast_eq
    have hdev := charPolyC_logMahler_dev hm hmS
    have hP_sq_lb : c₀ * Real.exp (2 * smythConstant * (m : ℝ)) ≤
        (charPolyC S m).mahlerMeasure ^ 2 := by
      have hm_eq_exp : (charPolyC S m).mahlerMeasure ^ 2 =
          Real.exp (2 * (charPolyC S m).logMahlerMeasure) := by
        rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, mul_comm 2 _, Real.exp_mul,
          Real.exp_log (Polynomial.mahlerMeasure_pos_of_ne_zero (charPolyC_ne_zero hmS))]
        rw [Real.rpow_two]
      have hexp_c0 : c₀ * Real.exp (2 * smythConstant * (m : ℝ)) =
          Real.exp (2 * ((m : ℝ) * smythConstant - C₀)) := by
        dsimp [c₀]
        rw [← Real.exp_add]
        congr 1; ring
      rw [hm_eq_exp, hexp_c0]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hdev).1])
    have hP_le_E : c₀ * Real.exp (2 * smythConstant * (m : ℝ)) ≤ (polyEnergy2 H : ℝ) := by
      have hsq_mono : (charPolyC S m).mahlerMeasure ^ 2 ≤ HC.mahlerMeasure ^ 2 :=
        pow_le_pow_left₀ (Polynomial.mahlerMeasure_nonneg _) hm_le_H 2
      linarith
    refine ⟨hP_le_E, ?_⟩
    intro hheight
    have hcard_eq : polyEnergy2 H = (H.support.card : ℤ) := by
      rw [polyEnergy2, Finset.card_eq_sum_ones]
      push_cast
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hne0 : H.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
      have hle1 : |H.coeff i| ≤ 1 := hheight i
      have hbounds := abs_le.mp hle1
      have hor : H.coeff i = 1 ∨ H.coeff i = -1 := by omega
      rcases hor with h1 | h1 <;> simp [h1]
    rw [hcard_eq] at hP_le_E
    exact_mod_cast hP_le_E

/-- **Theorem 5 (Perron–Frobenius Degree Floor for Bounded-Height Quotient Multiples):**
Along any positive-determinant characteristic equation (`1 ≤ m`, `3^m < 2^S`, `ρ ∈ (1, 2)` solving
`ρ^S = (ρ + 1)^m`), evaluating `B_poly - charPolyZ S m * H = (2 - X) * Q` at `X = ρ` forces:
1. If `∀ i, Q.coeff i ≤ 1`, then `(ρ - 1) ≤ (2 - ρ) * (ρ ^ (Q.natDegree + 1) - 1)` (hence
   `(2 - ρ) * ρ ^ (Q.natDegree + 2) ≥ 1` whenever `φ ≤ ρ`, i.e. `1 ≤ ρ^2 - ρ`).
2. For any height-`1` polynomial `H` (`∀ i, H.coeff i ≤ 1`) satisfying `1 ≤ (2 - ρ) * aeval ρ H`,
   whenever `1 ≤ ρ^2 - ρ`, we have `1 < (2 - ρ) * ρ ^ (H.natDegree + 2)`. -/
theorem littlewood_multiple_perron_degree_floor {S m : ℕ} (hm : 1 ≤ m) (hgt : 3 ^ m < 2 ^ S)
    {ρ : ℝ} (hρ1 : 1 < ρ) (hρ2 : ρ < 2) (hρ : ρ ^ S = (ρ + 1) ^ m) :
    (∀ (k : ℕ → ℕ) (H Q : Polynomial ℤ),
      (∀ t < m, 1 ≤ k t) → S = ∑ j ∈ Finset.range m, k j →
      (∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) *
        Polynomial.X ^ (∑ j ∈ Finset.range t, k j)) - charPolyZ S m * H = (2 - Polynomial.X) * Q →
      (∀ i : ℕ, Q.coeff i ≤ 1) →
      (ρ - 1) ≤ (2 - ρ) * (ρ ^ (Q.natDegree + 1) - 1) ∧
      ((1 : ℝ) ≤ ρ ^ 2 - ρ → 1 ≤ (2 - ρ) * ρ ^ (Q.natDegree + 2))) ∧
    (∀ H : Polynomial ℤ, (∀ i : ℕ, H.coeff i ≤ 1) →
      (1 : ℝ) ≤ ρ ^ 2 - ρ → (1 : ℝ) ≤ (2 - ρ) * Polynomial.aeval ρ H →
      1 < (2 - ρ) * ρ ^ (H.natDegree + 2)) := by
  have hmS : m < S := by
    by_contra hle
    have hSm : S ≤ m := by omega
    have h2S : 2 ^ S ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hSm
    have h23 : 2 ^ m < 3 ^ m := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  have hgeom_le : ∀ P : Polynomial ℤ, (∀ i : ℕ, P.coeff i ≤ 1) →
      Polynomial.aeval ρ P ≤ (ρ ^ (P.natDegree + 1) - 1) / (ρ - 1) := by
    intro P hP1
    have hsum : Polynomial.aeval ρ P =
        ∑ i ∈ Finset.range (P.natDegree + 1), ((P.coeff i : ℤ) : ℝ) * ρ ^ i := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
      have hsu : P.support ⊆ Finset.range (P.natDegree + 1) := by
        intro i hi
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))
      rw [← Finset.sum_subset hsu (fun i _ hi => by
        rw [Polynomial.notMem_support_iff.mp hi]
        simp)]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp
    rw [hsum]
    have hle_sum : ∑ i ∈ Finset.range (P.natDegree + 1), ((P.coeff i : ℤ) : ℝ) * ρ ^ i ≤
        ∑ i ∈ Finset.range (P.natDegree + 1), ρ ^ i := by
      refine Finset.sum_le_sum ?_
      intro i _
      have hi1 : ((P.coeff i : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hP1 i
      calc ((P.coeff i : ℤ) : ℝ) * ρ ^ i ≤ 1 * ρ ^ i :=
            mul_le_mul_of_nonneg_right hi1 (pow_nonneg (by linarith) i)
        _ = ρ ^ i := one_mul _
    have hgeom : ∑ i ∈ Finset.range (P.natDegree + 1), ρ ^ i =
        (ρ ^ (P.natDegree + 1) - 1) / (ρ - 1) := by
      have hsub : ρ - 1 ≠ 0 := by linarith
      have hmul : (∑ i ∈ Finset.range (P.natDegree + 1), ρ ^ i) * (ρ - 1) =
          ρ ^ (P.natDegree + 1) - 1 := by
        induction (P.natDegree + 1) with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
      exact (eq_div_iff hsub).mpr hmul
    linarith
  constructor
  · intro k H Q _ _ hid hQ1
    let B : Polynomial ℤ :=
      ∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) *
        Polynomial.X ^ (∑ j ∈ Finset.range t, k j)
    have hchar0 : Polynomial.aeval ρ (charPolyZ S m) = 0 := by
      rw [charPolyZ]
      simp only [map_sub, map_pow, Polynomial.aeval_X, map_add, map_one]
      linarith
    have hev := congrArg (Polynomial.aeval ρ) hid
    simp only [map_sub, map_mul, Polynomial.aeval_X, map_ofNat] at hev
    change Polynomial.aeval ρ B - Polynomial.aeval ρ (charPolyZ S m) * Polynomial.aeval ρ H =
      (2 - ρ) * Polynomial.aeval ρ Q at hev
    rw [hchar0, zero_mul, sub_zero] at hev
    have hB_ge1 : 1 ≤ Polynomial.aeval ρ B := by
      have hsum : Polynomial.aeval ρ B =
          ∑ t ∈ Finset.range m, (ρ + 1) ^ (m - 1 - t) * ρ ^ (∑ j ∈ Finset.range t, k j) := by
        dsimp [B]
        rw [map_sum]
        refine Finset.sum_congr rfl ?_
        intro t _
        simp only [map_mul, map_pow, map_add, Polynomial.aeval_X, map_one]
      rw [hsum]
      have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have hρ_pos : 0 ≤ ρ := by linarith
      have hρ1_pos : 0 ≤ ρ + 1 := by linarith
      have hterm := Finset.single_le_sum
        (f := fun t => (ρ + 1) ^ (m - 1 - t) * ρ ^ (∑ j ∈ Finset.range t, k j))
        (fun t _ => mul_nonneg (pow_nonneg hρ1_pos _) (pow_nonneg hρ_pos _)) h0_mem
      have ht0 : (ρ + 1) ^ (m - 1 - 0) * ρ ^ (∑ j ∈ Finset.range 0, k j) = (ρ + 1) ^ (m - 1) := by
        simp
      have hp1 : 1 ≤ (ρ + 1) ^ (m - 1) := one_le_pow₀ (by linarith)
      rw [ht0] at hterm
      exact le_trans hp1 hterm
    have hQ_le := hgeom_le Q hQ1
    have h2r_pos : 0 < 2 - ρ := by linarith
    have hr1_pos : 0 < ρ - 1 := by linarith
    have hmul_le : 1 ≤ (2 - ρ) * ((ρ ^ (Q.natDegree + 1) - 1) / (ρ - 1)) := by
      calc 1 ≤ Polynomial.aeval ρ B := hB_ge1
        _ = (2 - ρ) * Polynomial.aeval ρ Q := hev
        _ ≤ (2 - ρ) * ((ρ ^ (Q.natDegree + 1) - 1) / (ρ - 1)) :=
            mul_le_mul_of_nonneg_left hQ_le h2r_pos.le
    have hfin1 : ρ - 1 ≤ (2 - ρ) * (ρ ^ (Q.natDegree + 1) - 1) := by
      have hm1 := mul_le_mul_of_nonneg_right hmul_le hr1_pos.le
      have hsub : ρ - 1 ≠ 0 := hr1_pos.ne'
      calc ρ - 1 = 1 * (ρ - 1) := (one_mul _).symm
        _ ≤ ((2 - ρ) * ((ρ ^ (Q.natDegree + 1) - 1) / (ρ - 1))) * (ρ - 1) := hm1
        _ = (2 - ρ) * (ρ ^ (Q.natDegree + 1) - 1) := by field_simp [hsub]
    refine ⟨hfin1, ?_⟩
    intro hphi
    have hpow_ge : 1 ≤ (ρ - 1) * ρ := by nlinarith
    have hmul_r := mul_le_mul_of_nonneg_right hfin1 (by linarith : 0 ≤ ρ)
    have hle : ρ ^ (Q.natDegree + 1) - 1 ≤ ρ ^ (Q.natDegree + 1) := by linarith
    set d := Q.natDegree + 1
    calc 1 ≤ (ρ - 1) * ρ := hpow_ge
      _ ≤ ((2 - ρ) * (ρ ^ d - 1)) * ρ := hmul_r
      _ = (2 - ρ) * ((ρ ^ d - 1) * ρ) := by ring
      _ ≤ (2 - ρ) * (ρ ^ d * ρ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (by linarith)) h2r_pos.le
      _ = (2 - ρ) * ρ ^ (Q.natDegree + 2) := by
          rw [← pow_succ]
  · intro H hH1 hphi hge1
    have h2r_pos : 0 < 2 - ρ := by linarith
    have hr1_pos : 0 < ρ - 1 := by linarith
    have hH_le := hgeom_le H hH1
    have hmul_le : 1 ≤ (2 - ρ) * ((ρ ^ (H.natDegree + 1) - 1) / (ρ - 1)) :=
      le_trans hge1 (mul_le_mul_of_nonneg_left hH_le h2r_pos.le)
    have hfin1 : ρ - 1 ≤ (2 - ρ) * (ρ ^ (H.natDegree + 1) - 1) := by
      have hm1 := mul_le_mul_of_nonneg_right hmul_le hr1_pos.le
      have hsub : ρ - 1 ≠ 0 := hr1_pos.ne'
      calc ρ - 1 = 1 * (ρ - 1) := (one_mul _).symm
        _ ≤ ((2 - ρ) * ((ρ ^ (H.natDegree + 1) - 1) / (ρ - 1))) * (ρ - 1) := hm1
        _ = (2 - ρ) * (ρ ^ (H.natDegree + 1) - 1) := by field_simp [hsub]
    have hpow_ge : 1 ≤ (ρ - 1) * ρ := by nlinarith
    have hmul_r := mul_le_mul_of_nonneg_right hfin1 (by linarith : 0 ≤ ρ)
    have hstrict : (2 - ρ) * (ρ ^ (H.natDegree + 1) - 1) * ρ < (2 - ρ) * ρ ^ (H.natDegree + 2) := by
      set d := H.natDegree + 1
      have hlt : (ρ ^ d - 1) * ρ < ρ ^ d * ρ :=
        mul_lt_mul_of_pos_right (by linarith) (by linarith)
      calc (2 - ρ) * (ρ ^ d - 1) * ρ
          = (2 - ρ) * ((ρ ^ d - 1) * ρ) := by ring
        _ < (2 - ρ) * (ρ ^ d * ρ) := mul_lt_mul_of_pos_left hlt h2r_pos
        _ = (2 - ρ) * ρ ^ (H.natDegree + 2) := by
            rw [← pow_succ]
    linarith

end InvariantFilterSoundness

