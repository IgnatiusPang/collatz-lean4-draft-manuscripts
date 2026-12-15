/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Complex.Norm
import CollatzAnalytic.MultiPrimeCyclicShiftDivisibilitySieveCore
import CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore

/-!
# Composite-Modulus Skew-Product Zero-Mean Invariance & CRT Contraction (`Track 58A` Base)

Generalises `SkewProductModQTraceAndDiamondPhaseBase` and `MultiPrimeCyclicShiftDivisibilitySieveCore`
from prime moduli `[Fact q.Prime]` to arbitrary composite moduli `Q` coprime to `6`:

1. **`unit2ZMod`, `unit3ZMod`, & `inv3Comp`:** Constructs `(2 : ZMod Q)ˣ` and `(3 : ZMod Q)ˣ` via
   `ZMod.unitOfCoprime` for any `Nat.Coprime Q 6`, proving invertibility without primality.
2. **`skewProductStepComp` & `skewProductIterComp_preserves_zeroMean`:** Proves fiberwise zero-mean
   subspace invariance on `Fin (W + 1) × ZMod Q` for every composite modulus `Q` with `Nat.Coprime Q 6`.
3. **`composite_diamond_phase_contraction`:** Reduces arbitrary `(u, Q)` (`¬ Q ∣ u`, `5 ≤ Q / gcd u Q`)
   via effective modulus `Q_eff = Q / Nat.gcd u Q` to `diamond_phase_norm_le_two_cos`, plus certified
   composite witnesses `Q = 35 = 5 * 7` and `Q = 115 = 5 * 23`.
4. **`absTwoThreeDiff_coprime_six` & `five_le_radNat_absTwoThreeDiff`:** Establishes `Nat.Coprime |2^P - 3^m| 6`
   for all `P, m ≥ 1` and `5 ≤ radNat |2^P - 3^m|` whenever `2 ≤ |2^P - 3^m|`.
-/

namespace CollatzAnalytic.CompositeModulusSkewProductAndCRTBase

open scoped BigOperators Classical
open Real Complex
open CollatzAnalytic.SkewProductModQTraceAndDiamondPhaseBase
open CollatzAnalytic.MultiPrimeCyclicShiftDivisibilitySieveCore
open CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore

/-! ## 1. Composite Units in `ZMod Q` for `Nat.Coprime Q 6` -/

private lemma coprime_two_of_coprime_six {Q : ℕ} (hcop6 : Nat.Coprime Q 6) : Nat.Coprime Q 2 :=
  (Nat.coprime_mul_iff_right.mp (show Nat.Coprime Q (2 * 3) by simpa using hcop6)).1

private lemma coprime_three_of_coprime_six {Q : ℕ} (hcop6 : Nat.Coprime Q 6) : Nat.Coprime Q 3 :=
  (Nat.coprime_mul_iff_right.mp (show Nat.Coprime Q (2 * 3) by simpa using hcop6)).2

/-- Unit `2 ∈ (ZMod Q)ˣ` for any `Q` coprime to `2`. -/
def unit2ZMod (Q : ℕ) (hcop2 : Nat.Coprime Q 2) : (ZMod Q)ˣ :=
  ZMod.unitOfCoprime 2 hcop2.symm

/-- Unit `3 ∈ (ZMod Q)ˣ` for any `Q` coprime to `6`. -/
def unit3ZMod (Q : ℕ) (hcop6 : Nat.Coprime Q 6) : (ZMod Q)ˣ :=
  ZMod.unitOfCoprime 3 (coprime_three_of_coprime_six hcop6).symm

/-- Canonical inverse of `3` modulo composite `Q` (`Nat.Coprime Q 6`). -/
def inv3Comp (Q : ℕ) (hcop6 : Nat.Coprime Q 6) : ZMod Q :=
  ↑((unit3ZMod Q hcop6)⁻¹)

lemma unit2ZMod_coe (Q : ℕ) (hcop2 : Nat.Coprime Q 2) :
    ((unit2ZMod Q hcop2 : (ZMod Q)ˣ) : ZMod Q) = (2 : ZMod Q) := by
  simp [unit2ZMod, ZMod.coe_unitOfCoprime]

lemma unit3ZMod_coe (Q : ℕ) (hcop6 : Nat.Coprime Q 6) :
    ((unit3ZMod Q hcop6 : (ZMod Q)ˣ) : ZMod Q) = (3 : ZMod Q) := by
  simp [unit3ZMod, ZMod.coe_unitOfCoprime]

lemma inv3Comp_mul_three (Q : ℕ) (hcop6 : Nat.Coprime Q 6) :
    inv3Comp Q hcop6 * (3 : ZMod Q) = 1 := by
  rw [inv3Comp, ← unit3ZMod_coe Q hcop6]
  exact_mod_cast (unit3ZMod Q hcop6).inv_mul

lemma three_mul_inv3Comp (Q : ℕ) (hcop6 : Nat.Coprime Q 6) :
    (3 : ZMod Q) * inv3Comp Q hcop6 = 1 := by
  rw [mul_comm]; exact inv3Comp_mul_three Q hcop6

/-- Affine multiplication by a unit `u ∈ (ZMod Q)ˣ` plus a shift `b : ZMod Q` is bijective. -/
lemma unit_affine_bijective (Q : ℕ) (u : (ZMod Q)ˣ) (b : ZMod Q) :
    Function.Bijective (fun r : ZMod Q => (u : ZMod Q) * r + b) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y => ((u⁻¹ : (ZMod Q)ˣ) : ZMod Q) * (y - b), ?_, ?_⟩
  · intro r
    calc ((u⁻¹ : (ZMod Q)ˣ) : ZMod Q) * ((u : ZMod Q) * r + b - b)
        = ((u⁻¹ : (ZMod Q)ˣ) : ZMod Q) * ((u : ZMod Q) * r) := by ring
      _ = (((u⁻¹ * u : (ZMod Q)ˣ) : ZMod Q)) * r := by push_cast; ring
      _ = r := by simp
  · intro y
    calc (u : ZMod Q) * (((u⁻¹ : (ZMod Q)ˣ) : ZMod Q) * (y - b)) + b
        = (((u * u⁻¹ : (ZMod Q)ˣ) : ZMod Q)) * (y - b) + b := by push_cast; ring
      _ = y := by simp

/-! ## 2. Composite-Modulus Skew-Product Operator & Zero-Mean Invariance -/

/-- Composite-modulus skew-product step operator on `Fin (W + 1) × ZMod Q` (`Nat.Coprime Q 6`). -/
def skewProductStepComp (W Q up dn : ℕ) (hcop6 : Nat.Coprime Q 6)
    (f : (Fin (W + 1) × ZMod Q) → ℂ) : (Fin (W + 1) × ZMod Q) → ℂ :=
  fun ⟨z', r'⟩ =>
    (if _ : up ≤ z'.1 then
        f (⟨z'.1 - up, by omega⟩, inv3Comp Q hcop6 * (2 * r' - 1)) else 0) +
    (if _ : z'.1 + dn ≤ W then
        f (⟨z'.1 + dn, by omega⟩, (2 : ZMod Q) * r') else 0)

/-- Iterated composite-modulus skew-product operator across a schedule of `(up, dn)` step sizes. -/
def skewProductIterComp (W Q : ℕ) (hcop6 : Nat.Coprime Q 6) :
    List (ℕ × ℕ) → ((Fin (W + 1) × ZMod Q) → ℂ) → ((Fin (W + 1) × ZMod Q) → ℂ)
  | [], f => f
  | step :: steps, f =>
      skewProductIterComp W Q hcop6 steps (skewProductStepComp W Q step.1 step.2 hcop6 f)

/-- Every composite-modulus skew-product step preserves `InZeroMeanSubspace W Q`. -/
theorem skewProductStepComp_preserves_zeroMean (W Q up dn : ℕ) [NeZero Q]
    (hcop6 : Nat.Coprime Q 6) (f : (Fin (W + 1) × ZMod Q) → ℂ)
    (hf : InZeroMeanSubspace W Q f) :
    InZeroMeanSubspace W Q (skewProductStepComp W Q up dn hcop6 f) := by
  let u2 := unit2ZMod Q (coprime_two_of_coprime_six hcop6)
  let u3 := unit3ZMod Q hcop6
  have hbij_up : Function.Bijective (fun r' : ZMod Q => inv3Comp Q hcop6 * (2 * r' - 1)) := by
    have heq : (fun r' : ZMod Q => inv3Comp Q hcop6 * (2 * r' - 1)) =
        (fun r' : ZMod Q => (((u3⁻¹ * u2 : (ZMod Q)ˣ) : ZMod Q)) * r' + (-inv3Comp Q hcop6)) := by
      funext r'
      rw [Units.val_mul, show ((u3⁻¹ : (ZMod Q)ˣ) : ZMod Q) = inv3Comp Q hcop6 from rfl,
        unit2ZMod_coe Q (coprime_two_of_coprime_six hcop6)]
      ring
    rw [heq]
    exact unit_affine_bijective Q (u3⁻¹ * u2) (-inv3Comp Q hcop6)
  have hbij_dn : Function.Bijective (fun r' : ZMod Q => (2 : ZMod Q) * r') := by
    have heq : (fun r' : ZMod Q => (2 : ZMod Q) * r') =
        (fun r' : ZMod Q => ((u2 : (ZMod Q)ˣ) : ZMod Q) * r' + 0) := by
      funext r'; rw [unit2ZMod_coe Q (coprime_two_of_coprime_six hcop6), add_zero]
    rw [heq]
    exact unit_affine_bijective Q u2 0
  intro z'
  dsimp [skewProductStepComp]
  rw [Finset.sum_add_distrib]
  have hs1 : ∑ r' : ZMod Q, (if _ : up ≤ z'.1 then
      f (⟨z'.1 - up, by omega⟩, inv3Comp Q hcop6 * (2 * r' - 1)) else 0) = 0 := by
    by_cases h1 : up ≤ z'.1
    · simp only [h1, ↓reduceDIte]
      rw [Fintype.sum_bijective _ hbij_up _ (fun r => f (⟨z'.1 - up, by omega⟩, r)) (fun _ => rfl)]
      exact hf ⟨z'.1 - up, by omega⟩
    · simp only [h1, ↓reduceDIte, Finset.sum_const_zero]
  have hs2 : ∑ r' : ZMod Q, (if _ : z'.1 + dn ≤ W then
      f (⟨z'.1 + dn, by omega⟩, (2 : ZMod Q) * r') else 0) = 0 := by
    by_cases h2 : z'.1 + dn ≤ W
    · simp only [h2, ↓reduceDIte]
      rw [Fintype.sum_bijective _ hbij_dn _ (fun r => f (⟨z'.1 + dn, by omega⟩, r)) (fun _ => rfl)]
      exact hf ⟨z'.1 + dn, by omega⟩
    · simp only [h2, ↓reduceDIte, Finset.sum_const_zero]
  rw [hs1, hs2, add_zero]

/-- Arbitrary iterates `skewProductIterComp` preserve `InZeroMeanSubspace W Q`. -/
theorem skewProductIterComp_preserves_zeroMean (W Q : ℕ) [NeZero Q] (hcop6 : Nat.Coprime Q 6)
    (steps : List (ℕ × ℕ)) (f : (Fin (W + 1) × ZMod Q) → ℂ)
    (hf : InZeroMeanSubspace W Q f) :
    InZeroMeanSubspace W Q (skewProductIterComp W Q hcop6 steps f) := by
  induction steps generalizing f with
  | nil => simpa [skewProductIterComp] using hf
  | cons step rest ih =>
      exact ih (skewProductStepComp W Q step.1 step.2 hcop6 f)
        (skewProductStepComp_preserves_zeroMean W Q step.1 step.2 hcop6 f hf)

/-! ## 3. Primitive-Divisor Composite Diamond Contraction & `Q = 35, 115` Witnesses -/

/-- **Composite Diamond-Phase Contraction (`Track 58A`):**
For any composite modulus `Q ≥ 1` and shift `u : ℕ` with `¬ Q ∣ u` and effective quotient
`Q_eff = Q / Nat.gcd u Q ≥ 5`, reducing `u / Q` to `(u / gcd u Q) % Q_eff` modulo `Q_eff` gives
`‖1 + exp(2π i u / Q)‖ = 2 * |cos(π * u / Q)| ≤ 2 * cos(π / Q_eff) < 2`. -/
theorem composite_diamond_phase_contraction {Q u : ℕ} (hQ : 1 ≤ Q) (hndvd : ¬ Q ∣ u)
    (hQeff : 5 ≤ Q / Nat.gcd u Q) :
    let g := Nat.gcd u Q
    let Q_eff := Q / g
    let e1 : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((u : ℂ) / (Q : ℂ)))
    let e2 : ℂ := Complex.exp (4 * Real.pi * Complex.I * ((u : ℂ) / (Q : ℂ)))
    ‖e1 + e2‖ ≤ 2 * Real.cos (Real.pi / (Q_eff : ℝ)) ∧
    2 * Real.cos (Real.pi / (Q_eff : ℝ)) < 2 := by
  intro g Q_eff e1 e2
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right u hQ
  have hQeff_ge5 : 5 ≤ Q_eff := by simpa [Q_eff, g] using hQeff
  have hQeff_pos : 0 < Q_eff := by omega
  let u_eff := u / g
  have hQ_eq : Q = g * Q_eff := (Nat.mul_div_cancel' (Nat.gcd_dvd_right u Q)).symm
  have hu_eq : u = g * u_eff := (Nat.mul_div_cancel' (Nat.gcd_dvd_left u Q)).symm
  have hnot_dvd_eff : ¬ Q_eff ∣ u_eff := fun hd => hndvd (by
    rcases hd with ⟨k, hk⟩
    exact ⟨k, by rw [hu_eq, hk, ← mul_assoc, ← hQ_eq]⟩)
  have hrem_pos : 1 ≤ u_eff % Q_eff := by
    have hnz : u_eff % Q_eff ≠ 0 := fun hz => hnot_dvd_eff (Nat.dvd_of_mod_eq_zero hz)
    omega
  have hrem_le : u_eff % Q_eff ≤ Q_eff - 1 := by
    have hlt := Nat.mod_lt u_eff hQeff_pos
    omega
  have hphase := diamond_phase_norm_le_two_cos (q := Q_eff) (u := u_eff % Q_eff)
    (by omega) hrem_pos hrem_le
  set r := u_eff % Q_eff
  have hdiv_eq : u_eff = (u_eff / Q_eff) * Q_eff + r := by
    simpa [r, mul_comm] using (Nat.div_add_mod u_eff Q_eff).symm
  have hratio_C : ((u : ℂ) / (Q : ℂ)) = ((u_eff / Q_eff : ℕ) : ℂ) + ((r : ℂ) / (Q_eff : ℂ)) := by
    have hgC : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hQC : (Q_eff : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQeff_pos.ne'
    have hQ_C : (Q : ℂ) = (g : ℂ) * (Q_eff : ℂ) := by exact_mod_cast hQ_eq
    have hu_C : (u : ℂ) = (g : ℂ) * (((u_eff / Q_eff : ℕ) : ℂ) * (Q_eff : ℂ) + (r : ℂ)) := by
      have hnat : u = g * ((u_eff / Q_eff) * Q_eff + r) := by rw [← hdiv_eq, ← hu_eq]
      exact_mod_cast hnat
    rw [hu_C, hQ_C]
    field_simp [hgC, hQC]
  have hper1 : e1 = Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) / (Q_eff : ℂ))) := by
    dsimp [e1]
    rw [hratio_C, mul_add, Complex.exp_add]
    have htwo : Complex.exp (2 * Real.pi * Complex.I * ((u_eff / Q_eff : ℕ) : ℂ)) = 1 := by
      rw [show 2 * Real.pi * Complex.I * ((u_eff / Q_eff : ℕ) : ℂ) =
        ((u_eff / Q_eff : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_nat_mul_two_pi_mul_I (u_eff / Q_eff)
    rw [htwo, one_mul]
  have hper2 : e2 = Complex.exp (4 * Real.pi * Complex.I * ((r : ℂ) / (Q_eff : ℂ))) := by
    dsimp [e2]
    rw [hratio_C, mul_add, Complex.exp_add]
    have hfour : Complex.exp (4 * Real.pi * Complex.I * ((u_eff / Q_eff : ℕ) : ℂ)) = 1 := by
      rw [show 4 * Real.pi * Complex.I * ((u_eff / Q_eff : ℕ) : ℂ) =
        (((2 * (u_eff / Q_eff) : ℕ) : ℂ)) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_nat_mul_two_pi_mul_I (2 * (u_eff / Q_eff))
    rw [hfour, one_mul]
  rw [hper1, hper2]
  exact ⟨hphase.2.1, hphase.2.2⟩

/-- Certified composite skew-product and primitive phase contraction witnesses `Q = 35` and `Q = 115`. -/
theorem composite_35_115_skew_product_and_phase_witnesses :
    Nat.Coprime 35 6 ∧ Nat.Coprime 115 6 ∧
    (∀ W up dn f, InZeroMeanSubspace W 35 f →
      InZeroMeanSubspace W 35 (skewProductStepComp W 35 up dn (by decide) f)) ∧
    (∀ W up dn f, InZeroMeanSubspace W 115 f →
      InZeroMeanSubspace W 115 (skewProductStepComp W 115 up dn (by decide) f)) ∧
    (∀ Q ∈ ({35, 115} : Finset ℕ), ∀ u : ℕ, 1 ≤ u → Nat.Coprime u Q →
      ‖Complex.exp (2 * Real.pi * Complex.I * ((u : ℂ) / (Q : ℂ))) +
        Complex.exp (4 * Real.pi * Complex.I * ((u : ℂ) / (Q : ℂ)))‖ ≤
          2 * Real.cos (Real.pi / (Q : ℝ)) ∧
      2 * Real.cos (Real.pi / (Q : ℝ)) < 2) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro W up dn f hf; exact skewProductStepComp_preserves_zeroMean W 35 up dn (by decide) f hf
  · intro W up dn f hf; exact skewProductStepComp_preserves_zeroMean W 115 up dn (by decide) f hf
  · intro Q hQ u hu1 hcop
    have hQ_ge5 : 5 ≤ Q := by
      rcases Finset.mem_insert.mp hQ with rfl | h115
      · decide
      · rw [Finset.mem_singleton.mp h115]; decide
    have hg1 : Nat.gcd u Q = 1 := hcop
    have hnd : ¬ Q ∣ u := fun hd => by
      have := Nat.dvd_gcd hd dvd_rfl
      rw [hg1] at this
      have := Nat.le_of_dvd (by decide) this
      omega
    have hc := composite_diamond_phase_contraction (Q := Q) (u := u) (by omega) hnd (by simpa [hg1])
    simpa [hg1] using hc

/-! ## 4. Non-Zero Difference `|2^P - 3^m|`, Coprimality to `6`, & Radical Lower Bound -/

/-- Absolute linear-form difference `|2^P - 3^m|` in `ℕ`. -/
def absTwoThreeDiff (P m : ℕ) : ℕ :=
  max (2 ^ P) (3 ^ m) - min (2 ^ P) (3 ^ m)

lemma two_pow_ne_three_pow {P m : ℕ} (hP : 1 ≤ P) : 2 ^ P ≠ 3 ^ m := by
  intro heq
  have h2dvd : 2 ∣ 2 ^ P := dvd_pow_self 2 (by omega)
  have h2_3 : 2 ∣ 3 ^ m := heq ▸ h2dvd
  have hprime2 : Nat.Prime 2 := Nat.prime_two
  have h23 := hprime2.dvd_of_dvd_pow h2_3
  exact absurd h23 (by decide)

lemma one_le_absTwoThreeDiff {P m : ℕ} (hP : 1 ≤ P) : 1 ≤ absTwoThreeDiff P m := by
  unfold absTwoThreeDiff
  have hne := two_pow_ne_three_pow hP (m := m)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · simp [max_eq_right hlt.le, min_eq_left hlt.le]; omega
  · simp [max_eq_left hgt.le, min_eq_right hgt.le]; omega

theorem absTwoThreeDiff_coprime_six {P m : ℕ} (hP : 1 ≤ P) (hm : 1 ≤ m) :
    Nat.Coprime (absTwoThreeDiff P m) 6 := by
  set d := absTwoThreeDiff P m
  have hd_mod2 : d % 2 = 1 := by
    have h2 : 2 ^ P % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
    have h3 : 3 ^ m % 2 = 1 := by
      induction m with
      | zero => omega
      | succ k ih =>
          by_cases hk : k = 0
          · subst hk; decide
          · rw [pow_succ, Nat.mul_mod, ih (by omega)]
    unfold d absTwoThreeDiff
    rcases Nat.le_total (2 ^ P) (3 ^ m) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle]; omega
    · rw [max_eq_left hle, min_eq_right hle]; omega
  have hd_mod3 : d % 3 ≠ 0 := by
    have h3 : 3 ^ m % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 3 (by omega))
    have hcop23 : Nat.Coprime (2 ^ P) 3 := (by decide : Nat.Coprime 2 3).pow_left P
    have h2_nd : ¬ (3 ∣ 2 ^ P) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hcop23.symm
    have h2_mod : 2 ^ P % 3 ≠ 0 := fun hz => h2_nd (Nat.dvd_of_mod_eq_zero hz)
    unfold d absTwoThreeDiff
    rcases Nat.le_total (2 ^ P) (3 ^ m) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle]; omega
    · rw [max_eq_left hle, min_eq_right hle]; omega
  have h2d : Nat.Coprime d 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega) |>.symm
  have h3d : Nat.Coprime d 3 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega) |>.symm
  simpa using Nat.Coprime.mul_right h2d h3d

theorem radNat_absTwoThreeDiff_coprime_six {P m : ℕ} (hP : 1 ≤ P) (hm : 1 ≤ m) :
    Nat.Coprime (radNat (absTwoThreeDiff P m)) 6 := by
  have hdvd : radNat (absTwoThreeDiff P m) ∣ absTwoThreeDiff P m := Nat.prod_primeFactors_dvd _
  exact (absTwoThreeDiff_coprime_six hP hm).coprime_dvd_left hdvd

theorem five_le_radNat_absTwoThreeDiff {P m : ℕ} (hP : 1 ≤ P) (hm : 1 ≤ m)
    (hge2 : 2 ≤ absTwoThreeDiff P m) :
    5 ≤ radNat (absTwoThreeDiff P m) := by
  set d := absTwoThreeDiff P m
  have hcop6 := absTwoThreeDiff_coprime_six hP hm
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  have hp_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩
  have hp_ge5 : 5 ≤ p := by
    have hp_cop6 : Nat.Coprime p 6 := hcop6.coprime_dvd_left hp_dvd
    have hne2 : p ≠ 2 := by intro h; subst h; exact absurd hp_cop6 (by decide)
    have hne3 : p ≠ 3 := by intro h; subst h; exact absurd hp_cop6 (by decide)
    rcases hp_prime.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hne2
    · have hp2 := hp_prime.two_le; omega
  have hp_dvd_rad : p ∣ radNat d := Finset.dvd_prod_of_mem _ hp_mem
  have hrad_pos : 0 < radNat d := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  exact hp_ge5.trans (Nat.le_of_dvd hrad_pos hp_dvd_rad)

end CollatzAnalytic.CompositeModulusSkewProductAndCRTBase

-- APAF Bioinformatics | CompositeModulusSkewProductAndCRTBase.lean | Approved | 2026-12-15