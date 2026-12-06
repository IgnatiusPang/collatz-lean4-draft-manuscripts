/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import InvariantFilterSoundness.CarryPolyFoundations
import InvariantFilterSoundness.InjectiveHammingCarryPinch
import InvariantFilterSoundness.MultiRootSpectralRigidity
import InvariantFilterSoundness.NewmanQuotientPolyCore
import InvariantFilterSoundness.NewmanUnitCircleElimination


/-!
# Newman `{0, 1}[X]` Quotient Rigidity, Universal Ghost Pole Elimination & Cycle Exclusion (`NewmanQuotientCycleRigidity`)

Advances the `{0, 1}[X]` Frey–carry polynomial programme (`FreyCarryPolynomialCurve.lean`,
`MultiRootSpectralRigidity.lean`) past the `F7` rational Mahler continuation barrier by fusing
Newman `{0, 1}[X]` coefficient stiffness, unit-circle `X = 1` pole obstructions, discrete
Parseval/Cauchy–Schwarz bounds, twin top-bit degree gaps, and residual-carry rigidity:

Formalises `9` universal (`∀`) principal theorems with zero `sorryAx` and zero `Lean.ofReduceBool`:
1. `newman_poly_canonical_uniqueness`: exact characterisation `isNewmanPoly P ↔ ∃ n, P = binPoly n`
   and `X = 2` canonical injectivity on `{0, 1}[X]`.
2. `mahler_unit_circle_pole_eliminates_all_f1_f3_f7_ghosts`: universal `X = 1` pole law
   `M(1) = (2^m - 1) * R(1) ≥ 2^m - 1 ≥ 1` ruling out *every* periodic `F1` negative integer
   tail and `F3`/`F7` $2$-adic rational Mahler continuation `(N(X)/(1 - X^p), M(X)/(1 - X^p))`.
3. `newman_quotient_iff_syracuse_cycle`: two-way equivalence between `{0, 1}[X]` polynomial
   divisibility `((X + 1)^m - X^S) * Φ + B_Ω = (2 - X) * Q` and genuine positive odd Syracuse
   cycles, with unique recovery `Φ = binPoly (x 0)` and `Q = Q_Ω`.
4. `characteristic_roots_inner_radius_and_open_annulus`: sharp complex-root spectral annulus
   `1/2 < η_{S,m} ≤ ‖z‖` and exact inner-boundary equality `‖z‖ = η ↔ 2 ∣ S ∧ z = -η`.
5. `parseval_characteristic_poly_and_newman_cauchy_schwarz`: Chu–Vandermonde Parseval energy
   `E_2(X^S - (X + 1)^m) = 1 + C(2m, m)` and discrete Parseval/Cauchy–Schwarz lower bound on
   `((2^m - 1) * s_2(x_0))^2`.
6. `top_carry_twin_bit_and_degree_dichotomy`: exact twin top-carry coefficients
   `coeff_{L-1}(Q_n) = coeff_L(Q_n) = topCarry n - 1` (`0` above `L`), ruling out degree `L - 1`.
7. `cycle_carry_top_telescoping_and_coeff_S_pred_recovery`: exact top-degree carry telescoping
   showing `coeff_{S-1}(Q_Ω) ≤ x_0`, with exact equality `coeff_{S-1}(Q_Ω) = x_0` whenever `x_0 < 2^(S-m)`.
8. `residual_carry_fibbinary_and_paired_run_rigidity`: complete characterisation of residual carry
   `R_n := syracuseCarryInt n / 2^{v_2(3n+1)}`: `R_n = 0 ↔ adjOnes2 n = 0`, `R_n(1) ≠ 1`, and
   `adjOnes2 n + 1 ≤ R_n(1)` whenever `adjOnes2 n ≥ 1`.
9. `cycle_residual_carry_exclusion_and_spectral_pinch`: grand synthesis — exact cycle residual
   conservation, unconditional exclusion of non-trivial fibbinary cycles across arbitrary `1`-runs,
   minimal-cycle Hamming–residual divergence, and convergent spectral-gap bit-length pinch.
-/

namespace InvariantFilterSoundness

open scoped BigOperators
open Polynomial

private lemma rippleCarryBits_step_false {a b : ℕ} (h : ¬(a = 0 ∧ b = 0)) :
    rippleCarryBits a b false =
      (if 2 ≤ a % 2 + b % 2 then 1 else 0) +
        2 * rippleCarryBits (a / 2) (b / 2) (decide (2 ≤ a % 2 + b % 2)) := by
  have hs := rippleCarryBits_step h false
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, decide_eq_true_eq] at hs ⊢
  exact hs

private lemma rippleCarryBits_step_true {a b : ℕ} (h : ¬(a = 0 ∧ b = 0)) :
    rippleCarryBits a b true =
      (if 1 ≤ a % 2 + b % 2 then 1 else 0) +
        2 * rippleCarryBits (a / 2) (b / 2) (decide (1 ≤ a % 2 + b % 2)) := by
  have hs := rippleCarryBits_step h true
  have hiff : decide (2 ≤ a % 2 + b % 2 + 1) = decide (1 ≤ a % 2 + b % 2) := by
    apply Bool.eq_iff_iff.mpr
    simp [Nat.succ_le_succ_iff]
  simp only [↓reduceIte, hiff, decide_eq_true_eq] at hs ⊢
  exact hs

private lemma rippleCarryBits_two_mul_left_false (k : ℕ) :
    rippleCarryBits (2 * (2 * k)) (2 * k) false = 2 * rippleCarryBits (2 * k) k false := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [rippleCarryBits_step_false (by omega)]
    have hm1 : (2 * (2 * k)) % 2 + (2 * k) % 2 = 0 := by omega
    have hnot : ¬ (2 ≤ (2 * (2 * k)) % 2 + (2 * k) % 2) := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), decide_eq_false hnot, zero_add,
      show 2 * (2 * k) / 2 = 2 * k by omega, show 2 * k / 2 = k by omega]

private lemma rippleCarryBits_4q1_false (q : ℕ) :
    rippleCarryBits (2 * (4 * q + 1)) (4 * q + 1) false = 4 * rippleCarryBits (2 * q) q false := by
  rw [rippleCarryBits_step_false (by omega)]
  have hnot1 : ¬ (2 ≤ (2 * (4 * q + 1)) % 2 + (4 * q + 1) % 2) := by
    have h1 : (2 * (4 * q + 1)) % 2 = 0 := by omega
    have h2 : (4 * q + 1) % 2 = 1 := by omega
    omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hnot1), decide_eq_false hnot1, zero_add,
    show 2 * (4 * q + 1) / 2 = 4 * q + 1 by omega, show (4 * q + 1) / 2 = 2 * q by omega]
  rw [rippleCarryBits_step_false (by omega)]
  have hnot2 : ¬ (2 ≤ (4 * q + 1) % 2 + (2 * q) % 2) := by
    have h1 : (4 * q + 1) % 2 = 1 := by omega
    have h2 : (2 * q) % 2 = 0 := by omega
    omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hnot2), decide_eq_false hnot2, zero_add,
    show (4 * q + 1) / 2 = 2 * q by omega, show 2 * q / 2 = q by omega]
  ring

private lemma rippleCarryBits_4q3_false (q : ℕ) :
    rippleCarryBits (2 * (4 * q + 3)) (4 * q + 3) false = 2 * syracuseCarryInt (2 * q + 1) := by
  rw [rippleCarryBits_step_false (by omega)]
  have hnot1 : ¬ (2 ≤ (2 * (4 * q + 3)) % 2 + (4 * q + 3) % 2) := by
    have h1 : (2 * (4 * q + 3)) % 2 = 0 := by omega
    have h2 : (4 * q + 3) % 2 = 1 := by omega
    omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hnot1), decide_eq_false hnot1, zero_add,
    show 2 * (4 * q + 3) / 2 = 4 * q + 3 by omega, show (4 * q + 3) / 2 = 2 * q + 1 by omega]
  rw [rippleCarryBits_step_false (by omega)]
  have hle2 : 2 ≤ (4 * q + 3) % 2 + (2 * q + 1) % 2 := by
    have h1 : (4 * q + 3) % 2 = 1 := by omega
    have h2 : (2 * q + 1) % 2 = 1 := by omega
    omega
  rw [ite_eq_left_iff.mpr (fun h => absurd hle2 h), decide_eq_true hle2,
    show (4 * q + 3) / 2 = 2 * q + 1 by omega, show (2 * q + 1) / 2 = q by omega]
  conv_rhs =>
    unfold syracuseCarryInt
    rw [rippleCarryBits_step_true (by omega)]
  have hle3 : 1 ≤ (2 * (2 * q + 1)) % 2 + (2 * q + 1) % 2 := by
    have h1 : (2 * (2 * q + 1)) % 2 = 0 := by omega
    have h2 : (2 * q + 1) % 2 = 1 := by omega
    omega
  rw [ite_eq_left_iff.mpr (fun h => absurd hle3 h), decide_eq_true hle3,
    show 2 * (2 * q + 1) / 2 = 2 * q + 1 by omega, show (2 * q + 1) / 2 = q by omega]

private lemma padicValNat_two_four : padicValNat 2 4 = 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.padicValNat_def]
  have hp0 : (2 ^ 2 : ℕ) ≠ 0 := by decide
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have hge : 3 ≤ multiplicity 2 (2 ^ 2) := by omega
    have hd := (Nat.pow_dvd_iff_le_multiplicity (by decide) hp0).mpr hge
    norm_num at hd
  · exact (Nat.pow_dvd_iff_le_multiplicity (by decide) hp0).mp dvd_rfl

private lemma syracuseCarryInt_4m1_rec (m : ℕ) (hm : m % 2 = 1) :
    syracuseCarryInt (4 * m + 1) = 3 + 4 * syracuseCarryInt m ∧
    padicValNat 2 (3 * (4 * m + 1) + 1) = padicValNat 2 (3 * m + 1) + 2 ∧
    syracuseResidualCarryInt (4 * m + 1) = syracuseResidualCarryInt m := by
  have hm_eq : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
  rcases hm_eq with ⟨q, rfl⟩
  have h3m_eq : 3 * (4 * (2 * q + 1) + 1) + 1 = 4 * (3 * (2 * q + 1) + 1) := by ring
  have hmul2 : ∀ z : ℕ, z ≠ 0 → padicValNat 2 (2 * z) = padicValNat 2 z + 1 := by
    intro z hz
    rw [Nat.padicValNat_def, Nat.padicValNat_def]
    have h2ne1 : (2 : ℕ) ≠ 1 := by decide
    have hmul_ne : 2 * z ≠ 0 := Nat.mul_ne_zero (by decide) hz
    refine le_antisymm ?_ ?_
    · by_contra hgt
      have hge : multiplicity 2 z + 2 ≤ multiplicity 2 (2 * z) := by omega
      have hd : 2 ^ (multiplicity 2 z + 2) ∣ 2 * z :=
        (Nat.pow_dvd_iff_le_multiplicity h2ne1 hmul_ne).mpr hge
      rw [show multiplicity 2 z + 2 = 1 + (multiplicity 2 z + 1) by ring, pow_add, pow_one] at hd
      have hd' : 2 ^ (multiplicity 2 z + 1) ∣ z := (Nat.mul_dvd_mul_iff_left (by decide)).mp hd
      have hmm := (Nat.pow_dvd_iff_le_multiplicity h2ne1 hz).mp hd'
      omega
    · have hd : 2 ^ (multiplicity 2 z + 1) ∣ 2 * z := by
        rw [add_comm, pow_add, pow_one]
        exact Nat.mul_dvd_mul_left 2 ((Nat.pow_dvd_iff_le_multiplicity h2ne1 hz).mpr le_rfl)
      exact (Nat.pow_dvd_iff_le_multiplicity h2ne1 hmul_ne).mp hd
  have hv2 : padicValNat 2 (3 * (4 * (2 * q + 1) + 1) + 1) = padicValNat 2 (3 * (2 * q + 1) + 1) + 2 := by
    rw [h3m_eq, show 4 * (3 * (2 * q + 1) + 1) = 2 * (2 * (3 * (2 * q + 1) + 1)) by ring,
      hmul2 _ (by omega), hmul2 _ (by omega)]
  have hc : syracuseCarryInt (4 * (2 * q + 1) + 1) = 3 + 4 * syracuseCarryInt (2 * q + 1) := by
    unfold syracuseCarryInt
    rw [rippleCarryBits_step_true (by omega)]
    have hle1 : 1 ≤ (2 * (4 * (2 * q + 1) + 1)) % 2 + (4 * (2 * q + 1) + 1) % 2 := by
      have h1 : (2 * (4 * (2 * q + 1) + 1)) % 2 = 0 := by omega
      have h2 : (4 * (2 * q + 1) + 1) % 2 = 1 := by omega
      omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hle1 h), decide_eq_true hle1,
      show 2 * (4 * (2 * q + 1) + 1) / 2 = 4 * (2 * q + 1) + 1 by omega,
      show (4 * (2 * q + 1) + 1) / 2 = 2 * (2 * q + 1) by omega]
    rw [rippleCarryBits_step_true (by omega)]
    have hle2 : 1 ≤ (4 * (2 * q + 1) + 1) % 2 + (2 * (2 * q + 1)) % 2 := by
      have h1 : (4 * (2 * q + 1) + 1) % 2 = 1 := by omega
      have h2 : (2 * (2 * q + 1)) % 2 = 0 := by omega
      omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hle2 h), decide_eq_true hle2,
      show (4 * (2 * q + 1) + 1) / 2 = 2 * (2 * q + 1) by omega,
      show 2 * (2 * q + 1) / 2 = 2 * q + 1 by omega]
    ring
  have hres : syracuseResidualCarryInt (4 * (2 * q + 1) + 1) = syracuseResidualCarryInt (2 * q + 1) := by
    unfold syracuseResidualCarryInt
    rw [hc, hv2, pow_add]
    have hp2 : 2 ^ 2 = 4 := by decide
    rw [hp2, show 3 + 4 * syracuseCarryInt (2 * q + 1) = 4 * syracuseCarryInt (2 * q + 1) + 3 by ring,
      mul_comm (2 ^ padicValNat 2 (3 * (2 * q + 1) + 1)) 4, ← Nat.div_div_eq_div_mul]
    have h4 : (4 * syracuseCarryInt (2 * q + 1) + 3) / 4 = syracuseCarryInt (2 * q + 1) := by omega
    rw [h4]
  exact ⟨hc, hv2, hres⟩

private lemma syracuseResidualCarryInt_8u1 (u : ℕ) :
    syracuseResidualCarryInt (8 * u + 1) = 2 * rippleCarryBits (2 * u) u false := by
  have h3n : 3 * (8 * u + 1) + 1 = 4 * (6 * u + 1) := by ring
  have hv2 : padicValNat 2 (3 * (8 * u + 1) + 1) = 2 := by
    rw [h3n, show 4 * (6 * u + 1) = 2 ^ 2 * (6 * u + 1) by ring, Nat.padicValNat_def]
    have hp0 : 2 ^ 2 * (6 * u + 1) ≠ 0 := by omega
    refine le_antisymm ?_ ?_
    · by_contra hgt
      have hge : 3 ≤ multiplicity 2 (2 ^ 2 * (6 * u + 1)) := by omega
      have hd : 2 ^ 3 ∣ 2 ^ 2 * (6 * u + 1) := (Nat.pow_dvd_iff_le_multiplicity (by decide) hp0).mpr hge
      rw [show (2 ^ 3 : ℕ) = 2 ^ 2 * 2 by decide] at hd
      have h2dvd : 2 ∣ 6 * u + 1 := (Nat.mul_dvd_mul_iff_left (by decide)).mp hd
      omega
    · exact (Nat.pow_dvd_iff_le_multiplicity (by decide) hp0).mp (dvd_mul_right _ _)
  have hc : syracuseCarryInt (8 * u + 1) = 3 + 8 * rippleCarryBits (2 * u) u false := by
    unfold syracuseCarryInt
    rw [rippleCarryBits_step_true (by omega)]
    have hle1 : 1 ≤ (2 * (8 * u + 1)) % 2 + (8 * u + 1) % 2 := by
      have h1 : (2 * (8 * u + 1)) % 2 = 0 := by omega
      have h2 : (8 * u + 1) % 2 = 1 := by omega
      omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hle1 h), decide_eq_true hle1,
      show 2 * (8 * u + 1) / 2 = 8 * u + 1 by omega, show (8 * u + 1) / 2 = 4 * u by omega]
    rw [rippleCarryBits_step_true (by omega)]
    have hle2 : 1 ≤ (8 * u + 1) % 2 + (4 * u) % 2 := by
      have h1 : (8 * u + 1) % 2 = 1 := by omega
      have h2 : (4 * u) % 2 = 0 := by omega
      omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hle2 h), decide_eq_true hle2,
      show (8 * u + 1) / 2 = 4 * u by omega, show 4 * u / 2 = 2 * u by omega]
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · rw [rippleCarryBits_step_true (by omega)]
      have hnot3 : ¬ (1 ≤ (4 * u) % 2 + (2 * u) % 2) := by
        have h1 : (4 * u) % 2 = 0 := by omega
        have h2 : (2 * u) % 2 = 0 := by omega
        omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnot3), decide_eq_false hnot3, zero_add,
        show 4 * u / 2 = 2 * u by omega, show 2 * u / 2 = u by omega]
      ring
  unfold syracuseResidualCarryInt
  rw [hc, hv2]
  omega

private lemma syracuseResidualCarryInt_4q3 (q : ℕ) :
    syracuseResidualCarryInt (4 * q + 3) = syracuseCarryInt (2 * q + 1) := by
  have h3n : 3 * (4 * q + 3) + 1 = 2 * (6 * q + 5) := by ring
  have hv2 : padicValNat 2 (3 * (4 * q + 3) + 1) = 1 := by
    rw [h3n, show (2 * (6 * q + 5)) = 2 ^ 1 * (6 * q + 5) by ring, Nat.padicValNat_def]
    have hp0 : 2 ^ 1 * (6 * q + 5) ≠ 0 := by omega
    refine le_antisymm ?_ ?_
    · by_contra hgt
      have hge : 2 ≤ multiplicity 2 (2 ^ 1 * (6 * q + 5)) := by omega
      have hd : 2 ^ 2 ∣ 2 ^ 1 * (6 * q + 5) := (Nat.pow_dvd_iff_le_multiplicity (by decide) hp0).mpr hge
      rw [show (2 ^ 2 : ℕ) = 2 ^ 1 * 2 by decide] at hd
      have h2dvd : 2 ∣ 6 * q + 5 := (Nat.mul_dvd_mul_iff_left (by decide)).mp hd
      omega
    · exact (Nat.pow_dvd_iff_le_multiplicity (by decide) hp0).mp (dvd_mul_right _ _)
  have hc : syracuseCarryInt (4 * q + 3) = 1 + 2 * syracuseCarryInt (2 * q + 1) := by
    unfold syracuseCarryInt
    rw [rippleCarryBits_step_true (by omega)]
    have hle1 : 1 ≤ (2 * (4 * q + 3)) % 2 + (4 * q + 3) % 2 := by
      have h1 : (2 * (4 * q + 3)) % 2 = 0 := by omega
      have h2 : (4 * q + 3) % 2 = 1 := by omega
      omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hle1 h), decide_eq_true hle1,
      show 2 * (4 * q + 3) / 2 = 4 * q + 3 by omega, show (4 * q + 3) / 2 = 2 * q + 1 by omega]
    rw [rippleCarryBits_step_true (by omega)]
    have hle2 : 1 ≤ (4 * q + 3) % 2 + (2 * q + 1) % 2 := by
      have h1 : (4 * q + 3) % 2 = 1 := by omega
      have h2 : (2 * q + 1) % 2 = 1 := by omega
      omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hle2 h), decide_eq_true hle2,
      show (4 * q + 3) / 2 = 2 * q + 1 by omega, show (2 * q + 1) / 2 = q by omega]
    conv_rhs =>
      rw [rippleCarryBits_step_true (by omega)]
    have hle3 : 1 ≤ (2 * (2 * q + 1)) % 2 + (2 * q + 1) % 2 := by
      have h1 : (2 * (2 * q + 1)) % 2 = 0 := by omega
      have h2 : (2 * q + 1) % 2 = 1 := by omega
      omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hle3 h), decide_eq_true hle3,
      show 2 * (2 * q + 1) / 2 = 2 * q + 1 by omega, show (2 * q + 1) / 2 = q by omega]
  unfold syracuseResidualCarryInt
  rw [hc, hv2]
  omega

private lemma adjOnes2_two_mul (k : ℕ) : adjOnes2 (2 * k) = adjOnes2 k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [adjOnes2_step (by omega)]
    have h4 : (2 * k) % 4 ≠ 3 := by omega
    simp [h4, show 2 * k / 2 = k by omega]

private lemma adjOnes2_4q1 (q : ℕ) : adjOnes2 (4 * q + 1) = adjOnes2 q := by
  rw [adjOnes2_step (by omega)]
  have h4a : (4 * q + 1) % 4 ≠ 3 := by omega
  simp only [h4a, ↓reduceIte, zero_add, show (4 * q + 1) / 2 = 2 * q by omega]
  exact adjOnes2_two_mul q

private lemma adjOnes2_4q3 (q : ℕ) : adjOnes2 (4 * q + 3) = 1 + adjOnes2 (2 * q + 1) := by
  rw [adjOnes2_step (by omega)]
  have h4a : (4 * q + 3) % 4 = 3 := by omega
  simp [h4a, show (4 * q + 3) / 2 = 2 * q + 1 by omega]

private lemma syracuseCarryInt_one : syracuseCarryInt 1 = 3 := by
  unfold syracuseCarryInt
  rw [rippleCarryBits_step_true (by omega)]
  norm_num
  rw [rippleCarryBits_step_true (by omega)]
  norm_num

private lemma syracuseOdd_one : syracuseOdd 1 = 1 := by
  unfold syracuseOdd
  rw [show 3 * 1 + 1 = 4 by decide, padicValNat_two_four]
  decide
private lemma popcount2_syracuseCarryInt_eq_val_add_residual {n : ℕ} (hodd : n % 2 = 1) :
    popcount2 (syracuseCarryInt n) =
      padicValNat 2 (3 * n + 1) + popcount2 (syracuseResidualCarryInt n) := by
  let k := padicValNat 2 (3 * n + 1)
  have hpref := (syracuse_carry_cyclotomic_prefix_decomp hodd).1
  have hdvd : 2 ^ k ∣ syracuseCarryInt n + 1 := (syracuse_carry_cyclotomic_prefix_decomp hodd).2.1
  have hge : 2 ^ k - 1 ≤ syracuseCarryInt n := (syracuse_carry_cyclotomic_prefix_decomp hodd).2.2
  have hsplit := Nat.div_add_mod (syracuseCarryInt n) (2 ^ k)
  have hmod : syracuseCarryInt n % 2 ^ k = 2 ^ k - 1 := by
    rcases hdvd with ⟨t, ht⟩
    have ht1 : 1 ≤ t := by
      by_contra h0
      have : t = 0 := by omega
      rw [this, mul_zero] at ht
      omega
    have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hsy : syracuseCarryInt n = 2 ^ k * (t - 1) + (2 ^ k - 1) := by
      have : 2 ^ k * t = 2 ^ k * (t - 1) + 2 ^ k := by
        calc 2 ^ k * t = 2 ^ k * ((t - 1) + 1) := congrArg (2 ^ k * ·) (by omega)
          _ = 2 ^ k * (t - 1) + 2 ^ k := by ring
      omega
    rw [hsy, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hpop_eq : syracuseCarryInt n = 2 ^ k * syracuseResidualCarryInt n + (2 ^ k - 1) := by
    unfold syracuseResidualCarryInt
    linarith
  have hpop_pow_sub : ∀ j : ℕ, popcount2 (2 ^ j - 1) = j := by
    intro j
    induction j with
    | zero => simp [popcount2_zero]
    | succ j ih =>
      have hp1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
      have hexp : 2 ^ (j + 1) - 1 = 2 * (2 ^ j - 1) + 1 := by rw [pow_succ']; omega
      rw [hexp, popcount2_two_mul_add_one, ih]
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  rw [hpop_eq, popcount2_shift_add_of_lt_two_pow k (syracuseResidualCarryInt n) (2 ^ k - 1) (by omega),
    hpop_pow_sub k]
  ring

private lemma residual_carry_and_rc0_rigidity_aux :
    ∀ u : ℕ,
      ((rippleCarryBits (2 * u) u false = 0 ↔ adjOnes2 u = 0) ∧
        (1 ≤ adjOnes2 u → adjOnes2 u + 1 ≤ popcount2 (rippleCarryBits (2 * u) u false))) ∧
      (u % 2 = 1 →
        (syracuseResidualCarryInt u = 0 ↔ adjOnes2 u = 0) ∧
        (1 ≤ adjOnes2 u → adjOnes2 u + 1 ≤ popcount2 (syracuseResidualCarryInt u)) ∧
        adjOnes2 u + 2 ≤ popcount2 (syracuseCarryInt u)) := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    have hrc0 : (rippleCarryBits (2 * u) u false = 0 ↔ adjOnes2 u = 0) ∧
        (1 ≤ adjOnes2 u → adjOnes2 u + 1 ≤ popcount2 (rippleCarryBits (2 * u) u false)) := by
      rcases eq_or_ne u 0 with rfl | hu0
      · simp
      · rcases Nat.even_or_odd' u with ⟨k, rfl | rfl⟩
        · have hk_lt : k < 2 * k := by omega
          obtain ⟨⟨ih_z, ih_lb⟩, _⟩ := ih k hk_lt
          rw [rippleCarryBits_two_mul_left_false, popcount2_two_mul, adjOnes2_two_mul]
          refine ⟨?_, ih_lb⟩
          constructor <;> intro h
          · exact ih_z.mp (by omega)
          · rw [ih_z.mpr h]
        · rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
          · have hq_lt : q < 2 * (2 * q) + 1 := by omega
            obtain ⟨⟨ih_z, ih_lb⟩, _⟩ := ih q hq_lt
            rw [show 2 * (2 * q) + 1 = 4 * q + 1 by ring,
              rippleCarryBits_4q1_false, adjOnes2_4q1,
              show 4 * rippleCarryBits (2 * q) q false = 2 * (2 * rippleCarryBits (2 * q) q false) by ring,
              popcount2_two_mul, popcount2_two_mul]
            refine ⟨?_, ih_lb⟩
            constructor <;> intro h
            · exact ih_z.mp (by omega)
            · rw [ih_z.mpr h]
          · have hm_lt : 2 * q + 1 < 2 * (2 * q + 1) + 1 := by omega
            obtain ⟨_, ih_m⟩ := ih (2 * q + 1) hm_lt
            obtain ⟨_, _, hsc_m⟩ := ih_m (by omega)
            have heq : 2 * (2 * q + 1) + 1 = 4 * q + 3 := by ring
            rw [heq, rippleCarryBits_4q3_false, popcount2_two_mul, adjOnes2_4q3]
            constructor
            · constructor
              · intro hz
                exfalso
                have hp0 : popcount2 (syracuseCarryInt (2 * q + 1)) = 0 := by
                  have hsc0 : syracuseCarryInt (2 * q + 1) = 0 := by omega
                  rw [hsc0, popcount2_zero]
                omega
              · intro hadj
                exfalso
                omega
            · intro _
              omega
    refine ⟨hrc0, ?_⟩
    intro hu_odd
    rcases Nat.even_or_odd' (u / 2) with ⟨j, hj | hj⟩
    · have hu_eq : u = 4 * j + 1 := by omega
      rcases eq_or_ne j 0 with rfl | hj0
      · have hu1 : u = 1 := by omega
        subst hu1
        have hadj1 : adjOnes2 1 = 0 := by rw [adjOnes2_step (by omega)]; simp
        have hsc1 : syracuseCarryInt 1 = 3 := syracuseCarryInt_one
        have hp3 : popcount2 3 = 2 := by
          rw [show (3 : ℕ) = 2 * 1 + 1 by decide, popcount2_two_mul_add_one,
            show (1 : ℕ) = 2 * 0 + 1 by decide, popcount2_two_mul_add_one, popcount2_zero]
        have hv1 : padicValNat 2 4 = 2 := padicValNat_two_four
        have hres1 : syracuseResidualCarryInt 1 = 0 := by
          unfold syracuseResidualCarryInt
          rw [hsc1, show 3 * 1 + 1 = 4 by decide, hv1]
          decide
        refine ⟨by simp [hres1, hadj1], ?_, ?_⟩
        · intro hadj; rw [hadj1] at hadj; omega
        · rw [hadj1, hsc1, hp3]
      · rcases Nat.even_or_odd' j with ⟨w, rfl | rfl⟩
        · -- u = 8 * w + 1
          have hw_lt : w < u := by omega
          obtain ⟨⟨ih_z, ih_lb⟩, _⟩ := ih w hw_lt
          have hu8 : u = 8 * w + 1 := by omega
          have hadj_eq : adjOnes2 u = adjOnes2 w := by
            rw [hu8, show 8 * w + 1 = 4 * (2 * w) + 1 by ring, adjOnes2_4q1, adjOnes2_two_mul]
          have hres_eq : syracuseResidualCarryInt u = 2 * rippleCarryBits (2 * w) w false := by
            rw [hu8, syracuseResidualCarryInt_8u1]
          have hpop_sc := popcount2_syracuseCarryInt_eq_val_add_residual hu_odd
          have hv_ge2 : padicValNat 2 (3 * u + 1) = 2 := by
            rw [hu8, show 3 * (8 * w + 1) + 1 = 2 ^ 2 * (6 * w + 1) by ring]
            rw [Nat.padicValNat_def]
            have hp0 : 2 ^ 2 * (6 * w + 1) ≠ 0 := by omega
            refine le_antisymm ?_ ?_
            · by_contra hgt
              have hge : 3 ≤ multiplicity 2 (2 ^ 2 * (6 * w + 1)) := by omega
              have hd := (Nat.pow_dvd_iff_le_multiplicity (by decide) hp0).mpr hge
              rw [show (2 ^ 3 : ℕ) = 2 ^ 2 * 2 by decide] at hd
              have h2d := (Nat.mul_dvd_mul_iff_left (by decide)).mp hd
              omega
            · exact (Nat.pow_dvd_iff_le_multiplicity (by decide) hp0).mp (dvd_mul_right _ _)
          rw [hres_eq, hadj_eq, popcount2_two_mul] at *
          refine ⟨?_, ih_lb, ?_⟩
          · constructor <;> intro h
            · exact ih_z.mp (by omega)
            · exact congrArg (2 * ·) (ih_z.mpr h)
          · by_cases hw0 : adjOnes2 w = 0
            · rw [hw0]; omega
            · have := ih_lb (by omega); omega
        · -- u = 4 * (2*w + 1) + 1
          have hm_lt : 2 * w + 1 < u := by omega
          obtain ⟨_, ih_m⟩ := ih (2 * w + 1) hm_lt
          obtain ⟨hres_m, hlb_m, hsc_m⟩ := ih_m (by omega)
          have hu4 : u = 4 * (2 * w + 1) + 1 := by omega
          have hrec := syracuseCarryInt_4m1_rec (2 * w + 1) (by omega)
          have hadj_eq : adjOnes2 u = adjOnes2 (2 * w + 1) := by rw [hu4, adjOnes2_4q1]
          have hres_eq : syracuseResidualCarryInt u = syracuseResidualCarryInt (2 * w + 1) := by
            rw [hu4]; exact hrec.2.2
          have hpop_sc := popcount2_syracuseCarryInt_eq_val_add_residual hu_odd
          have hpop_m := popcount2_syracuseCarryInt_eq_val_add_residual (n := 2 * w + 1) (by omega)
          rw [hu4, hrec.2.1, hrec.2.2] at hpop_sc
          rw [← hu4] at hpop_sc
          rw [hres_eq, hadj_eq]
          refine ⟨hres_m, hlb_m, ?_⟩
          omega
    · -- u = 4 * j + 3 (since u / 2 = 2 * j + 1 and u % 2 = 1)
      have hu_eq : u = 4 * j + 3 := by omega
      have hm_lt : 2 * j + 1 < u := by omega
      obtain ⟨_, ih_m⟩ := ih (2 * j + 1) hm_lt
      obtain ⟨_, _, hsc_m⟩ := ih_m (by omega)
      have hres_eq : syracuseResidualCarryInt u = syracuseCarryInt (2 * j + 1) := by
        rw [hu_eq, syracuseResidualCarryInt_4q3]
      have hadj_eq : adjOnes2 u = 1 + adjOnes2 (2 * j + 1) := by
        rw [hu_eq, adjOnes2_4q3]
      have hpop_sc := popcount2_syracuseCarryInt_eq_val_add_residual hu_odd
      have hv_ge1 : 1 ≤ padicValNat 2 (3 * u + 1) := by
        have hdvd : 2 ^ 1 ∣ 3 * u + 1 := by omega
        rw [Nat.padicValNat_def]
        exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp hdvd
      rw [hres_eq, hadj_eq] at *
      refine ⟨?_, ?_, by omega⟩
      · constructor
        · intro hz
          exfalso
          have hp0 : popcount2 (syracuseCarryInt (2 * j + 1)) = 0 := by rw [hz, popcount2_zero]
          omega
        · intro h
          exfalso
          omega
      · intro _
        omega

/-- **Theorem 8 (Residual Carry Fibbinary & Paired-Run Rigidity):**
For every odd integer `n`:
1. `syracuseResidualCarryPoly n = 0 ↔ syracuseResidualCarryInt n = 0 ↔ adjOnes2 n = 0`;
2. `(syracuseResidualCarryPoly n).eval 1 ≠ 1` (impossible isolated bit);
3. Whenever `1 ≤ adjOnes2 n`, `(adjOnes2 n : ℤ) + 1 ≤ (syracuseResidualCarryPoly n).eval 1`. -/
theorem residual_carry_fibbinary_and_paired_run_rigidity {n : ℕ} (hodd : n % 2 = 1) :
    (syracuseResidualCarryPoly n = 0 ↔ adjOnes2 n = 0) ∧
    (syracuseResidualCarryInt n = 0 ↔ adjOnes2 n = 0) ∧
    ((syracuseResidualCarryPoly n).eval 1 ≠ 1) ∧
    (1 ≤ adjOnes2 n → (adjOnes2 n : ℤ) + 1 ≤ (syracuseResidualCarryPoly n).eval 1) := by
  obtain ⟨_, hmain⟩ := residual_carry_and_rc0_rigidity_aux n
  obtain ⟨hzero, hlb⟩ := hmain hodd
  have hev1 : (syracuseResidualCarryPoly n).eval 1 = (popcount2 (syracuseResidualCarryInt n) : ℤ) := by
    unfold syracuseResidualCarryPoly
    exact (binPoly_coeff_zero_or_one_and_evals (syracuseResidualCarryInt n)).2.2.1
  have hpoly_zero : syracuseResidualCarryPoly n = 0 ↔ syracuseResidualCarryInt n = 0 := by
    unfold syracuseResidualCarryPoly
    constructor
    · intro h0
      have h2 := congrArg (Polynomial.eval 2) h0
      rw [(binPoly_coeff_zero_or_one_and_evals (syracuseResidualCarryInt n)).2.1, eval_zero] at h2
      exact Nat.cast_eq_zero.mp h2
    · intro h0
      rw [h0, binPoly_zero]
  have hne : (syracuseResidualCarryPoly n).eval 1 ≠ 1 := by
    rw [hev1]
    by_cases ha : adjOnes2 n = 0
    · have hr0 : syracuseResidualCarryInt n = 0 := hzero.mpr ha
      rw [hr0, popcount2_zero]
      norm_num
    · have hge := hlb.1 (by omega)
      have hgeZ : (2 : ℤ) ≤ (popcount2 (syracuseResidualCarryInt n) : ℤ) := by
        exact_mod_cast (by omega : 2 ≤ popcount2 (syracuseResidualCarryInt n))
      linarith
  have hlbZ : 1 ≤ adjOnes2 n → (adjOnes2 n : ℤ) + 1 ≤ (syracuseResidualCarryPoly n).eval 1 := by
    intro ha
    rw [hev1]
    have hge := hlb.1 ha
    exact_mod_cast hge
  exact ⟨hpoly_zero.trans hzero, hzero, hne, hlbZ⟩

private lemma two_pow_partHalving_mul_orbit_lt_of_ge_three (x : ℕ → ℕ)
    (hge3 : ∀ t, 3 ≤ x t) (hstep : ∀ t, x (t + 1) = syracuseOdd (x t)) :
    ∀ t : ℕ, 1 ≤ t →
      2 ^ (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)) * x t < 4 ^ t * x 0 := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    have hstep_eq : 2 ^ padicValNat 2 (3 * x t + 1) * x (t + 1) = 3 * x t + 1 := by
      rw [hstep t]
      unfold syracuseOdd
      refine Nat.mul_div_cancel' ?_
      rw [Nat.padicValNat_def]
      exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr le_rfl
    have hxt3 : 3 ≤ x t := hge3 t
    have hstep_lt : 2 ^ padicValNat 2 (3 * x t + 1) * x (t + 1) < 4 * x t := by omega
    rw [Finset.sum_range_succ, pow_add, mul_assoc, hstep_eq]
    rcases eq_or_ne t 0 with rfl | ht0
    · simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul]
      rw [pow_one, ← hstep_eq]
      exact hstep_lt
    · have ih' := ih (by omega)
      have hpow_pos : 1 ≤ 2 ^ (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)) :=
        Nat.one_le_pow _ _ (by decide)
      calc 2 ^ (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)) * (3 * x t + 1)
          = 2 ^ (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)) *
              (2 ^ padicValNat 2 (3 * x t + 1) * x (t + 1)) := by rw [hstep_eq]
        _ < 2 ^ (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)) * (4 * x t) :=
            Nat.mul_lt_mul_of_pos_left hstep_lt hpow_pos
        _ = 4 * (2 ^ (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)) * x t) := by ring
        _ < 4 * (4 ^ t * x 0) := Nat.mul_lt_mul_of_pos_left ih' (by decide)
        _ = 4 ^ (t + 1) * x 0 := by rw [pow_succ']; ring

/-- **Theorem 9 (Cycle Residual-Carry Exclusion & Convergent Spectral Pinch):**
Along any `m`-step odd Syracuse cycle (`1 ≤ m`, `x m = x 0`, `S := ∑_{j<m} v_2(3 x_j + 1)`):
1. **Exact Cycle Residual Conservation:** `∑_{t<m} s_2(x_t) + m = S + ∑_{t<m} s_2(R_{x_t})`.
2. **Unconditional Non-Trivial Fibbinary & Sub-Unit Residual Cycle Exclusion (`1 < x 0`):**
   Every state satisfies `3 ≤ x_t`, `S < 2 * m`, `m + 1 ≤ ∑_{t<m} s_2(R_{x_t})`, and
   `¬ (∀ t < m, adjOnes2 (x_t) = 0)`.
3. **Minimal-Cycle Hamming–Residual Divergence (`Set.InjOn x (range m)`, `L_2(x_t) ≤ L`, `1 < x 0`):**
   `(K + 1) * (m - ∑_{j≤K} C(L, j)) ≤ (S - m) + ∑_{t<m} s_2(R_{x_t})`.
4. **Universal Spectral–Diophantine Convergent Bit-Length Pinch (`3^m < 2^S`, `ρ^S = (ρ+1)^m`):**
   `∃ t < m, (S - m) * (ρ - 1) * ρ^{S-1} ≤ (2^S - 3^m) * (ρ^{L_2(3 x_t + 1)} - 1)`. -/
theorem cycle_residual_carry_exclusion_and_spectral_pinch (m : ℕ) (hm : 1 ≤ m)
    (x : ℕ → ℕ) (hodd : ∀ t, x t % 2 = 1)
    (hstep : ∀ t, x (t + 1) = syracuseOdd (x t)) (hper : x m = x 0) :
    let S := ∑ j ∈ Finset.range m, padicValNat 2 (3 * x j + 1)
    (∑ t ∈ Finset.range m, popcount2 (x t) + m =
      S + ∑ t ∈ Finset.range m, popcount2 (syracuseResidualCarryInt (x t))) ∧
    (1 < x 0 →
      (∀ t < m, 3 ≤ x t) ∧
      S < 2 * m ∧
      m + 1 ≤ ∑ t ∈ Finset.range m, popcount2 (syracuseResidualCarryInt (x t)) ∧
      ¬ (∀ t < m, adjOnes2 (x t) = 0)) ∧
    (∀ L K : ℕ, Set.InjOn x (Finset.range m) → (∀ t < m, bitLength2 (x t) ≤ L) →
      (K + 1) * (m - ∑ j ∈ Finset.range (K + 1), L.choose j) ≤
        (S - m) + ∑ t ∈ Finset.range m, popcount2 (syracuseResidualCarryInt (x t))) ∧
    (∀ ρ : ℝ, 3 ^ m < 2 ^ S → 1 < ρ → ρ < 2 → ρ ^ S = (ρ + 1) ^ m →
      ∃ t ∈ Finset.range m,
        ((S - m : ℕ) : ℝ) * (ρ - 1) * ρ ^ (S - 1) ≤
          ((2 : ℝ) ^ S - (3 : ℝ) ^ m) * (ρ ^ bitLength2 (3 * x t + 1) - 1)) := by
  intro S
  have hstep_pt : ∀ t : ℕ,
      2 * popcount2 (x t) + 1 =
        popcount2 (x (t + 1)) + padicValNat 2 (3 * x t + 1) + popcount2 (syracuseResidualCarryInt (x t)) := by
    intro t
    obtain ⟨hid, _, _⟩ := syracuse_frey_carry_curve_identity_and_unique (hodd t)
    have hev1 := congrArg (Polynomial.eval 1) hid
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat, one_pow] at hev1
    have hxt1 := (binPoly_coeff_zero_or_one_and_evals (x t)).2.2.1
    have hxn1 := (binPoly_coeff_zero_or_one_and_evals (x (t + 1))).2.2.1
    have hqc1 := (binPoly_coeff_zero_or_one_and_evals (syracuseCarryInt (x t))).2.2.1
    change (syracuseCarryPoly (x t)).eval 1 = (popcount2 (syracuseCarryInt (x t)) : ℤ) at hqc1
    rw [← hstep t] at hev1
    rw [hxt1, hxn1, hqc1] at hev1
    have hpop_c := popcount2_syracuseCarryInt_eq_val_add_residual (hodd t)
    omega
  have hstep_sum :
      ∑ t ∈ Finset.range m, (2 * popcount2 (x t) + 1) =
        ∑ t ∈ Finset.range m,
          (popcount2 (x (t + 1)) + padicValNat 2 (3 * x t + 1) +
            popcount2 (syracuseResidualCarryInt (x t))) := by
    refine Finset.sum_congr rfl ?_
    intro t _
    exact hstep_pt t
  have hshift : ∑ t ∈ Finset.range m, popcount2 (x (t + 1)) =
      ∑ t ∈ Finset.range m, popcount2 (x t) := by
    have h1 := Finset.sum_range_succ' (fun t => popcount2 (x t)) m
    have h2 := Finset.sum_range_succ (fun t => popcount2 (x t)) m
    rw [hper] at h2
    omega
  have hcons_all : ∑ t ∈ Finset.range m, popcount2 (x t) + m =
      S + ∑ t ∈ Finset.range m, popcount2 (syracuseResidualCarryInt (x t)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hshift] at hstep_sum
    have h2sum : ∑ t ∈ Finset.range m, 2 * popcount2 (x t) =
        2 * ∑ t ∈ Finset.range m, popcount2 (x t) := (Finset.mul_sum _ _ _).symm
    have h1sum : ∑ _t ∈ Finset.range m, (1 : ℕ) = m := by simp
    dsimp [S]
    rw [h2sum, h1sum] at hstep_sum
    omega
  refine ⟨hcons_all, ?_, ?_, ?_⟩
  · intro hx0_gt1
    have hx_ge3_lt : ∀ r : ℕ, r < m → 3 ≤ x r := by
      intro r hrm
      have hrodd := hodd r
      by_contra hlt
      have hr1 : x r = 1 := by omega
      have hsyr1 : syracuseOdd 1 = 1 := syracuseOdd_one
      have hreach : ∀ u : ℕ, x (r + u) = 1 := by
        intro u
        induction u with
        | zero => simpa using hr1
        | succ u ih => rw [← add_assoc, hstep (r + u), ih, hsyr1]
      have hm1 : x m = 1 := by
        rw [show m = r + (m - r) by omega]
        exact hreach (m - r)
      rw [hper] at hm1
      omega
    have hper_all : ∀ u : ℕ, x (u + m) = x u := by
      intro u
      induction u with
      | zero => simpa using hper
      | succ u ih =>
        rw [show u + 1 + m = (u + m) + 1 by ring, hstep (u + m), ih, ← hstep u]
    have hx_ge3 : ∀ t : ℕ, 3 ≤ x t := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t ih =>
        by_cases htm : t < m
        · exact hx_ge3_lt t htm
        · have hsub_lt : t - m < t := by omega
          have heq : x t = x (t - m) := by
            simpa [show t - m + m = t by omega] using hper_all (t - m)
          rw [heq]
          exact ih (t - m) hsub_lt
    have hlt_4m : 2 ^ S * x m < 4 ^ m * x 0 :=
      two_pow_partHalving_mul_orbit_lt_of_ge_three x hx_ge3 hstep m hm
    rw [hper] at hlt_4m
    have hx0_pos : 0 < x 0 := by omega
    have hpow_lt : 2 ^ S < 4 ^ m := Nat.lt_of_mul_lt_mul_right hlt_4m
    have h4eq : 4 ^ m = 2 ^ (2 * m) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    rw [h4eq] at hpow_lt
    have hS_lt : S < 2 * m := by
      by_contra hle
      have h2m_le : 2 ^ (2 * m) ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hpop_ge2 : ∀ t ∈ Finset.range m, 2 ≤ popcount2 (x t) := by
      intro t _
      have h3 := hx_ge3 t
      have ho := hodd t
      rcases Nat.even_or_odd' (x t / 2) with ⟨q, hq | hq⟩
      · have hx_eq : x t = 2 * (2 * q) + 1 := by omega
        have hq0 : q ≠ 0 := by omega
        rw [hx_eq, popcount2_two_mul_add_one, popcount2_two_mul]
        have hpq := popcount2_pos_of_ne_zero hq0
        omega
      · have hx_eq : x t = 2 * (2 * q + 1) + 1 := by omega
        rw [hx_eq, popcount2_two_mul_add_one, popcount2_two_mul_add_one]
        omega
    have hsum_ge2m : 2 * m ≤ ∑ t ∈ Finset.range m, popcount2 (x t) := by
      calc 2 * m = ∑ _t ∈ Finset.range m, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ t ∈ Finset.range m, popcount2 (x t) := Finset.sum_le_sum hpop_ge2
    have hres_ge : m + 1 ≤ ∑ t ∈ Finset.range m, popcount2 (syracuseResidualCarryInt (x t)) := by
      omega
    have hnot_fib : ¬ (∀ t < m, adjOnes2 (x t) = 0) := by
      intro hfib
      have hsum0 : ∑ t ∈ Finset.range m, popcount2 (syracuseResidualCarryInt (x t)) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro t ht
        have hr0 := ((residual_carry_fibbinary_and_paired_run_rigidity (hodd t)).2.1).mpr
          (hfib t (Finset.mem_range.mp ht))
        rw [hr0, popcount2_zero]
      omega
    exact ⟨fun t _ => hx_ge3 t, hS_lt, hres_ge, hnot_fib⟩
  · intro L K hinj hlen
    have hpinch := injective_cycle_hamming_carry_pinch x m L K hodd hstep hper hinj hlen
    have hk_le : m ≤ S := by
      have hpt : ∀ j ∈ Finset.range m, 1 ≤ padicValNat 2 (3 * x j + 1) := by
        intro j _
        have hj := hodd j
        have hdvd : 2 ^ 1 ∣ 3 * x j + 1 := by omega
        rw [Nat.padicValNat_def]
        exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp hdvd
      have hsum := Finset.sum_le_sum hpt
      simpa [S] using hsum
    omega
  · intro ρ hgt hρ1 hρ2 hρ
    have hbez := (bezout_adjoint_and_perron_frobenius_gap_bounds).2 hm hgt hρ1 hρ2 hρ
    obtain ⟨hgap_eq, hgap_lo, _⟩ := hbez
    obtain ⟨_, _, _, hpeak⟩ := perron_frobenius_gibbs_carry_expectation_and_peak m hm x hodd hstep hper hρ1 hρ2 hρ
    rcases hpeak with ⟨t, ht, hpeak_t⟩
    refine ⟨t, ht, ?_⟩
    have h2r_pos : 0 < 2 - ρ := by linarith
    have hA_pos : 0 < Polynomial.aeval ρ (bezoutAdjointPoly S m) := by
      have hD_pos : (0 : ℝ) < (2 : ℝ) ^ S - (3 : ℝ) ^ m := by
        have hZ : ((3 ^ m : ℕ) : ℝ) < ((2 ^ S : ℕ) : ℝ) := by exact_mod_cast hgt
        push_cast at hZ; linarith
      nlinarith
    have hmul_peak : (ρ - 1) * Polynomial.aeval ρ (bezoutAdjointPoly S m) ≤
        ((2 - ρ) * Polynomial.aeval ρ (bezoutAdjointPoly S m)) * (ρ ^ bitLength2 (3 * x t + 1) - 1) := by
      calc (ρ - 1) * Polynomial.aeval ρ (bezoutAdjointPoly S m)
          ≤ ((2 - ρ) * (ρ ^ bitLength2 (3 * x t + 1) - 1)) *
              Polynomial.aeval ρ (bezoutAdjointPoly S m) :=
            mul_le_mul_of_nonneg_right hpeak_t (le_of_lt hA_pos)
        _ = ((2 - ρ) * Polynomial.aeval ρ (bezoutAdjointPoly S m)) *
              (ρ ^ bitLength2 (3 * x t + 1) - 1) := by ring
    rw [hgap_eq] at hmul_peak
    have hmul_lo : ((S - m : ℕ) : ℝ) * (ρ - 1) * ρ ^ (S - 1) ≤
        (ρ - 1) * Polynomial.aeval ρ (bezoutAdjointPoly S m) := by
      calc ((S - m : ℕ) : ℝ) * (ρ - 1) * ρ ^ (S - 1)
          = (ρ - 1) * (((S - m : ℕ) : ℝ) * ρ ^ (S - 1)) := by ring
        _ ≤ (ρ - 1) * Polynomial.aeval ρ (bezoutAdjointPoly S m) :=
            mul_le_mul_of_nonneg_left hgap_lo (by linarith)
    exact le_trans hmul_lo hmul_peak

end InvariantFilterSoundness
