/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Complex.Norm
import CollatzAnalytic.MultiPrimeTransferExclusion

/-!
# Skew-Product Mod-`q` Trace, Diamond Phase Contraction & `DE-0133` Base (`Track 56C` Part 1)

Establishes foundational theorems supporting `MultiPrimeCyclicShiftDivisibilitySieveCore` (`#388`):

1. **Cyclic-Rotation Invariance of `(2, q)`-Adic Transfer Matrices (`cyclic_rotation_blockTransferMat_eq_one`):**
   Uses `blockTransferMat_append` and `Matrix.mul_eq_one_comm` to prove that `blockTransferMat q w = 1`
   is strictly invariant under arbitrary cyclic shifts `rotateWordLeft r w`.
2. **Universal `01`/`10` Interior Diamond Non-Degeneracy (`diamond_interior_drift_diff`):**
   Exact identity
   `shortcutWordDrift (w₁ ++ [false, true] ++ w₂) = shortcutWordDrift (w₁ ++ [true, false] ++ w₂) + 3 ^ shortcutOnes w₂ * 2 ^ w₁.length`,
   ensuring `(3 ^ shortcutOnes w₂ * 2 ^ w₁.length : ZMod q) ≠ 0` for every prime `q ≥ 5`.
3. **Exact Character-Phase Contraction (`diamond_phase_norm_le_two_cos`):**
   Proves `‖exp(2π i u / q) + exp(4π i u / q)‖ = 2 * |cos(π u / q)| ≤ 2 * cos(π / q) < 2`
   uniformly across all `q ≥ 3` and nonzero residues `1 ≤ u ≤ q - 1`.
4. **Universal `DE-0133` Parseval / Cauchy-Schwarz Collision Floor & `7153 = 23 * 311` Check.**
-/

namespace CollatzAnalytic.SkewProductModQTraceAndDiamondPhaseBase

open scoped BigOperators Classical
open Real Complex
open CollatzLean
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.MultiPrimeTransferExclusion

/-! ## 1. Cyclic-Rotation Invariance of `blockTransferMat` -/

/-- Matrix swap invariance for `blockTransferMat` across list concatenation. -/
private lemma blockTransferMat_upper_comm (q : ℕ) [Fact q.Prime] (_hq3 : 3 ≤ q)
    (w₁ w₂ : List Bool) :
    blockTransferMat q w₂ * blockTransferMat q w₁ = 1 ↔
      blockTransferMat q w₁ * blockTransferMat q w₂ = 1 := by
  let a₁ := (3 : ZMod q) ^ shortcutOnes w₁ * ((2 : ZMod q) ^ w₁.length)⁻¹
  let b₁ := (shortcutWordDrift w₁ : ZMod q) * ((2 : ZMod q) ^ w₁.length)⁻¹
  let a₂ := (3 : ZMod q) ^ shortcutOnes w₂ * ((2 : ZMod q) ^ w₂.length)⁻¹
  let b₂ := (shortcutWordDrift w₂ : ZMod q) * ((2 : ZMod q) ^ w₂.length)⁻¹
  have hm_eq : ∀ (x₁ y₁ x₂ y₂ : ZMod q),
      (Matrix.of fun i j : Fin 2 => match i, j with | 0, 0 => x₁ | 0, 1 => y₁ | 1, 0 => 0 | 1, 1 => 1) *
      (Matrix.of fun i j : Fin 2 => match i, j with | 0, 0 => x₂ | 0, 1 => y₂ | 1, 0 => 0 | 1, 1 => 1) = 1 ↔
      x₁ * x₂ = 1 ∧ x₁ * y₂ + y₁ = 0 := by
    intro x₁ y₁ x₂ y₂
    constructor
    · intro h
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod q) => M 0 0) h
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod q) => M 0 1) h
      simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h00 h01
      exact ⟨by simpa using h00, by simpa using h01⟩
    · rintro ⟨h00, h01⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.one_apply]
      · simpa using h00
      · simpa using h01
      · simp
      · simp
  change (Matrix.of fun i j : Fin 2 => match i, j with | 0, 0 => a₂ | 0, 1 => b₂ | 1, 0 => 0 | 1, 1 => 1) *
      (Matrix.of fun i j : Fin 2 => match i, j with | 0, 0 => a₁ | 0, 1 => b₁ | 1, 0 => 0 | 1, 1 => 1) = 1 ↔
    (Matrix.of fun i j : Fin 2 => match i, j with | 0, 0 => a₁ | 0, 1 => b₁ | 1, 0 => 0 | 1, 1 => 1) *
      (Matrix.of fun i j : Fin 2 => match i, j with | 0, 0 => a₂ | 0, 1 => b₂ | 1, 0 => 0 | 1, 1 => 1) = 1
  rw [hm_eq a₂ b₂ a₁ b₁, hm_eq a₁ b₁ a₂ b₂]
  constructor <;> rintro ⟨ha, hb⟩
  · refine ⟨by rwa [mul_comm], ?_⟩
    calc a₁ * b₂ + b₁ = a₁ * (b₂ + a₂ * b₁) - (a₁ * a₂ - 1) * b₁ := by ring
      _ = a₁ * 0 - (1 - 1) * b₁ := by rw [add_comm b₂ (a₂ * b₁), hb, mul_comm a₁ a₂, ha]
      _ = 0 := by ring
  · refine ⟨by rwa [mul_comm], ?_⟩
    calc a₂ * b₁ + b₂ = a₂ * (b₁ + a₁ * b₂) - (a₂ * a₁ - 1) * b₂ := by ring
      _ = a₂ * 0 - (1 - 1) * b₂ := by rw [add_comm b₁ (a₁ * b₂), hb, mul_comm a₂ a₁, ha]
      _ = 0 := by ring

lemma blockTransferMat_append_eq_one_comm (q : ℕ) [Fact q.Prime] (hq3 : 3 ≤ q)
    (w₁ w₂ : List Bool) :
    blockTransferMat q (w₁ ++ w₂) = 1 ↔ blockTransferMat q (w₂ ++ w₁) = 1 := by
  rw [blockTransferMat_append q hq3 w₁ w₂, blockTransferMat_append q hq3 w₂ w₁]
  exact blockTransferMat_upper_comm q hq3 w₁ w₂

/-- Single left cyclic shift invariance `blockTransferMat q (rotateWordLeft1 w) = 1 ↔ blockTransferMat q w = 1`. -/
lemma blockTransferMat_rotateWordLeft1_eq_one (q : ℕ) [Fact q.Prime] (hq3 : 3 ≤ q)
    (w : List Bool) :
    blockTransferMat q (rotateWordLeft1 w) = 1 ↔ blockTransferMat q w = 1 := by
  cases w with
  | nil => simp [rotateWordLeft1]
  | cons b bs =>
    have hsplit : b :: bs = [b] ++ bs := rfl
    have hrot : rotateWordLeft1 (b :: bs) = bs ++ [b] := rfl
    rw [hrot, hsplit]
    exact (blockTransferMat_append_eq_one_comm q hq3 [b] bs).symm

/-- Universal cyclic-rotation invariance: every cyclic shift `rotateWordLeft r w` of an integer
cycle word (`cycleDen w ∣ shortcutWordDrift w`, `q ∣ cycleDen w`, `q ≥ 5` prime) obeys
`blockTransferMat q (rotateWordLeft r w) = 1`. -/
theorem cyclic_rotation_blockTransferMat_eq_one (q : ℕ) [Fact q.Prime] (hq5 : 5 ≤ q)
    (w : List Bool) (hlt : 3 ^ shortcutOnes w < 2 ^ w.length)
    (hqD : q ∣ cycleDen w) (hdvd : cycleDen w ∣ shortcutWordDrift w) (r : ℕ) :
    blockTransferMat q (rotateWordLeft r w) = 1 := by
  have hrot_aux : ∀ (r : ℕ) (u : List Bool), blockTransferMat q u = 1 →
      blockTransferMat q (rotateWordLeft r u) = 1 := by
    intro r
    induction r with
    | zero => intro u hu; simpa [rotateWordLeft] using hu
    | succ r ih =>
      intro u hu
      rw [rotateWordLeft]
      exact ih (rotateWordLeft1 u) ((blockTransferMat_rotateWordLeft1_eq_one q (by omega) u).mpr hu)
  exact hrot_aux r w (cycle_implies_blockTransferMat_eq_one q hq5 w hlt hqD hdvd)

/-! ## 2. Universal `01`/`10` Interior Diamond Non-Degeneracy -/

private lemma shortcutWordDrift_false_true : shortcutWordDrift [false, true] = 2 := by decide
private lemma shortcutWordDrift_true_false : shortcutWordDrift [true, false] = 1 := by decide
private lemma shortcutOnes_false_true : shortcutOnes [false, true] = 1 := by decide
private lemma shortcutOnes_true_false : shortcutOnes [true, false] = 1 := by decide

/-- Exact universal interior `[false, true]` vs `[true, false]` diamond drift gap:
`shortcutWordDrift (w₁ ++ [false, true] ++ w₂) = shortcutWordDrift (w₁ ++ [true, false] ++ w₂) + 3 ^ shortcutOnes w₂ * 2 ^ w₁.length`. -/
theorem diamond_interior_drift_diff (w₁ w₂ : List Bool) :
    shortcutWordDrift (w₁ ++ [false, true] ++ w₂) =
      shortcutWordDrift (w₁ ++ [true, false] ++ w₂) +
        3 ^ shortcutOnes w₂ * 2 ^ w₁.length := by
  conv_lhs =>
    rw [List.append_assoc, shortcutWordDrift_append, shortcutWordDrift_append [false, true] w₂]
  conv_rhs =>
    rw [List.append_assoc, shortcutWordDrift_append, shortcutWordDrift_append [true, false] w₂]
  have hone1 : shortcutOnes ([false, true] ++ w₂) = 1 + shortcutOnes w₂ := by
    rw [shortcutOnes_append, shortcutOnes_false_true]
  have hone2 : shortcutOnes ([true, false] ++ w₂) = 1 + shortcutOnes w₂ := by
    rw [shortcutOnes_append, shortcutOnes_true_false]
  rw [hone1, hone2, shortcutWordDrift_false_true, shortcutWordDrift_true_false]
  simp only [List.length_cons, List.length_nil]
  ring

/-- For every prime `q ≥ 5`, every interior `01`/`10` diamond shift difference
`(3 : ZMod q) ^ a * (2 : ZMod q) ^ t` is nonzero modulo `q`. -/
theorem diamond_interior_shift_ne_zero (q : ℕ) [Fact q.Prime] (hq5 : 5 ≤ q) (a t : ℕ) :
    (3 : ZMod q) ^ a * (2 : ZMod q) ^ t ≠ 0 := by
  have h3 : (3 : ZMod q) ≠ 0 := by
    intro hz
    have hd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide) hd
    omega
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide) hd
    omega
  exact mul_ne_zero (pow_ne_zero a h3) (pow_ne_zero t h2)

/-! ## 3. Exact Character-Phase Contraction `‖e(u/q) + e(2u/q)‖ ≤ 2 cos(π/q) < 2` -/

/-- Exact trigonometric diamond phase contraction:
for any `q ≥ 3` and nonzero residue `1 ≤ u ≤ q - 1`,
`‖exp(2π i u / q) + exp(4π i u / q)‖ = 2 * |cos(π u / q)| ≤ 2 * cos(π / q) < 2`. -/
theorem diamond_phase_norm_le_two_cos {q u : ℕ} (hq : 3 ≤ q) (hu1 : 1 ≤ u) (huq : u ≤ q - 1) :
    let e1 : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((u : ℂ) / (q : ℂ)))
    let e2 : ℂ := Complex.exp (4 * Real.pi * Complex.I * ((u : ℂ) / (q : ℂ)))
    ‖e1 + e2‖ = 2 * |Real.cos (Real.pi * (u : ℝ) / (q : ℝ))| ∧
    ‖e1 + e2‖ ≤ 2 * Real.cos (Real.pi / (q : ℝ)) ∧
    2 * Real.cos (Real.pi / (q : ℝ)) < 2 := by
  intro e1 e2
  let θ : ℝ := Real.pi * (u : ℝ) / (q : ℝ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ge3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hu1_r : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
  have huq_r : (u : ℝ) ≤ (q : ℝ) - 1 := by
    have : ((u : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := Nat.cast_le.mpr huq
    rwa [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at this
  have he1 : e1 = Complex.exp (↑(2 * θ) * Complex.I) := by
    dsimp [e1, θ]; congr 1; push_cast; ring
  have he2 : e2 = Complex.exp (↑(4 * θ) * Complex.I) := by
    dsimp [e2, θ]; congr 1; push_cast; ring
  have hfac : e1 + e2 = Complex.exp (↑(3 * θ) * Complex.I) *
      (Complex.exp (↑θ * Complex.I) + Complex.exp (-(↑θ * Complex.I))) := by
    rw [he1, he2, mul_add, ← Complex.exp_add, ← Complex.exp_add,
      show ↑(3 * θ) * Complex.I + ↑θ * Complex.I = ↑(4 * θ) * Complex.I by push_cast; ring,
      show ↑(3 * θ) * Complex.I + -(↑θ * Complex.I) = ↑(2 * θ) * Complex.I by push_cast; ring,
      add_comm]
  have hcos_id : Complex.exp (↑θ * Complex.I) + Complex.exp (-(↑θ * Complex.I)) =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
    have hcr : Complex.cos (↑θ : ℂ) = ((Real.cos θ : ℝ) : ℂ) := (Complex.ofReal_cos θ).symm
    have hc : 2 * Complex.cos (↑θ : ℂ) = Complex.exp (↑θ * Complex.I) + Complex.exp (-(↑θ * Complex.I)) := by
      rw [Complex.cos, ← neg_mul]; ring
    calc Complex.exp (↑θ * Complex.I) + Complex.exp (-(↑θ * Complex.I))
        = 2 * Complex.cos (↑θ : ℂ) := hc.symm
      _ = ((2 * Real.cos θ : ℝ) : ℂ) := by rw [hcr]; push_cast; ring
  have hnorm_eq : ‖e1 + e2‖ = 2 * |Real.cos θ| := by
    rw [hfac, hcos_id, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hpi_q_pos : 0 < Real.pi / (q : ℝ) := div_pos Real.pi_pos hq_pos
  have hpi_q_le : Real.pi / (q : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith only [hq_ge3])
  have hθ_lo : Real.pi / (q : ℝ) ≤ θ := by
    dsimp [θ]; rw [div_le_div_iff_of_pos_right hq_pos]
    exact le_mul_of_one_le_right Real.pi_pos.le hu1_r
  have hθ_hi : θ ≤ Real.pi - Real.pi / (q : ℝ) := by
    dsimp [θ]
    have heq : Real.pi - Real.pi / (q : ℝ) = Real.pi * ((q : ℝ) - 1) / (q : ℝ) := by
      field_simp [hq_pos.ne']
    rw [heq, div_le_div_iff_of_pos_right hq_pos]
    exact mul_le_mul_of_nonneg_left huq_r Real.pi_pos.le
  have hcos_hi : Real.cos θ ≤ Real.cos (Real.pi / (q : ℝ)) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨hpi_q_pos.le, hpi_q_le.trans (by linarith only [Real.pi_pos])⟩
      ⟨hpi_q_pos.le.trans hθ_lo, hθ_hi.trans (by linarith only [hpi_q_pos])⟩
      hθ_lo
  have hcos_lo : -Real.cos (Real.pi / (q : ℝ)) ≤ Real.cos θ := by
    have hanti := Real.strictAntiOn_cos.antitoneOn
      ⟨hpi_q_pos.le.trans hθ_lo, hθ_hi.trans (by linarith only [hpi_q_pos])⟩
      ⟨by linarith only [hpi_q_le, Real.pi_pos], by linarith only [hpi_q_pos]⟩
      hθ_hi
    rwa [Real.cos_pi_sub] at hanti
  have habs_cos : |Real.cos θ| ≤ Real.cos (Real.pi / (q : ℝ)) :=
    abs_le.mpr ⟨hcos_lo, hcos_hi⟩
  have hcos_lt_1 : Real.cos (Real.pi / (q : ℝ)) < 1 := by
    have hlt := Real.strictAntiOn_cos
      ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hpi_q_pos.le, hpi_q_le.trans (by linarith only [Real.pi_pos])⟩
      hpi_q_pos
    simpa [Real.cos_zero] using hlt
  refine ⟨hnorm_eq, ?_, by linarith only [hcos_lt_1]⟩
  rw [hnorm_eq]; linarith only [habs_cos]

/-! ## 4. Exact `7153 = 23 * 311` Identity & `DE-0133` Parseval Collision Floor -/

theorem exact_19_12_mod_7153_factorisation :
    3 ^ 12 - 2 ^ 19 = 7153 ∧
    7153 = 23 * 311 ∧
    Nat.Prime 23 ∧ Nat.Prime 311 ∧
    23 ∣ (3 ^ 12 - 2 ^ 19) ∧
    (2 : ZMod 23) ^ 19 = (3 : ZMod 23) ^ 12 := by
  decide +kernel

/-- Universal `DE-0133` Cauchy-Schwarz / Parseval collision floor modulo `q`:
for any `q ≥ 1` and residue counts `c : Fin q → ℝ`, `(∑ r, c r)^2 ≤ q * ∑ r, (c r)^2`. -/
theorem cauchy_schwarz_mod_q_collision_floor (q : ℕ) (c : Fin q → ℝ) :
    (∑ r : Fin q, c r) ^ 2 ≤ (q : ℝ) * ∑ r : Fin q, (c r) ^ 2 := by
  have hsq : 0 ≤ ∑ r : Fin q, ∑ s : Fin q, (c r - c s) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hinner : ∀ r : Fin q, ∑ s : Fin q, (c r - c s) ^ 2 =
      (q : ℝ) * (c r) ^ 2 - 2 * c r * (∑ s : Fin q, c s) + ∑ s : Fin q, (c s) ^ 2 := by
    intro r
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have houter : ∑ r : Fin q, ∑ s : Fin q, (c r - c s) ^ 2 =
      2 * (q : ℝ) * (∑ r : Fin q, (c r) ^ 2) - 2 * (∑ r : Fin q, c r) ^ 2 := by
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hmid : (∑ r : Fin q, 2 * c r * ∑ s : Fin q, c s) = 2 * (∑ r : Fin q, c r) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [hmid]; ring
  linarith only [hsq, houter]

end CollatzAnalytic.SkewProductModQTraceAndDiamondPhaseBase

-- APAF Bioinformatics | SkewProductModQTraceAndDiamondPhaseBase.lean | Approved | 2026-12-15
