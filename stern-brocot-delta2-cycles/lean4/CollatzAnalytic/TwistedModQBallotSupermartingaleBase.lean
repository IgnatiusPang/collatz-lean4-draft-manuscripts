/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AdelicTwoThreeBallotDualityBase
import CollatzAnalytic.AdaptiveBallotSupermartingaleBase

/-!
# Twisted `ZMod (q₀ * 2^L)` Ballot Supermartingale & Phase Unification (`#614` Base 2A)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) on the actual unweighted Collatz strict-ballot tree `C_L`:

1. **Exact `addCharQ` Algebra:** `addCharQ_zero`, `addCharQ_add`, `norm_addCharQ`,
   `addCharQ_two_mul_cast`, and the 5-line cosine collapse
   `norm_addCharQ_neg_two_add_neg_eq_two_abs_cos`.
2. **Exact `z3Output mod q₀` Tree Factorisation & Phase Unification:**
   - `z3Output_char_factorisation`: for `Odd q₀`, `¬ (3 ∣ q₀)`, `u_L * 2^L ≡ 1 (mod q₀)`,
     `e(a z_3 / q₀) = e(a u_L C_L / q₀) * e(a u_L 3^{m_L} z_2 / q₀)`.
   - `z3Output_phase_unification_mod_q2`:
     `e(a u_L C_L / q₀) * addCharB L (r * z_2) = addCharQ L q₀ (-(3⁻¹)^m_L * C_L * Δ)`
     where `Δ = q₀ * r.val - b_j * 2^L` whenever `b_j ≡ a u_L 3^{m_L} (mod q₀)`.
3. **Twist-Invariant Adaptive `U_2` Supermartingale:**
   `norm_twistedQNu_le_twistedQAdaptU2Stop` for any unit-modulus twist `‖ζ‖ = 1`
   (in particular `ζ = eReal (h / d₀)`).
-/

namespace CollatzAnalytic.TwistedModQBallotSupermartingaleBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdaptiveBallotSupermartingaleBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase

/-! ## 1. Additive Character `addCharQ` on `ZMod (q₀ * 2^n)` & Basic Algebra -/

/-- Additive circle character `x ↦ e(x.val / (q₀ * 2^n))` on `ZMod (q₀ * 2^n)`. -/
def addCharQ (n q₀ : ℕ) (x : ZMod (q₀ * 2 ^ n)) : ℂ :=
  eReal ((x.val : ℝ) / ((q₀ * 2 ^ n : ℕ) : ℝ))

lemma three_mul_inv_zmodQ {n q₀ : ℕ} (hq : 1 ≤ q₀) (h3 : ¬ (3 ∣ q₀)) :
    (3 : ZMod (q₀ * 2 ^ n)) * (3 : ZMod (q₀ * 2 ^ n))⁻¹ = 1 := by
  have : NeZero (q₀ * 2 ^ n) := ⟨by positivity⟩
  have hcop : Nat.Coprime 3 (q₀ * 2 ^ n) :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr h3).mul_right
      (Nat.Coprime.pow_right n (by decide : Nat.Coprime 3 2))
  exact ZMod.mul_inv_of_unit _ (ZMod.isUnit_iff_coprime 3 (q₀ * 2 ^ n) |>.mpr hcop).unit.isUnit

lemma zmodQ_inv_three_mul_left_cancel {n q₀ : ℕ} (hq : 1 ≤ q₀) (h3 : ¬ (3 ∣ q₀))
    {x y : ZMod (q₀ * 2 ^ n)}
    (h : (3 : ZMod (q₀ * 2 ^ n)) * x = (3 : ZMod (q₀ * 2 ^ n)) * y) : x = y := by
  have hi : (3 : ZMod (q₀ * 2 ^ n))⁻¹ * (3 : ZMod (q₀ * 2 ^ n)) = 1 :=
    (mul_comm _ _).trans (three_mul_inv_zmodQ hq h3)
  have hm := congrArg ((3 : ZMod (q₀ * 2 ^ n))⁻¹ * ·) h
  simpa only [← mul_assoc, hi, one_mul] using hm

lemma castHom_three_inv_q {M₁ M₂ q₀ : ℕ} (hq : 1 ≤ q₀) (h3 : ¬ (3 ∣ q₀)) (hle : M₁ ≤ M₂) :
    let c : ZMod (q₀ * 2 ^ M₂) →+* ZMod (q₀ * 2 ^ M₁) :=
      ZMod.castHom (Nat.mul_dvd_mul_left q₀ (pow_dvd_pow 2 hle)) (ZMod (q₀ * 2 ^ M₁))
    c ((3 : ZMod (q₀ * 2 ^ M₂))⁻¹) = (3 : ZMod (q₀ * 2 ^ M₁))⁻¹ := by
  intro c
  have hmul : (3 : ZMod (q₀ * 2 ^ M₁)) * c ((3 : ZMod (q₀ * 2 ^ M₂))⁻¹) = 1 := by
    rw [show (3 : ZMod (q₀ * 2 ^ M₁)) = c 3 from (map_ofNat _ 3).symm,
      ← map_mul, three_mul_inv_zmodQ hq h3, map_one]
  have h1 : (3 : ZMod (q₀ * 2 ^ M₁)) * c ((3 : ZMod (q₀ * 2 ^ M₂))⁻¹) =
      (3 : ZMod (q₀ * 2 ^ M₁)) * (3 : ZMod (q₀ * 2 ^ M₁))⁻¹ := by
    rw [hmul, three_mul_inv_zmodQ hq h3]
  exact zmodQ_inv_three_mul_left_cancel hq h3 h1

lemma addCharQ_intCast {n q₀ : ℕ} (hq : 1 ≤ q₀) (z : ℤ) :
    addCharQ n q₀ (z : ZMod (q₀ * 2 ^ n)) = eReal ((z : ℝ) / ((q₀ * 2 ^ n : ℕ) : ℝ)) := by
  have : NeZero (q₀ * 2 ^ n) := ⟨by positivity⟩
  set M : ℕ := q₀ * 2 ^ n
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by positivity)
  have hmod : (((z : ZMod M).val : ℕ) : ℤ) = z % (M : ℤ) := by exact_mod_cast ZMod.val_intCast z
  have hdiv : z = (M : ℤ) * (z / (M : ℤ)) + (((z : ZMod M).val : ℕ) : ℤ) := by
    rw [hmod]; exact (Int.mul_ediv_add_emod z (M : ℤ)).symm
  have hdiv_r : (z : ℝ) = (M : ℝ) * ((z / (M : ℤ) : ℤ) : ℝ) + ((z : ZMod M).val : ℝ) := by
    exact_mod_cast hdiv
  have hrat : (z : ℝ) / (M : ℝ) = ((z : ZMod M).val : ℝ) / (M : ℝ) + ((z / (M : ℤ) : ℤ) : ℝ) := by
    rw [hdiv_r]; field_simp [hM_pos.ne']; ring
  unfold addCharQ
  rw [show ((q₀ * 2 ^ n : ℕ) : ℝ) = (M : ℝ) from rfl, hrat, eReal_add_int]

lemma addCharQ_zero (n q₀ : ℕ) : addCharQ n q₀ 0 = 1 := by
  unfold addCharQ; simp [eReal_zero]

lemma addCharQ_add {n q₀ : ℕ} (hq : 1 ≤ q₀) (x y : ZMod (q₀ * 2 ^ n)) :
    addCharQ n q₀ (x + y) = addCharQ n q₀ x * addCharQ n q₀ y := by
  have : NeZero (q₀ * 2 ^ n) := ⟨by positivity⟩
  have hx : x = ((x.val : ℤ) : ZMod (q₀ * 2 ^ n)) := by simp
  have hy : y = ((y.val : ℤ) : ZMod (q₀ * 2 ^ n)) := by simp
  rw [hx, hy, ← Int.cast_add, addCharQ_intCast hq, addCharQ_intCast hq, addCharQ_intCast hq,
    ← eReal_add]
  congr 1; push_cast; ring

lemma norm_addCharQ (n q₀ : ℕ) (x : ZMod (q₀ * 2 ^ n)) : ‖addCharQ n q₀ x‖ = 1 :=
  norm_eReal _

lemma addCharQ_two_mul_cast {n q₀ : ℕ} (hq : 1 ≤ q₀) (x : ZMod (q₀ * 2 ^ (n + 1))) :
    addCharQ (n + 1) q₀ (2 * x) =
      addCharQ n q₀ (ZMod.castHom (Nat.mul_dvd_mul_left q₀ (pow_dvd_pow 2 (Nat.le_succ n)))
        (ZMod (q₀ * 2 ^ n)) x) := by
  have : NeZero (q₀ * 2 ^ (n + 1)) := ⟨by positivity⟩
  have : NeZero (q₀ * 2 ^ n) := ⟨by positivity⟩
  set c := ZMod.castHom (Nat.mul_dvd_mul_left q₀ (pow_dvd_pow 2 (Nat.le_succ n))) (ZMod (q₀ * 2 ^ n))
  have hx : 2 * x = ((2 * (x.val : ℤ) : ℤ) : ZMod (q₀ * 2 ^ (n + 1))) := by
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hcx : c x = ((x.val : ℤ) : ZMod (q₀ * 2 ^ n)) := by
    rw [show x = ((x.val : ℕ) : ZMod (q₀ * 2 ^ (n + 1))) from (ZMod.natCast_zmod_val x).symm]
    simp [c]
  rw [hx, hcx, addCharQ_intCast hq, addCharQ_intCast hq]
  congr 1
  have hM : ((q₀ * 2 ^ (n + 1) : ℕ) : ℝ) = 2 * ((q₀ * 2 ^ n : ℕ) : ℝ) := by
    push_cast; rw [pow_succ]; ring
  rw [hM]; push_cast
  have hne : ((q₀ * 2 ^ n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by positivity : q₀ * 2 ^ n ≠ 0)
  field_simp [hne]

lemma norm_addCharQ_neg_two_add_neg_eq_two_abs_cos {n q₀ : ℕ} (hq : 1 ≤ q₀)
    (u : ZMod (q₀ * 2 ^ n)) :
    ‖addCharQ n q₀ (-(2 : ZMod (q₀ * 2 ^ n)) * u) + addCharQ n q₀ (-u)‖ =
      2 * |Real.cos (Real.pi * (u.val : ℝ) / ((q₀ * 2 ^ n : ℕ) : ℝ))| := by
  have : NeZero (q₀ * 2 ^ n) := ⟨by positivity⟩
  have hfac : addCharQ n q₀ (-(2 : ZMod (q₀ * 2 ^ n)) * u) + addCharQ n q₀ (-u) =
      addCharQ n q₀ (-u) * (addCharQ n q₀ (-u) + 1) := by
    rw [mul_add, mul_one, ← addCharQ_add hq]; congr 2; ring
  rw [hfac, norm_mul, norm_addCharQ, one_mul]
  have heq : addCharQ n q₀ (-u) = eReal (-(u.val : ℝ) / ((q₀ * 2 ^ n : ℕ) : ℝ)) := by
    have h1 := addCharQ_intCast hq (n := n) (-(u.val : ℤ))
    have hcast : ((-(u.val : ℤ) : ℤ) : ZMod (q₀ * 2 ^ n)) = -u := by
      rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hcast] at h1
    exact h1.trans (by congr 1)
  rw [heq]
  set θ : ℝ := Real.pi * (u.val : ℝ) / ((q₀ * 2 ^ n : ℕ) : ℝ)
  have harg : eReal (-(u.val : ℝ) / ((q₀ * 2 ^ n : ℕ) : ℝ)) = Complex.exp ((-(2 * θ) : ℝ) * Complex.I) := by
    unfold eReal; dsimp only [θ]; push_cast; ring_nf
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre : ((Real.cos (-(2 * θ)) : ℂ) + (Real.sin (-(2 * θ)) : ℂ) * Complex.I + 1).re = Real.cos (2 * θ) + 1 := by
    rw [Complex.add_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Real.cos_neg]; ring
  have him : ((Real.cos (-(2 * θ)) : ℂ) + (Real.sin (-(2 * θ)) : ℂ) * Complex.I + 1).im = -Real.sin (2 * θ) := by
    rw [Complex.add_im, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, Real.sin_neg]; ring
  have hsq : ‖(Real.cos (-(2 * θ)) : ℂ) + (Real.sin (-(2 * θ)) : ℂ) * Complex.I + 1‖ ^ 2 =
      (2 * |Real.cos θ|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, Real.cos_two_mul, Real.sin_two_mul,
      mul_pow, sq_abs]
    have hpy := Real.sin_sq_add_cos_sq θ
    nlinarith
  nlinarith [norm_nonneg ((Real.cos (-(2 * θ)) : ℂ) + (Real.sin (-(2 * θ)) : ℂ) * Complex.I + 1),
    abs_nonneg (Real.cos θ)]

/-! ## 2. Exact `z3Output mod q₀` Factorisation & `ZMod (q₀ * 2^L)` Phase Unification -/

/-- Exact factorisation of `e(a * z_3 / q₀)` on every leaf `w ∈ C_L`. -/
theorem z3Output_char_factorisation {L q₀ a u_L : ℕ} (hL : 1 ≤ L) (hq : 1 ≤ q₀)
    (hu : (u_L * 2 ^ L) % q₀ = 1 % q₀) {w : Fin L → Bool} (hw : w ∈ ballotFinset 0 0 L) :
    eReal ((a : ℝ) * (z3Output L w : ℝ) / (q₀ : ℝ)) =
      eReal (((a * u_L : ℕ) : ℝ) * (finWordC L w : ℝ) / (q₀ : ℝ)) *
      eReal (((a * u_L * 3 ^ finOnes L w % q₀ : ℕ) : ℝ) * ((zPreimage L w).val : ℝ) / (q₀ : ℝ)) := by
  have hcons := (z3Output_exact_and_no_wrap hL hw).1
  have hqR : (q₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : q₀ ≠ 0)
  have hmod1 : (u_L * 2 ^ L : ℤ) ≡ 1 [ZMOD (q₀ : ℤ)] := Int.ModEq.symm (by exact_mod_cast hu.symm)
  have hmod_z : (a : ℤ) * (z3Output L w : ℤ) ≡
      (a * u_L : ℤ) * (finWordC L w : ℤ) +
      ((a * u_L * 3 ^ finOnes L w % q₀ : ℕ) : ℤ) * ((zPreimage L w).val : ℤ) [ZMOD (q₀ : ℤ)] := by
    have h1 : (a : ℤ) * (z3Output L w : ℤ) ≡ (a * u_L : ℤ) * ((2 ^ L * z3Output L w : ℕ) : ℤ) [ZMOD (q₀ : ℤ)] := by
      have := (hmod1.mul_left ((a : ℤ) * (z3Output L w : ℤ))).symm
      rw [mul_one] at this
      exact this.trans (by rw [show (a : ℤ) * (z3Output L w : ℤ) * (u_L * 2 ^ L : ℤ) =
        (a * u_L : ℤ) * ((2 ^ L * z3Output L w : ℕ) : ℤ) by push_cast; ring])
    have h2 : ((2 ^ L * z3Output L w : ℕ) : ℤ) =
        (3 : ℤ) ^ finOnes L w * ((zPreimage L w).val : ℤ) + (finWordC L w : ℤ) := by
      exact_mod_cast hcons
    rw [h2] at h1
    have h3 : ((a * u_L * 3 ^ finOnes L w % q₀ : ℕ) : ℤ) ≡
        (a * u_L : ℤ) * (3 : ℤ) ^ finOnes L w [ZMOD (q₀ : ℤ)] := by
      rw [Int.ModEq, Int.natCast_emod, Int.emod_emod]
      push_cast; rfl
    refine h1.trans ?_
    have hlin : (a * u_L : ℤ) * ((3 : ℤ) ^ finOnes L w * ((zPreimage L w).val : ℤ) + (finWordC L w : ℤ)) =
        (a * u_L : ℤ) * (finWordC L w : ℤ) +
        ((a * u_L : ℤ) * (3 : ℤ) ^ finOnes L w) * ((zPreimage L w).val : ℤ) := by ring
    rw [hlin]
    exact (Int.ModEq.rfl).add (h3.symm.mul_right _)
  rcases Int.modEq_iff_dvd.mp hmod_z with ⟨t, ht⟩
  rw [← eReal_add]
  have hrat : (a : ℝ) * (z3Output L w : ℝ) / (q₀ : ℝ) =
      (((a * u_L : ℕ) : ℝ) * (finWordC L w : ℝ) / (q₀ : ℝ) +
       ((a * u_L * 3 ^ finOnes L w % q₀ : ℕ) : ℝ) * ((zPreimage L w).val : ℝ) / (q₀ : ℝ)) +
      ((-t : ℤ) : ℝ) := by
    have ht_r : (a : ℝ) * (u_L : ℝ) * (finWordC L w : ℝ) +
        ((a * u_L * 3 ^ finOnes L w % q₀ : ℕ) : ℝ) * ((zPreimage L w).val : ℝ) -
        (a : ℝ) * (z3Output L w : ℝ) = (q₀ : ℝ) * (t : ℝ) := by
      exact_mod_cast ht
    field_simp [hqR]; push_cast; linarith
  rw [hrat, eReal_add_int]

/-- Exact `ZMod (q₀ * 2^L)` phase unification identity on every leaf `w ∈ C_L`. -/
theorem z3Output_phase_unification_mod_q2 {L q₀ a u_L b_j : ℕ} (hq : 1 ≤ q₀) (h3 : ¬ (3 ∣ q₀))
    (r : ZMod (2 ^ L)) {w : Fin L → Bool}
    (hb : (b_j : ℤ) ≡ (a * u_L * 3 ^ finOnes L w : ℕ) [ZMOD (q₀ : ℤ)]) :
    let Δ : ℤ := (q₀ : ℤ) * (r.val : ℤ) - (b_j : ℤ) * ((2 ^ L : ℕ) : ℤ)
    eReal (((a * u_L : ℕ) : ℝ) * (finWordC L w : ℝ) / (q₀ : ℝ)) *
        addCharB L (r * zPreimage L w) =
      addCharQ L q₀ (-(3 : ZMod (q₀ * 2 ^ L))⁻¹ ^ finOnes L w *
        ((finWordC L w : ℕ) : ZMod (q₀ * 2 ^ L)) * (Δ : ZMod (q₀ * 2 ^ L))) := by
  intro Δ
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have : NeZero (q₀ * 2 ^ L) := ⟨by positivity⟩
  set M : ℕ := q₀ * 2 ^ L
  set m : ℕ := finOnes L w
  set C : ℕ := finWordC L w
  set y : ℕ := (zPreimage L w).val
  have hy_dvd : 2 ^ L ∣ (3 ^ m * y + C) := by
    have hz := three_pow_mul_zPreimage L w
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by
      push_cast; rw [ZMod.natCast_zmod_val]; exact add_eq_zero_iff_eq_neg.mpr hz)
  rcases hy_dvd with ⟨z3, hz3⟩
  -- Pick integer inv3_val representing (3⁻¹)^m mod M.
  set inv3 : ℕ := ((3 : ZMod M)⁻¹ ^ m).val
  have h3inv : (3 : ℤ) ^ m * (inv3 : ℤ) ≡ 1 [ZMOD (M : ℤ)] := by
    have h0 : (((3 : ℤ) ^ m * (inv3 : ℤ) - 1 : ℤ) : ZMod M) = 0 := by
      push_cast; rw [show ((inv3 : ℕ) : ZMod M) = (3 : ZMod M)⁻¹ ^ m from ZMod.natCast_zmod_val _,
        ← mul_pow, three_mul_inv_zmodQ hq h3, one_pow, sub_self]
    have hd : (M : ℤ) ∣ ((3 : ℤ) ^ m * (inv3 : ℤ) - 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    exact (Int.modEq_iff_dvd.mpr hd).symm
  have hrhs_eq :
      addCharQ L q₀ (-(3 : ZMod M)⁻¹ ^ m * (C : ZMod M) * (Δ : ZMod M)) =
      eReal (-((inv3 : ℝ) * (C : ℝ) * (Δ : ℝ)) / (M : ℝ)) := by
    have hcast : (-(3 : ZMod M)⁻¹ ^ m * (C : ZMod M) * (Δ : ZMod M)) =
        ((-((inv3 : ℤ) * (C : ℤ) * Δ) : ℤ) : ZMod M) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [hcast, addCharQ_intCast hq]; push_cast; dsimp only [M]; push_cast; rfl
  rw [hrhs_eq, addCharB_eq_eReal, ← eReal_add]
  have hnum_cong : (a * u_L * C * 2 ^ L : ℤ) + (q₀ * r.val * y : ℤ) ≡
      -((inv3 : ℤ) * (C : ℤ) * Δ) [ZMOD (M : ℤ)] := by
    have h1 : ((3 : ℤ) ^ m * (inv3 : ℤ)) * ((a * u_L * C * 2 ^ L : ℤ) + (q₀ * r.val * y : ℤ)) ≡
        (a * u_L * C * 2 ^ L : ℤ) + (q₀ * r.val * y : ℤ) [ZMOD (M : ℤ)] := by
      simpa [one_mul] using h3inv.mul_right ((a * u_L * C * 2 ^ L : ℤ) + (q₀ * r.val * y : ℤ))
    have h2 : (3 : ℤ) ^ m * ((a * u_L * C * 2 ^ L : ℤ) + (q₀ * r.val * y : ℤ)) ≡
        -((C : ℤ) * Δ) [ZMOD (M : ℤ)] := by
      have hsub1 : (3 : ℤ) ^ m * ((q₀ : ℤ) * (r.val : ℤ) * (y : ℤ)) =
          (q₀ : ℤ) * (r.val : ℤ) * ((2 : ℤ) ^ L * (z3 : ℤ) - (C : ℤ)) := by
        have : (3 : ℤ) ^ m * (y : ℤ) + (C : ℤ) = (2 : ℤ) ^ L * (z3 : ℤ) := by exact_mod_cast hz3
        linear_combination (q₀ : ℤ) * (r.val : ℤ) * this
      have hsub2 : (q₀ : ℤ) ∣ ((b_j : ℤ) - (a * u_L * 3 ^ m : ℤ)) :=
        Int.modEq_iff_dvd.mp hb.symm
      rcases hsub2 with ⟨k, hk⟩
      have hdvd_diff : (M : ℤ) ∣
          ((3 : ℤ) ^ m * ((a * u_L * C * 2 ^ L : ℤ) + (q₀ * r.val * y : ℤ)) - (-((C : ℤ) * Δ))) := by
        refine ⟨(r.val : ℤ) * (z3 : ℤ) - (C : ℤ) * k, ?_⟩
        dsimp only [M, Δ]; push_cast
        linear_combination (C : ℤ) * ((2 : ℤ) ^ L * (-hk)) + hsub1
      exact (Int.modEq_iff_dvd.mpr hdvd_diff).symm
    have h3m := h2.mul_left (inv3 : ℤ)
    have h4 : (inv3 : ℤ) * ((3 : ℤ) ^ m * ((a * u_L * C * 2 ^ L : ℤ) + (q₀ * r.val * y : ℤ))) =
        ((3 : ℤ) ^ m * (inv3 : ℤ)) * ((a * u_L * C * 2 ^ L : ℤ) + (q₀ * r.val * y : ℤ)) := by ring
    rw [h4] at h3m
    exact h1.symm.trans (h3m.trans (by ring_nf; exact Int.ModEq.rfl))
  -- Also note (r * zPreimage).val ≡ r.val * y mod 2^L.
  have hrz_mod : (((r * zPreimage L w).val : ℕ) : ℤ) ≡ (r.val : ℤ) * (y : ℤ) [ZMOD ((2 ^ L : ℕ) : ℤ)] := by
    have hz0 : (((((r * zPreimage L w).val : ℕ) : ℤ) - (r.val : ℤ) * (y : ℤ) : ℤ) : ZMod (2 ^ L)) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
    exact (Int.modEq_iff_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz0)).symm
  rcases Int.modEq_iff_dvd.mp hrz_mod with ⟨k1, hk1⟩
  rcases Int.modEq_iff_dvd.mp hnum_cong with ⟨k2, hk2⟩
  have hrat : ((a * u_L : ℕ) : ℝ) * (C : ℝ) / (q₀ : ℝ) +
      ((r * zPreimage L w).val : ℝ) / (2 : ℝ) ^ L =
      -((inv3 : ℝ) * (C : ℝ) * (Δ : ℝ)) / (M : ℝ) + ((-(k1 + k2) : ℤ) : ℝ) := by
    have hqR : (q₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : q₀ ≠ 0)
    have h2R : (2 : ℝ) ^ L ≠ 0 := by positivity
    have hMR : (M : ℝ) = (q₀ : ℝ) * (2 : ℝ) ^ L := by dsimp only [M]; push_cast; rfl
    have hk1_r : (r.val : ℝ) * (y : ℝ) - ((r * zPreimage L w).val : ℝ) = (2 : ℝ) ^ L * (k1 : ℝ) := by
      exact_mod_cast hk1
    have hk2_r : -((inv3 : ℝ) * (C : ℝ) * (Δ : ℝ)) -
        ((a : ℝ) * (u_L : ℝ) * (C : ℝ) * (2 : ℝ) ^ L + (q₀ : ℝ) * (r.val : ℝ) * (y : ℝ)) =
        (M : ℝ) * (k2 : ℝ) := by
      exact_mod_cast hk2
    rw [hMR] at hk2_r ⊢
    field_simp [hqR, h2R]; push_cast; nlinarith only [hk1_r, hk2_r]
  rw [hrat, eReal_add_int]

/-! ## 3. Twist-Invariant Adaptive `U_2` Supermartingale on `ZMod (q₀ * 2^n)` -/

/-- Exact subtree twisted `ZMod (q₀ * 2^n)` ballot Fourier sum. -/
def twistedQSum (q₀ : ℕ) (ζ : ℂ) (t m n : ℕ) (Δ : ZMod (q₀ * 2 ^ n)) : ℂ :=
  ∑ w ∈ ballotFinset t m n,
    ζ ^ finOnes n w *
      addCharQ n q₀ (-(3 : ZMod (q₀ * 2 ^ n))⁻¹ ^ (m + finOnes n w) *
        ((finWordC n w : ℕ) : ZMod (q₀ * 2 ^ n)) * Δ)

/-- Normalised subtree twisted `ZMod (q₀ * 2^n)` ballot Fourier average. -/
def twistedQNu (q₀ : ℕ) (ζ : ℂ) (t m n : ℕ) (Δ : ZMod (q₀ * 2 ^ n)) : ℂ :=
  twistedQSum q₀ ζ t m n Δ / ((ballotCount t m n : ℝ) : ℂ)

private lemma twistedTerm_false_alg {R : Type*} [CommRing R] (inv3 : R) (m fn c : ℕ) (Δ : R) :
    -inv3 ^ (m + fn) * ((2 * c : ℕ) : R) * Δ =
      (2 : R) * (-inv3 ^ (m + fn) * (c : R) * Δ) := by
  push_cast; ring

private lemma twistedTerm_true_alg' {R : Type*} [CommRing R] (inv3 : R) (h3 : (3 : R) * inv3 = 1)
    (m fn c : ℕ) (Δ : R) :
    -inv3 ^ (m + (fn + 1)) * ((2 * c + 3 ^ fn : ℕ) : R) * Δ =
      (2 : R) * (-inv3 ^ ((m + 1) + fn) * (c : R) * Δ) +
      (-inv3 ^ (m + 1) * Δ) := by
  have hcancel : inv3 ^ fn * (3 : R) ^ fn = 1 := by
    rw [← mul_pow, mul_comm, h3, one_pow]
  have hpow : inv3 ^ (m + (fn + 1)) = inv3 ^ (m + 1) * inv3 ^ fn := by
    rw [← pow_add]; congr 1; omega
  have hpow' : inv3 ^ ((m + 1) + fn) = inv3 ^ (m + 1) * inv3 ^ fn := by rw [pow_add]
  rw [hpow, hpow']; push_cast
  linear_combination (-inv3 ^ (m + 1) * Δ) * hcancel

private lemma twistedQSum_cons_false {q₀ t m n : ℕ} (hq : 1 ≤ q₀) (h3 : ¬ (3 ∣ q₀))
    (ζ : ℂ) (Δ : ZMod (q₀ * 2 ^ (n + 1))) :
    let c : ZMod (q₀ * 2 ^ (n + 1)) →+* ZMod (q₀ * 2 ^ n) :=
      ZMod.castHom (Nat.mul_dvd_mul_left q₀ (pow_dvd_pow 2 (Nat.le_succ n))) (ZMod (q₀ * 2 ^ n))
    ∑ w ∈ ballotFinset (t + 1) m n,
      ζ ^ finOnes (n + 1) (consWord false w) *
        addCharQ (n + 1) q₀ (-(3 : ZMod (q₀ * 2 ^ (n + 1)))⁻¹ ^ (m + finOnes (n + 1) (consWord false w)) *
          ((finWordC (n + 1) (consWord false w) : ℕ) : ZMod (q₀ * 2 ^ (n + 1))) * Δ) =
    twistedQSum q₀ ζ (t + 1) m n (c Δ) := by
  intro c
  unfold twistedQSum
  refine Finset.sum_congr rfl fun w _ => ?_
  have hf : finOnes (n + 1) (consWord false w) = finOnes n w := by
    rw [finOnes_cons]; simp
  have hc : finWordC (n + 1) (consWord false w) = 2 * finWordC n w := by
    rw [finWordC_cons]; simp
  rw [hf, hc, twistedTerm_false_alg, addCharQ_two_mul_cast hq]
  simp only [c, map_mul, map_neg, map_pow, map_natCast, castHom_three_inv_q hq h3 (Nat.le_succ n)]

private lemma twistedQSum_cons_true {q₀ t m n : ℕ} (hq : 1 ≤ q₀) (h3 : ¬ (3 ∣ q₀))
    (ζ : ℂ) (Δ : ZMod (q₀ * 2 ^ (n + 1))) :
    let c : ZMod (q₀ * 2 ^ (n + 1)) →+* ZMod (q₀ * 2 ^ n) :=
      ZMod.castHom (Nat.mul_dvd_mul_left q₀ (pow_dvd_pow 2 (Nat.le_succ n))) (ZMod (q₀ * 2 ^ n))
    ∑ w ∈ ballotFinset (t + 1) (m + 1) n,
      ζ ^ finOnes (n + 1) (consWord true w) *
        addCharQ (n + 1) q₀ (-(3 : ZMod (q₀ * 2 ^ (n + 1)))⁻¹ ^ (m + finOnes (n + 1) (consWord true w)) *
          ((finWordC (n + 1) (consWord true w) : ℕ) : ZMod (q₀ * 2 ^ (n + 1))) * Δ) =
    ζ * addCharQ (n + 1) q₀ (-(3 : ZMod (q₀ * 2 ^ (n + 1)))⁻¹ ^ (m + 1) * Δ) *
      twistedQSum q₀ ζ (t + 1) (m + 1) n (c Δ) := by
  intro c
  unfold twistedQSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hf : finOnes (n + 1) (consWord true w) = finOnes n w + 1 := by
    rw [finOnes_cons]; simp [add_comm]
  have hc : finWordC (n + 1) (consWord true w) = 2 * finWordC n w + 3 ^ finOnes n w := by
    rw [finWordC_cons]; simp [add_comm]
  rw [hf, hc, twistedTerm_true_alg' _ (three_mul_inv_zmodQ hq h3),
    addCharQ_add hq, addCharQ_two_mul_cast hq]
  simp only [c, map_mul, map_neg, map_pow, map_natCast, castHom_three_inv_q hq h3 (Nat.le_succ n),
    pow_succ]
  ring

private lemma twistedQSum_step {q₀ t m n : ℕ} (hq : 1 ≤ q₀) (h3 : ¬ (3 ∣ q₀))
    (ζ : ℂ) (Δ : ZMod (q₀ * 2 ^ (n + 1))) :
    let c : ZMod (q₀ * 2 ^ (n + 1)) →+* ZMod (q₀ * 2 ^ n) :=
      ZMod.castHom (Nat.mul_dvd_mul_left q₀ (pow_dvd_pow 2 (Nat.le_succ n))) (ZMod (q₀ * 2 ^ n))
    twistedQSum q₀ ζ t m (n + 1) Δ =
      (if 2 ^ (t + 1) < 3 ^ m then twistedQSum q₀ ζ (t + 1) m n (c Δ) else 0) +
      (if 2 ^ (t + 1) < 3 ^ (m + 1) then
        ζ * addCharQ (n + 1) q₀ (-(3 : ZMod (q₀ * 2 ^ (n + 1)))⁻¹ ^ (m + 1) * Δ) *
          twistedQSum q₀ ζ (t + 1) (m + 1) n (c Δ) else 0) := by
  intro c
  unfold twistedQSum
  rw [ballotSum_succ]
  exact congrArg₂ (· + ·)
    (by split_ifs <;> [exact twistedQSum_cons_false hq h3 ζ Δ; rfl])
    (by split_ifs <;> [exact twistedQSum_cons_true hq h3 ζ Δ; rfl])

private lemma norm_twistedQSum_two_step_interior {q₀ t m n : ℕ} (hq : 1 ≤ q₀) (h3 : ¬ (3 ∣ q₀))
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hint : 2 ^ (t + 1) < 3 ^ m) (Δ : ZMod (q₀ * 2 ^ (n + 2))) :
    let c₂ : ZMod (q₀ * 2 ^ (n + 2)) →+* ZMod (q₀ * 2 ^ n) :=
      ZMod.castHom (Nat.mul_dvd_mul_left q₀ (pow_dvd_pow 2 (by omega : n ≤ n + 2))) (ZMod (q₀ * 2 ^ n))
    let u : ZMod (q₀ * 2 ^ (n + 2)) := (3 : ZMod (q₀ * 2 ^ (n + 2)))⁻¹ ^ (m + 1) * Δ
    ‖twistedQSum q₀ ζ t m (n + 2) Δ‖ ≤
      (if 2 ^ (t + 2) < 3 ^ m then ‖twistedQSum q₀ ζ (t + 2) m n (c₂ Δ)‖ else 0) +
      2 * |Real.cos (Real.pi * (u.val : ℝ) / ((q₀ * 2 ^ (n + 2) : ℕ) : ℝ))| *
        ‖twistedQSum q₀ ζ (t + 2) (m + 1) n (c₂ Δ)‖ +
      ‖twistedQSum q₀ ζ (t + 2) (m + 2) n (c₂ Δ)‖ := by
  intro c₂ u
  set c₁ : ZMod (q₀ * 2 ^ (n + 2)) →+* ZMod (q₀ * 2 ^ (n + 1)) :=
    ZMod.castHom (Nat.mul_dvd_mul_left q₀ (pow_dvd_pow 2 (Nat.le_succ (n + 1)))) (ZMod (q₀ * 2 ^ (n + 1)))
  set c₀ : ZMod (q₀ * 2 ^ (n + 1)) →+* ZMod (q₀ * 2 ^ n) :=
    ZMod.castHom (Nat.mul_dvd_mul_left q₀ (pow_dvd_pow 2 (Nat.le_succ n))) (ZMod (q₀ * 2 ^ n))
  have hc_comp : c₀ (c₁ Δ) = c₂ Δ := by
    have := ZMod.castHom_comp
      (Nat.mul_dvd_mul_left q₀ (pow_dvd_pow 2 (Nat.le_succ n)))
      (Nat.mul_dvd_mul_left q₀ (pow_dvd_pow 2 (Nat.le_succ (n + 1))))
    exact congrFun (congrArg DFunLike.coe this) Δ
  have hlt_m1 : 2 ^ (t + 1) < 3 ^ (m + 1) := lt_trans hint (Nat.pow_lt_pow_right (by decide) (by omega))
  have hlt_m1' : 2 ^ (t + 2) < 3 ^ (m + 1) := by rw [pow_succ, pow_succ]; omega
  have hlt_m2' : 2 ^ (t + 2) < 3 ^ (m + 2) := lt_trans hlt_m1' (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [twistedQSum_step hq h3 ζ Δ, twistedQSum_step hq h3 ζ (c₁ Δ), twistedQSum_step hq h3 ζ (c₁ Δ)]
  simp only [hint, hlt_m1, hlt_m1', hlt_m2', ↓reduceIte]
  rw [show t + 1 + 1 = t + 2 by omega, show m + 1 + 1 = m + 2 by omega,
    show (ZMod.castHom _ (ZMod (q₀ * 2 ^ n))) (c₁ Δ) = c₂ Δ from hc_comp]
  have hmid :
      ζ * addCharQ (n + 1) q₀ (-(3 : ZMod (q₀ * 2 ^ (n + 1)))⁻¹ ^ (m + 1) * c₁ Δ) =
      ζ * addCharQ (n + 2) q₀ (-(2 : ZMod (q₀ * 2 ^ (n + 2))) * u) := by
    refine congrArg (ζ * ·) ?_
    rw [show -(2 : ZMod (q₀ * 2 ^ (n + 2))) * u = 2 * (-u) by ring, addCharQ_two_mul_cast hq]
    congr 1; simp only [map_neg, map_mul, map_pow, castHom_three_inv_q hq h3 (Nat.le_succ (n + 1)), u]
    ring
  have hmid_comb :
      ζ * addCharQ (n + 1) q₀ (-(3 : ZMod (q₀ * 2 ^ (n + 1)))⁻¹ ^ (m + 1) * c₁ Δ) *
        twistedQSum q₀ ζ (t + 2) (m + 1) n (c₂ Δ) +
      ζ * addCharQ (n + 2) q₀ (-(3 : ZMod (q₀ * 2 ^ (n + 2)))⁻¹ ^ (m + 1) * Δ) *
        twistedQSum q₀ ζ (t + 2) (m + 1) n (c₂ Δ) =
      ζ * (addCharQ (n + 2) q₀ (-(2 : ZMod (q₀ * 2 ^ (n + 2))) * u) + addCharQ (n + 2) q₀ (-u)) *
        twistedQSum q₀ ζ (t + 2) (m + 1) n (c₂ Δ) := by
    rw [hmid, show -(3 : ZMod (q₀ * 2 ^ (n + 2)))⁻¹ ^ (m + 1) * Δ = -u by dsimp only [u]; ring]
    ring
  set A0 := if 2 ^ (t + 2) < 3 ^ m then twistedQSum q₀ ζ (t + 2) m n (c₂ Δ) else 0
  have hrearr :
      (A0 +
        ζ * addCharQ (n + 1) q₀ (-(3 : ZMod (q₀ * 2 ^ (n + 1)))⁻¹ ^ (m + 1) * c₁ Δ) *
          twistedQSum q₀ ζ (t + 2) (m + 1) n (c₂ Δ)) +
      ζ * addCharQ (n + 2) q₀ (-(3 : ZMod (q₀ * 2 ^ (n + 2)))⁻¹ ^ (m + 1) * Δ) *
        (twistedQSum q₀ ζ (t + 2) (m + 1) n (c₂ Δ) +
          ζ * addCharQ (n + 1) q₀ (-(3 : ZMod (q₀ * 2 ^ (n + 1)))⁻¹ ^ (m + 2) * c₁ Δ) *
            twistedQSum q₀ ζ (t + 2) (m + 2) n (c₂ Δ)) =
      A0 +
      (ζ * (addCharQ (n + 2) q₀ (-(2 : ZMod (q₀ * 2 ^ (n + 2))) * u) + addCharQ (n + 2) q₀ (-u)) *
        twistedQSum q₀ ζ (t + 2) (m + 1) n (c₂ Δ)) +
      (ζ * addCharQ (n + 2) q₀ (-(3 : ZMod (q₀ * 2 ^ (n + 2)))⁻¹ ^ (m + 1) * Δ) *
        ζ * addCharQ (n + 1) q₀ (-(3 : ZMod (q₀ * 2 ^ (n + 1)))⁻¹ ^ (m + 2) * c₁ Δ) *
        twistedQSum q₀ ζ (t + 2) (m + 2) n (c₂ Δ)) := by
    rw [mul_add, ← hmid_comb]; ring
  rw [hrearr]
  have ht1 := norm_add_le
    (A0 +
      ζ * (addCharQ (n + 2) q₀ (-(2 : ZMod (q₀ * 2 ^ (n + 2))) * u) + addCharQ (n + 2) q₀ (-u)) *
        twistedQSum q₀ ζ (t + 2) (m + 1) n (c₂ Δ))
    (ζ * addCharQ (n + 2) q₀ (-(3 : ZMod (q₀ * 2 ^ (n + 2)))⁻¹ ^ (m + 1) * Δ) *
      ζ * addCharQ (n + 1) q₀ (-(3 : ZMod (q₀ * 2 ^ (n + 1)))⁻¹ ^ (m + 2) * c₁ Δ) *
      twistedQSum q₀ ζ (t + 2) (m + 2) n (c₂ Δ))
  have ht2 := norm_add_le A0
    (ζ * (addCharQ (n + 2) q₀ (-(2 : ZMod (q₀ * 2 ^ (n + 2))) * u) + addCharQ (n + 2) q₀ (-u)) *
      twistedQSum q₀ ζ (t + 2) (m + 1) n (c₂ Δ))
  have h1n : ‖ζ * (addCharQ (n + 2) q₀ (-(2 : ZMod (q₀ * 2 ^ (n + 2))) * u) + addCharQ (n + 2) q₀ (-u)) *
      twistedQSum q₀ ζ (t + 2) (m + 1) n (c₂ Δ)‖ =
      2 * |Real.cos (Real.pi * (u.val : ℝ) / ((q₀ * 2 ^ (n + 2) : ℕ) : ℝ))| *
        ‖twistedQSum q₀ ζ (t + 2) (m + 1) n (c₂ Δ)‖ := by
    rw [norm_mul, norm_mul, hζ, one_mul, norm_addCharQ_neg_two_add_neg_eq_two_abs_cos hq u]
  have h2n : ‖ζ * addCharQ (n + 2) q₀ (-(3 : ZMod (q₀ * 2 ^ (n + 2)))⁻¹ ^ (m + 1) * Δ) *
      ζ * addCharQ (n + 1) q₀ (-(3 : ZMod (q₀ * 2 ^ (n + 1)))⁻¹ ^ (m + 2) * c₁ Δ) *
      twistedQSum q₀ ζ (t + 2) (m + 2) n (c₂ Δ)‖ =
      ‖twistedQSum q₀ ζ (t + 2) (m + 2) n (c₂ Δ)‖ := by
    simp only [norm_mul, hζ, norm_addCharQ, one_mul]
  have h0n : ‖A0‖ = if 2 ^ (t + 2) < 3 ^ m then ‖twistedQSum q₀ ζ (t + 2) m n (c₂ Δ)‖ else 0 := by
    dsimp only [A0]; split_ifs <;> simp
  linarith [ht1, ht2, h1n, h2n, h0n]

/-- Node phase representative `u = 3^{-(j+1)} * Δ` in `ZMod (q₀ * 2^n)`. -/
def nodeUQ (n q₀ j : ℕ) (Δ : ℕ) : ℕ :=
  ((3 : ZMod (q₀ * 2 ^ n))⁻¹ ^ (j + 1) * (Δ : ZMod (q₀ * 2 ^ n))).val

/-- Twist-invariant adaptive `U_2` supermartingale over `ZMod (q₀ * 2^{L - t})`. -/
def twistedQAdaptU2Stop (L q₀ t_stop t m Δ : ℕ) : ℝ :=
  if h : t + 16 ≤ t_stop ∧ t_stop ≤ L then
    let b := forcedOnes t m
    let t₁ := t + b
    let m₁ := m + b
    let t₂ := t₁ + 2
    let u := nodeUQ (L - t₁) q₀ m₁ Δ
    let c := Real.cos (Real.pi * (u : ℝ) / ((q₀ * 2 ^ (L - t₁) : ℕ) : ℝ))
    let w0 := ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) /
      (ballotCount t₁ m₁ (L - t₁) : ℝ)
    let w1 := (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
    let w2 := (ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
    w0 * twistedQAdaptU2Stop L q₀ t_stop t₂ m₁ Δ +
    (2 * w1 * |c|) * twistedQAdaptU2Stop L q₀ t_stop t₂ (m₁ + 1) Δ +
    w2 * twistedQAdaptU2Stop L q₀ t_stop t₂ (m₁ + 2) Δ
  else 1
termination_by t_stop - t
decreasing_by all_goals (have := forcedOnes_le_two t m; omega)

lemma twistedQAdaptU2Stop_nonneg (L q₀ t_stop t m Δ : ℕ) :
    0 ≤ twistedQAdaptU2Stop L q₀ t_stop t m Δ := by
  unfold twistedQAdaptU2Stop
  split_ifs with h
  · dsimp only
    have h0 := twistedQAdaptU2Stop_nonneg L q₀ t_stop (t + forcedOnes t m + 2) (m + forcedOnes t m) Δ
    have h1 := twistedQAdaptU2Stop_nonneg L q₀ t_stop (t + forcedOnes t m + 2) (m + forcedOnes t m + 1) Δ
    have h2 := twistedQAdaptU2Stop_nonneg L q₀ t_stop (t + forcedOnes t m + 2) (m + forcedOnes t m + 2) Δ
    positivity
  · norm_num
termination_by t_stop - t
decreasing_by all_goals (have := forcedOnes_le_two t m; omega)

lemma norm_twistedQNu_le_one {q₀ t m n : ℕ} {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hle : 2 ^ t ≤ 3 ^ m) (Δ : ZMod (q₀ * 2 ^ n)) :
    ‖twistedQNu q₀ ζ t m n Δ‖ ≤ 1 := by
  have hcnt : 0 < ballotCount t m n := ballotCount_pos_of_ge hle
  unfold twistedQNu twistedQSum
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_le_one (by positivity)]
  calc _ ≤ ∑ w ∈ ballotFinset t m n,
            ‖ζ ^ finOnes n w * addCharQ n q₀ (-(3 : ZMod (q₀ * 2 ^ n))⁻¹ ^ (m + finOnes n w) *
              ((finWordC n w : ℕ) : ZMod (q₀ * 2 ^ n)) * Δ)‖ := norm_sum_le _ _
    _ = (ballotCount t m n : ℝ) := by
          simp only [norm_mul, norm_pow, hζ, one_pow, norm_addCharQ, Finset.sum_const,
            nsmul_eq_mul, mul_one]; rfl

/-- **Theorem 2A (`0` Axioms):** Twist-invariant adaptive `U_2` supermartingale domination. -/
theorem norm_twistedQNu_le_twistedQAdaptU2Stop {L q₀ t_stop : ℕ}
    (hq : 1 ≤ q₀) (h3 : ¬ (3 ∣ q₀)) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (htstop_L : t_stop ≤ L) (t m Δ : ℕ) (hle : 2 ^ t ≤ 3 ^ m) :
    ‖twistedQNu q₀ ζ t m (L - t) (Δ : ZMod (q₀ * 2 ^ (L - t)))‖ ≤
      twistedQAdaptU2Stop L q₀ t_stop t m Δ := by
  unfold twistedQAdaptU2Stop
  split_ifs with h
  · dsimp only
    set b := forcedOnes t m; set t₁ := t + b; set m₁ := m + b; set t₂ := t₁ + 2
    have hb := forcedOnes_le_two t m
    have hint : 2 ^ (t₁ + 1) < 3 ^ m₁ := forcedOnes_interior hle
    have hle_m1 : 2 ^ t₂ ≤ 3 ^ (m₁ + 1) := by
      have : 2 ^ t₂ < 3 ^ (m₁ + 1) := by rw [show t₂ = (t₁ + 1) + 1 by omega, pow_succ, pow_succ]; omega
      exact this.le
    have hle_m2 : 2 ^ t₂ ≤ 3 ^ (m₁ + 2) := le_trans hle_m1 (Nat.pow_le_pow_right (by decide) (by omega))
    -- Strip b forced 1-steps.
    have hforced : ∀ k : ℕ, k ≤ b →
        ‖twistedQNu q₀ ζ t m (L - t) (Δ : ZMod (q₀ * 2 ^ (L - t)))‖ ≤
          ‖twistedQNu q₀ ζ (t + k) (m + k) (L - (t + k)) (Δ : ZMod (q₀ * 2 ^ (L - (t + k))))‖ := by
      intro k hk
      induction k with
      | zero => simp
      | succ j ih =>
          refine (ih (by omega)).trans ?_
          obtain ⟨hdead, halive⟩ := forcedOnes_step_alive hle (j := j) (by omega)
          have hsub : L - (t + j) = (L - (t + (j + 1))) + 1 := by omega
          have hcnt : ballotCount (t + j) (m + j) (L - (t + j)) =
              ballotCount (t + (j + 1)) (m + (j + 1)) (L - (t + (j + 1))) := by
            rw [hsub, ballotCount_succ, if_neg hdead, if_pos halive, zero_add,
              show t + j + 1 = t + (j + 1) by omega, show m + j + 1 = m + (j + 1) by omega]
          have hsum_eq : ‖twistedQSum q₀ ζ (t + j) (m + j) (L - (t + j)) (Δ : ZMod (q₀ * 2 ^ (L - (t + j))))‖ =
              ‖twistedQSum q₀ ζ (t + j + 1) (m + j + 1) (L - (t + (j + 1)))
                (Δ : ZMod (q₀ * 2 ^ (L - (t + (j + 1)))))‖ := by
            have hstep : ∀ k : ℕ, k = L - (t + (j + 1)) →
                ‖twistedQSum q₀ ζ (t + j) (m + j) (k + 1) (Δ : ZMod (q₀ * 2 ^ (k + 1)))‖ =
                ‖twistedQSum q₀ ζ (t + j + 1) (m + j + 1) k (Δ : ZMod (q₀ * 2 ^ k))‖ := fun k _ => by
              rw [twistedQSum_step hq h3 ζ (Δ : ZMod (q₀ * 2 ^ (k + 1)))]
              simp only [hdead, halive, ↓reduceIte, zero_add, norm_mul, hζ, norm_addCharQ, one_mul, map_natCast]
            have := hstep (L - (t + (j + 1))) rfl
            rw [show L - (t + j) = (L - (t + (j + 1))) + 1 from hsub]
            exact this
          unfold twistedQNu
          rw [norm_div, norm_div, hsum_eq, show t + j + 1 = t + (j + 1) by omega,
              show m + j + 1 = m + (j + 1) by omega, hcnt]
    have hstep1 := hforced b le_rfl
    have hsub2 : L - t₁ = (L - t₂) + 2 := by omega
    have hcnt_pos : (0 : ℝ) < (ballotCount t₁ m₁ (L - t₁) : ℝ) := by
      exact_mod_cast ballotCount_pos_of_ge (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega : t₁ < t₁ + 1)) hint.le).le
    have hnu2 : ‖twistedQNu q₀ ζ t₁ m₁ (L - t₁) (Δ : ZMod (q₀ * 2 ^ (L - t₁)))‖ ≤
        ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ) *
          (if 2 ^ t₂ < 3 ^ m₁ then ‖twistedQNu q₀ ζ t₂ m₁ (L - t₂) (Δ : ZMod (q₀ * 2 ^ (L - t₂)))‖ else 0) +
        (2 * ((ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)) *
          |Real.cos (Real.pi * (nodeUQ (L - t₁) q₀ m₁ Δ : ℝ) / ((q₀ * 2 ^ (L - t₁) : ℕ) : ℝ))|) *
          ‖twistedQNu q₀ ζ t₂ (m₁ + 1) (L - t₂) (Δ : ZMod (q₀ * 2 ^ (L - t₂)))‖ +
        ((ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)) *
          ‖twistedQNu q₀ ζ t₂ (m₁ + 2) (L - t₂) (Δ : ZMod (q₀ * 2 ^ (L - t₂)))‖ := by
      have hgen : ∀ k : ℕ, k = L - t₂ →
          ‖twistedQNu q₀ ζ t₁ m₁ (k + 2) (Δ : ZMod (q₀ * 2 ^ (k + 2)))‖ ≤
          ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ k else 0 : ℕ) : ℝ) / (ballotCount t₁ m₁ (k + 2) : ℝ) *
            (if 2 ^ t₂ < 3 ^ m₁ then ‖twistedQNu q₀ ζ t₂ m₁ k (Δ : ZMod (q₀ * 2 ^ k))‖ else 0) +
          (2 * ((ballotCount t₂ (m₁ + 1) k : ℝ) / (ballotCount t₁ m₁ (k + 2) : ℝ)) *
            |Real.cos (Real.pi * (nodeUQ (k + 2) q₀ m₁ Δ : ℝ) / ((q₀ * 2 ^ (k + 2) : ℕ) : ℝ))|) *
            ‖twistedQNu q₀ ζ t₂ (m₁ + 1) k (Δ : ZMod (q₀ * 2 ^ k))‖ +
          ((ballotCount t₂ (m₁ + 2) k : ℝ) / (ballotCount t₁ m₁ (k + 2) : ℝ)) *
            ‖twistedQNu q₀ ζ t₂ (m₁ + 2) k (Δ : ZMod (q₀ * 2 ^ k))‖ := fun k _ => by
        have hsum2 := norm_twistedQSum_two_step_interior (q₀ := q₀) (t := t₁) (m := m₁) (n := k)
          hq h3 hζ hint (Δ : ZMod (q₀ * 2 ^ (k + 2)))
        dsimp only at hsum2; rw [map_natCast] at hsum2
        have hcp : (0 : ℝ) < (ballotCount t₁ m₁ (k + 2) : ℝ) := by
          exact_mod_cast ballotCount_pos_of_ge
            (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega : t₁ < t₁ + 1)) hint.le).le
        have hc1 : (0 : ℝ) < (ballotCount t₂ (m₁ + 1) k : ℝ) := by
          exact_mod_cast ballotCount_pos_of_ge hle_m1
        have hc2 : (0 : ℝ) < (ballotCount t₂ (m₁ + 2) k : ℝ) := by
          exact_mod_cast ballotCount_pos_of_ge hle_m2
        unfold twistedQNu
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcp]
        have hdiv := div_le_div_of_nonneg_right hsum2 hcp.le
        rw [add_div, add_div] at hdiv
        have hterm0 : (if 2 ^ t₂ < 3 ^ m₁ then ‖twistedQSum q₀ ζ t₂ m₁ k (Δ : ZMod (q₀ * 2 ^ k))‖ else 0) /
              (ballotCount t₁ m₁ (k + 2) : ℝ) =
            ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ k else 0 : ℕ) : ℝ) / (ballotCount t₁ m₁ (k + 2) : ℝ) *
              (if 2 ^ t₂ < 3 ^ m₁ then ‖twistedQSum q₀ ζ t₂ m₁ k (Δ : ZMod (q₀ * 2 ^ k)) /
                ((ballotCount t₂ m₁ k : ℝ) : ℂ)‖ else 0) := by
          split_ifs with ha
          · have hc0 : (0 : ℝ) < (ballotCount t₂ m₁ k : ℝ) := by exact_mod_cast ballotCount_pos_of_ge ha.le
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
            field_simp [hc0.ne', hcp.ne']
          · simp
        refine hdiv.trans_eq ?_
        rw [hterm0, norm_div, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hc1, abs_of_pos hc2]
        unfold nodeUQ; field_simp [hc1.ne', hc2.ne', hcp.ne']; ring
      have hres := hgen (L - t₂) rfl
      rw [hsub2]; exact hres
    have h0_bd : ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ) *
          (if 2 ^ t₂ < 3 ^ m₁ then ‖twistedQNu q₀ ζ t₂ m₁ (L - t₂) (Δ : ZMod (q₀ * 2 ^ (L - t₂)))‖ else 0) ≤
        ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ) *
          twistedQAdaptU2Stop L q₀ t_stop t₂ m₁ Δ := by
      split_ifs with ha
      · exact mul_le_mul_of_nonneg_left
          (norm_twistedQNu_le_twistedQAdaptU2Stop hq h3 hζ htstop_L t₂ m₁ Δ ha.le) (by positivity)
      · simp
    have h1_bd := norm_twistedQNu_le_twistedQAdaptU2Stop hq h3 hζ htstop_L t₂ (m₁ + 1) Δ hle_m1
    have h2_bd := norm_twistedQNu_le_twistedQAdaptU2Stop hq h3 hζ htstop_L t₂ (m₁ + 2) Δ hle_m2
    refine hstep1.trans (hnu2.trans ?_)
    have hm1 := mul_le_mul_of_nonneg_left h1_bd
      (by positivity : 0 ≤ 2 * ((ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)) *
        |Real.cos (Real.pi * (nodeUQ (L - t₁) q₀ m₁ Δ : ℝ) / ((q₀ * 2 ^ (L - t₁) : ℕ) : ℝ))|)
    have hm2 := mul_le_mul_of_nonneg_left h2_bd
      (by positivity : 0 ≤ (ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ))
    linarith
  · exact norm_twistedQNu_le_one hζ hle _
termination_by t_stop - t
decreasing_by all_goals (have := forcedOnes_le_two t m; omega)

end

end CollatzAnalytic.TwistedModQBallotSupermartingaleBase

/- APAF Bioinformatics | TwistedModQBallotSupermartingaleBase.lean | Approved | 2026-12-20 -/
