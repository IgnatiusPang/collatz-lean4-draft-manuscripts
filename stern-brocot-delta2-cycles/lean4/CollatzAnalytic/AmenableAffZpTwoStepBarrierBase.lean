/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.TwinRootElementaryBoundsBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Hermitian
/-!
# Amenable Metabelian `Aff(Z_p)` Two-Step Barrier (`SB-735` Module 3 of 4)
Independent pure-`Real`, finite-ring, and Hermitian-PSD foundations:
1. `amenableBarrierF u = u / 2 + 2 / (exp u + 1)`, `f'(u) = (1 / 2) * tanh(u / 2)^2 > 0`,
   `f(0) = 1`, `f(u) > 1` for `u > 0`, and `f(1) = (e + 5) / (2 * (e + 1)) > 1`.
2. Continuum `k`-step amenable recurrence `V_1 = 1`, `V_{k+1} = 1 + V_k / 2 - tanh(1 / 2)`,
   `V_k < V_∞ = 4 / (e + 1)`, `V_{k+1} / V_k > 1`, and `V_{k+1} / V_k → 1`.
3. Metabelian identity `[[g₁, g₂], [g₁, g₃]] = (1, 0)` in `Aff(ZMod N)` (and `N = p^(M - 1)`).
4. Top-digit equivariant lift on `ZMod (p^(M - 1))`, primitivity, and zero-holonomy inner product.
5. Exact `H₂`-projection perturbation norm `deltaSqTh`, worst-case Rayleigh loss bound for any
   Hermitian PSD matrix `A`, and threshold separation at `p = 3` (`< 1`) vs `p = 5, 11, 13` (`> 1`).
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
Zero `MeasureTheory`, zero `Padic`, zero legacy hubs, zero `sorryAx`, zero `native_decide`.
-/
namespace CollatzAnalytic.AmenableAffZpTwoStepBarrierBase
noncomputable section
open scoped BigOperators Classical Matrix
open Real Set Filter
open CollatzAnalytic.PadicMellinFactorisationBase
open CollatzAnalytic.TwinRootElementaryBoundsBase

/-! ## 1. Pure-`Real` Amenable Barrier Function -/
/-- The amenable two-step barrier function `f(u) = u / 2 + 2 / (e^u + 1)`. -/
def amenableBarrierF (u : ℝ) : ℝ := u / 2 + 2 / (Real.exp u + 1)
/-- The asymptotic primitive-root coset bound `2 * tanh(1 / 2)`. -/
def twoTanhHalf : ℝ := 2 * Real.tanh (1 / 2)
/-- Exact exponential form of `tanh (u / 2)`. -/
lemma tanh_half_eq (u : ℝ) : Real.tanh (u / 2) = (Real.exp u - 1) / (Real.exp u + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hs : Real.exp (u / 2) * (Real.exp (u / 2) - Real.exp (-(u / 2))) = Real.exp u - 1 := by
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add, show u / 2 + u / 2 = u by ring, add_neg_cancel, Real.exp_zero]
  have ha : Real.exp (u / 2) * (Real.exp (u / 2) + Real.exp (-(u / 2))) = Real.exp u + 1 := by
    rw [mul_add, ← Real.exp_add, ← Real.exp_add, show u / 2 + u / 2 = u by ring, add_neg_cancel, Real.exp_zero]
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0),
    div_eq_div_iff (by positivity) (by positivity), ← hs, ← ha]; ring
/-- Exponential identity `2 * tanh(1 / 2) = 2 * (e - 1) / (e + 1)`. -/
lemma twoTanhHalf_eq : twoTanhHalf = 2 * (Real.exp 1 - 1) / (Real.exp 1 + 1) := by unfold twoTanhHalf; rw [tanh_half_eq]; ring
/-- Value at the origin: `f(0) = 1`. -/
theorem amenableBarrierF_zero : amenableBarrierF 0 = 1 := by unfold amenableBarrierF; norm_num
/-- Exact derivative identity `f'(u) = (1 / 2) * tanh(u / 2)^2` for all `u : ℝ`. -/
theorem hasDerivAt_amenableBarrierF_eq_half_tanh_sq (u : ℝ) :
    HasDerivAt amenableBarrierF ((1 / 2 : ℝ) * (Real.tanh (u / 2)) ^ 2) u := by
  have hd : 0 < Real.exp u + 1 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2 : ℝ) u := by simpa using (hasDerivAt_id u).div_const 2
  have h2 : HasDerivAt (fun t : ℝ => 2 / (Real.exp t + 1)) (-(2 * Real.exp u) / (Real.exp u + 1) ^ 2) u :=
    ((hasDerivAt_const u (2 : ℝ)).fun_div ((Real.hasDerivAt_exp u).add_const 1) hd.ne').congr_deriv (by ring)
  exact (h1.fun_add h2).congr_deriv (by rw [tanh_half_eq]; field_simp [hd.ne']; ring)
/-- Strict barrier inequality `1 < f(u)` for every `u > 0`. -/
theorem amenableBarrierF_gt_one_of_pos {u : ℝ} (hu : 0 < u) : 1 < amenableBarrierF u := by
  have hmono : StrictMonoOn amenableBarrierF (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ => (hasDerivAt_amenableBarrierF_eq_half_tanh_sq x).continuousAt.continuousWithinAt)
      (fun x hx => by
        have hx' : 0 < x := by simpa [interior_Ici] using hx
        rw [(hasDerivAt_amenableBarrierF_eq_half_tanh_sq x).deriv, tanh_half_eq]
        have : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx'); positivity)
  simpa only [amenableBarrierF_zero] using hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.le) hu
/-- Exact evaluation and strict positivity gap at `u = 1`. -/
theorem amenableBarrierF_one_eq_and_gt_one :
    amenableBarrierF 1 = (Real.exp 1 + 5) / (2 * (Real.exp 1 + 1)) ∧ 1 < amenableBarrierF 1 :=
  ⟨by unfold amenableBarrierF; field_simp [(by positivity : Real.exp 1 + 1 ≠ 0)]; ring,
    amenableBarrierF_gt_one_of_pos one_pos⟩

/-! ## 2. Exact Continuum `k`-Step Amenable Recurrence -/
/-- Limiting cumulative variance ratio `V_∞ = 4 / (e + 1)`. -/
def continuumVInf : ℝ := 4 / (Real.exp 1 + 1)
/-- Continuum `k`-step variance ratio: `V_1 = 1` and `V_{k+1} = 1 + V_k / 2 - tanh(1 / 2)`. -/
def continuumVSeq : ℕ → ℝ | 0 => 1 | 1 => 1 | k + 2 => 1 + continuumVSeq (k + 1) / 2 - Real.tanh (1 / 2)
private lemma continuumVSeq_closed {k : ℕ} (hk : 1 ≤ k) :
    continuumVSeq k = continuumVInf + (1 - continuumVInf) * ((1 : ℝ) / 2) ^ (k - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [show 1 + n - 1 = n by omega]
  induction n with
  | zero => simp [continuumVSeq]
  | succ m ih =>
    have hstep : continuumVSeq (1 + (m + 1)) = 1 + continuumVSeq (1 + m) / 2 - Real.tanh (1 / 2) := by
      rw [show 1 + (m + 1) = m + 2 by omega, show 1 + m = m + 1 by omega]; rfl
    have hth : 1 - Real.tanh (1 / 2) = continuumVInf / 2 := by
      rw [tanh_half_eq]; unfold continuumVInf; field_simp [(by positivity : Real.exp 1 + 1 ≠ 0)]; ring
    rw [hstep, ih (by omega), pow_succ]; linarith
/-- Exact continuum `k`-step amenable recurrence, fixed-point limit `V_∞`, and ratio limit `→ 1^+`. -/
theorem continuum_k_step_recurrence_and_v_inf :
    continuumVSeq 1 = 1 ∧ continuumVSeq 2 = amenableBarrierF 1 ∧
    (∀ {k : ℕ}, 1 ≤ k →
      continuumVSeq (k + 1) = 1 + continuumVSeq k / 2 - Real.tanh (1 / 2) ∧
      0 < continuumVSeq k ∧ continuumVSeq k < continuumVInf ∧
      1 < continuumVSeq (k + 1) / continuumVSeq k ∧
      continuumVSeq (k + 1) / continuumVSeq k = 1 / 2 + 2 / ((Real.exp 1 + 1) * continuumVSeq k)) ∧
    Tendsto continuumVSeq atTop (nhds continuumVInf) ∧
    Tendsto (fun k => continuumVSeq (k + 1) / continuumVSeq k) atTop (nhds 1) := by
  have he_pos : 0 < Real.exp 1 + 1 := by positivity
  have hv_gt1 : 1 < continuumVInf := by unfold continuumVInf; rw [one_lt_div he_pos]; linarith [Real.exp_one_lt_d9]
  have hv_ne : continuumVInf ≠ 0 := by linarith
  have hstep_all : ∀ {k : ℕ}, 1 ≤ k → continuumVSeq (k + 1) = 1 + continuumVSeq k / 2 - Real.tanh (1 / 2) :=
    fun {k} hk => by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [show 1 + n + 1 = n + 2 by omega, show 1 + n = n + 1 by omega]; rfl
  have hth : 1 - Real.tanh (1 / 2) = 2 / (Real.exp 1 + 1) := by rw [tanh_half_eq]; field_simp [he_pos.ne']; ring
  have hbound : ∀ {k : ℕ}, 1 ≤ k → 0 < continuumVSeq k ∧ continuumVSeq k < continuumVInf := fun {k} hk => by
    have hcl := continuumVSeq_closed hk
    have hp0 : (0 : ℝ) < ((1 : ℝ) / 2) ^ (k - 1) := by positivity
    have hp1 : ((1 : ℝ) / 2) ^ (k - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨by nlinarith, by nlinarith⟩
  have hlimV : Tendsto continuumVSeq atTop (nhds continuumVInf) := by
    have hp0 : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ (k - 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).comp (tendsto_sub_atTop_nat 1)
    have ht : Tendsto (fun k : ℕ => continuumVInf + (1 - continuumVInf) * ((1 : ℝ) / 2) ^ (k - 1))
        atTop (nhds continuumVInf) := by simpa using tendsto_const_nhds.add (hp0.const_mul (1 - continuumVInf))
    exact ht.congr' (by filter_upwards [Filter.eventually_ge_atTop 1] with k hk; exact (continuumVSeq_closed hk).symm)
  have hlimR : Tendsto (fun k => continuumVSeq (k + 1) / continuumVSeq k) atTop (nhds 1) :=
    (div_self hv_ne) ▸ (hlimV.comp (tendsto_add_atTop_nat 1)).div hlimV hv_ne
  refine ⟨rfl, by rw [hstep_all le_rfl, show continuumVSeq 1 = 1 from rfl]; unfold amenableBarrierF; linarith,
    fun {k} hk => ?_, hlimV, hlimR⟩
  have hst := hstep_all hk; have ⟨hpos, hlt⟩ := hbound hk; have hrew : continuumVSeq (k + 1) = continuumVSeq k / 2 + 2 / (Real.exp 1 + 1) := by linarith
  have hlt2 : continuumVSeq k / 2 < 2 / (Real.exp 1 + 1) := by
    have hvh : continuumVInf / 2 = 2 / (Real.exp 1 + 1) := by unfold continuumVInf; ring
    linarith [hlt, hvh]
  exact ⟨hst, hpos, hlt, by rw [one_lt_div hpos, hrew]; linarith,
    by rw [hrew]; field_simp [hpos.ne', he_pos.ne']⟩

/-! ## 3. Exact Metabelian Identity in `Aff(ZMod N)` -/
/-- The non-abelian affine group `Aff(ZMod N) = { z ↦ a * z + b | a ∈ (ZMod N)ˣ, b ∈ ZMod N }`. -/
@[ext] structure AffZMod (N : ℕ) [NeZero N] where
  /-- Linear dilation multiplier `a ∈ (ZMod N)ˣ`. -/
  a : (ZMod N)ˣ
  /-- Translation shift `b ∈ ZMod N`. -/
  b : ZMod N
namespace AffZMod
variable {N : ℕ} [NeZero N]
/-- Identity affine map `z ↦ 1 * z + 0`. -/
def idMap : AffZMod N := ⟨1, 0⟩
/-- Affine composition `(g₁ ∘ g₂)(z) = g₁(g₂(z))`. -/
def compose (g₁ g₂ : AffZMod N) : AffZMod N := ⟨g₁.a * g₂.a, (g₁.a : ZMod N) * g₂.b + g₁.b⟩
/-- Inverse affine map `g⁻¹(z) = a⁻¹ * (z - b)`. -/
def invMap (g : AffZMod N) : AffZMod N := ⟨g.a⁻¹, -(((g.a⁻¹ : (ZMod N)ˣ) : ZMod N) * g.b)⟩
/-- Group commutator `[g₁, g₂] = g₁ ∘ g₂ ∘ g₁⁻¹ ∘ g₂⁻¹`. -/
def comm (g₁ g₂ : AffZMod N) : AffZMod N := compose (compose (compose g₁ g₂) (invMap g₁)) (invMap g₂)
/-- Action of an affine map on `ZMod N`. -/
def act (g : AffZMod N) (z : ZMod N) : ZMod N := (g.a : ZMod N) * z + g.b
lemma act_compose (g₁ g₂ : AffZMod N) (z : ZMod N) : (compose g₁ g₂).act z = g₁.act (g₂.act z) := by simp only [act, compose, Units.val_mul]; ring
lemma comm_a_eq_one (g₁ g₂ : AffZMod N) : (comm g₁ g₂).a = 1 := by simp only [comm, compose, invMap]; rw [mul_comm g₁.a g₂.a]; group
lemma comm_eq_id_of_a_eq_one {u v : AffZMod N} (hu : u.a = 1) (hv : v.a = 1) : comm u v = idMap := by
  ext; · simp [comm_a_eq_one, idMap]
  · simp only [comm, compose, invMap, idMap, hu, hv, inv_one, mul_one, Units.val_one, one_mul]; ring
end AffZMod
/-- **Exact metabelian identity:** `[[g₁, g₂], [g₁, g₃]] = (1, 0)` in `Aff(ZMod N)`. -/
theorem aff_zmod_metabelian_commutator_eq_id {N : ℕ} [NeZero N] (g₁ g₂ g₃ : AffZMod N) :
    AffZMod.comm (AffZMod.comm g₁ g₂) (AffZMod.comm g₁ g₃) = AffZMod.idMap :=
  AffZMod.comm_eq_id_of_a_eq_one (AffZMod.comm_a_eq_one g₁ g₂) (AffZMod.comm_a_eq_one g₁ g₃)
/-- Prime-power instantiation of the metabelian identity at `N = p ^ (M - 1)` (`M ≥ 2`). -/
theorem aff_zmod_prime_pow_metabelian_commutator_eq_id {p M : ℕ} (hp : p.Prime) (_hM : 2 ≤ M) [NeZero (p ^ (M - 1))] (g₁ g₂ g₃ : AffZMod (p ^ (M - 1))) :
    AffZMod.comm (AffZMod.comm g₁ g₂) (AffZMod.comm g₁ g₃) = AffZMod.idMap := by
  have _ : 0 < p := hp.pos; exact aff_zmod_metabelian_commutator_eq_id g₁ g₂ g₃

/-! ## 4. Top-Digit Equivariant Lift on `ZMod (p ^ (M - 1))` -/
/-- Base coordinate `z mod p^(M - 2)` of `z ∈ ZMod (p ^ (M - 1))`. -/
def baseCoord (p M : ℕ) [NeZero (p ^ (M - 1))] [NeZero (p ^ (M - 2))] (z : ZMod (p ^ (M - 1))) : ZMod (p ^ (M - 2)) :=
  ZMod.castHom (pow_dvd_pow p (by omega : M - 2 ≤ M - 1)) (ZMod (p ^ (M - 2))) z
/-- Top base-`p` digit `⌊z / p^(M - 2)⌋ ∈ ZMod p` of `z ∈ ZMod (p ^ (M - 1))`. -/
def topDigit (p M : ℕ) [NeZero p] [NeZero (p ^ (M - 1))] (z : ZMod (p ^ (M - 1))) : ZMod p := ((z.val / p ^ (M - 2) : ℕ) : ZMod p)
/-- Combine base coordinate `zb` and top digit `t` into `zb + p^(M - 2) * t ∈ ZMod (p ^ (M - 1))`. -/
def combineCoord (p M : ℕ) [NeZero p] [NeZero (p ^ (M - 1))] [NeZero (p ^ (M - 2))] (zb : ZMod (p ^ (M - 2))) (t : ZMod p) : ZMod (p ^ (M - 1)) :=
  ((zb.val + p ^ (M - 2) * t.val : ℕ) : ZMod (p ^ (M - 1)))
private lemma combineCoord_val {p M : ℕ} (_hp : p.Prime) (hM : 2 ≤ M)
    [NeZero p] [NeZero (p ^ (M - 1))] [NeZero (p ^ (M - 2))] (zb : ZMod (p ^ (M - 2))) (t : ZMod p) :
    (combineCoord p M zb t).val = zb.val + p ^ (M - 2) * t.val := by
  have hsp : p ^ (M - 1) = p ^ (M - 2) * p := by rw [← pow_succ, show M - 2 + 1 = M - 1 by omega]
  unfold combineCoord; exact ZMod.val_natCast_of_lt (by rw [hsp]; nlinarith [ZMod.val_lt zb, ZMod.val_lt t, Nat.pos_of_ne_zero (NeZero.ne (p ^ (M - 2)))])
lemma baseCoord_combineCoord {p M : ℕ} (hM : 2 ≤ M) [NeZero p] [NeZero (p ^ (M - 1))] [NeZero (p ^ (M - 2))] (zb : ZMod (p ^ (M - 2))) (t : ZMod p) :
    baseCoord p M (combineCoord p M zb t) = zb := by
  unfold baseCoord combineCoord
  rw [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow p (by omega : M - 2 ≤ M - 1)),
    Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
lemma topDigit_combineCoord {p M : ℕ} (hp : p.Prime) (hM : 2 ≤ M)
    [NeZero p] [NeZero (p ^ (M - 1))] [NeZero (p ^ (M - 2))] (zb : ZMod (p ^ (M - 2))) (t : ZMod p) :
    topDigit p M (combineCoord p M zb t) = t := by
  unfold topDigit; rw [combineCoord_val hp hM, Nat.add_mul_div_left _ _ (pow_pos hp.pos (M - 2)),
    Nat.div_eq_of_lt (ZMod.val_lt zb), zero_add, ZMod.natCast_zmod_val]
lemma combineCoord_base_top {p M : ℕ} (hM : 2 ≤ M) [NeZero p] [NeZero (p ^ (M - 1))] [NeZero (p ^ (M - 2))] (z : ZMod (p ^ (M - 1))) :
    combineCoord p M (baseCoord p M z) (topDigit p M z) = z := by
  have hsp : p ^ (M - 1) = p ^ (M - 2) * p := by rw [← pow_succ, show M - 2 + 1 = M - 1 by omega]
  have hbv : (baseCoord p M z).val = z.val % p ^ (M - 2) := by unfold baseCoord; rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  have htv : (topDigit p M z).val = z.val / p ^ (M - 2) := ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (hsp ▸ ZMod.val_lt z)); unfold combineCoord; rw [hbv, htv, Nat.mod_add_div, ZMod.natCast_zmod_val]
private lemma sum_stdAddChar_mul_eq {p : ℕ} (hp : p.Prime) [NeZero p] (c : ZMod p) :
    ∑ t : ZMod p, (ZMod.stdAddChar (c * t) : ℂ) = if c = 0 then (p : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc; simp [ZMod.card]
  · rw [ite_eq_right hc]; have : Fact p.Prime := ⟨hp⟩
    have hψ : AddChar.mulShift (ZMod.stdAddChar : AddChar (ZMod p) ℂ) c ≠ 1 := fun h1 => by
      have hval := congrArg (fun f : AddChar (ZMod p) ℂ => f c⁻¹) h1; simp only [AddChar.mulShift_apply, mul_inv_cancel₀ hc, one_apply] at hval
      rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ZMod.val_one p] at hval; obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (by simpa [mul_div_assoc] using hval)
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hnc : ((1 : ℂ) / (p : ℂ)) = (n : ℂ) := mul_right_cancel₀ hpi (by simpa [mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using hn)
      have hnp : (n : ℤ) * (p : ℤ) = 1 := by
        have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
        have : (1 : ℂ) = (n : ℂ) * (p : ℂ) := (div_eq_iff hp_ne).mp hnc
        exact_mod_cast this.symm
      have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
      have : n ≠ 0 := by intro h0; subst h0; simp at hnp
      rcases lt_or_gt_of_ne this with hlt | hgt <;> nlinarith
    simpa only [AddChar.mulShift_apply] using AddChar.sum_eq_zero_of_ne_one hψ
/-- `L²`-isometric top-digit equivariant lift on `ZMod (p ^ (M - 1))`. -/
def topDigitEquivariantLift (p M : ℕ) [NeZero p] [NeZero (p ^ (M - 1))] [NeZero (p ^ (M - 2))]
    (fBase : ZMod (p ^ (M - 2)) → ℂ) (phase : ZMod (p ^ (M - 2)) → (ZMod p)ˣ)
    (z : ZMod (p ^ (M - 1))) : ℂ := ((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ * fBase (baseCoord p M z) *
    ZMod.stdAddChar ((phase (baseCoord p M z) : ZMod p) * topDigit p M z)
/-- Every fibre sum over the top digit vanishes identically (primitivity). -/
theorem topDigitPrimSumEqZero {p M : ℕ} (hp : p.Prime) (hM : 2 ≤ M)
    [NeZero p] [NeZero (p ^ (M - 1))] [NeZero (p ^ (M - 2))] (fBase : ZMod (p ^ (M - 2)) → ℂ) (phase : ZMod (p ^ (M - 2)) → (ZMod p)ˣ)
    (zb : ZMod (p ^ (M - 2))) :
    ∑ t : ZMod p, topDigitEquivariantLift p M fBase phase (combineCoord p M zb t) = 0 := by
  have hne : (phase zb : ZMod p) ≠ 0 := fun h0 => by
    have : Fact (1 < p) := ⟨hp.one_lt⟩; exact not_isUnit_zero (h0 ▸ (phase zb).isUnit)
  have hrew : ∑ t : ZMod p, topDigitEquivariantLift p M fBase phase (combineCoord p M zb t) =
      (((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ * fBase zb) * ∑ t : ZMod p, (ZMod.stdAddChar ((phase zb : ZMod p) * t) : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_; unfold topDigitEquivariantLift; rw [baseCoord_combineCoord hM, topDigit_combineCoord hp hM]
  rw [hrew, sum_stdAddChar_mul_eq hp, ite_eq_right hne, mul_zero]
/-- Projected affine action of `g : AffZMod (p ^ (M - 1))` on `ZMod (p ^ (M - 2))`. -/
def affBaseAct {p M : ℕ} (hM : 2 ≤ M) [NeZero (p ^ (M - 1))] [NeZero (p ^ (M - 2))]
    (g : AffZMod (p ^ (M - 1))) (zb : ZMod (p ^ (M - 2))) : ZMod (p ^ (M - 2)) :=
  let φ := ZMod.castHom (pow_dvd_pow p (by omega : M - 2 ≤ M - 1)) (ZMod (p ^ (M - 2))); φ (g.a : ZMod (p ^ (M - 1))) * zb + φ g.b
/-- Linear multiplier of `g` reduced modulo `p`. -/
def affAModP {p M : ℕ} (hM : 2 ≤ M) [NeZero p] [NeZero (p ^ (M - 1))] (g : AffZMod (p ^ (M - 1))) : ZMod p :=
  ZMod.castHom (dvd_pow_self p (by omega : M - 1 ≠ 0)) (ZMod p) (g.a : ZMod (p ^ (M - 1)))

/-- Split-action zero-holonomy equivariant inner product on `ZMod (p ^ (M - 2)) × ZMod p`. -/
theorem zero_holonomy_equivariant_top_digit_lift_inner {p M : ℕ} (hp : p.Prime) (hM : 2 ≤ M)
    [NeZero p] [NeZero (p ^ (M - 1))] [NeZero (p ^ (M - 2))] (fBase : ZMod (p ^ (M - 2)) → ℂ) (phase : ZMod (p ^ (M - 2)) → (ZMod p)ˣ)
    (g : AffZMod (p ^ (M - 1))) :
    ∑ zb : ZMod (p ^ (M - 2)), ∑ t : ZMod p,
      star (topDigitEquivariantLift p M fBase phase (combineCoord p M zb t)) *
        topDigitEquivariantLift p M fBase phase (combineCoord p M (affBaseAct hM g zb) (affAModP hM g * t)) =
      ∑ zb : ZMod (p ^ (M - 2)), star (fBase zb) * fBase (affBaseAct hM g zb) *
        (if (phase (affBaseAct hM g zb) : ZMod p) * affAModP hM g = (phase zb : ZMod p) then 1 else 0) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hsq : star (((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹) * ((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ = ((p : ℂ))⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hp_pos.le, Complex.ofReal_natCast]
  refine Finset.sum_congr rfl fun zb _ => ?_
  have hterm : ∀ t : ZMod p,
      star (topDigitEquivariantLift p M fBase phase (combineCoord p M zb t)) *
        topDigitEquivariantLift p M fBase phase (combineCoord p M (affBaseAct hM g zb) (affAModP hM g * t)) =
      ((p : ℂ))⁻¹ * (star (fBase zb) * fBase (affBaseAct hM g zb)) *
        (ZMod.stdAddChar (((phase (affBaseAct hM g zb) : ZMod p) * affAModP hM g - (phase zb : ZMod p)) * t) : ℂ) := fun t => by
    unfold topDigitEquivariantLift; rw [baseCoord_combineCoord hM, topDigit_combineCoord hp hM, baseCoord_combineCoord hM, topDigit_combineCoord hp hM]
    have hconj : star (ZMod.stdAddChar ((phase zb : ZMod p) * t) : ℂ) = (ZMod.stdAddChar (-((phase zb : ZMod p) * t)) : ℂ) := by
      have hunit : ‖(ZMod.stdAddChar ((phase zb : ZMod p) * t) : ℂ)‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.pos.ne').mp <| by
          rw [← norm_pow, ← AddChar.map_nsmul_eq_pow, show p • ((phase zb : ZMod p) * t) = 0 by simp, AddChar.map_zero_eq_one, norm_one]
      refine mul_left_cancel₀ (show (ZMod.stdAddChar ((phase zb : ZMod p) * t) : ℂ) ≠ 0 by
        intro h0; rw [h0, norm_zero] at hunit; norm_num at hunit) ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]; norm_num
    have hadd : (ZMod.stdAddChar (-((phase zb : ZMod p) * t)) : ℂ) *
        (ZMod.stdAddChar ((phase (affBaseAct hM g zb) : ZMod p) * (affAModP hM g * t)) : ℂ) =
        (ZMod.stdAddChar (((phase (affBaseAct hM g zb) : ZMod p) * affAModP hM g - (phase zb : ZMod p)) * t) : ℂ) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    rw [star_mul', star_mul', hconj, ← hsq, ← hadd]; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_stdAddChar_mul_eq hp]; have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  by_cases heq : (phase (affBaseAct hM g zb) : ZMod p) * affAModP hM g = (phase zb : ZMod p)
  · simp [heq]
    field_simp [hp_ne]
  · simp [heq, sub_ne_zero.mpr heq]

/-! ## 5. Exact `H₂`-Projection Perturbation Loss & Threshold Separation -/
/-- Theoretical `‖ΔΦ_F‖²` for a `T_{2^{-d₁}}`-invariant Folner vector under `H₂` projection. -/
def deltaSqTh (p d₁ : ℕ) (w : ℝ) : ℝ := (1 / (p : ℝ)) * ((1 - w ^ d₁) / (1 + w ^ d₁)) * ((1 + w ^ (p * d₁)) / (1 - w ^ (p * d₁)))
/-- Theoretical squared norm `‖Φ̃_F‖² = 1 - 2 / p + deltaSqTh p d₁ w`. -/
def normTildeSqTh (p d₁ : ℕ) (w : ℝ) : ℝ := 1 - 2 / (p : ℝ) + deltaSqTh p d₁ w
/-- General worst-case `H₂`-projection Rayleigh-quotient loss for arbitrary `d₁`. -/
def h2ProjLossWCGen (p d₁ : ℕ) (w muAm : ℝ) : ℝ := muAm * deltaSqTh p d₁ w / normTildeSqTh p d₁ w
/-- Worst-case `H₂`-projection loss at primitive-root order `d₁ = p - 1`. -/
@[irreducible] def h2ProjLossWC (p : ℕ) (w muAm : ℝ) : ℝ := h2ProjLossWCGen p (p - 1) w muAm

/-- Exact `p`-cycle geometric-sum identity for `‖ΔΦ‖²` and `‖Φ - ΔΦ‖²`. -/
theorem h2_projection_delta_norm_sq_exact {p d₁ : ℕ} (hp : 1 ≤ p) (hd₁ : 1 ≤ d₁) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    let q := w ^ d₁; let phi : Fin p → ℝ := fun _ => (Real.sqrt (p : ℝ))⁻¹; let deltaPhi : Fin p → ℝ := fun j => ((1 - q) / (1 - q ^ p)) * (Real.sqrt (p : ℝ))⁻¹ * q ^ (j : ℕ)
    (∑ j : Fin p, (deltaPhi j) ^ 2 = deltaSqTh p d₁ w) ∧
    (∑ j : Fin p, phi j * deltaPhi j = 1 / (p : ℝ)) ∧
    (∑ j : Fin p, (phi j - deltaPhi j) ^ 2 = normTildeSqTh p d₁ w) := by
  intro q phi deltaPhi
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hq0 : 0 < q := pow_pos hw0 d₁
  have hq1 : q < 1 := pow_lt_one₀ hw0.le hw1 (by omega)
  have hqp1 : q ^ p < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hsqp : (Real.sqrt (p : ℝ))⁻¹ ^ 2 = 1 / (p : ℝ) := by rw [inv_pow, Real.sq_sqrt hp_pos.le, one_div]
  have hsum_q2 : ∑ j : Fin p, (q ^ (j : ℕ)) ^ 2 = (1 - q ^ (2 * p)) / (1 - q ^ 2) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (q ^ k) ^ 2),
      show ∑ k ∈ Finset.range p, (q ^ k) ^ 2 = ∑ k ∈ Finset.range p, (q ^ 2) ^ k from
        Finset.sum_congr rfl fun k _ => by rw [← pow_mul, Nat.mul_comm, pow_mul],
      geom_sum_eq (by nlinarith : q ^ 2 ≠ 1), ← pow_mul]
    field_simp [(by nlinarith : 1 - q ^ 2 ≠ 0), (by nlinarith : q ^ 2 - 1 ≠ 0)]; ring
  have hsum_q : ∑ j : Fin p, q ^ (j : ℕ) = (1 - q ^ p) / (1 - q) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => q ^ k), geom_sum_eq (by linarith : q ≠ 1)]; field_simp [(by linarith : 1 - q ≠ 0), (by linarith : q - 1 ≠ 0)]; ring
  have hD : ∑ j : Fin p, (deltaPhi j) ^ 2 = deltaSqTh p d₁ w := by
    rw [show ∑ j : Fin p, (deltaPhi j) ^ 2 = ((1 - q) / (1 - q ^ p)) ^ 2 * (Real.sqrt (p : ℝ))⁻¹ ^ 2 *
        ∑ j : Fin p, (q ^ (j : ℕ)) ^ 2 by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by dsimp [deltaPhi]; ring,
      hsqp, hsum_q2]; unfold deltaSqTh
    rw [show q ^ (2 * p) = (q ^ p) ^ 2 by rw [Nat.mul_comm, pow_mul], show w ^ (p * d₁) = q ^ p by dsimp [q]; rw [Nat.mul_comm, pow_mul]]
    field_simp [hp_pos.ne', (by linarith : 1 - q ^ p ≠ 0), (by linarith : 1 + q ≠ 0), (by nlinarith : 1 - q ^ 2 ≠ 0)]; ring
  have hI : ∑ j : Fin p, phi j * deltaPhi j = 1 / (p : ℝ) := by
    rw [show ∑ j : Fin p, phi j * deltaPhi j = ((1 - q) / (1 - q ^ p)) * (Real.sqrt (p : ℝ))⁻¹ ^ 2 *
        ∑ j : Fin p, q ^ (j : ℕ) by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by dsimp [phi, deltaPhi]; ring,
      hsqp, hsum_q]; field_simp [hp_pos.ne', (by linarith : 1 - q ^ p ≠ 0), (by linarith : 1 - q ≠ 0)]
  refine ⟨hD, hI, ?_⟩
  have hphi_sq : ∑ j : Fin p, (phi j) ^ 2 = 1 := by
    simp only [phi, hsqp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hp_pos.ne']
  rw [show ∑ j : Fin p, (phi j - deltaPhi j) ^ 2 = ∑ j : Fin p, (phi j) ^ 2 - 2 * ∑ j : Fin p, phi j * deltaPhi j +
      ∑ j : Fin p, (deltaPhi j) ^ 2 by rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
                                       exact Finset.sum_congr rfl fun _ _ => by ring, hphi_sq, hI, hD]
  unfold normTildeSqTh; ring
/-- Worst-case `H₂`-projection Rayleigh-quotient loss bound for any Hermitian PSD matrix `A`. -/
theorem h2_projection_rayleigh_loss_wc_bound {n p d₁ : ℕ} (hp : 3 ≤ p) (hd₁ : 1 ≤ d₁)
    {w muAm : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (_hmu : 0 ≤ muAm) (A : Matrix (Fin n) (Fin n) ℂ) (hHerm : A.IsHermitian) (hpsd : ∀ v : Fin n → ℂ, 0 ≤ (star v ⬝ᵥ A.mulVec v).re) (Φ ΔΦ : Fin n → ℂ)
    (hnorm : (star Φ ⬝ᵥ Φ).re = 1) (hcross : (star Φ ⬝ᵥ ΔΦ).re = 1 / (p : ℝ))
    (hdelta : (star ΔΦ ⬝ᵥ ΔΦ).re = deltaSqTh p d₁ w) (heig : A.mulVec Φ = (muAm : ℂ) • Φ) :
    let Φt := Φ - ΔΦ
    muAm - h2ProjLossWCGen p d₁ w muAm ≤ (star Φt ⬝ᵥ A.mulVec Φt).re / (star Φt ⬝ᵥ Φt).re := by
  intro Φt; have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hd_pos : 0 < deltaSqTh p d₁ w := by
    unfold deltaSqTh; have := pow_lt_one₀ hw0.le hw1 (by omega : d₁ ≠ 0); have := pow_lt_one₀ hw0.le hw1 (Nat.mul_ne_zero (by omega) (by omega) : p * d₁ ≠ 0)
    exact mul_pos (mul_pos (div_pos one_pos hp_pos) (div_pos (by linarith) (by positivity))) (div_pos (by positivity) (by linarith))
  have hsym : (star ΔΦ ⬝ᵥ Φ).re = (star Φ ⬝ᵥ ΔΦ).re := by
    have hst : star (star Φ ⬝ᵥ ΔΦ) = star ΔΦ ⬝ᵥ Φ := by simp [dotProduct, mul_comm]
    rw [← hst, Complex.star_def, Complex.conj_re]
  have hden_eq : (star Φt ⬝ᵥ Φt).re = normTildeSqTh p d₁ w := by
    rw [show star Φt ⬝ᵥ Φt = star Φ ⬝ᵥ Φ - star Φ ⬝ᵥ ΔΦ - star ΔΦ ⬝ᵥ Φ + star ΔΦ ⬝ᵥ ΔΦ by
      dsimp [Φt]; simp only [star_sub, sub_dotProduct, dotProduct_sub]; ring,
      Complex.add_re, Complex.sub_re, Complex.sub_re, hnorm, hsym, hcross, hdelta]; unfold normTildeSqTh; ring
  have hden_pos : 0 < normTildeSqTh p d₁ w := by unfold normTildeSqTh; linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hp3]
  have hherm : (star ΔΦ ⬝ᵥ A.mulVec Φ).re = (star Φ ⬝ᵥ A.mulVec ΔΦ).re := by
    have hst : star (star Φ ⬝ᵥ A.mulVec ΔΦ) = star ΔΦ ⬝ᵥ A.mulVec Φ := by
      simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have hij : star (A i j) = A j i := by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hHerm.eq j) i
      rw [hij, Pi.star_apply, star_star]; simp only [Pi.star_apply]; ring
    rw [← hst, Complex.star_def, Complex.conj_re]
  have hΦAΦ : (star Φ ⬝ᵥ A.mulVec Φ).re = muAm := by
    rw [heig, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hnorm]; ring
  have hΔAΦ : (star ΔΦ ⬝ᵥ A.mulVec Φ).re = muAm / (p : ℝ) := by
    rw [heig, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hsym, hcross]; ring
  have hnum_ge : muAm * (1 - 2 / (p : ℝ)) ≤ (star Φt ⬝ᵥ A.mulVec Φt).re := by
    rw [show star Φt ⬝ᵥ A.mulVec Φt = star Φ ⬝ᵥ A.mulVec Φ - star Φ ⬝ᵥ A.mulVec ΔΦ -
      star ΔΦ ⬝ᵥ A.mulVec Φ + star ΔΦ ⬝ᵥ A.mulVec ΔΦ by
      dsimp [Φt]; simp only [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]; ring,
      Complex.add_re, Complex.sub_re, Complex.sub_re, hΦAΦ, ← hherm, hΔAΦ]
    have h2 : muAm * (1 - 2 / (p : ℝ)) = muAm - muAm / (p : ℝ) - muAm / (p : ℝ) := by ring
    linarith [hpsd ΔΦ]
  have hrhs_eq : muAm - h2ProjLossWCGen p d₁ w muAm = muAm * (1 - 2 / (p : ℝ)) / normTildeSqTh p d₁ w := by
    unfold h2ProjLossWCGen; rw [eq_div_iff hden_pos.ne', sub_mul, div_mul_cancel₀ _ hden_pos.ne']
    have hsub : normTildeSqTh p d₁ w - deltaSqTh p d₁ w = 1 - 2 / (p : ℝ) := by unfold normTildeSqTh; ring
    linarith [congrArg (muAm * ·) hsub]
  rw [hden_eq, hrhs_eq]; exact div_le_div_of_nonneg_right hnum_ge hden_pos.le

/-! ## 6. Threshold Separation Witnesses (`p = 3` vs `p = 5, 11, 13`) -/
/-- Exact inverse-power coset bound `B_coset(p, w, r)` defined directly in `ZMod p`. -/
@[irreducible] def amBCoset (p : ℕ) (_hp_odd : p % 2 = 1) (w : ℝ) (r : ℕ) : ℝ :=
  let d₁ := p - 1; let κ₁ := (2 ^ d₁ - 1) / p; let inv2 : ZMod p := ((p + 1) / 2 : ℕ)
  (∑ s ∈ Finset.Icc 1 d₁, ∑ σ ∈ Finset.Icc 1 d₁,
    if inv2 ^ s + ((r * κ₁ : ℕ) : ZMod p) = inv2 ^ σ then w ^ (s - 1 + (σ - 1)) else 0) /
    (∑ s ∈ Finset.Icc 1 d₁, w ^ (2 * (s - 1)))
/-- Exact amenable `H₁` Rayleigh value `μ_{H₁}^{am}(p, w)` for a primitive-root prime `p`. -/
@[irreducible] def amMuH1 (p : ℕ) (hp_odd : p % 2 = 1) (w : ℝ) : ℝ :=
  let d₁ := p - 1; let c2 := cTwoConst p w; let wd1 := w ^ d₁; let wpd1 := wd1 ^ p
  c2 * (1 + wpd1) / (1 - wpd1) +
    ∑ r ∈ Finset.Icc 1 (p - 1), c2 * 2 * (wd1 ^ r / (1 - wpd1)) * amBCoset p hp_odd w r

private def amPowMod (b : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m | n + 1, m => (b * amPowMod b n m) % m
private lemma amPowMod_eq (b e m : ℕ) : amPowMod b e m = b ^ e % m := by
  induction e with
  | zero => simp [amPowMod]
  | succ n ih => rw [amPowMod, ih, pow_succ', Nat.mul_mod_mod]
private lemma amExpHi {y r : ℝ} (hy : 0 ≤ y) (h1 : y ≤ 1)
    (hr : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 * (7 / 4320) < r) : Real.exp y < r := by
  have hb := Real.exp_bound (show |y| ≤ 1 by rw [abs_of_nonneg hy]; exact h1) (n := 6) (by decide)
  rw [abs_of_nonneg hy, show ((6 : ℕ).succ : ℝ) / ((6 : ℕ).factorial * (6 : ℕ)) = (7 : ℝ) / 4320 by norm_num [Nat.factorial]] at hb
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb; norm_num at hb; linarith [(abs_le.mp hb).2]
private lemma amExpLo {y r : ℝ} (hy : 0 ≤ y) (hr : r < 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120) : r < Real.exp y := by
  have hb := Real.sum_le_exp_of_nonneg hy 6; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb; norm_num at hb; linarith
private lemma amDerivArtanh {u : ℝ} (h1p : 0 < 1 + u) (h1m : 0 < 1 - u) :
    HasDerivAt (fun v : ℝ => Real.log ((1 + v) / (1 - v))) (2 / (1 - u ^ 2)) u := by
  have hq : HasDerivAt (fun v : ℝ => (1 + v) / (1 - v)) (2 / (1 - u) ^ 2) u :=
    (((hasDerivAt_id u).const_add 1).fun_div ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u))
      h1m.ne').congr_deriv (by dsimp [id]; ring)
  exact (hq.log (div_pos h1p h1m).ne').congr_deriv
    (by field_simp [h1p.ne', h1m.ne', (by nlinarith : 1 - u ^ 2 ≠ 0)]; ring)
private lemma amArtanhHi {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5) + 2 * t ^ 7 / (7 * (1 - t ^ 2)) := by
  let g : ℝ → ℝ := fun u => Real.log ((1 + u) / (1 - u)) - (2 * (u + u ^ 3 / 3 + u ^ 5 / 5) + 2 * u ^ 7 / (7 * (1 - t ^ 2)))
  have hd : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (2 * u ^ 6 / (1 - u ^ 2) - 2 * u ^ 6 / (1 - t ^ 2)) u := fun u hu => by
    have hP : HasDerivAt (fun v : ℝ => 2 * (v + v ^ 3 / 3 + v ^ 5 / 5)) (2 * (1 + u ^ 2 + u ^ 4)) u :=
      ((((hasDerivAt_id u).fun_add ((hasDerivAt_pow 3 u).div_const 3)).fun_add ((hasDerivAt_pow 5 u).div_const 5)).const_mul 2).congr_deriv (by ring)
    have hR : HasDerivAt (fun v : ℝ => 2 * v ^ 7 / (7 * (1 - t ^ 2))) (2 * u ^ 6 / (1 - t ^ 2)) u :=
      (((hasDerivAt_pow 7 u).const_mul 2).div_const (7 * (1 - t ^ 2))).congr_deriv (by field_simp [(by nlinarith : 1 - t ^ 2 ≠ 0)]; ring)
    exact ((amDerivArtanh (by linarith [hu.1]) (by linarith [hu.2, ht1])).fun_sub (hP.fun_add hR)).congr_deriv
      (by field_simp [(by nlinarith [hu.1, hu.2, ht1] : 1 - u ^ 2 ≠ 0), (by nlinarith : 1 - t ^ 2 ≠ 0)]; ring)
  have h := (antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by rw [(hd u (interior_subset hu)).deriv]
                    linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * u ^ 6) (by nlinarith : 0 < 1 - t ^ 2)
                      (by nlinarith [(interior_subset hu).1, (interior_subset hu).2] : 1 - t ^ 2 ≤ 1 - u ^ 2)]))
    ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  dsimp [g] at h; simp at h; linarith
private lemma amArtanhLo {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : 2 * (t + t ^ 3 / 3) ≤ Real.log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := fun u => Real.log ((1 + u) / (1 - u)) - 2 * (u + u ^ 3 / 3)
  have hd : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (2 * u ^ 4 / (1 - u ^ 2)) u := fun u hu => by
    have hQ : HasDerivAt (fun v : ℝ => 2 * (v + v ^ 3 / 3)) (2 * (1 + u ^ 2)) u :=
      (((hasDerivAt_id u).fun_add ((hasDerivAt_pow 3 u).div_const 3)).const_mul 2).congr_deriv (by ring)
    exact ((amDerivArtanh (by linarith [hu.1]) (by linarith [hu.2, ht1])).fun_sub hQ).congr_deriv
      (by field_simp [(by nlinarith [hu.1, hu.2, ht1] : 1 - u ^ 2 ≠ 0)]; ring)
  have h := (monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by rw [(hd u (interior_subset hu)).deriv]
                    exact div_nonneg (by positivity) (by nlinarith [(interior_subset hu).1, (interior_subset hu).2, ht1])))
    ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  dsimp [g] at h; simp at h; linarith
private lemma amGeomDen_le {d₁ : ℕ} {w denHi : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1)
    (h : (1 - w ^ (2 * d₁)) / (1 - w ^ 2) ≤ denHi) : ∑ s ∈ Finset.Icc 1 d₁, w ^ (2 * (s - 1)) ≤ denHi := by
  have heq : ∑ s ∈ Finset.Icc 1 d₁, w ^ (2 * (s - 1)) = ∑ k ∈ Finset.range d₁, (w ^ 2) ^ k :=
    Finset.sum_nbij (fun s => s - 1)
      (fun s hs => by rcases Finset.mem_Icc.mp hs with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega))
      (fun a ha b hb hab => by
        rcases Finset.mem_Icc.mp ha with ⟨ha1, _⟩; rcases Finset.mem_Icc.mp hb with ⟨hb1, _⟩; dsimp only at hab; omega)
      (fun k hk => by
        have hkl := Finset.mem_range.mp hk; exact ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), Nat.add_sub_cancel k 1⟩)
      (fun _ _ => by rw [pow_mul])
  rw [heq, geom_sum_eq (by nlinarith : w ^ 2 ≠ 1), ← pow_mul]; exact h.trans_eq' (by field_simp [(by nlinarith : 1 - w ^ 2 ≠ 0), (by nlinarith : w ^ 2 - 1 ≠ 0)]; ring)
private lemma twinWeight_bracket_of_exp {p : ℕ} (hp : 5 ≤ p) {a b wlo whi : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) (ha : (p : ℝ) * ((2 : ℝ) ^ a - 1) < (p : ℝ) ^ a) (hb : (p : ℝ) ^ b < (p : ℝ) * ((2 : ℝ) ^ b - 1)) (hwlo : 0 < wlo) (h1 : Real.exp (b * Real.log 2) < 1 / wlo)
    (h2 : 1 / whi < Real.exp (a * Real.log 2)) (hwhi : 0 < whi) :
    wlo < twinWeightW p ∧ twinWeightW p < whi := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  let g : ℝ → ℝ := fun s => (p : ℝ) * ((2 : ℝ) ^ s - 1) - (p : ℝ) ^ s
  have hcont : ContinuousOn g (Set.Icc a b) :=
    ((continuous_const.mul ((Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).sub
      continuous_const)).sub (Real.continuous_const_rpow hp_pos.ne')).continuousOn
  have hga : g a < 0 := by show (p : ℝ) * ((2 : ℝ) ^ a - 1) - (p : ℝ) ^ a < 0; linarith
  have hgb : 0 < g b := by show 0 < (p : ℝ) * ((2 : ℝ) ^ b - 1) - (p : ℝ) ^ b; linarith
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Ioo hab.le hcont ⟨hga, hgb⟩
  have hseq : s = twinRootS p := twinRoot_eq_of_spec hp (lt_trans ha0 hs.1) (lt_trans hs.2 hb1) <| by
    rw [Real.rpow_sub hp_pos, Real.rpow_one]; exact (eq_div_iff hp_pos.ne').mpr (by dsimp [g] at hgs; linarith)
  rw [hseq] at hs
  have hw_eq : twinWeightW p = (Real.exp (twinRootS p * Real.log 2))⁻¹ := by
    unfold twinWeightW; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]; congr 1; ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num); rw [hw_eq]; have hhi1 : Real.exp (twinRootS p * Real.log 2) < 1 / wlo := (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hs.2 hlog2)).trans h1
  have hlo1 : 1 / whi < Real.exp (twinRootS p * Real.log 2) := h2.trans (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hs.1 hlog2))
  exact ⟨by rw [← one_div, lt_div_iff₀ (Real.exp_pos _)]; linarith [(lt_div_iff₀ hwlo).mp hhi1],
    by rw [← one_div, div_lt_iff₀ (Real.exp_pos _)]; linarith [(div_lt_iff₀ hwhi).mp hlo1]⟩
private lemma amBCoset_nn {p : ℕ} (hp_odd : p % 2 = 1) {w : ℝ} (hw : 0 ≤ w) (r : ℕ) : 0 ≤ amBCoset p hp_odd w r := by
  unfold amBCoset; exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    (Finset.sum_nonneg fun _ _ => by positivity)
private lemma amBCoset_ge_of_pairs {p : ℕ} (hp_odd : p % 2 = 1) (hp3 : 3 ≤ p) (r k1 : ℕ)
    (hk1 : k1 = (2 ^ (p - 1) - 1) / p) {w wlo whi denHi numLo : ℝ} (hwlo0 : 0 < wlo) (hlo : wlo ≤ w) (hhi : w ≤ whi)
    (hden_pos : 0 < denHi) (hnum_nn : 0 ≤ numLo) (hden : ∑ s ∈ Finset.Icc 1 (p - 1), whi ^ (2 * (s - 1)) ≤ denHi) (pairs : List (ℕ × ℕ)) (hnodup : pairs.Nodup)
    (hmem : pairs.all (fun x => (1 ≤ x.1) && (x.1 ≤ p - 1) && (1 ≤ x.2) && (x.2 ≤ p - 1) &&
      ((amPowMod ((p + 1) / 2) x.1 p + r * k1) % p == amPowMod ((p + 1) / 2) x.2 p)) = true)
    (hnum : numLo ≤ (pairs.map (fun x => wlo ^ (x.1 - 1 + (x.2 - 1)))).sum) :
    numLo / denHi ≤ amBCoset p hp_odd w r := by
  have hw0 : 0 < w := lt_of_lt_of_le hwlo0 hlo; have hok : ∀ x ∈ pairs, 1 ≤ x.1 ∧ x.1 ≤ p - 1 ∧ 1 ≤ x.2 ∧ x.2 ≤ p - 1 ∧
      (((p + 1) / 2 : ℕ) : ZMod p) ^ x.1 + ((r * ((2 ^ (p - 1) - 1) / p) : ℕ) : ZMod p) =
        (((p + 1) / 2 : ℕ) : ZMod p) ^ x.2 := fun x hx => by
    have hb := List.all_eq_true.mp hmem x hx; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, amPowMod_eq, hk1] at hb; refine ⟨hb.1.1.1.1, hb.1.1.1.2, hb.1.1.2, hb.1.2, ?_⟩
    have hm : (((p + 1) / 2) ^ x.1 + r * ((2 ^ (p - 1) - 1) / p)) % p = (((p + 1) / 2) ^ x.2) % p := by
      have := hb.2; rwa [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod] at this
    simpa only [Nat.cast_add, Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ p).mpr hm
  unfold amBCoset
  have hd_pos : 0 < ∑ s ∈ Finset.Icc 1 (p - 1), w ^ (2 * (s - 1)) :=
    Finset.sum_pos (fun _ _ => pow_pos hw0 _) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hd_le : ∑ s ∈ Finset.Icc 1 (p - 1), w ^ (2 * (s - 1)) ≤ denHi := (Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ hw0.le hhi _).trans hden; have hprod : (pairs.map (fun x => wlo ^ (x.1 - 1 + (x.2 - 1)))).sum ≤
      ∑ s ∈ Finset.Icc 1 (p - 1), ∑ σ ∈ Finset.Icc 1 (p - 1),
        if (((p + 1) / 2 : ℕ) : ZMod p) ^ s + ((r * ((2 ^ (p - 1) - 1) / p) : ℕ) : ZMod p) =
            (((p + 1) / 2 : ℕ) : ZMod p) ^ σ then w ^ (s - 1 + (σ - 1)) else 0 := by
    rw [← Finset.sum_product', ← List.sum_toFinset _ hnodup]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
      have hm := hok x (List.mem_toFinset.mp hx); exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm.1, hm.2.1⟩, Finset.mem_Icc.mpr ⟨hm.2.2.1, hm.2.2.2.1⟩⟩)
      (fun _ _ _ => by split_ifs <;> positivity)).trans' (Finset.sum_le_sum fun x hx => by
      rw [ite_eq_left (hok x (List.mem_toFinset.mp hx)).2.2.2.2]; exact pow_le_pow_left₀ hwlo0.le hlo _)
  exact (div_le_div_of_nonneg_right (hnum.trans hprod) hden_pos.le).trans
    (div_le_div_of_nonneg_left (hnum_nn.trans (hnum.trans hprod)) hd_pos hd_le)
private lemma amMu_minus_loss_gt_one_of_terms {p : ℕ} (hp : 5 ≤ p) (hp_odd : p % 2 = 1)
    {w wlo whi wdLo wdHi wpdHi c2Lo extraLo dsqHi : ℝ} (hwlo0 : 0 < wlo) (hlo : wlo < w) (hhi : w < whi) (hwhi1 : whi < 1) (hwd_lo : wdLo ≤ wlo ^ (p - 1)) (hwd_hi : whi ^ (p - 1) ≤ wdHi)
    (hwd_lo_pos : 0 < wdLo) (hwpd_hi : wdHi ^ p ≤ wpdHi) (hwpd_hi_lt1 : wpdHi < 1) (hc2_lo : c2Lo ≤ (p : ℝ) * (1 - whi) / (1 + whi)) (hc2_pos : 0 < c2Lo)
    (hextra : extraLo ≤ ∑ r ∈ Finset.Icc 1 (p - 1), 2 * (wdLo ^ r) * amBCoset p hp_odd w r) (hextra_nn : 0 ≤ extraLo)
    (hdsq_hi : (1 / (p : ℝ)) * ((1 - wdLo) / (1 + wdLo)) * ((1 + wpdHi) / (1 - wpdHi)) ≤ dsqHi)
    (hfinal : 1 < c2Lo * (1 + extraLo) * (1 - 2 / (p : ℝ)) / (1 - 2 / (p : ℝ) + dsqHi)) :
    1 < amMuH1 p hp_odd w - h2ProjLossWC p w (amMuH1 p hp_odd w) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hw0 : 0 < w := lt_trans hwlo0 hlo
  have hw1 : w < 1 := lt_trans hhi hwhi1
  have hwd_le : wdLo ≤ w ^ (p - 1) := hwd_lo.trans (pow_le_pow_left₀ hwlo0.le hlo.le _)
  have hwpd_hi' : (w ^ (p - 1)) ^ p ≤ wpdHi :=
    (pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ hw0.le hhi.le _).trans hwd_hi) _).trans hwpd_hi
  have hwpd_pos : 0 < (w ^ (p - 1)) ^ p := pow_pos (pow_pos hw0 _) _; have h1m_pos : 0 < 1 - (w ^ (p - 1)) ^ p := by linarith
  have hc2_le : c2Lo ≤ cTwoConst p w := hc2_lo.trans (by unfold cTwoConst; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith)
  have hmu_ge : c2Lo * (1 + extraLo) ≤ amMuH1 p hp_odd w := by
    unfold amMuH1; have hdiag : 1 ≤ (1 + (w ^ (p - 1)) ^ p) / (1 - (w ^ (p - 1)) ^ p) := by rw [one_le_div h1m_pos]; linarith
    have hsum_ge : extraLo ≤ ∑ r ∈ Finset.Icc 1 (p - 1), 2 * ((w ^ (p - 1)) ^ r / (1 - (w ^ (p - 1)) ^ p)) * amBCoset p hp_odd w r :=
      hextra.trans (Finset.sum_le_sum fun r _ => by
        have hq_r : 0 ≤ (w ^ (p - 1)) ^ r := pow_nonneg (pow_nonneg hw0.le _) r
        have h1 : wdLo ^ r ≤ (w ^ (p - 1)) ^ r / (1 - (w ^ (p - 1)) ^ p) :=
          (pow_le_pow_left₀ hwd_lo_pos.le hwd_le r).trans ((le_div_iff₀ h1m_pos).mpr (by nlinarith))
        nlinarith [amBCoset_nn hp_odd hw0.le r])
    have hpull : cTwoConst p w * (1 + (w ^ (p - 1)) ^ p) / (1 - (w ^ (p - 1)) ^ p) +
        ∑ r ∈ Finset.Icc 1 (p - 1), cTwoConst p w * 2 * ((w ^ (p - 1)) ^ r / (1 - (w ^ (p - 1)) ^ p)) * amBCoset p hp_odd w r =
      cTwoConst p w * ((1 + (w ^ (p - 1)) ^ p) / (1 - (w ^ (p - 1)) ^ p) +
        ∑ r ∈ Finset.Icc 1 (p - 1), 2 * ((w ^ (p - 1)) ^ r / (1 - (w ^ (p - 1)) ^ p)) * amBCoset p hp_odd w r) := by
      have hm : cTwoConst p w * ∑ r ∈ Finset.Icc 1 (p - 1),
          2 * ((w ^ (p - 1)) ^ r / (1 - (w ^ (p - 1)) ^ p)) * amBCoset p hp_odd w r =
        ∑ r ∈ Finset.Icc 1 (p - 1),
          cTwoConst p w * 2 * ((w ^ (p - 1)) ^ r / (1 - (w ^ (p - 1)) ^ p)) * amBCoset p hp_odd w r := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [mul_add (cTwoConst p w) ((1 + (w ^ (p - 1)) ^ p) / (1 - (w ^ (p - 1)) ^ p)), hm]; ring
    rw [hpull]; nlinarith
  have hd_le : deltaSqTh p (p - 1) w ≤ dsqHi := by
    unfold deltaSqTh; rw [show p * (p - 1) = (p - 1) * p by ring, pow_mul]; have hq_nn : 0 ≤ w ^ (p - 1) := pow_nonneg hw0.le _; have hq_le1 : w ^ (p - 1) ≤ 1 := pow_le_one₀ hw0.le hw1.le
    have hfrac1 : (1 - w ^ (p - 1)) / (1 + w ^ (p - 1)) ≤ (1 - wdLo) / (1 + wdLo) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hfrac2 : (1 + (w ^ (p - 1)) ^ p) / (1 - (w ^ (p - 1)) ^ p) ≤ (1 + wpdHi) / (1 - wpdHi) := by rw [div_le_div_iff₀ h1m_pos (by linarith)]; nlinarith
    have hfrac2_nn : 0 ≤ (1 + (w ^ (p - 1)) ^ p) / (1 - (w ^ (p - 1)) ^ p) := div_nonneg (by positivity) h1m_pos.le
    have h1wd_nn : 0 ≤ (1 - wdLo) / (1 + wdLo) := div_nonneg (by linarith [hwd_le, hq_le1]) (by linarith [hwd_lo_pos])
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hfrac1 (by positivity)) hfrac2 hfrac2_nn (mul_nonneg (by positivity) h1wd_nn)).trans hdsq_hi
  have h1m2 : 0 < 1 - 2 / (p : ℝ) := by linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hp5]
  have hd_nn : 0 ≤ deltaSqTh p (p - 1) w := by
    unfold deltaSqTh; have hq1 : w ^ (p - 1) < 1 := pow_lt_one₀ hw0.le hw1 (by omega); have hqp1 : w ^ (p * (p - 1)) < 1 := pow_lt_one₀ hw0.le hw1 (Nat.mul_ne_zero (by omega) (by omega))
    exact mul_nonneg (mul_nonneg (by positivity) (div_nonneg (by linarith) (by positivity))) (div_nonneg (by positivity) (by linarith))
  have hd_pos_den : 0 < 1 - 2 / (p : ℝ) + deltaSqTh p (p - 1) w := by linarith
  have hrew : amMuH1 p hp_odd w - h2ProjLossWC p w (amMuH1 p hp_odd w) =
      amMuH1 p hp_odd w * (1 - 2 / (p : ℝ)) / (1 - 2 / (p : ℝ) + deltaSqTh p (p - 1) w) := by
    unfold h2ProjLossWC h2ProjLossWCGen; have hnt : normTildeSqTh p (p - 1) w = 1 - 2 / (p : ℝ) + deltaSqTh p (p - 1) w := rfl; rw [hnt, eq_div_iff hd_pos_den.ne', sub_mul, div_mul_cancel₀ _ hd_pos_den.ne']; ring
  rw [hrew]; have hnum_nn : 0 ≤ c2Lo * (1 + extraLo) * (1 - 2 / (p : ℝ)) := mul_nonneg (mul_nonneg hc2_pos.le (by linarith)) h1m2.le
  exact hfinal.trans_le ((div_le_div_of_nonneg_left hnum_nn hd_pos_den (by linarith)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmu_ge h1m2.le) hd_pos_den.le))
private lemma witness_p3_lt_one :
    amMuH1 3 (by decide) ((1 : ℝ) / 2) = 9 / 7 ∧
    amMuH1 3 (by decide) ((1 : ℝ) / 2) - h2ProjLossWC 3 ((1 : ℝ) / 2) (amMuH1 3 (by decide) ((1 : ℝ) / 2)) = 27 / 34 ∧
    amMuH1 3 (by decide) ((1 : ℝ) / 2) - h2ProjLossWC 3 ((1 : ℝ) / 2) (amMuH1 3 (by decide) ((1 : ℝ) / 2)) < 1 := by
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  have hbc : ∀ r ∈ ({1, 2} : Finset ℕ), amBCoset 3 (by decide) ((1 : ℝ) / 2) r = 2 / 5 := fun r hr => by
    unfold amBCoset; dsimp only; rw [show (3 - 1 : ℕ) = 2 by decide, hIcc]; simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    rcases Finset.mem_insert.mp hr with rfl | hr2
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide)]; norm_num
    · rw [Finset.mem_singleton.mp hr2, ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; norm_num
  have hmu : amMuH1 3 (by decide) ((1 : ℝ) / 2) = 9 / 7 := by
    unfold amMuH1 cTwoConst; dsimp only; rw [show (3 - 1 : ℕ) = 2 by decide, hIcc,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hbc 1 (by decide), hbc 2 (by decide)]; norm_num
  exact ⟨hmu, by rw [hmu]; unfold h2ProjLossWC h2ProjLossWCGen normTildeSqTh deltaSqTh; rw [show (3 - 1 : ℕ) = 2 by decide]; norm_num,
    by rw [hmu]; unfold h2ProjLossWC h2ProjLossWCGen normTildeSqTh deltaSqTh; rw [show (3 - 1 : ℕ) = 2 by decide]; norm_num⟩
private lemma witness_p5_gt_one (hodd : 5 % 2 = 1) :
    1 < amMuH1 5 hodd (twinWeightW 5) - h2ProjLossWC 5 (twinWeightW 5) (amMuH1 5 hodd (twinWeightW 5)) := by
  have hl2_lo := Real.log_two_gt_d9; have hl2_hi := Real.log_two_lt_d9
  have h5_log : (16094 : ℝ) / 10000 < Real.log 5 ∧ Real.log 5 < (16095 : ℝ) / 10000 := by
    have hlo := amArtanhLo (t := 1 / 9) (by norm_num) (by norm_num); have hhi := amArtanhHi (t := 1 / 9) (by norm_num) (by norm_num)
    rw [show (1 + (1 : ℝ) / 9) / (1 - 1 / 9) = 5 / 4 by norm_num] at hlo hhi; norm_num at hlo hhi
    rw [show (5 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num; exact ⟨by linarith, by linarith⟩
  have hw := twinWeight_bracket_of_exp (p := 5) (a := 648 / 1000) (b := 654 / 1000) (wlo := 635 / 1000) (whi := 639 / 1000)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5)]
        have h1 := (Real.exp_lt_exp.mpr (by nlinarith : Real.log 2 * (648 / 1000) < 4492 / 10000)).trans (amExpHi (y := 4492 / 10000) (r := 15672 / 10000) (by norm_num) (by norm_num) (by norm_num))
        have h2 := amExpLo (y := 5214 / 10000) (r := 16843 / 10000) (by norm_num) (by norm_num); have h3 := Real.exp_lt_exp.mpr (by nlinarith : 2 * (5214 / 10000 : ℝ) < Real.log 5 * (648 / 1000))
        rw [show 2 * (5214 / 10000 : ℝ) = 5214 / 10000 + 5214 / 10000 by ring, Real.exp_add] at h3
        have hsq : (16843 / 10000 : ℝ) * (16843 / 10000) < Real.exp (5214 / 10000) * Real.exp (5214 / 10000) :=
          mul_lt_mul'' h2 h2 (by norm_num) (by norm_num)
        linarith [h1, h3, hsq])
    (by push_cast; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5)]
        have h1 := (amExpLo (y := 4533 / 10000) (r := 15734 / 10000) (by norm_num) (by norm_num)).trans (Real.exp_lt_exp.mpr (by nlinarith : 4533 / 10000 < Real.log 2 * (654 / 1000)))
        have h2 := amExpHi (y := 5264 / 10000) (r := 16929 / 10000) (by norm_num) (by norm_num) (by norm_num); have h3 := Real.exp_lt_exp.mpr (by nlinarith : Real.log 5 * (654 / 1000) < 2 * (5264 / 10000 : ℝ))
        rw [show 2 * (5264 / 10000 : ℝ) = 5264 / 10000 + 5264 / 10000 by ring, Real.exp_add] at h3; nlinarith [Real.exp_pos (5264 / 10000 : ℝ)])
    (by norm_num) ((Real.exp_lt_exp.mpr (by nlinarith : (654 / 1000 : ℝ) * Real.log 2 < 4534 / 10000)).trans (amExpHi (y := 4534 / 10000) (r := 1 / (635 / 1000)) (by norm_num) (by norm_num) (by norm_num)))
    ((amExpLo (y := 4491 / 10000) (r := 1 / (639 / 1000)) (by norm_num) (by norm_num)).trans (Real.exp_lt_exp.mpr (by nlinarith : 4491 / 10000 < (648 / 1000 : ℝ) * Real.log 2))) (by norm_num)
  have hb1 := amBCoset_ge_of_pairs (p := 5) hodd (by decide) 1 3 (by norm_num) (wlo := 635 / 1000) (whi := 639 / 1000) (denHi := 165 / 100) (numLo := 674 / 1000)
    (by norm_num) hw.1.le hw.2.le (by norm_num) (by norm_num) (amGeomDen_le (by norm_num) (by norm_num) (by norm_num)) [(1, 4), (2, 3), (4, 2)] (by decide) (by decide) (by norm_num)
  have hextra5 : 2 * (162 / 1000 : ℝ) * ((674 / 1000) / (165 / 100)) ≤
      ∑ r ∈ Finset.Icc 1 (5 - 1), 2 * ((162 / 1000 : ℝ) ^ r) * amBCoset 5 hodd (twinWeightW 5) r := by
    have h1 := mul_le_mul_of_nonneg_left hb1 (by norm_num : (0 : ℝ) ≤ 2 * (162 / 1000)); have h1' : 2 * (162 / 1000 : ℝ) * ((674 / 1000) / (165 / 100)) ≤
        2 * ((162 / 1000 : ℝ) ^ 1) * amBCoset 5 hodd (twinWeightW 5) 1 := by rw [show (162 / 1000 : ℝ) ^ 1 = 162 / 1000 from pow_one _]; exact h1
    exact h1'.trans (Finset.single_le_sum (f := fun r => 2 * ((162 / 1000 : ℝ) ^ r) * amBCoset 5 hodd (twinWeightW 5) r)
      (fun r _ => mul_nonneg (by positivity) (amBCoset_nn hodd (by linarith [hw.1]) r)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  exact amMu_minus_loss_gt_one_of_terms (p := 5) (by decide) hodd (wlo := 635 / 1000) (whi := 639 / 1000)
    (wdLo := 162 / 1000) (wdHi := 167 / 1000) (wpdHi := 1 / 1000) (c2Lo := 1101 / 1000) (extraLo := 2 * (162 / 1000) * ((674 / 1000) / (165 / 100))) (dsqHi := 145 / 1000)
    (by norm_num) hw.1 hw.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hextra5 (by norm_num) (by norm_num) (by norm_num)
private lemma hextra_pair_ge {p : ℕ} (hp : 3 ≤ p) (hodd : p % 2 = 1) {w wd b1 b2 : ℝ} (hw : 0 ≤ w) (hwd : 0 ≤ wd)
    (hb1 : b1 ≤ amBCoset p hodd w 1) (hb2 : b2 ≤ amBCoset p hodd w 2) :
    2 * wd * b1 + 2 * wd ^ 2 * b2 ≤ ∑ r ∈ Finset.Icc 1 (p - 1), 2 * (wd ^ r) * amBCoset p hodd w r := by
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 (p - 1) := fun r hr => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rcases hr with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r => 2 * (wd ^ r) * amBCoset p hodd w r) hsub fun r _ _ => mul_nonneg (by positivity) (amBCoset_nn hodd hw r)
  rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at hsum
  have ht1 : 2 * wd * b1 ≤ 2 * (wd ^ 1) * amBCoset p hodd w 1 := by
    rw [show wd ^ 1 = wd from pow_one _]; exact mul_le_mul_of_nonneg_left hb1 (by positivity)
  exact (add_le_add ht1 (mul_le_mul_of_nonneg_left hb2 (by positivity))).trans hsum
private lemma witness_p11_gt_one (hodd : 11 % 2 = 1) :
    1 < amMuH1 11 hodd (twinWeightW 11) - h2ProjLossWC 11 (twinWeightW 11) (amMuH1 11 hodd (twinWeightW 11)) := by
  have hl2_lo := Real.log_two_gt_d9; have hl2_hi := Real.log_two_lt_d9
  have h11_log : (23978 : ℝ) / 10000 < Real.log 11 ∧ Real.log 11 < (23979 : ℝ) / 10000 := by
    have hlo := amArtanhLo (t := 3 / 19) (by norm_num) (by norm_num); have hhi := amArtanhHi (t := 3 / 19) (by norm_num) (by norm_num)
    rw [show (1 + (3 : ℝ) / 19) / (1 - 3 / 19) = 11 / 8 by norm_num] at hlo hhi; norm_num at hlo hhi
    rw [show (11 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (11 / 8) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num; exact ⟨by linarith, by linarith⟩
  have hw := twinWeight_bracket_of_exp (p := 11) (a := 1945 / 10000) (b := 1972 / 10000) (wlo := 872 / 1000) (whi := 874 / 1000)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 11)]
        linarith [(Real.exp_lt_exp.mpr (by nlinarith : Real.log 2 * (1945 / 10000) < 1349 / 10000)).trans (amExpHi (y := 1349 / 10000) (r := 11445 / 10000) (by norm_num) (by norm_num) (by norm_num)),
          (amExpLo (y := 4663 / 10000) (r := 1594 / 1000) (by norm_num) (by norm_num)).trans (Real.exp_lt_exp.mpr (by nlinarith : 4663 / 10000 < Real.log 11 * (1945 / 10000)))])
    (by push_cast; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 11)]
        linarith [(amExpLo (y := 1366 / 10000) (r := 11463 / 10000) (by norm_num) (by norm_num)).trans (Real.exp_lt_exp.mpr (by nlinarith : 1366 / 10000 < Real.log 2 * (1972 / 10000))),
          (Real.exp_lt_exp.mpr (by nlinarith : Real.log 11 * (1972 / 10000) < 473 / 1000)).trans (amExpHi (y := 473 / 1000) (r := 1605 / 1000) (by norm_num) (by norm_num) (by norm_num))])
    (by norm_num) ((Real.exp_lt_exp.mpr (by nlinarith : (1972 / 10000 : ℝ) * Real.log 2 < 1367 / 10000)).trans (amExpHi (y := 1367 / 10000) (r := 1 / (872 / 1000)) (by norm_num) (by norm_num) (by norm_num)))
    ((amExpLo (y := 1348 / 10000) (r := 1 / (874 / 1000)) (by norm_num) (by norm_num)).trans (Real.exp_lt_exp.mpr (by nlinarith : 1348 / 10000 < (1945 / 10000 : ℝ) * Real.log 2))) (by norm_num)
  have hden := amGeomDen_le (d₁ := 11 - 1) (w := 874 / 1000) (denHi := 395 / 100) (by norm_num) (by norm_num) (by norm_num)
  have hb1 := amBCoset_ge_of_pairs (p := 11) hodd (by decide) 1 93 (by norm_num) (wlo := 872 / 1000) (whi := 874 / 1000) (denHi := 395 / 100) (numLo := 264 / 100)
    (by norm_num) hw.1.le hw.2.le (by norm_num) (by norm_num) hden [(2, 7), (3, 10), (4, 2), (5, 8), (6, 5), (7, 9), (8, 4), (9, 3), (10, 1)] (by decide) (by decide) (by norm_num)
  have hb2 := amBCoset_ge_of_pairs (p := 11) hodd (by decide) 2 93 (by norm_num) (wlo := 872 / 1000) (whi := 874 / 1000) (denHi := 395 / 100) (numLo := 319 / 100)
    (by norm_num) hw.1.le hw.2.le (by norm_num) (by norm_num) hden [(1, 6), (2, 9), (3, 1), (4, 7), (5, 4), (6, 8), (7, 3), (8, 2), (9, 10)] (by decide) (by decide) (by norm_num)
  have h11_d1 : (11 - 1 : ℕ) = 10 := by decide
  exact amMu_minus_loss_gt_one_of_terms (p := 11) (by decide) hodd (wlo := 872 / 1000) (whi := 874 / 1000) (wdLo := 254 / 1000) (wdHi := 261 / 1000) (wpdHi := 1 / 1000) (c2Lo := 739 / 1000) (extraLo := 2 * (254 / 1000) * ((264 / 100) / (395 / 100)) + 2 * (254 / 1000) ^ 2 * ((319 / 100) / (395 / 100))) (dsqHi := 542 / 10000) (by norm_num) hw.1 hw.2 (by norm_num) (by rw [h11_d1]; norm_num) (by rw [h11_d1]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hextra_pair_ge (by decide) hodd (by linarith [hw.1]) (by norm_num) hb1 hb2) (by norm_num) (by norm_num) (by norm_num)
private lemma witness_p13_gt_one (hodd : 13 % 2 = 1) : 1 < amMuH1 13 hodd (twinWeightW 13) - h2ProjLossWC 13 (twinWeightW 13) (amMuH1 13 hodd (twinWeightW 13)) := by
  have hl2_lo := Real.log_two_gt_d9; have hl2_hi := Real.log_two_lt_d9
  have h13_log : (25646 : ℝ) / 10000 < Real.log 13 ∧ Real.log 13 < (25650 : ℝ) / 10000 := by
    have hlo := amArtanhLo (t := 5 / 21) (by norm_num) (by norm_num); have hhi := amArtanhHi (t := 5 / 21) (by norm_num) (by norm_num)
    rw [show (1 + (5 : ℝ) / 21) / (1 - 5 / 21) = 13 / 8 by norm_num] at hlo hhi; norm_num at hlo hhi
    rw [show (13 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (13 / 8) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num; exact ⟨by linarith, by linarith⟩
  have hw := twinWeight_bracket_of_exp (p := 13) (a := 1555 / 10000) (b := 1582 / 10000) (wlo := 896 / 1000) (whi := 898 / 1000) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 13)]
        linarith [(Real.exp_lt_exp.mpr (by nlinarith : Real.log 2 * (1555 / 10000) < 1078 / 10000)).trans (amExpHi (y := 1078 / 10000) (r := 11139 / 10000) (by norm_num) (by norm_num) (by norm_num)),
          (amExpLo (y := 3987 / 10000) (r := 1489 / 1000) (by norm_num) (by norm_num)).trans (Real.exp_lt_exp.mpr (by nlinarith : 3987 / 10000 < Real.log 13 * (1555 / 10000)))])
    (by push_cast; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 13)]
        linarith [(amExpLo (y := 1096 / 10000) (r := 11158 / 10000) (by norm_num) (by norm_num)).trans (Real.exp_lt_exp.mpr (by nlinarith : 1096 / 10000 < Real.log 2 * (1582 / 10000))),
          (Real.exp_lt_exp.mpr (by nlinarith : Real.log 13 * (1582 / 10000) < 4058 / 10000)).trans (amExpHi (y := 4058 / 10000) (r := 1501 / 1000) (by norm_num) (by norm_num) (by norm_num))])
    (by norm_num) ((Real.exp_lt_exp.mpr (by nlinarith : (1582 / 10000 : ℝ) * Real.log 2 < 1097 / 10000)).trans (amExpHi (y := 1097 / 10000) (r := 1 / (896 / 1000)) (by norm_num) (by norm_num) (by norm_num)))
    ((amExpLo (y := 1077 / 10000) (r := 1 / (898 / 1000)) (by norm_num) (by norm_num)).trans (Real.exp_lt_exp.mpr (by nlinarith : 1077 / 10000 < (1555 / 10000 : ℝ) * Real.log 2))) (by norm_num)
  have hden := amGeomDen_le (d₁ := 13 - 1) (w := 898 / 1000) (denHi := 478 / 100) (by norm_num) (by norm_num) (by norm_num)
  have hb1 := amBCoset_ge_of_pairs (p := 13) hodd (by decide) 1 315 (by norm_num) (wlo := 896 / 1000) (whi := 898 / 1000) (denHi := 478 / 100) (numLo := 366 / 100) (by norm_num) hw.1.le hw.2.le (by norm_num) (by norm_num) hden [(1, 2), (3, 9), (4, 6), (5, 12), (6, 11), (7, 4), (8, 7), (9, 5), (10, 1), (11, 3), (12, 10)] (by decide) (by decide) (by norm_num)
  have hb2 := amBCoset_ge_of_pairs (p := 13) hodd (by decide) 2 315 (by norm_num) (wlo := 896 / 1000) (whi := 898 / 1000) (denHi := 478 / 100) (numLo := 340 / 100) (by norm_num) hw.1.le hw.2.le (by norm_num) (by norm_num) hden [(2, 8), (3, 5), (4, 11), (5, 10), (6, 3), (7, 6), (8, 4), (9, 12), (10, 2), (11, 9), (12, 1)] (by decide) (by decide) (by norm_num)
  have h13_d1 : (13 - 1 : ℕ) = 12 := by decide
  exact amMu_minus_loss_gt_one_of_terms (p := 13) (by decide) hodd (wlo := 896 / 1000) (whi := 898 / 1000) (wdLo := 267 / 1000) (wdHi := 275 / 1000) (wpdHi := 1 / 1000) (c2Lo := 698 / 1000) (extraLo := 2 * (267 / 1000) * ((366 / 100) / (478 / 100)) + 2 * (267 / 1000) ^ 2 * ((340 / 100) / (478 / 100))) (dsqHi := 446 / 10000) (by norm_num) hw.1 hw.2 (by norm_num) (by rw [h13_d1]; norm_num) (by rw [h13_d1]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hextra_pair_ge (by decide) hodd (by linarith [hw.1]) (by norm_num) hb1 hb2) (by norm_num) (by norm_num) (by norm_num)
/-- Rigorous threshold separation across `p = 3` (`< 1`) and `p = 5, 11, 13` (`> 1`). -/
theorem mu_am_minus_l_h2_wc_p_ge_threshold_gt_one_witnesses : (amMuH1 3 (by decide) ((1 : ℝ) / 2) = 9 / 7 ∧
      amMuH1 3 (by decide) ((1 : ℝ) / 2) - h2ProjLossWC 3 ((1 : ℝ) / 2) (amMuH1 3 (by decide) ((1 : ℝ) / 2)) = 27 / 34 ∧
      amMuH1 3 (by decide) ((1 : ℝ) / 2) - h2ProjLossWC 3 ((1 : ℝ) / 2) (amMuH1 3 (by decide) ((1 : ℝ) / 2)) < 1) ∧
    (1 < amMuH1 5 (by decide) (twinWeightW 5) - h2ProjLossWC 5 (twinWeightW 5) (amMuH1 5 (by decide) (twinWeightW 5))) ∧
    (1 < amMuH1 11 (by decide) (twinWeightW 11) - h2ProjLossWC 11 (twinWeightW 11) (amMuH1 11 (by decide) (twinWeightW 11))) ∧
    (1 < amMuH1 13 (by decide) (twinWeightW 13) - h2ProjLossWC 13 (twinWeightW 13) (amMuH1 13 (by decide) (twinWeightW 13))) :=
  ⟨witness_p3_lt_one, witness_p5_gt_one (by decide), witness_p11_gt_one (by decide), witness_p13_gt_one (by decide)⟩
end
end CollatzAnalytic.AmenableAffZpTwoStepBarrierBase
/- APAF Bioinformatics | AmenableAffZpTwoStepBarrierBase.lean | Approved | 2026-12-29 -/
