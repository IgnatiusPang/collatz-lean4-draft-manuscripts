/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Conductor-Raising Additive Fourier Cocycle, LTE Phase Cancellation, & `L^s` Derivative (`SB #674`)
Unconditional, non-closing Side-A theorems (`collatz_conjecture_closed = false`) for odd primes `p ≥ 3`,
`M : ℕ`, `α > 0` (`q = 2^(-α) ∈ (0, 1)`): (1) `klConductorFourierCocycle_exact` (+ `hNext_recurrence`,
`syracuseOddWeight_dft_eq`, `freq_proj_conductor_step`, generalising `#669`), (2) `lte_p_term_phase_cancellation`,
(3) `ls_branching_factor_deriv_eq_kp` (+ `s = 2` specialisation, threshold, `p = 5` twin witness).
Pure Mathlib-only imports; zero `#613`/`#614`/`#689`, `sorry`, `native_decide`, or `maxHeartbeats`.
-/

namespace CollatzAnalytic.KrasikovConductorFourierCocycleBase
noncomputable section
open scoped BigOperators

/-! ## 1. Additive Characters, Normalised DFT, & Syracuse Transfer Operator -/

/-- Normalised negative additive character `x ↦ exp(-2πi x.val / N)` on `ZMod N`. -/
def addCharNeg (N : ℕ) (x : ZMod N) : ℂ := Complex.exp (-2 * Real.pi * Complex.I * ((x.val : ℂ) / (N : ℂ)))
/-- Normalised additive discrete Fourier transform `f̂(m) = N⁻¹ ∑_{r < N} f(r) e(-m r / N)`. -/
def addDFT (N : ℕ) (f : ZMod N → ℂ) (m : ZMod N) : ℂ := (N : ℂ)⁻¹ * ∑ r ∈ Finset.range N, f r * addCharNeg N (m * r)
/-- Canonical inverse of `2` in `ZMod (p ^ k)` for odd `p`: `((p ^ k + 1) / 2 : ℕ)`. -/
def invTwoMod (p k : ℕ) : ZMod (p ^ k) := (((p ^ k + 1) / 2 : ℕ) : ZMod (p ^ k))
/-- Canonical ring projection `ZMod (p ^ (k' + 1)) →+* ZMod (p ^ k')`. -/
def projPrev (p k' : ℕ) : ZMod (p ^ (k' + 1)) →+* ZMod (p ^ k') :=
  ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ k')) (ZMod (p ^ k'))
/-- Odd-child embedding `u ↦ (p * u + 1) * 2⁻¹ mod p ^ (k' + 1)`. -/
def oddChild (p k' : ℕ) (u : ZMod (p ^ k')) : ZMod (p ^ (k' + 1)) :=
  ((p * u.val + 1 : ℕ) : ZMod (p ^ (k' + 1))) * invTwoMod p (k' + 1)
/-- Single-step Syracuse odd-child weight supported on `2 * s ≡ 1 (mod p)`. -/
def syracuseOddWeight (p k' : ℕ) (c_od : ℂ) (h_prev : ZMod (p ^ k') → ℂ) (s : ZMod (p ^ (k' + 1))) : ℂ :=
  if (2 * s).val % p = 1 then c_od * h_prev (((2 * s).val / p : ℕ) : ZMod (p ^ k')) else 0
/-- Exact `φ(p ^ (k' + 1))`-step doubling-orbit lift `h_{M+1}` from `h_prev`. -/
def hNext (p k' : ℕ) (q c_od : ℂ) (h_prev : ZMod (p ^ k') → ℂ) (r : ZMod (p ^ (k' + 1))) : ℂ :=
  let D := Nat.totient (p ^ (k' + 1))
  (1 - q ^ D)⁻¹ * ∑ j ∈ Finset.range D, q ^ j * syracuseOddWeight p k' c_od h_prev ((2 : ZMod (p ^ (k' + 1))) ^ j * r)

private lemma addCharNeg_natCast_modEq {N a b : ℕ} (hN : 0 < N) (h : a ≡ b [MOD N]) :
    Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) / (N : ℂ))) = Complex.exp (-2 * Real.pi * Complex.I * ((b : ℂ) / (N : ℂ))) := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h).symm
  have htc : (a : ℂ) = (b : ℂ) + (N : ℂ) * (t : ℂ) := by
    have h' := congr_arg (Int.cast (R := ℂ)) ht; push_cast at h'; linear_combination h'
  rw [show -2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) / (N : ℂ)) = -2 * Real.pi * Complex.I * ((b : ℂ) / (N : ℂ)) +
      ((-t : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by rw [htc]; push_cast; field_simp [Nat.cast_ne_zero.mpr hN.ne']; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma addCharNeg_mul_oddChild_split {p k' : ℕ} (hp : 0 < p) (a : ZMod (p ^ (k' + 1))) (u : ZMod (p ^ k')) :
    addCharNeg (p ^ (k' + 1)) (a * ((p * u.val + 1 : ℕ) : ZMod (p ^ (k' + 1)))) =
      addCharNeg (p ^ (k' + 1)) a * addCharNeg (p ^ k') (projPrev p k' a * u) := by
  have : NeZero (p ^ (k' + 1)) := ⟨(pow_pos hp _).ne'⟩; have : NeZero (p ^ k') := ⟨(pow_pos hp _).ne'⟩
  have h1 : addCharNeg (p ^ (k' + 1)) (a * ((p * u.val + 1 : ℕ) : ZMod (p ^ (k' + 1)))) =
      Complex.exp (-2 * Real.pi * Complex.I * (((a.val * (p * u.val + 1) : ℕ) : ℂ) / ((p ^ (k' + 1) : ℕ) : ℂ))) :=
    addCharNeg_natCast_modEq (pow_pos hp _) (by rw [ZMod.val_mul, ZMod.val_natCast]; exact (Nat.mod_modEq _ _).trans (Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)))
  have h2 : addCharNeg (p ^ k') (projPrev p k' a * u) =
      Complex.exp (-2 * Real.pi * Complex.I * (((a.val * u.val : ℕ) : ℂ) / ((p ^ k' : ℕ) : ℂ))) :=
    addCharNeg_natCast_modEq (pow_pos hp _) (by
      rw [ZMod.val_mul, show (projPrev p k' a).val = a.val % p ^ k' by
        rw [show projPrev p k' a = ((a.val : ℕ) : ZMod (p ^ k')) by rw [projPrev, ZMod.castHom_apply, ZMod.cast_eq_val], ZMod.val_natCast]]
      exact (Nat.mod_modEq _ _).trans (Nat.ModEq.mul_right _ (Nat.mod_modEq _ _)))
  rw [h1, h2, addCharNeg, ← Complex.exp_add, ← mul_add]; congr 2
  rw [show ((p ^ (k' + 1) : ℕ) : ℂ) = (p : ℂ) * ((p ^ k' : ℕ) : ℂ) by rw [pow_succ', Nat.cast_mul]]
  push_cast; field_simp [Nat.cast_ne_zero.mpr hp.ne', Nat.cast_ne_zero.mpr (pow_pos hp k').ne']; ring
lemma two_mul_invTwoMod {p k : ℕ} (hp_odd : p % 2 = 1) : (2 : ZMod (p ^ k)) * invTwoMod p k = 1 := by
  have hodd : p ^ k % 2 = 1 := by rw [Nat.pow_mod, hp_odd, one_pow]; decide
  have hcast : ((2 * ((p ^ k + 1) / 2) : ℕ) : ZMod (p ^ k)) = ((p ^ k + 1 : ℕ) : ZMod (p ^ k)) := by
    rw [show 2 * ((p ^ k + 1) / 2) = p ^ k + 1 by omega]
  simpa [invTwoMod, Nat.cast_mul, Nat.cast_add, ZMod.natCast_self] using hcast

private lemma two_pow_totient_eq_one {p k : ℕ} (hp_odd : p % 2 = 1) : (2 : ZMod (p ^ k)) ^ Nat.totient (p ^ k) = 1 := by
  have hcop : Nat.Coprime 2 (p ^ k) := (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.mod_eq_zero_of_dvd hd; omega).pow_right k
  simpa [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hcop)

private lemma two_mul_oddChild {p k' : ℕ} (hp_odd : p % 2 = 1) (u : ZMod (p ^ k')) :
    (2 : ZMod (p ^ (k' + 1))) * oddChild p k' u = ((p * u.val + 1 : ℕ) : ZMod (p ^ (k' + 1))) := by
  unfold oddChild; rw [mul_left_comm, two_mul_invTwoMod hp_odd, mul_one]

private lemma oddChild_lt {p k' : ℕ} (hp : 2 ≤ p) (u : ZMod (p ^ k')) : p * u.val + 1 < p ^ (k' + 1) := by
  have : NeZero (p ^ k') := ⟨(pow_pos (by omega : 0 < p) _).ne'⟩
  calc p * u.val + 1 < p * u.val + p := by omega
    _ = p * (u.val + 1) := by ring
    _ ≤ p * p ^ k' := Nat.mul_le_mul_left p (ZMod.val_lt u)
    _ = p ^ (k' + 1) := (pow_succ' p k').symm
private lemma sum_range_eq_sum_zmod {N : ℕ} [NeZero N] (g : ZMod N → ℂ) :
    ∑ r ∈ Finset.range N, g (r : ZMod N) = ∑ r : ZMod N, g r :=
  Finset.sum_nbij (fun r : ℕ => (r : ZMod N)) (fun _ _ => Finset.mem_univ _)
    (fun _ ha _ hb heq => by
      have hv := congr_arg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha), ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at hv)
    (fun x _ => ⟨x.val, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt x)), ZMod.natCast_zmod_val x⟩) (fun _ _ => rfl)
private def mulTwoPowEquiv {p k : ℕ} (hp_odd : p % 2 = 1) (j : ℕ) : ZMod (p ^ k) ≃ ZMod (p ^ k) where
  toFun r := (2 : ZMod (p ^ k)) ^ j * r
  invFun s := (invTwoMod p k) ^ j * s
  left_inv r := by dsimp only; rw [← mul_assoc, ← mul_pow, mul_comm (invTwoMod p k), two_mul_invTwoMod hp_odd, one_pow, one_mul]
  right_inv s := by dsimp only; rw [← mul_assoc, ← mul_pow, two_mul_invTwoMod hp_odd, one_pow, one_mul]
/-! ## 2. Exact Conductor-Raising Fourier Cocycle & Recurrence -/
/-- Exact geometric-sum recurrence confirming `hNext` solves `h(r) - q h(2r) = w(r)`. -/
theorem hNext_recurrence {p k' : ℕ} (hp_odd : p % 2 = 1) {q : ℂ}
    (hq : q ^ Nat.totient (p ^ (k' + 1)) ≠ 1) (c_od : ℂ) (h_prev : ZMod (p ^ k') → ℂ) (r : ZMod (p ^ (k' + 1))) :
    hNext p k' q c_od h_prev r - q * hNext p k' q c_od h_prev (2 * r) = syracuseOddWeight p k' c_od h_prev r := by
  set D := Nat.totient (p ^ (k' + 1)); set w := syracuseOddWeight p k' c_od h_prev
  have hshift : q * ∑ j ∈ Finset.range D, q ^ j * w ((2 : ZMod (p ^ (k' + 1))) ^ j * (2 * r)) =
      ∑ j ∈ Finset.range D, q ^ (j + 1) * w ((2 : ZMod (p ^ (k' + 1))) ^ (j + 1) * r) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (2 : ZMod (p ^ (k' + 1))) ^ j * (2 * r) = (2 : ZMod (p ^ (k' + 1))) ^ (j + 1) * r by
      rw [pow_succ (2 : ZMod (p ^ (k' + 1))) j]; ring, pow_succ q j]; ring
  have htel : ∑ j ∈ Finset.range D, q ^ j * w ((2 : ZMod (p ^ (k' + 1))) ^ j * r) -
      ∑ j ∈ Finset.range D, q ^ (j + 1) * w ((2 : ZMod (p ^ (k' + 1))) ^ (j + 1) * r) = (1 - q ^ D) * w r := by
    have h1 := Finset.sum_range_succ' (fun j => q ^ j * w ((2 : ZMod (p ^ (k' + 1))) ^ j * r)) D
    rw [show ∑ j ∈ Finset.range D, q ^ (j + 1) * w ((2 : ZMod (p ^ (k' + 1))) ^ (j + 1) * r) =
      ∑ j ∈ Finset.range (D + 1), q ^ j * w ((2 : ZMod (p ^ (k' + 1))) ^ j * r) - w r by rw [h1]; simp,
      Finset.sum_range_succ (fun j => q ^ j * w ((2 : ZMod (p ^ (k' + 1))) ^ j * r)) D,
      two_pow_totient_eq_one hp_odd, one_mul]; ring
  show (1 - q ^ D)⁻¹ * ∑ j ∈ Finset.range D, q ^ j * w ((2 : ZMod (p ^ (k' + 1))) ^ j * r) -
      q * ((1 - q ^ D)⁻¹ * ∑ j ∈ Finset.range D, q ^ j * w ((2 : ZMod (p ^ (k' + 1))) ^ j * (2 * r))) = w r
  rw [show q * ((1 - q ^ D)⁻¹ * ∑ j ∈ Finset.range D, q ^ j * w ((2 : ZMod (p ^ (k' + 1))) ^ j * (2 * r))) =
      (1 - q ^ D)⁻¹ * (q * ∑ j ∈ Finset.range D, q ^ j * w ((2 : ZMod (p ^ (k' + 1))) ^ j * (2 * r))) by ring,
    hshift, ← mul_sub, htel, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hq.symm), one_mul]

/-- Exact affine-offset splitting of the DFT of `syracuseOddWeight`. -/
theorem syracuseOddWeight_dft_eq {p k' : ℕ} (hp_odd : p % 2 = 1) (hp : 2 ≤ p)
    (c_od : ℂ) (h_prev : ZMod (p ^ k') → ℂ) (a : ZMod (p ^ (k' + 1))) :
    addDFT (p ^ (k' + 1)) (syracuseOddWeight p k' c_od h_prev) a =
      (c_od / (p : ℂ)) * addCharNeg (p ^ (k' + 1)) (invTwoMod p (k' + 1) * a) *
        addDFT (p ^ k') h_prev (projPrev p k' (invTwoMod p (k' + 1) * a)) := by
  have hp_pos : 0 < p := by omega
  have : NeZero (p ^ (k' + 1)) := ⟨(pow_pos hp_pos _).ne'⟩
  have : NeZero (p ^ k') := ⟨(pow_pos hp_pos _).ne'⟩
  have hsum_eq : ∑ s : ZMod (p ^ (k' + 1)), syracuseOddWeight p k' c_od h_prev s * addCharNeg (p ^ (k' + 1)) (a * s) =
      ∑ u : ZMod (p ^ k'), c_od * h_prev u * addCharNeg (p ^ (k' + 1)) (a * oddChild p k' u) := by
    rw [show ∑ s : ZMod (p ^ (k' + 1)), syracuseOddWeight p k' c_od h_prev s * addCharNeg (p ^ (k' + 1)) (a * s) =
        ∑ s ∈ Finset.univ.filter (fun s : ZMod (p ^ (k' + 1)) => (2 * s).val % p = 1),
          syracuseOddWeight p k' c_od h_prev s * addCharNeg (p ^ (k' + 1)) (a * s) by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun s _ => by by_cases hs : (2 * s).val % p = 1 <;> simp [syracuseOddWeight, hs]]
    refine (Finset.sum_nbij (oddChild p k') ?_ ?_ ?_ ?_).symm
    · intro u _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [two_mul_oddChild hp_odd u, ZMod.val_natCast_of_lt (oddChild_lt hp u), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · intro u₁ _ u₂ _ heq
      have hv := congr_arg ZMod.val (show ((p * u₁.val + 1 : ℕ) : ZMod (p ^ (k' + 1))) =
        ((p * u₂.val + 1 : ℕ) : ZMod (p ^ (k' + 1))) by rw [← two_mul_oddChild hp_odd u₁, ← two_mul_oddChild hp_odd u₂, heq])
      rw [ZMod.val_natCast_of_lt (oddChild_lt hp u₁), ZMod.val_natCast_of_lt (oddChild_lt hp u₂)] at hv
      exact ZMod.val_injective (p ^ k') (Nat.eq_of_mul_eq_mul_left hp_pos (by omega))
    · intro s hs
      have hmod : (2 * s).val % p = 1 := (Finset.mem_filter.mp hs).2
      have hslt : (2 * s).val < p * p ^ k' := lt_of_lt_of_eq (ZMod.val_lt (2 * s)) (pow_succ' p k')
      refine ⟨(((2 * s).val / p : ℕ) : ZMod (p ^ k')), Finset.mem_univ _, ?_⟩
      change ((p * (((2 * s).val / p : ℕ) : ZMod (p ^ k')).val + 1 : ℕ) : ZMod (p ^ (k' + 1))) * invTwoMod p (k' + 1) = s
      rw [ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul hslt), show p * ((2 * s).val / p) + 1 = (2 * s).val by
        have := Nat.div_add_mod (2 * s).val p; omega, ZMod.natCast_zmod_val,
        mul_assoc, mul_comm s, ← mul_assoc, two_mul_invTwoMod hp_odd, one_mul]
    · intro u _
      have hval : ((2 : ZMod (p ^ (k' + 1))) * oddChild p k' u).val = p * u.val + 1 := by
        rw [two_mul_oddChild hp_odd u, ZMod.val_natCast_of_lt (oddChild_lt hp u)]
      simp [syracuseOddWeight, hval, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < p),
        Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega : 1 < p)]
  unfold addDFT
  rw [sum_range_eq_sum_zmod (g := fun s => syracuseOddWeight p k' c_od h_prev s * addCharNeg (p ^ (k' + 1)) (a * s)),
    sum_range_eq_sum_zmod (g := fun u => h_prev u * addCharNeg (p ^ k') (projPrev p k' (invTwoMod p (k' + 1) * a) * u)), hsum_eq]
  have hterm : ∀ u : ZMod (p ^ k'), c_od * h_prev u * addCharNeg (p ^ (k' + 1)) (a * oddChild p k' u) =
      c_od * addCharNeg (p ^ (k' + 1)) (invTwoMod p (k' + 1) * a) *
        (h_prev u * addCharNeg (p ^ k') (projPrev p k' (invTwoMod p (k' + 1) * a) * u)) := fun u => by
    rw [show a * oddChild p k' u = (invTwoMod p (k' + 1) * a) * ((p * u.val + 1 : ℕ) : ZMod (p ^ (k' + 1))) by
      unfold oddChild; ring, addCharNeg_mul_oddChild_split hp_pos]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hpk0 : ((p ^ k' : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hp_pos k').ne'
  rw [show ((p ^ (k' + 1) : ℕ) : ℂ) = (p : ℂ) * ((p ^ k' : ℕ) : ℂ) by rw [pow_succ', Nat.cast_mul]]; field_simp [hp0, hpk0]

/-- Exact conductor-raising additive `ZMod (p ^ (M + 2))` DFT cocycle for `h_{M+1}`. -/
theorem klConductorFourierCocycle_exact {p M : ℕ} (hp : p.Prime) (hp_odd : 3 ≤ p)
    {alpha : ℝ} (halpha : 0 < alpha) (h_prev : ZMod (p ^ (M + 1)) → ℂ) (m : ZMod (p ^ (M + 2))) :
    let D := Nat.totient (p ^ (M + 2)); let q : ℝ := (2 : ℝ) ^ (-alpha); let c_od : ℝ := (p : ℝ) * (1 - q)
    (q : ℂ) ^ D ≠ 1 ∧
    addDFT (p ^ (M + 2)) (hNext p (M + 1) (q : ℂ) (c_od : ℂ) h_prev) m =
      ((c_od : ℂ) / ((p : ℂ) * (1 - (q : ℂ) ^ D))) * ∑ j ∈ Finset.range D,
        (q : ℂ) ^ j * addCharNeg (p ^ (M + 2)) ((invTwoMod p (M + 2)) ^ (j + 1) * m) *
          addDFT (p ^ (M + 1)) h_prev (projPrev p (M + 1) ((invTwoMod p (M + 2)) ^ (j + 1) * m)) := by
  have hp2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have : NeZero (p ^ (M + 2)) := ⟨(pow_pos hp.pos _).ne'⟩
  set D := Nat.totient (p ^ (M + 2)); set q : ℝ := (2 : ℝ) ^ (-alpha); set c_od : ℝ := (p : ℝ) * (1 - q)
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _; have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨by exact_mod_cast (pow_lt_one₀ hq0.le hq1 (Nat.totient_pos.mpr (pow_pos hp.pos _)).ne').ne, ?_⟩
  have hinner : ∀ j ∈ Finset.range D, ((p ^ (M + 2) : ℕ) : ℂ)⁻¹ * ∑ r : ZMod (p ^ (M + 2)), (q : ℂ) ^ j *
        (syracuseOddWeight p (M + 1) (c_od : ℂ) h_prev ((2 : ZMod (p ^ (M + 2))) ^ j * r) * addCharNeg (p ^ (M + 2)) (m * r)) =
      (q : ℂ) ^ j * (((c_od : ℂ) / (p : ℂ)) * addCharNeg (p ^ (M + 2)) ((invTwoMod p (M + 2)) ^ (j + 1) * m) *
        addDFT (p ^ (M + 1)) h_prev (projPrev p (M + 1) ((invTwoMod p (M + 2)) ^ (j + 1) * m))) := by
    intro j _; rw [← Finset.mul_sum]
    have hbij : ∑ r : ZMod (p ^ (M + 2)), syracuseOddWeight p (M + 1) (c_od : ℂ) h_prev ((2 : ZMod (p ^ (M + 2))) ^ j * r) * addCharNeg (p ^ (M + 2)) (m * r) =
      ∑ s : ZMod (p ^ (M + 2)), syracuseOddWeight p (M + 1) (c_od : ℂ) h_prev s * addCharNeg (p ^ (M + 2)) (((invTwoMod p (M + 2)) ^ j * m) * s) :=
      (Finset.sum_congr rfl fun r _ => by
        have hinv : (invTwoMod p (M + 2)) ^ j * (2 : ZMod (p ^ (M + 2))) ^ j = 1 := by rw [← mul_pow, mul_comm, two_mul_invTwoMod hp2, one_pow]
        have harg : (invTwoMod p (M + 2)) ^ j * m * ((2 : ZMod (p ^ (M + 2))) ^ j * r) = m * r := by
          calc _ = ((invTwoMod p (M + 2)) ^ j * (2 : ZMod (p ^ (M + 2))) ^ j) * (m * r) := by ring
            _ = m * r := by rw [hinv, one_mul]
        show _ = syracuseOddWeight _ _ _ _ ((2 : ZMod (p ^ (M + 2))) ^ j * r) * addCharNeg _ ((invTwoMod p (M + 2)) ^ j * m * ((2 : ZMod (p ^ (M + 2))) ^ j * r)); rw [harg]).trans
        (Equiv.sum_comp (mulTwoPowEquiv hp2 j) (fun s => syracuseOddWeight p (M + 1) (c_od : ℂ) h_prev s * addCharNeg (p ^ (M + 2)) (((invTwoMod p (M + 2)) ^ j * m) * s)))
    rw [hbij]
    have hdft := syracuseOddWeight_dft_eq hp2 (by omega) (c_od : ℂ) h_prev ((invTwoMod p (M + 2)) ^ j * m)
    rw [show invTwoMod p (M + 2) * ((invTwoMod p (M + 2)) ^ j * m) = (invTwoMod p (M + 2)) ^ (j + 1) * m by rw [pow_succ (invTwoMod p (M + 2)) j]; ring] at hdft
    calc _ = (q : ℂ) ^ j * addDFT (p ^ (M + 2)) (syracuseOddWeight p (M + 1) (c_od : ℂ) h_prev) ((invTwoMod p (M + 2)) ^ j * m) := by
          unfold addDFT; rw [sum_range_eq_sum_zmod (g := fun s => syracuseOddWeight p (M + 1) (c_od : ℂ) h_prev s * addCharNeg (p ^ (M + 2)) (((invTwoMod p (M + 2)) ^ j * m) * s))]; ring
      _ = _ := by rw [hdft]
  unfold addDFT
  rw [sum_range_eq_sum_zmod (g := fun r => hNext p (M + 1) (q : ℂ) (c_od : ℂ) h_prev r * addCharNeg (p ^ (M + 2)) (m * r))]
  unfold hNext; simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  calc _ = (1 - (q : ℂ) ^ D)⁻¹ * ∑ j ∈ Finset.range D, ((p ^ (M + 2) : ℕ) : ℂ)⁻¹ * ∑ r : ZMod (p ^ (M + 2)),
          (q : ℂ) ^ j * (syracuseOddWeight p (M + 1) (c_od : ℂ) h_prev ((2 : ZMod (p ^ (M + 2))) ^ j * r) * addCharNeg (p ^ (M + 2)) (m * r)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        dsimp only [D]; simp_rw [mul_assoc]; rw [← Finset.mul_sum, mul_left_comm]
    _ = (1 - (q : ℂ) ^ D)⁻¹ * ∑ j ∈ Finset.range D, (q : ℂ) ^ j * (((c_od : ℂ) / (p : ℂ)) * addCharNeg (p ^ (M + 2)) ((invTwoMod p (M + 2)) ^ (j + 1) * m) *
          addDFT (p ^ (M + 1)) h_prev (projPrev p (M + 1) ((invTwoMod p (M + 2)) ^ (j + 1) * m))) := by rw [Finset.sum_congr rfl hinner]
    _ = _ := by
        rw [show ((c_od : ℂ) / ((p : ℂ) * (1 - (q : ℂ) ^ D))) = (1 - (q : ℂ) ^ D)⁻¹ * ((c_od : ℂ) / (p : ℂ)) by rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by dsimp only [addDFT]; ring

/-- Projection `projPrev` maps conductor `c` (`2 ≤ c ≤ k' + 1`, `c' = c - 1`) to exact conductor `c'`. -/
theorem freq_proj_conductor_step {p k' c' u j : ℕ} (hp : p.Prime) (hp_odd : 3 ≤ p)
    (hc1 : 1 ≤ c') (hc2 : c' ≤ k') (hu : ¬ p ∣ u) :
    let m : ZMod (p ^ (k' + 1)) := ((u * p ^ (k' - c') : ℕ) : ZMod (p ^ (k' + 1)))
    let m' := projPrev p k' ((invTwoMod p (k' + 1)) ^ (j + 1) * m)
    p ^ (k' - c') ∣ m'.val ∧ ¬ p ^ (k' - c' + 1) ∣ m'.val := by
  have hp2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hv_le : k' - c' + 1 ≤ k' := by omega
  set v := k' - c'; set inv2N := (p ^ (k' + 1) + 1) / 2; set a := inv2N ^ (j + 1) * u
  have ha_ndvd : ¬ p ∣ a := fun hd => by
    rcases hp.dvd_mul.mp hd with hpow | hu'
    · have h2 : 2 * inv2N = p ^ (k' + 1) + 1 := by
        have : p ^ (k' + 1) % 2 = 1 := by rw [Nat.pow_mod, hp2, one_pow]; decide
        omega
      have hd1 : p ∣ 2 * inv2N := dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hpow) 2
      rw [h2] at hd1; exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p (Nat.succ_ne_zero k'))).mp hd1)
    · exact hu hu'
  have hm'_val : (projPrev p k' ((invTwoMod p (k' + 1)) ^ (j + 1) * ((u * p ^ v : ℕ) : ZMod (p ^ (k' + 1))))).val =
      (a * p ^ v) % p ^ k' := by
    rw [map_mul, map_pow, map_natCast, invTwoMod, map_natCast, show (inv2N : ZMod (p ^ k')) ^ (j + 1) *
      ((u * p ^ v : ℕ) : ZMod (p ^ k')) = ((a * p ^ v : ℕ) : ZMod (p ^ k')) by push_cast [a]; ring, ZMod.val_natCast]
  refine ⟨by rw [hm'_val]; exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow p (by omega))).mpr (dvd_mul_left _ _), ?_⟩
  rw [hm'_val, Nat.dvd_mod_iff (Nat.pow_dvd_pow p hv_le)]; intro hd; rw [pow_succ'] at hd
  exact ha_ndvd ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos v)).mp (by simpa [mul_comm, mul_left_comm] using hd))

/-! ## 3. Exact `p`-Term LTE Phase Cancellation & 4. `L^s` Branching Factor Derivative -/
/-- Exact complex geometric-sum identity underlying `p`-term `LTE` conductor grouping. -/
theorem lte_p_term_phase_cancellation {p : ℕ} {q_d ω : ℂ} (hω : ω ^ p = 1) (hq_d : q_d ^ p ≠ 1) :
    (1 - q_d ^ p)⁻¹ * ∑ t ∈ Finset.range p, (q_d * ω) ^ t = (1 - q_d * ω)⁻¹ := by
  have h1 : (1 - q_d * ω) ≠ 0 := fun h0 =>
    hq_d (by have := congr_arg (fun z : ℂ => z ^ p) (sub_eq_zero.mp h0).symm; simpa [mul_pow, hω] using this)
  have h2 : (1 - q_d ^ p) ≠ 0 := sub_ne_zero.mpr hq_d.symm
  have hgeom : (∑ t ∈ Finset.range p, (q_d * ω) ^ t) * (1 - q_d * ω) = 1 - q_d ^ p := by
    have hg := geom_sum_mul (q_d * ω) p; rw [mul_pow, hω, mul_one] at hg; linear_combination -hg
  field_simp [h1, h2]; exact hgeom

/-- `L^s` branching factor `c_F(p, q, s) = p ^ (s - 1) * (1 - q) ^ s / (1 - q ^ s)`. -/
def lsBranchingFactor (p : ℕ) (q s : ℝ) : ℝ := (p : ℝ) ^ (s - 1) * (1 - q) ^ s / (1 - q ^ s)
/-- Kahane-Peyriere entropy `kp(p, q) = log(p (1 - q)) + (q / (1 - q)) log q`. -/
def kahanePeyriereEntropy (p : ℕ) (q : ℝ) : ℝ := Real.log ((p : ℝ) * (1 - q)) + (q / (1 - q)) * Real.log q

/-- Exact derivative of `log c_F(p, q, s)` at `s = 1` equals `kahanePeyriereEntropy p q`. -/
theorem ls_branching_factor_hasDerivAt_eq_kp {p : ℕ} {q : ℝ} (hp : 2 ≤ p) (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (fun s => Real.log (lsBranchingFactor p q s)) (kahanePeyriereEntropy p q) 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have h1q_pos : 0 < 1 - q := by linarith
  have hev : (fun s => Real.log (lsBranchingFactor p q s)) =ᶠ[nhds (1 : ℝ)]
      (fun s => (s - 1) * Real.log (p : ℝ) + s * Real.log (1 - q) - Real.log (1 - q ^ s)) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with s hs
    unfold lsBranchingFactor
    rw [Real.log_div (mul_pos (Real.rpow_pos_of_pos hp_pos _) (Real.rpow_pos_of_pos h1q_pos _)).ne'
      (by linarith [Real.rpow_lt_one hq0.le hq1 hs] : 0 < 1 - q ^ s).ne',
      Real.log_mul (Real.rpow_pos_of_pos hp_pos _).ne' (Real.rpow_pos_of_pos h1q_pos _).ne',
      Real.log_rpow hp_pos, Real.log_rpow h1q_pos]
  have hd1 : HasDerivAt (fun s : ℝ => (s - 1) * Real.log (p : ℝ)) (Real.log (p : ℝ)) 1 := by simpa using ((hasDerivAt_id (1 : ℝ)).sub_const 1).mul_const (Real.log (p : ℝ))
  have hd2 : HasDerivAt (fun s : ℝ => s * Real.log (1 - q)) (Real.log (1 - q)) 1 := by simpa using (hasDerivAt_id (1 : ℝ)).mul_const (Real.log (1 - q))
  have hd_pow : HasDerivAt (fun s : ℝ => 1 - q ^ s) (-(q * Real.log q)) 1 := by
    convert (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (by simpa [Real.rpow_one, mul_comm] using (hasDerivAt_id (1 : ℝ)).const_rpow hq0 : HasDerivAt (fun s : ℝ => q ^ s) (q * Real.log q) 1) using 1; ring
  have hd3 : HasDerivAt (fun s : ℝ => Real.log (1 - q ^ s)) (-(q * Real.log q) / (1 - q)) 1 := by simpa [Real.rpow_one] using hd_pow.log (by simpa [Real.rpow_one] using h1q_pos.ne')
  rw [← show Real.log (p : ℝ) + Real.log (1 - q) - -(q * Real.log q) / (1 - q) = kahanePeyriereEntropy p q by unfold kahanePeyriereEntropy; rw [Real.log_mul hp_pos.ne' h1q_pos.ne']; ring]
  exact ((hd1.add hd2).sub hd3).congr_of_eventuallyEq hev

/-- `deriv` form of `ls_branching_factor_hasDerivAt_eq_kp`. -/
theorem ls_branching_factor_deriv_eq_kp {p : ℕ} {q : ℝ} (hp : 2 ≤ p) (hq0 : 0 < q) (hq1 : q < 1) :
    deriv (fun s => Real.log (lsBranchingFactor p q s)) 1 = kahanePeyriereEntropy p q := (ls_branching_factor_hasDerivAt_eq_kp hp hq0 hq1).deriv
/-- Exact `s = 2` specialisation `c_F(p, q, 2) = p * (1 - q) / (1 + q)`. -/
theorem ls_branching_factor_at_two {p : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    lsBranchingFactor p q 2 = (p : ℝ) * (1 - q) / (1 + q) := by
  unfold lsBranchingFactor
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, Real.rpow_two,
    show 1 - q ^ 2 = (1 - q) * (1 + q) by ring]; field_simp [show 1 - q ≠ 0 by linarith, show 1 + q ≠ 0 by linarith]
/-- Exact `L^2` divergence threshold `1 < c_F(p, q, 2) ↔ q < (p - 1) / (p + 1)`. -/
theorem lsBranchingFactor_two_gt_one_iff {p : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    1 < lsBranchingFactor p q 2 ↔ q < ((p : ℝ) - 1) / ((p : ℝ) + 1) := by
  rw [ls_branching_factor_at_two hq0 hq1, one_lt_div (by linarith), lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith
/-- Explicit `p = 5` twin-regime witness: `c_F(5, 2^{-0.65091864}, 2) > 1` (`L^2` divergence). -/
theorem lsBranchingFactor_p5_twin_gt_one : 1 < lsBranchingFactor 5 ((2 : ℝ) ^ (-(65091864 / 100000000 : ℝ))) 2 := by
  set α : ℝ := 65091864 / 100000000; set q : ℝ := (2 : ℝ) ^ (-α)
  rw [lsBranchingFactor_two_gt_one_iff (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num [α]))]
  have h32 : (3 : ℝ) / 2 < (2 : ℝ) ^ (13 / 20 : ℝ) := by
    by_contra h; push Not at h; have hp20 := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) h 20
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (13 / 20 : ℝ)), ← Real.rpow_mul (by norm_num)] at hp20; norm_num at hp20
  have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 3 / 2)
    (lt_of_lt_of_le h32 (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show (13 : ℝ) / 20 ≤ α by norm_num [α])))
  rw [Real.rpow_neg (by norm_num)]; norm_num; linarith

/-! ## 5. Bundled Non-Closing Flagship Theorem & Non-Vacuity Witness -/
/-- Bundled `SB #674` Side-A flagship (`collatz_conjecture_closed = false`). -/
theorem krasikov_conductor_fourier_cocycle_base_core {p M : ℕ} (hp : p.Prime) (hp_odd : 3 ≤ p)
    {alpha : ℝ} (halpha : 0 < alpha) (h_prev : ZMod (p ^ (M + 1)) → ℂ) (m : ZMod (p ^ (M + 2)))
    {q_d ω : ℂ} (hω : ω ^ p = 1) (hq_d : q_d ^ p ≠ 1) :
    let D := Nat.totient (p ^ (M + 2)); let q : ℝ := (2 : ℝ) ^ (-alpha); let c_od : ℝ := (p : ℝ) * (1 - q)
    (q : ℂ) ^ D ≠ 1 ∧
    (addDFT (p ^ (M + 2)) (hNext p (M + 1) (q : ℂ) (c_od : ℂ) h_prev) m =
      ((c_od : ℂ) / ((p : ℂ) * (1 - (q : ℂ) ^ D))) * ∑ j ∈ Finset.range D,
        (q : ℂ) ^ j * addCharNeg (p ^ (M + 2)) ((invTwoMod p (M + 2)) ^ (j + 1) * m) *
          addDFT (p ^ (M + 1)) h_prev (projPrev p (M + 1) ((invTwoMod p (M + 2)) ^ (j + 1) * m))) ∧
    ((1 - q_d ^ p)⁻¹ * ∑ t ∈ Finset.range p, (q_d * ω) ^ t = (1 - q_d * ω)⁻¹) ∧
    (HasDerivAt (fun s => Real.log (lsBranchingFactor p q s)) (kahanePeyriereEntropy p q) 1 ∧
      deriv (fun s => Real.log (lsBranchingFactor p q s)) 1 = kahanePeyriereEntropy p q ∧
      lsBranchingFactor p q 2 = (p : ℝ) * (1 - q) / (1 + q)) := by
  have hq0 : 0 < (2 : ℝ) ^ (-alpha) := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : (2 : ℝ) ^ (-alpha) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨hqD, hc⟩ := klConductorFourierCocycle_exact hp hp_odd halpha h_prev m
  exact ⟨hqD, hc, lte_p_term_phase_cancellation hω hq_d, ls_branching_factor_hasDerivAt_eq_kp (by omega) hq0 hq1,
    ls_branching_factor_deriv_eq_kp (by omega) hq0 hq1, ls_branching_factor_at_two hq0 hq1⟩

/-- Non-vacuity witness at `p = 3, M = 1, α = 1`, `ω = exp(2πi/3)`, `q_d = 1/2`. -/
theorem krasikov_conductor_fourier_cocycle_base_nonvacuous_p3 :
    ∃ (ω q_d : ℂ), ω ^ 3 = 1 ∧ ω ≠ 1 ∧ q_d ^ 3 ≠ 1 ∧ lsBranchingFactor 3 (1 / 2 : ℝ) 2 = 1 ∧
      (1 - q_d ^ 3)⁻¹ * ∑ t ∈ Finset.range 3, (q_d * ω) ^ t = (1 - q_d * ω)⁻¹ := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω : ω ^ 3 = 1 := by rw [← Complex.exp_nat_mul, show (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3) = 2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]
  have hω_ne : ω ≠ 1 := fun h => by
    have him := congr_arg Complex.im h; dsimp only [ω] at him
    rw [show (2 : ℂ) * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three, Complex.one_im] at him
    linarith [show 0 < Real.sqrt 3 / 2 by positivity]
  exact ⟨ω, 1 / 2, hω, hω_ne, by norm_num, by rw [ls_branching_factor_at_two (by norm_num) (by norm_num)]; norm_num,
    lte_p_term_phase_cancellation hω (by norm_num)⟩
end
end CollatzAnalytic.KrasikovConductorFourierCocycleBase
/- APAF Bioinformatics | KrasikovConductorFourierCocycleBase.lean | Approved | 2026-12-26 -/
