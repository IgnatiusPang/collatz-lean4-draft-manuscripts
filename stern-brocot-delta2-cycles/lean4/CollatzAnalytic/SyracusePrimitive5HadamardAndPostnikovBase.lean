import CollatzAnalytic.SyracusePrimitive5CharactersBase

/-!
# Syracuse 5-Adic Primitive Hadamard Flatness and Postnikov Base

Extends `CollatzAnalytic.SyracusePrimitive5CharactersBase` with unconditional proofs of:
1. Exact mod-5 quadratic Gauss sum `odd_gauss5_eval` (`5 ∤ m`).
2. Unified exact 5-adic Postnikov stationary-phase evaluation
   (`syracuseKStepKernel5_postnikov_exact`, `syracuseCouplingG5_postnikov_exact`) for all
   `M ≥ 2`, `k ≥ 1`, and primitive modes `m, m'`, with NO `M = 3` anomaly and purely real
   prefactor `postnikovEps5 M m ∈ {+1, -1}`.
3. Exact `k`-step flatness and `C`-covariance (`syracuseKStepKernel5_flatness_and_covariance`),
   Complex Hadamard flatness (`syracuseCouplingG5_complex_hadamard_flatness`),
   exact column isometry `G_M^* G_M = 5 * I`, and unit row `ℓ²`-norm squared
   (`syracuseCouplingG5_column_isometry_and_row_norm`).

Pure Mathlib / `Finset.sum` base module for Wave 132 (`SB #755`). Makes no claim
that the Collatz conjecture, Wall 3 (`Q1`), or `p5_twin` `Q1` is closed.
-/

namespace CollatzAnalytic

open Finset Complex
open scoped BigOperators

/-! ## Section 4: Exact 5-Adic Postnikov Stationary-Phase Formula -/

/-- Legendre symbol modulo `5` taking values `{+1, -1}` on `5 ∤ m`. -/
def leg5 (m : ℕ) : ℝ := if m % 5 = 1 ∨ m % 5 = 4 then 1 else -1

/-- Exact 5-adic Postnikov stationary-phase prefactor `ε_M^{(5)}(m)` (purely real `±1`, no `M = 3` anomaly). -/
noncomputable def postnikovEps5 (M m : ℕ) : ℂ :=
  if M % 2 = 0 then 1 else (leg5 m : ℂ)

lemma norm_postnikovEps5 (M m : ℕ) : ‖postnikovEps5 M m‖ = 1 := by
  unfold postnikovEps5; split_ifs
  · simp
  · simp only [Complex.norm_real]; unfold leg5; split_ifs <;> norm_num

/-- Exact mod-5 quadratic Gauss sum for all `m` with `¬ (5 ∣ m)`. -/
theorem odd_gauss5_eval (m : ℕ) (hm : ¬ (5 ∣ m)) :
    ∑ j ∈ Finset.range 5, eZ 5 (-(m : ℤ) * (j : ℤ) ^ 2) = (leg5 m : ℂ) * (Real.sqrt 5 : ℂ) := by
  have hsum5 : eZ 5 0 + eZ 5 1 + eZ 5 2 + eZ 5 3 + eZ 5 4 = 0 := by
    have hg := eZ_geom_sum (by norm_num : 0 < 5) 1
    simp only [one_mul] at hg
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hg
    simpa [Nat.cast_ofNat] using hg
  rw [eZ_zero] at hsum5
  have hcos_eq : ∀ a : ℤ, eZ 5 a + eZ 5 (-a) = ((2 * Real.cos (2 * Real.pi * (a : ℝ) / 5) : ℝ) : ℂ) := fun a => by
    have he : ∀ z : ℤ, eZ 5 z = Complex.exp (((2 * Real.pi * (z : ℝ) / 5 : ℝ) : ℂ) * Complex.I) := fun z => by
      unfold eZ; congr 1; push_cast; ring
    rw [he a, he (-a), Complex.exp_mul_I, Complex.exp_mul_I,
      show ((2 * Real.pi * ((-a : ℤ) : ℝ) / 5 : ℝ) : ℂ) = -((2 * Real.pi * (a : ℝ) / 5 : ℝ) : ℂ) by push_cast; ring,
      Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
    push_cast; ring
  let xR : ℝ := 2 * Real.cos (2 * Real.pi / 5)
  let yR : ℝ := 2 * Real.cos (4 * Real.pi / 5)
  have hx : eZ 5 1 + eZ 5 4 = (xR : ℂ) := by
    have h4 : eZ 5 4 = eZ 5 (-1) := eZ_modEq (q := 5) (by norm_num) (by rw [Int.ModEq]; norm_num)
    rw [h4, hcos_eq 1]
    exact congrArg Complex.ofReal (congrArg (fun u => 2 * Real.cos u) (by push_cast; ring))
  have hy : eZ 5 2 + eZ 5 3 = (yR : ℂ) := by
    have h3 : eZ 5 3 = eZ 5 (-2) := eZ_modEq (q := 5) (by norm_num) (by rw [Int.ModEq]; norm_num)
    rw [h3, hcos_eq 2]
    exact congrArg Complex.ofReal (congrArg (fun u => 2 * Real.cos u) (by push_cast; ring))
  have hxy_sum : xR + yR = -1 := by
    have hc : ((xR + yR : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_add, ← hx, ← hy, Complex.ofReal_neg, Complex.ofReal_one]
      linear_combination hsum5
    exact Complex.ofReal_injective hc
  have hxy_prod : xR * yR = -1 := by
    have hc : ((xR * yR : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) := by
      push_cast; rw [← hx, ← hy]
      calc (eZ 5 1 + eZ 5 4) * (eZ 5 2 + eZ 5 3)
          = eZ 5 (1 + 2) + eZ 5 (1 + 3) + eZ 5 (4 + 2) + eZ 5 (4 + 3) := by
              simp_rw [eZ_add]; ring
        _ = eZ 5 3 + eZ 5 4 + eZ 5 1 + eZ 5 2 := by
              rw [show eZ 5 (4 + 2) = eZ 5 1 from eZ_modEq (by norm_num) (by rw [Int.ModEq]; norm_num),
                show eZ 5 (4 + 3) = eZ 5 2 from eZ_modEq (by norm_num) (by rw [Int.ModEq]; norm_num)]
              norm_num
        _ = -1 := by linear_combination hsum5
    exact_mod_cast hc
  have hx_pos : 0 < 1 + 2 * xR := by
    have hc : 0 < Real.cos (2 * Real.pi / 5) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    dsimp [xR]; linarith
  have hx_eval : 1 + 2 * xR = Real.sqrt 5 := by
    have hsq : (1 + 2 * xR) ^ 2 = 5 := by nlinarith [hxy_sum, hxy_prod]
    rw [← hsq, Real.sqrt_sq hx_pos.le]
  have hy_eval : 1 + 2 * yR = -Real.sqrt 5 := by linarith [hxy_sum, hx_eval]
  have hL : ∑ j ∈ Finset.range 5, eZ 5 (-(m : ℤ) * (j : ℤ) ^ 2) =
      1 + 2 * (eZ 5 (-(m : ℤ)) + eZ 5 (m : ℤ)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : eZ 5 (-(m : ℤ) * ((0 : ℕ) : ℤ) ^ 2) = 1 := by simp [eZ_zero]
    have h1 : eZ 5 (-(m : ℤ) * ((1 : ℕ) : ℤ) ^ 2) = eZ 5 (-(m : ℤ)) := by norm_num
    have h2 : eZ 5 (-(m : ℤ) * ((2 : ℕ) : ℤ) ^ 2) = eZ 5 (m : ℤ) := eZ_modEq (by norm_num) (Int.modEq_iff_dvd.mpr ⟨m, by ring⟩)
    have h3 : eZ 5 (-(m : ℤ) * ((3 : ℕ) : ℤ) ^ 2) = eZ 5 (m : ℤ) := eZ_modEq (by norm_num) (Int.modEq_iff_dvd.mpr ⟨2 * m, by ring⟩)
    have h4 : eZ 5 (-(m : ℤ) * ((4 : ℕ) : ℤ) ^ 2) = eZ 5 (-(m : ℤ)) := eZ_modEq (by norm_num) (Int.modEq_iff_dvd.mpr ⟨3 * m, by ring⟩)
    rw [h0, h1, h2, h3, h4]; ring
  rw [hL]
  have hcases : m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
  rcases hcases with h1 | h2 | h3 | h4
  · have hm1 : (m : ℤ) ≡ 1 [ZMOD 5] := by rw [Int.ModEq]; omega
    rw [show leg5 m = 1 by simp [leg5, h1], eZ_modEq (by norm_num) hm1.neg, eZ_modEq (by norm_num) hm1,
      show eZ 5 (-1) = eZ 5 4 from eZ_modEq (by norm_num) (by rw [Int.ModEq]; norm_num), add_comm (eZ 5 4), hx]
    simpa [one_mul] using congrArg Complex.ofReal hx_eval
  · have hm2 : (m : ℤ) ≡ 2 [ZMOD 5] := by rw [Int.ModEq]; omega
    rw [show leg5 m = -1 by simp [leg5, h2], eZ_modEq (by norm_num) hm2.neg, eZ_modEq (by norm_num) hm2,
      show eZ 5 (-2) = eZ 5 3 from eZ_modEq (by norm_num) (by rw [Int.ModEq]; norm_num), add_comm (eZ 5 3), hy]
    simpa [neg_mul, one_mul] using congrArg Complex.ofReal hy_eval
  · have hm3 : (m : ℤ) ≡ 3 [ZMOD 5] := by rw [Int.ModEq]; omega
    rw [show leg5 m = -1 by simp [leg5, h3], eZ_modEq (by norm_num) hm3.neg, eZ_modEq (by norm_num) hm3,
      show eZ 5 (-3) = eZ 5 2 from eZ_modEq (by norm_num) (by rw [Int.ModEq]; norm_num), hy]
    simpa [neg_mul, one_mul] using congrArg Complex.ofReal hy_eval
  · have hm4 : (m : ℤ) ≡ 4 [ZMOD 5] := by rw [Int.ModEq]; omega
    rw [show leg5 m = 1 by simp [leg5, h4], eZ_modEq (by norm_num) hm4.neg, eZ_modEq (by norm_num) hm4,
      show eZ 5 (-4) = eZ 5 1 from eZ_modEq (by norm_num) (by rw [Int.ModEq]; norm_num), hx]
    simpa [one_mul] using congrArg Complex.ofReal hx_eval

private noncomputable def kernelTerm5 (M k m' m w : ℕ) : ℂ :=
  chi5Pow M m w * starRingEnd ℂ (chi5Pow (M + k) m' ((5 ^ k * w + 1) % 5 ^ (M + k)))

private lemma kernelTerm5_eq_raw (M k m' m w : ℕ) :
    chi5Pow M m w * starRingEnd ℂ (chi5Pow (M + k) m' ((5 ^ k * (w : ℤ) + 1).emod (5 ^ (M + k) : ℤ)).toNat) =
    kernelTerm5 M k m' m w := by
  have : ((5 ^ k * (w : ℤ) + 1).emod (5 ^ (M + k) : ℤ)).toNat = (5 ^ k * w + 1) % 5 ^ (M + k) := by
    have h : (5 ^ k * (w : ℤ) + 1) = ((5 ^ k * w + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [h]; exact nat_emod5_toNat _ _
  simp [kernelTerm5, this]

private lemma kernelTerm5_mod_eq {M k m' m w₁ w₂ : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hw₁ : ¬ (5 ∣ w₁))
    (h : w₁ ≡ w₂ [MOD 5 ^ M]) : kernelTerm5 M k m' m w₁ = kernelTerm5 M k m' m w₂ := by
  unfold kernelTerm5
  have h1 : 5 ^ k * w₁ + 1 ≡ 5 ^ k * w₂ + 1 [MOD 5 ^ (M + k)] := by
    simpa [show 5 ^ k * 5 ^ M = 5 ^ (M + k) by rw [← pow_add]; congr 1; omega] using (h.mul_left' (5 ^ k)).add_right 1
  rw [chi5Pow_mod_eq hM hw₁ h, chi5Pow_mod_eq (by omega) (ndvd5_mod (by omega) (ndvd5_5k_add1 hk))
    ((Nat.mod_modEq _ _).trans (h1.trans (Nat.mod_modEq _ _).symm))]

private lemma chi5Pow_affine_shift {M k s m' w₁ d t v : ℕ}
    (hk : 1 ≤ k) (hs : 1 ≤ s) (hsM : s ≤ M) (h2s : M ≤ 2 * s + k)
    (hd : (5 ^ k * w₁ + 1) * d ≡ 1 [MOD 5 ^ (M - s)])
    (hv : uCoeff5 (s + k - 1) * v ≡ 1 [MOD 5 ^ (M - s)]) :
    chi5Pow (M + k) m' ((5 ^ k * (w₁ * (1 + 5 ^ s * t)) + 1) % 5 ^ (M + k)) =
      chi5Pow (M + k) m' ((5 ^ k * w₁ + 1) % 5 ^ (M + k)) * eZ (5 ^ (M - s)) ((m' : ℤ) * (w₁ * d) * (v * t)) := by
  have harg : 5 ^ k * (w₁ * (1 + 5 ^ s * t)) + 1 ≡ (5 ^ k * w₁ + 1) * (1 + 5 ^ (s + k) * (w₁ * d * t)) [MOD 5 ^ (M + k)] := by
    rw [show 5 ^ k * (w₁ * (1 + 5 ^ s * t)) + 1 = (5 ^ k * w₁ + 1) + 5 ^ (s + k) * (w₁ * t) by rw [pow_add]; ring,
      show (5 ^ k * w₁ + 1) * (1 + 5 ^ (s + k) * (w₁ * d * t)) = (5 ^ k * w₁ + 1) + 5 ^ (s + k) * (((5 ^ k * w₁ + 1) * d) * (w₁ * t)) by ring]
    have hmul := (hd.symm.mul_right (w₁ * t)).mul_left' (5 ^ (s + k))
    rw [show 5 ^ (s + k) * 5 ^ (M - s) = 5 ^ (M + k) by rw [← pow_add]; congr 1; omega] at hmul
    simpa using hmul.add_left (5 ^ k * w₁ + 1)
  rw [chi5Pow_mod_eq (by omega) (ndvd5_mod (by omega) (ndvd5_5k_add1 hk)) ((Nat.mod_modEq _ _).trans harg),
    chi5Pow_mul (by omega) (ndvd5_5k_add1 hk) (ndvd5_one_add (by omega)),
    chi5Pow_mod_eq (by omega) (ndvd5_mod (by omega) (ndvd5_5k_add1 hk)) (Nat.mod_modEq _ _),
    chi5Pow_one_add_lin (s + k) (M + k) m' v (w₁ * d * t) (by omega) (by omega) (by omega)
      (by rwa [show M + k - (s + k) = M - s by omega]),
    show M + k - (s + k) = M - s by omega]
  congr 2; push_cast; ring

private lemma kernelTerm5_coset_lin {M k s m' m w₁ d v t : ℕ}
    (hM : 1 ≤ M) (hk : 1 ≤ k) (hs : 1 ≤ s) (hsM : s ≤ M) (h2s : M ≤ 2 * s) (hw₁ : ¬ (5 ∣ w₁))
    (hv : uCoeff5 (s - 1) * v ≡ 1 [MOD 5 ^ (M - s)]) (hd : (5 ^ k * w₁ + 1) * d ≡ 1 [MOD 5 ^ (M - s)]) :
    kernelTerm5 M k m' m (w₁ * (1 + 5 ^ s * t)) =
      kernelTerm5 M k m' m w₁ * eZ (5 ^ (M - s)) (((m : ℤ) - m' * w₁ * d) * v * t) := by
  have hu_k : uCoeff5 (s + k - 1) * v ≡ 1 [MOD 5 ^ (M - s)] := by
    rw [show s + k - 1 = (s - 1) + k by omega]
    exact (((uCoeff5_congr_add (s - 1) k).of_dvd (Nat.pow_dvd_pow 5 (by omega))).mul_right v).trans hv
  unfold kernelTerm5
  rw [chi5Pow_mul hM hw₁ (ndvd5_one_add hs), chi5Pow_one_add_lin s M m v t hs hsM h2s hv,
    chi5Pow_affine_shift hk hs hsM (by omega) hd hu_k, map_mul, eZ_conj]
  calc _ = chi5Pow M m w₁ * starRingEnd ℂ (chi5Pow (M + k) m' ((5 ^ k * w₁ + 1) % 5 ^ (M + k))) *
            (eZ (5 ^ (M - s)) ((m : ℤ) * v * t) * eZ (5 ^ (M - s)) (-((m' : ℤ) * (w₁ * d) * (v * t)))) := by ring
    _ = chi5Pow M m w₁ * starRingEnd ℂ (chi5Pow (M + k) m' ((5 ^ k * w₁ + 1) % 5 ^ (M + k))) *
            eZ (5 ^ (M - s)) (((m : ℤ) - m' * w₁ * d) * v * t) := by rw [← eZ_add]; congr 2; ring

private lemma crit_iff_phase_dvd5 {q k m' m w₁ d v : ℕ} (hv_cop : IsCoprime (v : ℤ) (q : ℤ))
    (hd : ((5 ^ k * w₁ + 1 : ℕ) : ℤ) * d ≡ 1 [ZMOD (q : ℤ)]) :
    (q : ℤ) ∣ ((m : ℤ) - m' * w₁ * d) * v ↔ (w₁ : ℤ) * ((m' : ℤ) - (5 : ℤ) ^ k * m) ≡ m [ZMOD (q : ℤ)] := by
  constructor
  · intro h
    have h2 : (m : ℤ) ≡ m' * w₁ * d [ZMOD q] :=
      Int.modEq_iff_dvd.mpr (by convert (hv_cop.symm.dvd_of_dvd_mul_right h).neg_right using 1; ring)
    have h3 : ((5 ^ k * w₁ + 1 : ℕ) : ℤ) * m ≡ m' * w₁ [ZMOD q] :=
      (h2.mul_left _).trans <| by
        calc ((5 ^ k * w₁ + 1 : ℕ) : ℤ) * ((m' : ℤ) * w₁ * d)
            = ((m' : ℤ) * w₁) * (((5 ^ k * w₁ + 1 : ℕ) : ℤ) * d) := by ring
          _ ≡ ((m' : ℤ) * w₁) * 1 [ZMOD q] := hd.mul_left _
          _ = _ := mul_one _
    rw [Int.modEq_iff_dvd] at h3 ⊢; convert h3.neg_right using 1; push_cast; ring
  · intro h
    have h3 : ((5 ^ k * w₁ + 1 : ℕ) : ℤ) * m ≡ m' * w₁ [ZMOD q] := by
      rw [Int.modEq_iff_dvd] at h ⊢; convert h.neg_right using 1; push_cast; ring
    have h2 : (m : ℤ) ≡ m' * w₁ * d [ZMOD q] :=
      calc (m : ℤ) = (m : ℤ) * 1 := (mul_one _).symm
        _ ≡ (m : ℤ) * (((5 ^ k * w₁ + 1 : ℕ) : ℤ) * d) [ZMOD q] := hd.symm.mul_left _
        _ = (((5 ^ k * w₁ + 1 : ℕ) : ℤ) * m) * d := by ring
        _ ≡ ((m' : ℤ) * w₁) * d [ZMOD q] := h3.mul_right d
    exact dvd_mul_of_dvd_left (by convert (Int.modEq_iff_dvd.mp h2).neg_right using 1; ring) _

private lemma kernelTerm5_eq_crit_coset {M k s m' m w₁ w₂ : ℕ}
    (hM : 1 ≤ M) (hk : 1 ≤ k) (hs : 1 ≤ s) (hsM : s ≤ M) (h2s : M ≤ 2 * s)
    (hw₁ : ¬ (5 ∣ w₁)) (hcong : w₁ ≡ w₂ [MOD 5 ^ s])
    (hcrit : (w₁ : ℤ) * ((m' : ℤ) - (5 : ℤ) ^ k * m) ≡ m [ZMOD (5 ^ (M - s) : ℤ)]) :
    kernelTerm5 M k m' m w₂ = kernelTerm5 M k m' m w₁ := by
  obtain ⟨v, hv⟩ := exists_inv5 (a := uCoeff5 (s - 1)) (n := M - s) (by
    have := (sixteen_pow_five_pow_eq (s - 1)).2; omega)
  obtain ⟨d, hd⟩ := exists_inv5 (a := 5 ^ k * w₁ + 1) (n := M - s) (ndvd5_5k_add1 hk)
  obtain ⟨vinv, hvinv⟩ := exists_inv5 (a := w₁) (n := M) hw₁
  have h1 : vinv * w₂ ≡ 1 [MOD 5 ^ s] :=
    (hcong.symm.mul_left vinv).trans (by rw [mul_comm]; exact hvinv.of_dvd (Nat.pow_dvd_pow 5 hsM))
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (mul_pos_modEq1_5 hs h1)).mp h1.symm
  have hw2 : w₁ * (1 + 5 ^ s * t) ≡ w₂ [MOD 5 ^ M] := by
    rw [show 1 + 5 ^ s * t = vinv * w₂ by have := mul_pos_modEq1_5 hs h1; omega, ← mul_assoc]; simpa using hvinv.mul_right w₂
  rw [← kernelTerm5_mod_eq hM hk (ndvd5_mul hw₁ (ndvd5_one_add hs)) hw2,
    kernelTerm5_coset_lin hM hk hs hsM h2s hw₁ hv hd,
    (eZ_eq_one_iff (by positivity) _).mpr (dvd_mul_of_dvd_left
      ((crit_iff_phase_dvd5 (isCoprime_inv5 hv) (Int.natCast_modEq_iff.mpr hd)).mpr hcrit) _), mul_one]

private lemma sum_unitMod5Pow_coset (M s : ℕ) (hs : 1 ≤ s) (hsM : s ≤ M) (f : ℕ → ℂ) :
    ∑ w ∈ unitMod5Pow M, f w =
      ∑ w₁ ∈ unitMod5Pow s, ∑ t ∈ Finset.range (5 ^ (M - s)), f ((w₁ * (1 + 5 ^ s * t)) % 5 ^ M) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_nbij (fun p : ℕ × ℕ => (p.1 * (1 + 5 ^ s * p.2)) % 5 ^ M)
    (fun ⟨w₁, t⟩ hp => by
      simp only [Finset.mem_product, mem_unitMod5Pow_iff, Finset.mem_range] at hp ⊢
      exact ⟨Nat.mod_lt _ (by positivity), ndvd5_mod (by omega) (ndvd5_mul hp.1.2 (ndvd5_one_add hs))⟩)
    (fun ⟨w₁, t₁⟩ hp₁ ⟨w₂, t₂⟩ hp₂ heq => by
      simp only [Finset.mem_coe, Finset.mem_product, mem_unitMod5Pow_iff, Finset.mem_range] at hp₁ hp₂
      have hcong : w₁ * (1 + 5 ^ s * t₁) ≡ w₂ * (1 + 5 ^ s * t₂) [MOD 5 ^ M] := heq
      have hws : ∀ w t, w * (1 + 5 ^ s * t) ≡ w [MOD 5 ^ s] := fun w t =>
        modEq_of_eq_add_mul (k := w * t) (by ring)
      have hw_eq : w₁ = w₂ := by
        have hc := (hws w₁ t₁).symm.trans ((hcong.of_dvd (Nat.pow_dvd_pow 5 hsM)).trans (hws w₂ t₂))
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hp₁.1.1, Nat.mod_eq_of_lt hp₂.1.1] using hc
      subst hw_eq
      have h12 := Nat.ModEq.add_left_cancel' 1 (Nat.ModEq.cancel_left_of_coprime (cop5pow hp₁.1.2).symm hcong)
      rw [← pow5_sub hsM] at h12
      exact Prod.ext rfl (by simpa [Nat.ModEq, Nat.mod_eq_of_lt hp₁.2, Nat.mod_eq_of_lt hp₂.2] using
        modEq_mul_left_cancel (by positivity : 0 < 5 ^ s) h12))
    (fun w hw => by
      rw [Finset.mem_coe, mem_unitMod5Pow_iff] at hw
      set w₁ := w % 5 ^ s; have hw₁_nd := ndvd5_mod hs hw.2
      obtain ⟨v, hv⟩ := exists_inv5 (a := w₁) (n := M) hw₁_nd
      have h1 : v * w ≡ 1 [MOD 5 ^ s] :=
        ((Nat.mod_modEq w (5 ^ s)).symm.mul_left v).trans (by rw [mul_comm]; exact hv.of_dvd (Nat.pow_dvd_pow 5 hsM))
      obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' (mul_pos_modEq1_5 hs h1)).mp h1.symm
      refine ⟨(w₁, q % 5 ^ (M - s)), Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨mem_unitMod5Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), hw₁_nd⟩, Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))⟩), ?_⟩
      have hmod := (Nat.mod_modEq q (5 ^ (M - s))).mul_left' (5 ^ s); rw [pow5_sub hsM] at hmod
      have hc : w₁ * (1 + 5 ^ s * (q % 5 ^ (M - s))) ≡ w [MOD 5 ^ M] :=
        (((show 1 + 5 ^ s * q = v * w by have := mul_pos_modEq1_5 hs h1; omega) ▸ hmod.add_left 1).mul_left w₁).trans
          (by rw [← mul_assoc]; simpa using hv.mul_right w)
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hw.1] using hc)
    (fun _ _ => rfl)).symm

private lemma coset_quint_sum (s w₀ : ℕ) (hs : 1 ≤ s) (hw₀ : ¬ (5 ∣ w₀)) (f : ℕ → ℂ) :
    ∑ w₁ ∈ (unitMod5Pow (s + 1)).filter (fun w₁ => w₁ % 5 ^ s = w₀ % 5 ^ s), f w₁ =
      ∑ j ∈ Finset.range 5, f ((w₀ * (1 + 5 ^ s * j)) % 5 ^ (s + 1)) :=
  (Finset.sum_nbij (fun j => (w₀ * (1 + 5 ^ s * j)) % 5 ^ (s + 1))
    (fun j _ => by
      rw [Finset.mem_filter, mem_unitMod5Pow_iff]
      refine ⟨⟨Nat.mod_lt _ (by positivity), ndvd5_mod (by omega) (ndvd5_mul hw₀ (ndvd5_one_add hs))⟩, ?_⟩
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 5 (by omega))]
      exact modEq_of_eq_add_mul (k := w₀ * j) (by ring))
    (fun j₁ hj₁ j₂ hj₂ heq => by
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      have h12 := Nat.ModEq.add_left_cancel' 1 (Nat.ModEq.cancel_left_of_coprime (cop5pow hw₀).symm heq)
      rw [pow_succ] at h12
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] using
        modEq_mul_left_cancel (by positivity : 0 < 5 ^ s) h12)
    (fun w₁ hw₁ => by
      rw [Finset.mem_coe, Finset.mem_filter, mem_unitMod5Pow_iff] at hw₁
      obtain ⟨v, hv⟩ := exists_inv5 (a := w₀) (n := s + 1) hw₀
      have h1 : v * w₁ ≡ 1 [MOD 5 ^ s] :=
        ((show w₁ ≡ w₀ [MOD 5 ^ s] from hw₁.2).mul_left v).trans (by rw [mul_comm]; exact hv.of_dvd (Nat.pow_dvd_pow 5 (by omega)))
      obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' (mul_pos_modEq1_5 hs h1)).mp h1.symm
      refine ⟨q % 5, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))), ?_⟩
      have hmod := (Nat.mod_modEq q 5).mul_left' (5 ^ s); rw [← pow_succ] at hmod
      have hc : w₀ * (1 + 5 ^ s * (q % 5)) ≡ w₁ [MOD 5 ^ (s + 1)] :=
        (((show 1 + 5 ^ s * q = v * w₁ by have := mul_pos_modEq1_5 hs h1; omega) ▸ hmod.add_left 1).mul_left w₀).trans
          (by rw [← mul_assoc]; simpa using hv.mul_right w₁)
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hw₁.1.1] using hc)
    (fun _ _ => rfl)).symm

private lemma coset_sum_lin_eval5 (M k s m' m w₁ : ℕ)
    (hM : 1 ≤ M) (hk : 1 ≤ k) (hs : 1 ≤ s) (hsM : s ≤ M) (h2s : M ≤ 2 * s) (hw₁ : ¬ (5 ∣ w₁)) :
    ∑ t ∈ Finset.range (5 ^ (M - s)), kernelTerm5 M k m' m ((w₁ * (1 + 5 ^ s * t)) % 5 ^ M) =
    if (w₁ : ℤ) * ((m' : ℤ) - (5 : ℤ) ^ k * m) ≡ m [ZMOD (5 ^ (M - s) : ℤ)] then
      ((5 ^ (M - s) : ℕ) : ℂ) * kernelTerm5 M k m' m w₁
    else 0 := by
  obtain ⟨v, hv⟩ := exists_inv5 (a := uCoeff5 (s - 1)) (n := M - s) (by
    have := (sixteen_pow_five_pow_eq (s - 1)).2; omega)
  obtain ⟨d, hd⟩ := exists_inv5 (a := 5 ^ k * w₁ + 1) (n := M - s) (ndvd5_5k_add1 hk)
  rw [Finset.sum_congr rfl fun t _ => by
        rw [kernelTerm5_mod_eq hM hk (ndvd5_mod hM (ndvd5_mul hw₁ (ndvd5_one_add hs))) (Nat.mod_modEq _ _),
          kernelTerm5_coset_lin hM hk hs hsM h2s hw₁ hv hd],
    ← Finset.mul_sum, eZ_geom_sum (by positivity)]
  have hiff := crit_iff_phase_dvd5 (isCoprime_inv5 hv) (Int.natCast_modEq_iff.mpr hd) (m' := m') (m := m)
  by_cases hc : (w₁ : ℤ) * ((m' : ℤ) - (5 : ℤ) ^ k * m) ≡ m [ZMOD (5 ^ (M - s) : ℤ)]
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]; ring
  · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]; ring

private def c5Corr (j : ℕ) : ℕ := (4 * j ^ 2 + 3 * j) % 5

private lemma chi5Pow_odd_j {r m v j : ℕ} (hr : 1 ≤ r)
    (hv : uCoeff5 (r - 1) * v ≡ 1 [MOD 5 ^ (r + 1)]) (hj : j < 5) :
    chi5Pow (2 * r + 1) m (1 + 5 ^ r * j) =
      eZ (5 ^ (r + 1)) ((m : ℤ) * (v * j + 5 ^ r * c5Corr j : ℕ)) := by
  set a := uCoeff5 (r - 1)
  set cj := c5Corr j
  set qj := v * j + 5 ^ r * cj
  have ha5 : a % 5 = 3 := (sixteen_pow_five_pow_eq (r - 1)).2
  have hv5 : v % 5 = 2 := by
    have : a * v % 5 = 1 % 5 := hv.of_dvd (dvd_pow_self 5 (by omega))
    rw [Nat.mul_mod, ha5] at this; omega
  have hqj_mod : qj % 5 = (2 * j) % 5 := by
    have : 5 ∣ 5 ^ r * cj := dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) _
    dsimp [qj]; rw [Nat.add_mod, Nat.mul_mod, hv5, Nat.dvd_iff_mod_eq_zero.mp this, add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt hj]
  have htri_mod : (a ^ 2 * (qj * (qj - 1) / 2)) % 5 = (3 * j ^ 2 + j) % 5 := by
    have hmul : 2 * (qj * (qj - 1) / 2) = qj * (qj - 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self qj))
    have h2t : (2 * (qj * (qj - 1) / 2)) % 5 = ((2 * j) * (2 * j + 4)) % 5 := by
      rw [hmul]
      by_cases hq0 : qj = 0
      · have hj0 : j = 0 := by
          have hv2 : 2 ≤ v := by omega
          have h0 : v * j = 0 := by dsimp [qj] at hq0; omega
          rcases Nat.mul_eq_zero.mp h0 with h | h <;> omega
        rw [hq0, hj0]
      · obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hq0
        have hq5 : (q + 1) % 5 = (2 * j) % 5 := by rwa [hq] at hqj_mod
        have hpred : q % 5 = (2 * j + 4) % 5 := by omega
        rw [hq, Nat.succ_sub_one, Nat.mul_mod, hq5, hpred, ← Nat.mul_mod]
    have hsq : (a ^ 2) % 5 = 4 := by rw [Nat.pow_mod, ha5]
    rw [Nat.mul_mod, hsq]
    interval_cases j <;> omega
  have hsum5 : (a * cj + a ^ 2 * (qj * (qj - 1) / 2)) % 5 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod a cj, ha5, htri_mod]
    dsimp [cj, c5Corr]; interval_cases j <;> norm_num
  have hcoeff : a * qj + 5 ^ r * (a ^ 2 * (qj * (qj - 1) / 2)) ≡ j [MOD 5 ^ (r + 1)] := by
    obtain ⟨t, ht⟩ : 5 ∣ a * cj + a ^ 2 * (qj * (qj - 1) / 2) := Nat.dvd_of_mod_eq_zero hsum5
    have hre : a * qj + 5 ^ r * (a ^ 2 * (qj * (qj - 1) / 2)) =
        (a * v) * j + 5 ^ (r + 1) * t := by
      dsimp [qj]
      calc a * (v * j + 5 ^ r * cj) + 5 ^ r * (a ^ 2 * (qj * (qj - 1) / 2))
          = (a * v) * j + 5 ^ r * (a * cj + a ^ 2 * (qj * (qj - 1) / 2)) := by ring
        _ = (a * v) * j + 5 ^ r * (5 * t) := by rw [ht]
        _ = _ := by rw [pow_succ]; ring
    rw [hre]
    exact (modEq_add_dvd (dvd_mul_right _ _)).trans (by simpa using hv.mul_right j)
  have hpow : 2 ^ (4 * 5 ^ (r - 1) * qj) ≡ 1 + 5 ^ r * j [MOD 5 ^ (2 * r + 1)] := by
    rw [two_pow_4mul5, show r - 1 + 1 = r by omega]
    have hm : 5 ^ r * (a * qj + 5 ^ r * (a ^ 2 * (qj * (qj - 1) / 2))) ≡ 5 ^ r * j [MOD 5 ^ (2 * r + 1)] := by
      have := hcoeff.mul_left' (5 ^ r)
      rwa [show 5 ^ r * 5 ^ (r + 1) = 5 ^ (2 * r + 1) by rw [← pow_add]; congr 1; omega] at this
    have hqeq : 1 + 5 ^ r * (a * qj) + 5 ^ (2 * r) * (a ^ 2 * (qj * (qj - 1) / 2)) =
        1 + 5 ^ r * (a * qj + 5 ^ r * (a ^ 2 * (qj * (qj - 1) / 2))) := by
      rw [show 5 ^ (2 * r) = 5 ^ r * 5 ^ r by rw [← pow_add]; congr 1; omega]; ring
    exact (one_add_pow_quad5 r a qj hr).trans (hqeq ▸ hm.add_left 1)
  unfold chi5Pow
  have hd : ((m * dlog5Pow (2 * r + 1) (1 + 5 ^ r * j) : ℕ) : ℤ) ≡
      ((m * (4 * 5 ^ (r - 1) * qj) : ℕ) : ℤ) [ZMOD (4 * 5 ^ (2 * r + 1 - 1) : ℕ)] :=
    Int.natCast_modEq_iff.mpr ((dlog5Pow_eq_of_pow_modEq (by omega) (ndvd5_one_add hr) hpow).mul_left m)
  refine (eZ_modEq (by positivity) (by simpa [Nat.cast_mul] using hd)).trans ?_
  rw [show 4 * 5 ^ (2 * r + 1 - 1) = 5 ^ (r + 1) * (4 * 5 ^ (r - 1)) by
        rw [show 2 * r + 1 - 1 = (r + 1) + (r - 1) by omega, pow_add]; ring,
    show (m : ℤ) * (4 * 5 ^ (r - 1) * (qj : ℤ)) = ((4 * 5 ^ (r - 1) : ℕ) : ℤ) * ((m : ℤ) * qj) by push_cast; ring]
  exact eZ_div_mul _ _ (by positivity) _

/-- Unified exact 5-adic Postnikov stationary-phase formula for ALL `M ≥ 2` and `k ≥ 1`
(no `M = 3` exception, purely real `postnikovEps5 = ±1`). -/
theorem syracuseKStepKernel5_postnikov_exact
    (M k : ℕ) (hM : 2 ≤ M) (hk : 1 ≤ k)
    (m : ℕ) (hm : m ∈ primModes5Pow M) (m' : ℕ) (hm' : m' ∈ primModes5Pow (M + k))
    (w₀ : ℕ) (hw₀ : w₀ ∈ unitMod5Pow M)
    (hcrit : (w₀ : ℤ) * ((m' : ℤ) - (5 : ℤ) ^ k * m) ≡ (m : ℤ) [ZMOD (5 ^ M : ℤ)]) :
    syracuseKStepKernel5 M k 1 m' m =
      (postnikovEps5 M m / (4 * (((5 : ℝ) ^ (((M : ℝ) - 2) / 2) : ℝ) : ℂ))) *
        chi5Pow M m w₀ * starRingEnd ℂ (chi5Pow (M + k) m' ((5 ^ k * w₀ + 1) % 5 ^ (M + k))) := by
  have hm5 := (mem_primModes5Pow_iff.mp hm).2; have hm'5 := (mem_primModes5Pow_iff.mp hm').2
  have hw₀5 := (mem_unitMod5Pow_iff.mp hw₀).2
  unfold syracuseKStepKernel5; simp_rw [kernelTerm5_eq_raw]
  rcases Nat.even_or_odd M with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hMeq : M = 2 * r := by omega
    have hr1 : 1 ≤ r := by omega
    have hinnerE : ∀ w₁ ∈ unitMod5Pow r,
        ∑ t ∈ Finset.range (5 ^ (M - r)), kernelTerm5 M k m' m ((w₁ * (1 + 5 ^ r * t)) % 5 ^ M) =
        if w₁ = w₀ % 5 ^ r then ((5 ^ r : ℕ) : ℂ) * kernelTerm5 M k m' m w₀ else 0 := fun w₁ hw₁ => by
      have hw₁m := mem_unitMod5Pow_iff.mp hw₁
      rw [coset_sum_lin_eval5 M k r m' m w₁ (by omega) hk hr1 (by omega) (by omega) hw₁m.2, show M - r = r by omega]
      have hw₀m := mem_unitMod5Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), ndvd5_mod hr1 hw₀5⟩
      have hw₀c : ((w₀ % 5 ^ r : ℕ) : ℤ) * ((m' : ℤ) - (5 : ℤ) ^ k * m) ≡ m [ZMOD 5 ^ r] :=
        ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq w₀ (5 ^ r))).mul_right _).trans (hcrit.of_dvd (int_pow5_dvd (by omega)))
      have hiff : ((w₁ : ℤ) * ((m' : ℤ) - (5 : ℤ) ^ k * m) ≡ m [ZMOD 5 ^ r]) ↔ w₁ = w₀ % 5 ^ r :=
        ⟨fun hc => (postnikov_critical_point5_exists_unique r k hr1 hk m m' hm5 hm'5).unique ⟨hw₁, hc⟩ ⟨hw₀m, hw₀c⟩, fun h => h ▸ hw₀c⟩
      by_cases heq : w₁ = w₀ % 5 ^ r
      · have hker : kernelTerm5 M k m' m w₀ = kernelTerm5 M k m' m w₁ :=
          kernelTerm5_eq_crit_coset (by omega) hk hr1 (by omega) (by omega)
            hw₁m.2 (heq ▸ Nat.mod_modEq w₀ (5 ^ r)) (by rw [show M - r = r by omega]; exact hiff.mpr heq)
        rw [ite_eq_left (hiff.mpr heq), ite_eq_left heq, hker]
      · rw [ite_eq_right (mt hiff.mp heq), ite_eq_right heq]
    rw [sum_unitMod5Pow_coset M r hr1 (by omega), Finset.sum_congr rfl hinnerE,
      Finset.sum_ite_eq', ite_eq_left (mem_unitMod5Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), ndvd5_mod hr1 hw₀5⟩)]
    have hrpow : (5 : ℝ) ^ (((M : ℝ) - 2) / 2) = ((5 ^ (r - 1) : ℕ) : ℝ) := by
      rw [show ((M : ℝ) - 2) / 2 = ((r - 1 : ℕ) : ℝ) by rw [hMeq, Nat.cast_sub hr1]; push_cast; ring,
        Real.rpow_natCast]; push_cast; rfl
    rw [show postnikovEps5 M m = 1 by simp [postnikovEps5, hMeq], hrpow,
      show 4 * 5 ^ (M - 1) = 5 ^ r * (4 * 5 ^ (r - 1)) by rw [show M - 1 = r + (r - 1) by omega, pow_add]; ring]
    unfold kernelTerm5; push_cast
    have h5r_ne : ((5 : ℂ) ^ r) ≠ 0 := pow_ne_zero r (by norm_num)
    have h5rm1_ne : ((5 : ℂ) ^ (r - 1)) ≠ 0 := pow_ne_zero (r - 1) (by norm_num)
    field_simp [h5r_ne, h5rm1_ne]
  · have hMeq : M = 2 * r + 1 := hr
    have hr1 : 1 ≤ r := by omega
    have hinnerO : ∀ w₁ ∈ unitMod5Pow (r + 1),
        ∑ t ∈ Finset.range (5 ^ (M - (r + 1))), kernelTerm5 M k m' m ((w₁ * (1 + 5 ^ (r + 1) * t)) % 5 ^ M) =
        if w₁ % 5 ^ r = w₀ % 5 ^ r then ((5 ^ r : ℕ) : ℂ) * kernelTerm5 M k m' m w₁ else 0 := fun w₁ hw₁ => by
      have hw₁m := mem_unitMod5Pow_iff.mp hw₁
      rw [coset_sum_lin_eval5 M k (r + 1) m' m w₁ (by omega) hk (by omega) (by omega) (by omega) hw₁m.2, show M - (r + 1) = r by omega]
      have hw₀m := mem_unitMod5Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), ndvd5_mod hr1 hw₀5⟩
      have hw₁rm := mem_unitMod5Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), ndvd5_mod hr1 hw₁m.2⟩
      have hw₀c : ((w₀ % 5 ^ r : ℕ) : ℤ) * ((m' : ℤ) - (5 : ℤ) ^ k * m) ≡ m [ZMOD 5 ^ r] :=
        ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq w₀ (5 ^ r))).mul_right _).trans (hcrit.of_dvd (int_pow5_dvd (by omega)))
      have hiff : ((w₁ : ℤ) * ((m' : ℤ) - (5 : ℤ) ^ k * m) ≡ m [ZMOD 5 ^ r]) ↔ w₁ % 5 ^ r = w₀ % 5 ^ r :=
        ⟨fun hc => (postnikov_critical_point5_exists_unique r k hr1 hk m m' hm5 hm'5).unique
          ⟨hw₁rm, ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq w₁ (5 ^ r))).mul_right _).trans hc⟩ ⟨hw₀m, hw₀c⟩,
         fun heq => ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq w₁ (5 ^ r)).symm).mul_right _).trans (heq ▸ hw₀c)⟩
      by_cases heq : w₁ % 5 ^ r = w₀ % 5 ^ r
      · rw [ite_eq_left (hiff.mpr heq), ite_eq_left heq]
      · rw [ite_eq_right (mt hiff.mp heq), ite_eq_right heq]
    have hrep : ∀ j ∈ Finset.range 5,
        kernelTerm5 M k m' m ((w₀ * (1 + 5 ^ r * j)) % 5 ^ (r + 1)) = kernelTerm5 M k m' m (w₀ * (1 + 5 ^ r * j)) := fun j _ =>
      (kernelTerm5_eq_crit_coset (by omega) hk (by omega) (by omega) (by omega)
        (ndvd5_mod (by omega) (ndvd5_mul hw₀5 (ndvd5_one_add hr1))) (Nat.mod_modEq _ _)
        (by rw [show M - (r + 1) = r by omega]
            exact ((Int.natCast_modEq_iff.mpr (((Nat.mod_modEq _ (5 ^ (r + 1))).of_dvd (Nat.pow_dvd_pow 5 (by omega))).trans
              (modEq_of_eq_add_mul (k := w₀ * j) (by ring) : w₀ * (1 + 5 ^ r * j) ≡ w₀ [MOD 5 ^ r]))).mul_right _).trans
              (hcrit.of_dvd (int_pow5_dvd (by omega))))).symm
    rw [sum_unitMod5Pow_coset M (r + 1) (by omega) (by omega), Finset.sum_congr rfl hinnerO,
      ← Finset.sum_filter, coset_quint_sum r w₀ hr1 hw₀5, ← Finset.mul_sum,
      Finset.sum_congr rfl hrep]
    obtain ⟨v, hv⟩ := exists_inv5 (a := uCoeff5 (r - 1)) (n := r + 1) (by have := (sixteen_pow_five_pow_eq (r - 1)).2; omega)
    obtain ⟨v', hv'⟩ := exists_inv5 (a := uCoeff5 r) (n := r + 1) (by have := (sixteen_pow_five_pow_eq r).2; omega)
    obtain ⟨d₀, hd₀⟩ := exists_inv5 (a := 5 ^ k * w₀ + 1) (n := r + 1) (ndvd5_5k_add1 hk)
    have hm'_c0 : m' * (w₀ * d₀) ≡ m [MOD 5 ^ (r + 1)] := by
      have h1 : (m' : ℤ) * w₀ ≡ ((5 ^ k * w₀ + 1 : ℕ) : ℤ) * m [ZMOD 5 ^ (r + 1)] := by
        have hc := Int.modEq_iff_dvd.mp (hcrit.of_dvd (int_pow5_dvd (by omega : r + 1 ≤ M)))
        rw [Int.modEq_iff_dvd]
        have he : ((5 ^ k * w₀ + 1 : ℕ) : ℤ) * m - (m' : ℤ) * w₀ =
            -((w₀ : ℤ) * ((m' : ℤ) - (5 : ℤ) ^ k * m) - m) := by push_cast; ring
        rw [he]; exact dvd_neg.mpr (by convert hc.neg_right using 1; ring)
      have hz : (m' : ℤ) * (w₀ * d₀) ≡ m [ZMOD 5 ^ (r + 1)] :=
        calc (m' : ℤ) * (w₀ * d₀) = ((m' : ℤ) * w₀) * d₀ := by ring
          _ ≡ (((5 ^ k * w₀ + 1 : ℕ) : ℤ) * m) * d₀ [ZMOD 5 ^ (r + 1)] := h1.mul_right d₀
          _ = (m : ℤ) * (((5 ^ k * w₀ + 1 : ℕ) : ℤ) * d₀) := by ring
          _ ≡ (m : ℤ) * 1 [ZMOD 5 ^ (r + 1)] := (Int.natCast_modEq_iff.mpr hd₀).mul_left m
          _ = m := mul_one _
      exact Int.natCast_modEq_iff.mp (by simpa [Nat.cast_mul] using hz)
    have hu_k : uCoeff5 (r + k - 1) * v' ≡ 1 [MOD 5 ^ (M - r)] := by
      rw [show M - r = r + 1 by omega, show r + k - 1 = r + (k - 1) by omega]
      exact ((uCoeff5_congr_add r (k - 1)).mul_right v').trans hv'
    have hv'_c : (v' : ℤ) ≡ (v : ℤ) + 3 * (5 ^ r : ℤ) [ZMOD (5 ^ (r + 1) : ℤ)] := by
      have hu_s := uCoeff5_succ_mod_all (r - 1)
      rw [show r - 1 + 1 = r by omega, show r - 1 + 2 = r + 1 by omega] at hu_s
      have hu3 := (sixteen_pow_five_pow_eq (r - 1)).2
      have hv5 : v % 5 = 2 := by
        have : uCoeff5 (r - 1) * v % 5 = 1 % 5 := hv.of_dvd (dvd_pow_self 5 (by omega))
        rw [Nat.mul_mod, hu3] at this; omega
      obtain ⟨c, hc⟩ : 5 ∣ uCoeff5 (r - 1) + v := by omega
      have hchk : uCoeff5 r * (v + 3 * 5 ^ r) ≡ 1 [MOD 5 ^ (r + 1)] := (hu_s.mul_right _).trans <| by
        rw [show (uCoeff5 (r - 1) + 3 * 5 ^ r) * (v + 3 * 5 ^ r) =
          uCoeff5 (r - 1) * v + (3 * 5 ^ r * (uCoeff5 (r - 1) + v) + 9 * (5 ^ r) ^ 2) by ring]
        have hsq : 5 ^ (r + 1) ∣ 9 * (5 ^ r) ^ 2 := by
          refine ⟨9 * 5 ^ (r - 1), ?_⟩
          rw [show (5 ^ r) ^ 2 = 5 ^ (r + 1) * 5 ^ (r - 1) by rw [← pow_add, ← pow_mul]; congr 1; omega]; ring
        exact (modEq_add_dvd (dvd_add ⟨3 * c, by rw [hc, pow_succ]; ring⟩ hsq)).trans hv
      have hz : (uCoeff5 r : ℤ) * v' ≡ (uCoeff5 r : ℤ) * (v + 3 * 5 ^ r) [ZMOD (5 ^ (r + 1) : ℤ)] := by
        have : uCoeff5 r * v' ≡ uCoeff5 r * (v + 3 * 5 ^ r) [MOD 5 ^ (r + 1)] := hv'.trans hchk.symm
        exact_mod_cast this
      have hcop : IsCoprime ((5 ^ (r + 1) : ℕ) : ℤ) (uCoeff5 r : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by
          simpa using (cop5pow (n := r + 1) (by have := (sixteen_pow_five_pow_eq r).2; omega : ¬ (5 ∣ uCoeff5 r))).symm)
      exact Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left (by
        have hd : ((5 ^ (r + 1) : ℕ) : ℤ) ∣ (uCoeff5 r : ℤ) * ((v : ℤ) + 3 * 5 ^ r) - (uCoeff5 r : ℤ) * (v' : ℤ) := by
          simpa [Nat.cast_pow] using Int.modEq_iff_dvd.mp hz
        rwa [← mul_sub] at hd))
    have hsum_eq : ∀ j ∈ Finset.range 5,
        kernelTerm5 M k m' m (w₀ * (1 + 5 ^ r * j)) =
        kernelTerm5 M k m' m w₀ * eZ 5 (-(m : ℤ) * (j : ℤ) ^ 2) := fun j hj => by
      unfold kernelTerm5
      have h1 : chi5Pow M m (1 + 5 ^ r * j) = eZ (5 ^ (r + 1)) ((m : ℤ) * (v * j + 5 ^ r * c5Corr j : ℕ)) :=
        hMeq ▸ chi5Pow_odd_j hr1 hv (Finset.mem_range.mp hj)
      have h2 := chi5Pow_affine_shift hk hr1 (by omega : r ≤ M) (by omega : M ≤ 2 * r + k)
        (by rwa [show M - r = r + 1 by omega]) hu_k (m' := m') (t := j)
      rw [show M - r = r + 1 by omega] at h2
      have h3 : eZ (5 ^ (r + 1)) ((m' : ℤ) * (w₀ * d₀) * (v' * j)) = eZ (5 ^ (r + 1)) ((m : ℤ) * (v' * j)) :=
        eZ_modEq (by positivity) (by
          have hz := Int.natCast_modEq_iff.mpr (hm'_c0.mul_right (v' * j))
          simpa [Nat.cast_mul, mul_assoc] using hz)
      have h2' : chi5Pow (M + k) m' ((5 ^ k * (w₀ * (1 + 5 ^ r * j)) + 1) % 5 ^ (M + k)) =
          chi5Pow (M + k) m' ((5 ^ k * w₀ + 1) % 5 ^ (M + k)) * eZ (5 ^ (r + 1)) ((m : ℤ) * (v' * j : ℕ)) := by
        convert h2.trans (congrArg _ h3) using 3; push_cast; rfl
      rw [chi5Pow_mul (by omega) hw₀5 (ndvd5_one_add hr1), h1, h2', map_mul]
      have hphase : eZ (5 ^ (r + 1)) ((m : ℤ) * (v * j + 5 ^ r * c5Corr j : ℕ)) *
            starRingEnd ℂ (eZ (5 ^ (r + 1)) ((m : ℤ) * (v' * j : ℕ))) =
          eZ 5 (-(m : ℤ) * (j : ℤ) ^ 2) := by
        rw [eZ_mul_conj]
        have hcj_mod : (c5Corr j : ℤ) - 3 * (j : ℤ) ≡ -((j : ℤ) ^ 2) [ZMOD 5] := by
          dsimp [c5Corr]
          have hj5 : j < 5 := Finset.mem_range.mp hj
          interval_cases j <;> rw [Int.ModEq] <;> norm_num
        have hdiv : (m : ℤ) * ((v * j + 5 ^ r * c5Corr j : ℕ) : ℤ) - (m : ℤ) * ((v' * j : ℕ) : ℤ) ≡
            ((5 ^ r : ℕ) : ℤ) * (-(m : ℤ) * (j : ℤ) ^ 2) [ZMOD (5 ^ (r + 1) : ℕ)] := by
          have hsub1 : (m : ℤ) * ((v * j + 5 ^ r * c5Corr j : ℕ) : ℤ) - (m : ℤ) * ((v' * j : ℕ) : ℤ) ≡
              ((5 ^ r : ℕ) : ℤ) * ((m : ℤ) * ((c5Corr j : ℤ) - 3 * j)) [ZMOD (5 ^ (r + 1) : ℕ)] := by
            have := ((hv'_c.mul_right (j : ℤ)).neg.add_left ((v : ℤ) * j + (5 ^ r : ℤ) * c5Corr j)).mul_left (m : ℤ)
            convert this using 1 <;> push_cast <;> ring
          have hsub2 : ((5 ^ r : ℕ) : ℤ) * ((m : ℤ) * ((c5Corr j : ℤ) - 3 * j)) ≡
              ((5 ^ r : ℕ) : ℤ) * (-(m : ℤ) * (j : ℤ) ^ 2) [ZMOD (5 ^ (r + 1) : ℕ)] := by
            obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hcj_mod
            refine Int.modEq_iff_dvd.mpr ⟨(m : ℤ) * t, ?_⟩
            rw [Nat.cast_pow, pow_succ]
            calc ((5 : ℤ) ^ r) * (-(m : ℤ) * (j : ℤ) ^ 2) - ((5 : ℤ) ^ r) * ((m : ℤ) * ((c5Corr j : ℤ) - 3 * j))
                = (5 : ℤ) ^ r * (m : ℤ) * (-(j : ℤ) ^ 2 - ((c5Corr j : ℤ) - 3 * j)) := by ring
              _ = (5 : ℤ) ^ r * (m : ℤ) * (5 * t) := by rw [ht]
              _ = _ := by push_cast; ring
          exact hsub1.trans hsub2
        refine (eZ_modEq (by positivity) hdiv).trans ?_
        rw [show 5 ^ (r + 1) = 5 * 5 ^ r by rw [pow_succ]; ring]
        exact eZ_div_mul 5 (5 ^ r) (by positivity) (-(m : ℤ) * (j : ℤ) ^ 2)
      calc _ = chi5Pow M m w₀ * starRingEnd ℂ (chi5Pow (M + k) m' ((5 ^ k * w₀ + 1) % 5 ^ (M + k))) *
                (eZ (5 ^ (r + 1)) ((m : ℤ) * (v * j + 5 ^ r * c5Corr j : ℕ)) *
                  starRingEnd ℂ (eZ (5 ^ (r + 1)) ((m : ℤ) * (v' * j : ℕ)))) := by ring
        _ = _ := by rw [hphase]
    rw [Finset.sum_congr rfl hsum_eq, ← Finset.mul_sum, odd_gauss5_eval m hm5,
      show (leg5 m : ℂ) = postnikovEps5 M m by simp [postnikovEps5, show M % 2 ≠ 0 by omega]]
    have hpow_c : (((5 : ℝ) ^ (((M : ℝ) - 2) / 2) : ℝ) : ℂ) * Real.sqrt 5 = ((5 ^ r : ℕ) : ℂ) := by
      exact_mod_cast (by
        rw [show ((M : ℝ) - 2) / 2 = (r : ℝ) - 1 / 2 by rw [hMeq]; push_cast; ring, Real.sqrt_eq_rpow,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 5), show (r : ℝ) - 1 / 2 + 1 / 2 = (r : ℝ) by ring, Real.rpow_natCast]
        push_cast; rfl : (5 : ℝ) ^ (((M : ℝ) - 2) / 2) * Real.sqrt 5 = ((5 ^ r : ℕ) : ℝ))
    have hpow_ne : (((5 : ℝ) ^ (((M : ℝ) - 2) / 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) _).ne'
    have h5r_ne : ((5 ^ r : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 5 ^ r).ne'
    rw [show 4 * 5 ^ (M - 1) = 5 ^ r * (4 * 5 ^ r) by rw [show M - 1 = r + r by omega, pow_add]; ring]
    unfold kernelTerm5
    have hsc : (1 / ((5 ^ r * (4 * 5 ^ r) : ℕ) : ℂ)) * ((5 ^ r : ℕ) : ℂ) * (postnikovEps5 M m * Real.sqrt 5) =
        postnikovEps5 M m / (4 * (((5 : ℝ) ^ (((M : ℝ) - 2) / 2) : ℝ) : ℂ)) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, eq_div_iff (mul_ne_zero (by norm_num) hpow_ne)]
      calc (1 / (((5 ^ r : ℕ) : ℂ) * (4 * ((5 ^ r : ℕ) : ℂ)))) * ((5 ^ r : ℕ) : ℂ) *
            (postnikovEps5 M m * Real.sqrt 5) * (4 * (((5 : ℝ) ^ (((M : ℝ) - 2) / 2) : ℝ) : ℂ))
          = postnikovEps5 M m * ((((5 : ℝ) ^ (((M : ℝ) - 2) / 2) : ℝ) : ℂ) * Real.sqrt 5) / ((5 ^ r : ℕ) : ℂ) := by
              field_simp [h5r_ne]
        _ = postnikovEps5 M m := by rw [hpow_c, mul_div_cancel_right₀ _ h5r_ne]
    calc _ = (1 / ((5 ^ r * (4 * 5 ^ r) : ℕ) : ℂ)) * ((5 ^ r : ℕ) : ℂ) * (postnikovEps5 M m * Real.sqrt 5) *
              chi5Pow M m w₀ * starRingEnd ℂ (chi5Pow (M + k) m' ((5 ^ k * w₀ + 1) % 5 ^ (M + k))) := by ring
      _ = _ := by rw [hsc]

/-- Exact 5-adic Postnikov stationary-phase formula for the 1-step kernel `G_{M, 1}^{(5)}`. -/
theorem syracuseCouplingG5_postnikov_exact
    (M : ℕ) (hM : 2 ≤ M) (m : ℕ) (hm : m ∈ primModes5Pow M) (m' : ℕ) (hm' : m' ∈ primModes5Pow (M + 1))
    (w₀ : ℕ) (hw₀ : w₀ ∈ unitMod5Pow M)
    (hcrit : (w₀ : ℤ) * ((m' : ℤ) - 5 * (m : ℤ)) ≡ (m : ℤ) [ZMOD (5 ^ M : ℤ)]) :
    syracuseCouplingG5 M 1 m' m =
      (postnikovEps5 M m / (4 * (((5 : ℝ) ^ (((M : ℝ) - 2) / 2) : ℝ) : ℂ))) *
        chi5Pow M m w₀ * starRingEnd ℂ (chi5Pow (M + 1) m' ((5 * w₀ + 1) % 5 ^ (M + 1))) := by
  rw [syracuseCouplingG5_eq_kStep_one]
  simpa using syracuseKStepKernel5_postnikov_exact M 1 hM (by omega) m hm m' hm' w₀ hw₀ (by simpa using hcrit)

/-! ## Section 5: Hadamard Flatness, Column Isometry, Row Norm, and k-Step Theorem -/

/-- Exact 5-adic `k`-step flatness and `C`-scaling covariance for all `M ≥ 2`, `k ≥ 1`, `5 ∤ C`. -/
theorem syracuseKStepKernel5_flatness_and_covariance
    (M k : ℕ) (hM : 2 ≤ M) (hk : 1 ≤ k) (C : ℤ) (hC : ¬ ((5 : ℤ) ∣ C))
    (m : ℕ) (hm : m ∈ primModes5Pow M) (m' : ℕ) (hm' : m' ∈ primModes5Pow (M + k)) :
    ‖syracuseKStepKernel5 M k C m' m‖ = 1 / (4 * (5 : ℝ) ^ (((M : ℝ) - 2) / 2)) ∧
      syracuseKStepKernel5 M k C m' m =
        chi5Pow M m (C.emod (5 ^ M : ℤ)).toNat *
          starRingEnd ℂ (chi5Pow (M + k) m' (C.emod (5 ^ (M + k) : ℤ)).toNat) *
          syracuseKStepKernel5 M k 1 m' m := by
  have hcov := syracuseKStepKernel5_c_covariance M k (by omega) hk C hC m' m
  refine ⟨?_, hcov⟩
  rw [hcov, norm_mul, norm_mul, norm_chi5Pow, RingHomIsometric.norm_map, norm_chi5Pow, one_mul, one_mul]
  obtain ⟨w₀, ⟨hw₀, hcrit⟩, _⟩ := postnikov_critical_point5_exists_unique M k (by omega) hk m m'
    (mem_primModes5Pow_iff.mp hm).2 (mem_primModes5Pow_iff.mp hm').2
  rw [syracuseKStepKernel5_postnikov_exact M k hM hk m hm m' hm' w₀ hw₀ hcrit]
  simp [norm_postnikovEps5, norm_chi5Pow, Complex.norm_real,
    abs_of_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) _)]

/-- Complex Hadamard flatness of `G_{M, c}^{(5)}(m', m)` for all `M ≥ 2` and `5 ∤ c`. -/
theorem syracuseCouplingG5_complex_hadamard_flatness
    (M : ℕ) (hM : 2 ≤ M) (c : ℤ) (hc : ¬ ((5 : ℤ) ∣ c))
    (m : ℕ) (hm : m ∈ primModes5Pow M) (m' : ℕ) (hm' : m' ∈ primModes5Pow (M + 1)) :
    ‖syracuseCouplingG5 M c m' m‖ = 1 / (4 * (5 : ℝ) ^ (((M : ℝ) - 2) / 2)) ∧
      ‖syracuseCouplingG5 M c m' m‖ ^ 2 = 1 / (16 * (5 : ℝ) ^ (M - 2)) := by
  have hnorm : ‖syracuseCouplingG5 M c m' m‖ = 1 / (4 * (5 : ℝ) ^ (((M : ℝ) - 2) / 2)) := by
    rw [syracuseCouplingG5_eq_kStep_one]
    exact (syracuseKStepKernel5_flatness_and_covariance M 1 hM (by omega) c hc m hm m' hm').1
  refine ⟨hnorm, ?_⟩
  rw [hnorm, div_pow, one_pow, mul_pow, ← Real.rpow_natCast ((5 : ℝ) ^ (((M : ℝ) - 2) / 2)) 2,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5),
    show (((M : ℝ) - 2) / 2) * ((2 : ℕ) : ℝ) = ((M - 2 : ℕ) : ℝ) by rw [Nat.cast_sub hM]; push_cast; ring,
    Real.rpow_natCast]; norm_num

/-- Exact column isometry `(G_M^{(5)})^* G_M^{(5)} = 5 * I` and unit row `ℓ²`-norm squared. -/
theorem syracuseCouplingG5_column_isometry_and_row_norm
    (M : ℕ) (hM : 2 ≤ M) (c : ℤ) (hc : ¬ ((5 : ℤ) ∣ c)) :
    (∀ m₁ ∈ primModes5Pow M, ∀ m₂ ∈ primModes5Pow M,
      ∑ m' ∈ primModes5Pow (M + 1),
        starRingEnd ℂ (syracuseCouplingG5 M c m' m₁) * syracuseCouplingG5 M c m' m₂ =
      if m₁ = m₂ then 5 else 0) ∧
    (∀ m' ∈ primModes5Pow (M + 1),
      ∑ m ∈ primModes5Pow M, ‖syracuseCouplingG5 M c m' m‖ ^ 2 = 1) := by
  refine ⟨fun m₁ hm₁ m₂ hm₂ => ?_, fun m' hm' => ?_⟩
  · set q := 4 * 5 ^ (M - 1)
    have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < q).ne'
    let y : ℕ → ℕ := fun w => ((5 * (w : ℤ) + c).emod (5 ^ (M + 1) : ℤ)).toNat
    have hy_mem : ∀ w ∈ unitMod5Pow M, y w ∈ unitMod5Pow (M + 1) := fun w _ =>
      mem_unitMod5Pow_iff.mpr
        ⟨by have hlt := Int.emod_lt_of_pos (5 * (w : ℤ) + c) (by positivity : (0 : ℤ) < 5 ^ (M + 1))
            have hnn := Int.emod_nonneg (5 * (w : ℤ) + c) (by positivity : (5 ^ (M + 1) : ℤ) ≠ 0)
            have hcast : ((5 * (w : ℤ) + c).emod (5 ^ (M + 1) : ℤ)).toNat < 5 ^ (M + 1) := by
              rw [← Int.ofNat_lt]
              have hto : (((5 * (w : ℤ) + c).emod (5 ^ (M + 1) : ℤ)).toNat : ℤ) =
                  (5 * (w : ℤ) + c).emod (5 ^ (M + 1) : ℤ) := Int.toNat_of_nonneg hnn
              rw [hto]; exact_mod_cast hlt
            exact hcast,
         ndvd5_emod_toNat (by omega) _ fun hd => hc ((dvd_add_right (dvd_mul_right (5 : ℤ) w)).mp hd)⟩
    have hy_iff : ∀ k, k ≤ M → ∀ w₁ w₂, (y w₁ : ℤ) ≡ y w₂ [ZMOD 5 ^ (k + 1)] ↔ (w₁ : ℤ) ≡ w₂ [ZMOD 5 ^ k] := fun k hk w₁ w₂ => by
      have h1 : (y w₁ : ℤ) ≡ 5 * (w₁ : ℤ) + c [ZMOD (5 : ℤ) ^ (k + 1)] :=
        (emod5_toNat_modEq (M + 1) (5 * (w₁ : ℤ) + c)).of_dvd (int_pow5_dvd (by omega))
      have h2 : (y w₂ : ℤ) ≡ 5 * (w₂ : ℤ) + c [ZMOD (5 : ℤ) ^ (k + 1)] :=
        (emod5_toNat_modEq (M + 1) (5 * (w₂ : ℤ) + c)).of_dvd (int_pow5_dvd (by omega))
      refine ⟨fun h => ?_, fun h => h1.trans ((Int.modEq_iff_dvd.mpr
        (by rw [pow_succ']; convert mul_dvd_mul_left (5 : ℤ) (Int.modEq_iff_dvd.mp h) using 1; ring)).trans h2.symm)⟩
      have hd : (5 : ℤ) ^ (k + 1) ∣ 5 * ((w₂ : ℤ) - w₁) := by
        convert Int.modEq_iff_dvd.mp (h1.symm.trans (h.trans h2)) using 1; ring
      rw [pow_succ'] at hd
      exact Int.modEq_iff_dvd.mpr ((mul_dvd_mul_iff_left (by norm_num : (5 : ℤ) ≠ 0)).mp hd)
    have hexp : ∑ m' ∈ primModes5Pow (M + 1), starRingEnd ℂ (syracuseCouplingG5 M c m' m₁) * syracuseCouplingG5 M c m' m₂ =
        (1 / ((q : ℂ) * q)) * ∑ w₁ ∈ unitMod5Pow M, ∑ w₂ ∈ unitMod5Pow M,
          starRingEnd ℂ (chi5Pow M m₁ w₁) * chi5Pow M m₂ w₂ *
            ((if w₁ = w₂ then ((4 * 5 ^ M : ℕ) : ℂ) else 0) -
             (if w₁ % 5 ^ (M - 1) = w₂ % 5 ^ (M - 1) then (q : ℂ) else 0)) := by
      have ht : ∀ m' ∈ primModes5Pow (M + 1),
          starRingEnd ℂ (syracuseCouplingG5 M c m' m₁) * syracuseCouplingG5 M c m' m₂ =
          (1 / ((q : ℂ) * q)) * ∑ w₁ ∈ unitMod5Pow M, ∑ w₂ ∈ unitMod5Pow M,
            starRingEnd ℂ (chi5Pow M m₁ w₁) * chi5Pow M m₂ w₂ *
              (chi5Pow (M + 1) m' (y w₁) * starRingEnd ℂ (chi5Pow (M + 1) m' (y w₂))) := fun m' _ => by
        let a : ℕ → ℂ := fun w => starRingEnd ℂ (chi5Pow M m₁ w)
        let b : ℕ → ℂ := fun w => chi5Pow M m₂ w
        let p : ℕ → ℂ := fun w => chi5Pow (M + 1) m' (y w)
        have hG1 : starRingEnd ℂ (syracuseCouplingG5 M c m' m₁) = (1 / (q : ℂ)) * ∑ w₁ ∈ unitMod5Pow M, a w₁ * p w₁ := by
          unfold syracuseCouplingG5
          have hqconj : starRingEnd ℂ (1 / ((4 * 5 ^ (M - 1) : ℕ) : ℂ)) = 1 / (q : ℂ) := by
            rw [map_div₀, map_one, map_natCast]
          rw [map_mul, hqconj, map_sum]
          exact congrArg ((1 / (q : ℂ)) * ·) (Finset.sum_congr rfl fun w₁ _ => by
            dsimp only [a, p, y]; rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply])
        have hG2 : syracuseCouplingG5 M c m' m₂ = (1 / (q : ℂ)) * ∑ w₂ ∈ unitMod5Pow M, b w₂ * starRingEnd ℂ (p w₂) := rfl
        have hstep : starRingEnd ℂ (syracuseCouplingG5 M c m' m₁) * syracuseCouplingG5 M c m' m₂ =
            (1 / ((q : ℂ) * q)) * ((∑ w₁ ∈ unitMod5Pow M, a w₁ * p w₁) *
              (∑ w₂ ∈ unitMod5Pow M, b w₂ * starRingEnd ℂ (p w₂))) := by
          rw [hG1, hG2, mul_mul_mul_comm, one_div_mul_one_div]
        rw [hstep, Finset.sum_mul_sum]
        refine congrArg ((1 / ((q : ℂ) * q)) * ·) (Finset.sum_congr rfl fun w₁ _ =>
          Finset.sum_congr rfl fun w₂ _ => ?_)
        exact mul_mul_mul_comm (a w₁) (p w₁) (b w₂) (starRingEnd ℂ (p w₂))
      rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w₁ hw₁ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w₂ hw₂ => ?_
      rw [← Finset.mul_sum, chi5Pow_prim_orthog (M + 1) (y w₁) (y w₂) (by omega) (hy_mem w₁ hw₁) (hy_mem w₂ hw₂)]
      simp only [Nat.add_sub_cancel, show M + 1 - 2 = M - 1 by omega]
      have h1 := mem_unitMod5Pow_iff.mp hw₁; have h2 := mem_unitMod5Pow_iff.mp hw₂
      have heq_iff : y w₁ = y w₂ ↔ w₁ = w₂ := ⟨fun heq => by
        have hm := (hy_iff M (le_refl M) w₁ w₂).mp (by rw [heq])
        change _ = _ at hm
        rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast h1.1), Int.emod_eq_of_lt (by omega) (by exact_mod_cast h2.1)] at hm
        exact_mod_cast hm, fun h => by rw [h]⟩
      have hpr_iff : y w₁ % 5 ^ M = y w₂ % 5 ^ M ↔ w₁ % 5 ^ (M - 1) = w₂ % 5 ^ (M - 1) := by
        have h := hy_iff (M - 1) (by omega) w₁ w₂
        rw [show M - 1 + 1 = M by omega] at h
        have hc1 : (y w₁ % 5 ^ M = y w₂ % 5 ^ M) ↔ ((y w₁ : ℤ) ≡ (y w₂ : ℤ) [ZMOD (5 : ℤ) ^ M]) := by
          change (y w₁ ≡ y w₂ [MOD 5 ^ M]) ↔ _
          rw [← Int.natCast_modEq_iff]; push_cast; rfl
        have hc2 : (w₁ % 5 ^ (M - 1) = w₂ % 5 ^ (M - 1)) ↔ ((w₁ : ℤ) ≡ (w₂ : ℤ) [ZMOD (5 : ℤ) ^ (M - 1)]) := by
          change (w₁ ≡ w₂ [MOD 5 ^ (M - 1)]) ↔ _
          rw [← Int.natCast_modEq_iff]; push_cast; rfl
        exact hc1.trans (h.trans hc2.symm)
      simp [heq_iff, hpr_iff, q]
    rw [hexp]; simp_rw [mul_sub, Finset.sum_sub_distrib]
    have ht1 : ∑ w₁ ∈ unitMod5Pow M, ∑ w₂ ∈ unitMod5Pow M,
        starRingEnd ℂ (chi5Pow M m₁ w₁) * chi5Pow M m₂ w₂ * (if w₁ = w₂ then ((4 * 5 ^ M : ℕ) : ℂ) else 0) =
        if m₁ = m₂ then 5 * (q : ℂ) * q else 0 := by
      have hrow : ∀ w₁ ∈ unitMod5Pow M, ∑ w₂ ∈ unitMod5Pow M,
          starRingEnd ℂ (chi5Pow M m₁ w₁) * chi5Pow M m₂ w₂ * (if w₁ = w₂ then ((4 * 5 ^ M : ℕ) : ℂ) else 0) =
          ((4 * 5 ^ M : ℕ) : ℂ) * (starRingEnd ℂ (chi5Pow M m₁ w₁) * chi5Pow M m₂ w₁) := fun w₁ hw₁ => by
        have hstep : ∀ w₂ ∈ unitMod5Pow M,
            starRingEnd ℂ (chi5Pow M m₁ w₁) * chi5Pow M m₂ w₂ * (if w₁ = w₂ then ((4 * 5 ^ M : ℕ) : ℂ) else 0) =
            if w₂ = w₁ then ((4 * 5 ^ M : ℕ) : ℂ) * (starRingEnd ℂ (chi5Pow M m₁ w₁) * chi5Pow M m₂ w₁) else 0 :=
          fun w₂ _ => by
            by_cases h : w₂ = w₁
            · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
            · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
        rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq', ite_eq_left hw₁]
      rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum,
        chi5Pow_char_orthog M m₁ m₂ (by omega) (mem_primModes5Pow_iff.mp hm₁).1 (mem_primModes5Pow_iff.mp hm₂).1,
        show ((4 * 5 ^ M : ℕ) : ℂ) = 5 * (q : ℂ) by dsimp [q]; cases M with | zero => omega | succ k => push_cast [pow_succ]; ring]
      by_cases hm12 : m₁ = m₂
      · rw [ite_eq_left hm12, ite_eq_left hm12]
      · rw [ite_eq_right hm12, ite_eq_right hm12, mul_zero]
    have ht2 : ∑ w₁ ∈ unitMod5Pow M, ∑ w₂ ∈ unitMod5Pow M,
        starRingEnd ℂ (chi5Pow M m₁ w₁) * chi5Pow M m₂ w₂ * (if w₁ % 5 ^ (M - 1) = w₂ % 5 ^ (M - 1) then (q : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun w₁ hw₁ => by
        have hw₁5 := (mem_unitMod5Pow_iff.mp hw₁).2
        obtain ⟨v, hv⟩ := exists_inv5 (a := uCoeff5 (M - 2)) (n := 1) (by have := (sixteen_pow_five_pow_eq (M - 2)).2; omega)
        have hvan : ∑ w₂ ∈ (unitMod5Pow M).filter (fun w₂ => w₁ % 5 ^ (M - 1) = w₂ % 5 ^ (M - 1)), chi5Pow M m₂ w₂ = 0 := by
          have hfilt : (unitMod5Pow M).filter (fun w₂ => w₁ % 5 ^ (M - 1) = w₂ % 5 ^ (M - 1)) =
              (unitMod5Pow M).filter (fun w₂ => w₂ % 5 ^ (M - 1) = w₁ % 5 ^ (M - 1)) := by ext; simp [eq_comm]
          rw [hfilt]
          have hquint := coset_quint_sum (M - 1) w₁ (by omega) hw₁5 (chi5Pow M m₂)
          rw [show M - 1 + 1 = M by omega] at hquint
          have hterm_j : ∀ j ∈ Finset.range 5,
              chi5Pow M m₂ ((w₁ * (1 + 5 ^ (M - 1) * j)) % 5 ^ M) =
              chi5Pow M m₂ w₁ * eZ 5 ((m₂ : ℤ) * v * (j : ℤ)) := fun j _ => by
            have hndj := ndvd5_one_add (s := M - 1) (t := j) (by omega)
            rw [chi5Pow_mod_eq (by omega) (ndvd5_mod (by omega) (ndvd5_mul hw₁5 hndj)) (Nat.mod_modEq _ _),
              chi5Pow_mul (by omega) hw₁5 hndj]
            congr 1
            have hlin := chi5Pow_one_add_lin (M - 1) M m₂ v j (by omega) (by omega) (by omega)
              (by simpa [show M - (M - 1) = 1 by omega, show M - 1 - 1 = M - 2 by omega] using hv)
            simpa [show M - (M - 1) = 1 by omega] using hlin
          rw [hquint, Finset.sum_congr rfl hterm_j, ← Finset.mul_sum, eZ_geom_sum (by norm_num : 0 < 5)]
          have hnd : ¬ (((5 : ℕ) : ℤ) ∣ (m₂ : ℤ) * v) := fun hd =>
            ndvd5_mul (mem_primModes5Pow_iff.mp hm₂).2 (inv_ndvd5 (by omega) hv) (Int.natCast_dvd_natCast.mp hd)
          rw [ite_eq_right hnd, mul_zero]
        rw [show ∑ w₂ ∈ unitMod5Pow M, starRingEnd ℂ (chi5Pow M m₁ w₁) * chi5Pow M m₂ w₂ *
              (if w₁ % 5 ^ (M - 1) = w₂ % 5 ^ (M - 1) then (q : ℂ) else 0) =
            (starRingEnd ℂ (chi5Pow M m₁ w₁) * q) * ∑ w₂ ∈ (unitMod5Pow M).filter (fun w₂ => w₁ % 5 ^ (M - 1) = w₂ % 5 ^ (M - 1)), chi5Pow M m₂ w₂ by
          rw [Finset.mul_sum, Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring, hvan, mul_zero]
    rw [ht1, ht2, sub_zero]; by_cases hm12 : m₁ = m₂
    · rw [ite_eq_left hm12, ite_eq_left hm12]; field_simp [hq_ne]
    · rw [ite_eq_right hm12, ite_eq_right hm12]; simp
  · rw [Finset.sum_congr rfl fun m hm => (syracuseCouplingG5_complex_hadamard_flatness M hM c hc m hm m' hm').2,
      Finset.sum_const, nsmul_eq_mul, card_primModes5Pow M hM]
    push_cast; field_simp [show (16 * (5 : ℝ) ^ (M - 2)) ≠ 0 by positivity]

end CollatzAnalytic
