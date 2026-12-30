import CollatzAnalytic.SyracusePrimitiveCharactersBase

/-!
# Syracuse Primitive Hadamard Flatness and 3-adic Postnikov Base

Extends `CollatzAnalytic.SyracusePrimitiveCharactersBase` with unconditional proofs of:
1. Exact 3-adic Postnikov stationary-phase evaluation
   (`syracuseKStepKernel_postnikov_exact`, `syracuseCouplingG_postnikov_exact`) for all
   `M ≥ 2`, `k ≥ 1`, and primitive modes `m, m'`.
2. Complex Hadamard flatness (`syracuseCouplingG_complex_hadamard_flatness`),
   exact column isometry `G_M^* G_M = 3 * I` and unit row `ℓ²`-norm
   (`syracuseCouplingG_column_isometry_and_row_norm`), and `k`-step flatness and
   covariance (`syracuseKStepKernel_flatness_and_covariance`).

Pure Mathlib base module for Wave 123 (`SB #752`, Milestone B1). Makes no claim
that the Collatz conjecture or Wall 3 (`Q1`) is closed.
-/

namespace CollatzAnalytic

open Finset Complex
open scoped BigOperators

/-! ## Section 4: Exact 3-adic Postnikov Stationary-Phase Formula -/

/-- Quadratic character modulo `3` taking values `{+1, -1}` on `3 ∤ m`. -/
def leg3 (m : ℕ) : ℝ := if m % 3 = 1 then 1 else -1
/-- Exact 3-adic Postnikov stationary-phase prefactor `ε_M(m)`. -/
noncomputable def postnikovEps (M m : ℕ) : ℂ :=
  if M % 2 = 0 then 1
  else if M = 3 then Complex.exp (-Real.pi * Complex.I * (leg3 m : ℂ) / 6)
  else Complex.I * (leg3 m : ℂ)

lemma norm_postnikovEps (M m : ℕ) : ‖postnikovEps M m‖ = 1 := by
  unfold postnikovEps; split_ifs
  · simp
  · rw [show -↑Real.pi * Complex.I * ↑(leg3 m) / 6 = ↑(-(Real.pi * leg3 m / 6)) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  · simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]; unfold leg3; split_ifs <;> norm_num

private noncomputable def kernelTerm (M k m' m w : ℕ) : ℂ :=
  chi3Pow M m w * starRingEnd ℂ (chi3Pow (M + k) m' ((3 ^ k * w + 1) % 3 ^ (M + k)))

private lemma kernelTerm_eq_raw (M k m' m w : ℕ) :
    chi3Pow M m w * starRingEnd ℂ (chi3Pow (M + k) m' ((3 ^ k * (w : ℤ) + 1).emod (3 ^ (M + k) : ℤ)).toNat) =
    kernelTerm M k m' m w := by
  have : ((3 ^ k * (w : ℤ) + 1).emod (3 ^ (M + k) : ℤ)).toNat = (3 ^ k * w + 1) % 3 ^ (M + k) := by
    have h : (3 ^ k * (w : ℤ) + 1) = ((3 ^ k * w + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [h]; exact nat_emod_toNat _ _
  simp [kernelTerm, this]

private lemma kernelTerm_mod_eq {M k m' m w₁ w₂ : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hw₁ : ¬ (3 ∣ w₁))
    (h : w₁ ≡ w₂ [MOD 3 ^ M]) : kernelTerm M k m' m w₁ = kernelTerm M k m' m w₂ := by
  unfold kernelTerm
  have h1 : 3 ^ k * w₁ + 1 ≡ 3 ^ k * w₂ + 1 [MOD 3 ^ (M + k)] := by
    simpa [show 3 ^ k * 3 ^ M = 3 ^ (M + k) by rw [← pow_add]; congr 1; omega] using (h.mul_left' (3 ^ k)).add_right 1
  rw [chi3Pow_mod_eq hM hw₁ h, chi3Pow_mod_eq (by omega) (ndvd3_mod (by omega) (ndvd3_3k_add1 hk))
    ((Nat.mod_modEq _ _).trans (h1.trans (Nat.mod_modEq _ _).symm))]

private lemma chi3Pow_affine_shift {M k s m' w₁ d t v : ℕ}
    (_hM : 1 ≤ M) (hk : 1 ≤ k) (hs : 1 ≤ s) (hsM : s ≤ M) (h2s : M ≤ 2 * s + k)
    (hd : (3 ^ k * w₁ + 1) * d ≡ 1 [MOD 3 ^ (M - s)])
    (hv : uCoeff (s + k - 1) * v ≡ 1 [MOD 3 ^ (M - s)]) :
    chi3Pow (M + k) m' ((3 ^ k * (w₁ * (1 + 3 ^ s * t)) + 1) % 3 ^ (M + k)) =
      chi3Pow (M + k) m' ((3 ^ k * w₁ + 1) % 3 ^ (M + k)) * eZ (3 ^ (M - s)) ((m' : ℤ) * (w₁ * d) * (v * t)) := by
  have harg : 3 ^ k * (w₁ * (1 + 3 ^ s * t)) + 1 ≡ (3 ^ k * w₁ + 1) * (1 + 3 ^ (s + k) * (w₁ * d * t)) [MOD 3 ^ (M + k)] := by
    rw [show 3 ^ k * (w₁ * (1 + 3 ^ s * t)) + 1 = (3 ^ k * w₁ + 1) + 3 ^ (s + k) * (w₁ * t) by rw [pow_add]; ring,
      show (3 ^ k * w₁ + 1) * (1 + 3 ^ (s + k) * (w₁ * d * t)) = (3 ^ k * w₁ + 1) + 3 ^ (s + k) * (((3 ^ k * w₁ + 1) * d) * (w₁ * t)) by ring]
    have hmul := (hd.symm.mul_right (w₁ * t)).mul_left' (3 ^ (s + k))
    rw [show 3 ^ (s + k) * 3 ^ (M - s) = 3 ^ (M + k) by rw [← pow_add]; congr 1; omega] at hmul
    simpa using hmul.add_left (3 ^ k * w₁ + 1)
  rw [chi3Pow_mod_eq (by omega) (ndvd3_mod (by omega) (ndvd3_3k_add1 hk)) ((Nat.mod_modEq _ _).trans harg),
    chi3Pow_mul (by omega) (ndvd3_3k_add1 hk) (ndvd3_one_add (by omega)),
    chi3Pow_mod_eq (by omega) (ndvd3_mod (by omega) (ndvd3_3k_add1 hk)) (Nat.mod_modEq _ _),
    chi3Pow_one_add_lin (s + k) (M + k) m' v (w₁ * d * t) (by omega) (by omega) (by omega)
      (by rwa [show M + k - (s + k) = M - s by omega]),
    show M + k - (s + k) = M - s by omega]
  congr 2; push_cast; ring

private lemma kernelTerm_coset_lin {M k s m' m w₁ d v t : ℕ}
    (hM : 1 ≤ M) (hk : 1 ≤ k) (hs : 1 ≤ s) (hsM : s ≤ M) (h2s : M ≤ 2 * s) (hw₁ : ¬ (3 ∣ w₁))
    (hv : uCoeff (s - 1) * v ≡ 1 [MOD 3 ^ (M - s)]) (hd : (3 ^ k * w₁ + 1) * d ≡ 1 [MOD 3 ^ (M - s)]) :
    kernelTerm M k m' m (w₁ * (1 + 3 ^ s * t)) =
      kernelTerm M k m' m w₁ * eZ (3 ^ (M - s)) (((m : ℤ) - m' * w₁ * d) * v * t) := by
  have hu_k : uCoeff (s + k - 1) * v ≡ 1 [MOD 3 ^ (M - s)] := by
    rw [show s + k - 1 = (s - 1) + k by omega]
    exact (((uCoeff_congr_add (s - 1) k).of_dvd (Nat.pow_dvd_pow 3 (by omega))).mul_right v).trans hv
  unfold kernelTerm
  rw [chi3Pow_mul hM hw₁ (ndvd3_one_add hs), chi3Pow_one_add_lin s M m v t hs hsM h2s hv,
    chi3Pow_affine_shift hM hk hs hsM (by omega) hd hu_k, map_mul, eZ_conj]
  calc _ = chi3Pow M m w₁ * starRingEnd ℂ (chi3Pow (M + k) m' ((3 ^ k * w₁ + 1) % 3 ^ (M + k))) *
            (eZ (3 ^ (M - s)) ((m : ℤ) * v * t) * eZ (3 ^ (M - s)) (-((m' : ℤ) * (w₁ * d) * (v * t)))) := by ring
    _ = chi3Pow M m w₁ * starRingEnd ℂ (chi3Pow (M + k) m' ((3 ^ k * w₁ + 1) % 3 ^ (M + k))) *
            eZ (3 ^ (M - s)) (((m : ℤ) - m' * w₁ * d) * v * t) := by rw [← eZ_add]; congr 2; ring

private lemma crit_iff_phase_dvd {q k m' m w₁ d v : ℕ} (hv_cop : IsCoprime (v : ℤ) (q : ℤ))
    (hd : ((3 ^ k * w₁ + 1 : ℕ) : ℤ) * d ≡ 1 [ZMOD (q : ℤ)]) :
    (q : ℤ) ∣ ((m : ℤ) - m' * w₁ * d) * v ↔ (w₁ : ℤ) * ((m' : ℤ) - (3 : ℤ) ^ k * m) ≡ m [ZMOD (q : ℤ)] := by
  constructor
  · intro h
    have h2 : (m : ℤ) ≡ m' * w₁ * d [ZMOD q] :=
      Int.modEq_iff_dvd.mpr (by convert (hv_cop.symm.dvd_of_dvd_mul_right h).neg_right using 1; ring)
    have h3 : ((3 ^ k * w₁ + 1 : ℕ) : ℤ) * m ≡ m' * w₁ [ZMOD q] :=
      (h2.mul_left _).trans <| by
        calc ((3 ^ k * w₁ + 1 : ℕ) : ℤ) * ((m' : ℤ) * w₁ * d)
            = ((m' : ℤ) * w₁) * (((3 ^ k * w₁ + 1 : ℕ) : ℤ) * d) := by ring
          _ ≡ ((m' : ℤ) * w₁) * 1 [ZMOD q] := hd.mul_left _
          _ = _ := mul_one _
    rw [Int.modEq_iff_dvd] at h3 ⊢; convert h3.neg_right using 1; push_cast; ring
  · intro h
    have h3 : ((3 ^ k * w₁ + 1 : ℕ) : ℤ) * m ≡ m' * w₁ [ZMOD q] := by
      rw [Int.modEq_iff_dvd] at h ⊢; convert h.neg_right using 1; push_cast; ring
    have h2 : (m : ℤ) ≡ m' * w₁ * d [ZMOD q] :=
      calc (m : ℤ) = (m : ℤ) * 1 := (mul_one _).symm
        _ ≡ (m : ℤ) * (((3 ^ k * w₁ + 1 : ℕ) : ℤ) * d) [ZMOD q] := hd.symm.mul_left _
        _ = (((3 ^ k * w₁ + 1 : ℕ) : ℤ) * m) * d := by ring
        _ ≡ ((m' : ℤ) * w₁) * d [ZMOD q] := h3.mul_right d
    exact dvd_mul_of_dvd_left (by convert (Int.modEq_iff_dvd.mp h2).neg_right using 1; ring) _

private lemma kernelTerm_eq_crit_coset {M k s m' m w₁ w₂ : ℕ}
    (hM : 1 ≤ M) (hk : 1 ≤ k) (hs : 1 ≤ s) (hsM : s ≤ M) (h2s : M ≤ 2 * s)
    (hw₁ : ¬ (3 ∣ w₁)) (hcong : w₁ ≡ w₂ [MOD 3 ^ s])
    (hcrit : (w₁ : ℤ) * ((m' : ℤ) - (3 : ℤ) ^ k * m) ≡ m [ZMOD (3 ^ (M - s) : ℤ)]) :
    kernelTerm M k m' m w₂ = kernelTerm M k m' m w₁ := by
  obtain ⟨v, hv⟩ := exists_inv3 (a := uCoeff (s - 1)) (n := M - s) (by
    have := (four_pow_three_pow_eq (s - 1)).2; omega)
  obtain ⟨d, hd⟩ := exists_inv3 (a := 3 ^ k * w₁ + 1) (n := M - s) (ndvd3_3k_add1 hk)
  obtain ⟨vinv, hvinv⟩ := exists_inv3 (a := w₁) (n := M) hw₁
  have h1 : vinv * w₂ ≡ 1 [MOD 3 ^ s] :=
    (hcong.symm.mul_left vinv).trans (by rw [mul_comm]; exact hvinv.of_dvd (Nat.pow_dvd_pow 3 hsM))
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (mul_pos_modEq1 hs h1)).mp h1.symm
  have hw2 : w₁ * (1 + 3 ^ s * t) ≡ w₂ [MOD 3 ^ M] := by
    rw [show 1 + 3 ^ s * t = vinv * w₂ by have := mul_pos_modEq1 hs h1; omega, ← mul_assoc]; simpa using hvinv.mul_right w₂
  rw [← kernelTerm_mod_eq hM hk (ndvd3_mul hw₁ (ndvd3_one_add hs)) hw2,
    kernelTerm_coset_lin hM hk hs hsM h2s hw₁ hv hd,
    (eZ_eq_one_iff (by positivity) _).mpr (dvd_mul_of_dvd_left
      ((crit_iff_phase_dvd (isCoprime_inv3 hv) (Int.natCast_modEq_iff.mpr hd)).mpr hcrit) _), mul_one]

private lemma sum_unitMod3Pow_coset (M s : ℕ) (hs : 1 ≤ s) (hsM : s ≤ M) (f : ℕ → ℂ) :
    ∑ w ∈ unitMod3Pow M, f w =
      ∑ w₁ ∈ unitMod3Pow s, ∑ t ∈ Finset.range (3 ^ (M - s)), f ((w₁ * (1 + 3 ^ s * t)) % 3 ^ M) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_nbij (fun p : ℕ × ℕ => (p.1 * (1 + 3 ^ s * p.2)) % 3 ^ M)
    (fun ⟨w₁, t⟩ hp => by
      simp only [Finset.mem_product, mem_unitMod3Pow_iff, Finset.mem_range] at hp ⊢
      exact ⟨Nat.mod_lt _ (by positivity), ndvd3_mod (by omega) (ndvd3_mul hp.1.2 (ndvd3_one_add hs))⟩)
    (fun ⟨w₁, t₁⟩ hp₁ ⟨w₂, t₂⟩ hp₂ heq => by
      simp only [Finset.mem_coe, Finset.mem_product, mem_unitMod3Pow_iff, Finset.mem_range] at hp₁ hp₂
      have hcong : w₁ * (1 + 3 ^ s * t₁) ≡ w₂ * (1 + 3 ^ s * t₂) [MOD 3 ^ M] := heq
      have hws : ∀ w t, w * (1 + 3 ^ s * t) ≡ w [MOD 3 ^ s] := fun w t =>
        modEq_of_eq_add_mul (k := w * t) (by ring)
      have hw_eq : w₁ = w₂ := by
        have hc := (hws w₁ t₁).symm.trans ((hcong.of_dvd (Nat.pow_dvd_pow 3 hsM)).trans (hws w₂ t₂))
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hp₁.1.1, Nat.mod_eq_of_lt hp₂.1.1] using hc
      subst hw_eq
      have h12 := Nat.ModEq.add_left_cancel' 1 (Nat.ModEq.cancel_left_of_coprime (cop3pow hp₁.1.2).symm hcong)
      rw [← pow3_sub hsM] at h12
      exact Prod.ext rfl (by simpa [Nat.ModEq, Nat.mod_eq_of_lt hp₁.2, Nat.mod_eq_of_lt hp₂.2] using
        modEq_mul_left_cancel (by positivity : 0 < 3 ^ s) h12))
    (fun w hw => by
      rw [Finset.mem_coe, mem_unitMod3Pow_iff] at hw
      set w₁ := w % 3 ^ s; have hw₁_nd := ndvd3_mod hs hw.2
      obtain ⟨v, hv⟩ := exists_inv3 (a := w₁) (n := M) hw₁_nd
      have h1 : v * w ≡ 1 [MOD 3 ^ s] :=
        ((Nat.mod_modEq w (3 ^ s)).symm.mul_left v).trans (by rw [mul_comm]; exact hv.of_dvd (Nat.pow_dvd_pow 3 hsM))
      obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' (mul_pos_modEq1 hs h1)).mp h1.symm
      refine ⟨(w₁, q % 3 ^ (M - s)), Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨mem_unitMod3Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), hw₁_nd⟩, Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))⟩), ?_⟩
      have hmod := (Nat.mod_modEq q (3 ^ (M - s))).mul_left' (3 ^ s); rw [pow3_sub hsM] at hmod
      have hc : w₁ * (1 + 3 ^ s * (q % 3 ^ (M - s))) ≡ w [MOD 3 ^ M] :=
        (((show 1 + 3 ^ s * q = v * w by have := mul_pos_modEq1 hs h1; omega) ▸ hmod.add_left 1).mul_left w₁).trans
          (by rw [← mul_assoc]; simpa using hv.mul_right w)
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hw.1] using hc)
    (fun _ _ => rfl)).symm

private lemma coset_triple_sum (s w₀ : ℕ) (hs : 1 ≤ s) (hw₀ : ¬ (3 ∣ w₀)) (f : ℕ → ℂ) :
    ∑ w₁ ∈ (unitMod3Pow (s + 1)).filter (fun w₁ => w₁ % 3 ^ s = w₀ % 3 ^ s), f w₁ =
      ∑ j ∈ Finset.range 3, f ((w₀ * (1 + 3 ^ s * j)) % 3 ^ (s + 1)) :=
  (Finset.sum_nbij (fun j => (w₀ * (1 + 3 ^ s * j)) % 3 ^ (s + 1))
    (fun j _ => by
      rw [Finset.mem_filter, mem_unitMod3Pow_iff]
      refine ⟨⟨Nat.mod_lt _ (by positivity), ndvd3_mod (by omega) (ndvd3_mul hw₀ (ndvd3_one_add hs))⟩, ?_⟩
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (by omega))]
      exact modEq_of_eq_add_mul (k := w₀ * j) (by ring))
    (fun j₁ hj₁ j₂ hj₂ heq => by
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      have h12 := Nat.ModEq.add_left_cancel' 1 (Nat.ModEq.cancel_left_of_coprime (cop3pow hw₀).symm heq)
      rw [pow_succ] at h12
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] using
        modEq_mul_left_cancel (by positivity : 0 < 3 ^ s) h12)
    (fun w₁ hw₁ => by
      rw [Finset.mem_coe, Finset.mem_filter, mem_unitMod3Pow_iff] at hw₁
      obtain ⟨v, hv⟩ := exists_inv3 (a := w₀) (n := s + 1) hw₀
      have h1 : v * w₁ ≡ 1 [MOD 3 ^ s] :=
        ((show w₁ ≡ w₀ [MOD 3 ^ s] from hw₁.2).mul_left v).trans (by rw [mul_comm]; exact hv.of_dvd (Nat.pow_dvd_pow 3 (by omega)))
      obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' (mul_pos_modEq1 hs h1)).mp h1.symm
      refine ⟨q % 3, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))), ?_⟩
      have hmod := (Nat.mod_modEq q 3).mul_left' (3 ^ s); rw [← pow_succ] at hmod
      have hc : w₀ * (1 + 3 ^ s * (q % 3)) ≡ w₁ [MOD 3 ^ (s + 1)] :=
        (((show 1 + 3 ^ s * q = v * w₁ by have := mul_pos_modEq1 hs h1; omega) ▸ hmod.add_left 1).mul_left w₀).trans
          (by rw [← mul_assoc]; simpa using hv.mul_right w₁)
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hw₁.1.1] using hc)
    (fun _ _ => rfl)).symm

private lemma coset_sum_lin_eval (M k s m' m w₁ : ℕ)
    (hM : 1 ≤ M) (hk : 1 ≤ k) (hs : 1 ≤ s) (hsM : s ≤ M) (h2s : M ≤ 2 * s) (hw₁ : ¬ (3 ∣ w₁)) :
    ∑ t ∈ Finset.range (3 ^ (M - s)), kernelTerm M k m' m ((w₁ * (1 + 3 ^ s * t)) % 3 ^ M) =
    if (w₁ : ℤ) * ((m' : ℤ) - (3 : ℤ) ^ k * m) ≡ m [ZMOD (3 ^ (M - s) : ℤ)] then
      ((3 ^ (M - s) : ℕ) : ℂ) * kernelTerm M k m' m w₁
    else 0 := by
  obtain ⟨v, hv⟩ := exists_inv3 (a := uCoeff (s - 1)) (n := M - s) (by
    have := (four_pow_three_pow_eq (s - 1)).2; omega)
  obtain ⟨d, hd⟩ := exists_inv3 (a := 3 ^ k * w₁ + 1) (n := M - s) (ndvd3_3k_add1 hk)
  rw [Finset.sum_congr rfl fun t _ => by
        rw [kernelTerm_mod_eq hM hk (ndvd3_mod hM (ndvd3_mul hw₁ (ndvd3_one_add hs))) (Nat.mod_modEq _ _),
          kernelTerm_coset_lin hM hk hs hsM h2s hw₁ hv hd],
    ← Finset.mul_sum, eZ_geom_sum (by positivity)]
  have hiff := crit_iff_phase_dvd (isCoprime_inv3 hv) (Int.natCast_modEq_iff.mpr hd) (m' := m') (m := m)
  by_cases hc : (w₁ : ℤ) * ((m' : ℤ) - (3 : ℤ) ^ k * m) ≡ m [ZMOD (3 ^ (M - s) : ℤ)]
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]; ring
  · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]; ring

private lemma odd_gauss_eval (M m : ℕ) (hM : M % 2 = 1) (hm : ¬ (3 ∣ m)) :
    (if M = 3 then (1 + eZ 3 (-(m : ℤ)) + 1) else (1 + eZ 3 (m : ℤ) + eZ 3 (m : ℤ))) =
      postnikovEps M m * (Real.sqrt 3 : ℂ) := by
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hsqc : (Real.sqrt 3 : ℂ) * Real.sqrt 3 = 3 := by exact_mod_cast Real.mul_self_sqrt (by norm_num)
  have he1 : eZ 3 1 = -(1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
    unfold eZ; rw [show 2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) / ↑(3 : ℕ) = ↑(2 * Real.pi / 3) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]; push_cast; ring
  have hem1 : eZ 3 (-1) = -(1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
    rw [← eZ_conj, he1]
    simp only [map_add, map_neg, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  rcases (by omega : m % 3 = 1 ∨ m % 3 = 2) with h1 | h2
  · have hm1 : (m : ℤ) ≡ 1 [ZMOD 3] := by rw [Int.ModEq]; omega
    split_ifs with heq
    · rw [heq]; simp only [postnikovEps, leg3, h1, ↓reduceIte]; rw [eZ_modEq (by norm_num) hm1.neg, hem1,
        show -↑Real.pi * Complex.I * ↑(1 : ℝ) / 6 = ↑(-(Real.pi / 6)) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_six, Real.sin_pi_div_six]; push_cast; linear_combination (-(1 : ℂ) / 2) * hsqc
    · simp only [postnikovEps, show M % 2 ≠ 0 by omega, heq, leg3, h1, ↓reduceIte]
      rw [eZ_modEq (by norm_num) hm1, he1]; push_cast; ring
  · have hm2 : (m : ℤ) ≡ -1 [ZMOD 3] := by rw [Int.ModEq]; omega
    split_ifs with heq
    · rw [heq]; simp only [postnikovEps, leg3, show m % 3 ≠ 1 by omega, ↓reduceIte]
      rw [eZ_modEq (by norm_num) (by simpa using hm2.neg), he1,
        show -↑Real.pi * Complex.I * ↑(-1 : ℝ) / 6 = ↑(Real.pi / 6) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_six, Real.sin_pi_div_six]; push_cast; linear_combination (-(1 : ℂ) / 2) * hsqc
    · simp only [postnikovEps, show M % 2 ≠ 0 by omega, heq, leg3, show m % 3 ≠ 1 by omega, ↓reduceIte]
      rw [eZ_modEq (by norm_num) hm2, hem1]; push_cast; ring

private lemma chi3Pow_odd_j {r m v j : ℕ} (hr : 1 ≤ r)
    (hv : uCoeff (r - 1) * v ≡ 1 [MOD 3 ^ (r + 1)]) (hj : j < 3) :
    chi3Pow (2 * r + 1) m (1 + 3 ^ r * j) =
      eZ (3 ^ (r + 1)) ((m : ℤ) * (v * j + if j = 2 then 2 * 3 ^ r else 0 : ℕ)) := by
  set qj := v * j + if j = 2 then 2 * 3 ^ r else 0
  have hu1 := (four_pow_three_pow_eq (r - 1)).2
  have hv3 : v % 3 = 1 := by
    have : uCoeff (r - 1) * v % 3 = 1 % 3 := hv.of_dvd (dvd_pow_self 3 (by omega))
    rw [Nat.mul_mod, hu1, one_mul, Nat.mod_mod] at this; exact this
  have hcoeff : uCoeff (r - 1) * qj + 3 ^ r * ((uCoeff (r - 1)) ^ 2 * (qj * (qj - 1) / 2)) ≡ j [MOD 3 ^ (r + 1)] := by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · change uCoeff (r - 1) * (v * 0 + 0) + 3 ^ r * ((uCoeff (r - 1)) ^ 2 * ((v * 0 + 0) * (v * 0 + 0 - 1) / 2)) ≡ 0 [MOD 3 ^ (r + 1)]
      simp [Nat.ModEq]
    · have hq1 : qj = v := by simp [qj]
      rw [hq1]
      have h3v : 3 ∣ v * (v - 1) / 2 := (by norm_num : Nat.Coprime 3 2).dvd_of_dvd_mul_left <| by
        rw [Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self v))]
        obtain ⟨t, ht⟩ : 3 ∣ v - 1 := by omega
        exact ⟨v * t, by rw [ht]; ring⟩
      obtain ⟨c, hc⟩ := h3v
      have hadd := modEq_add_dvd (a := uCoeff (r - 1) * v)
        (d := 3 ^ r * ((uCoeff (r - 1)) ^ 2 * (v * (v - 1) / 2))) (m := 3 ^ (r + 1))
        ⟨(uCoeff (r - 1)) ^ 2 * c, by rw [hc, pow_succ]; ring⟩
      exact hadd.trans hv
    · have hq2 : qj = v * 2 + 2 * 3 ^ r := by simp [qj]
      rw [hq2]
      set x := v * 2 + 2 * 3 ^ r
      have hxm : x % 3 = 2 := by have : 3 ∣ 2 * 3 ^ r := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _; omega
      have htri : (x * (x - 1) / 2) % 3 = 1 := by
        have hm := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self x))
        have hrhs : x * (x - 1) % 3 = 2 := by rw [Nat.mul_mod, hxm, show (x - 1) % 3 = 1 by omega]
        omega
      have hq : 3 ^ r * ((uCoeff (r - 1)) ^ 2 * (x * (x - 1) / 2)) ≡ 3 ^ r [MOD 3 ^ (r + 1)] := by
        have h1 : (uCoeff (r - 1)) ^ 2 * (x * (x - 1) / 2) ≡ 1 [MOD 3] := by
          rw [Nat.ModEq, Nat.mul_mod, Nat.pow_mod, hu1, htri]
        simpa [pow_succ] using h1.mul_left' (3 ^ r)
      have hl : uCoeff (r - 1) * x ≡ 2 + 2 * 3 ^ r [MOD 3 ^ (r + 1)] := by
        rw [show uCoeff (r - 1) * x = 2 * (uCoeff (r - 1) * v) + 2 * 3 ^ r * uCoeff (r - 1) by dsimp [x]; ring]
        refine (by simpa using hv.mul_left 2 : 2 * (uCoeff (r - 1) * v) ≡ 2 [MOD 3 ^ (r + 1)]).add ?_
        have h := (show uCoeff (r - 1) ≡ 1 [MOD 3] from hu1).mul_left' (2 * 3 ^ r)
        rw [mul_one, show 2 * 3 ^ r * 3 = 3 ^ (r + 1) * 2 by rw [pow_succ]; ring] at h
        exact h.of_dvd (dvd_mul_right _ _)
      have hsum : uCoeff (r - 1) * x + 3 ^ r * ((uCoeff (r - 1)) ^ 2 * (x * (x - 1) / 2)) ≡
          2 + 3 ^ (r + 1) [MOD 3 ^ (r + 1)] := by
        simpa [show 2 + 2 * 3 ^ r + 3 ^ r = 2 + 3 ^ (r + 1) by rw [pow_succ]; ring] using hl.add hq
      exact hsum.trans (modEq_add_dvd (dvd_refl _))
  have hpow : 2 ^ (2 * 3 ^ (r - 1) * qj) ≡ 1 + 3 ^ r * j [MOD 3 ^ (2 * r + 1)] := by
    rw [two_pow_2mul3, show r - 1 + 1 = r by omega]
    have hm : 3 ^ r * (uCoeff (r - 1) * qj + 3 ^ r * ((uCoeff (r - 1)) ^ 2 * (qj * (qj - 1) / 2))) ≡
        3 ^ r * j [MOD 3 ^ (2 * r + 1)] := by
      have := hcoeff.mul_left' (3 ^ r)
      rwa [show 3 ^ r * 3 ^ (r + 1) = 3 ^ (2 * r + 1) by rw [← pow_add]; congr 1; omega] at this
    have hqeq : 1 + 3 ^ r * (uCoeff (r - 1) * qj) + 3 ^ (2 * r) * ((uCoeff (r - 1)) ^ 2 * (qj * (qj - 1) / 2)) =
        1 + 3 ^ r * (uCoeff (r - 1) * qj + 3 ^ r * ((uCoeff (r - 1)) ^ 2 * (qj * (qj - 1) / 2))) := by
      rw [show 3 ^ (2 * r) = 3 ^ r * 3 ^ r by rw [← pow_add]; congr 1; omega]; ring
    exact (one_add_pow_quad r (uCoeff (r - 1)) qj hr).trans (hqeq ▸ hm.add_left 1)
  rw [chi3Pow_eq_eZ]
  have hd : ((m * dlog3Pow (2 * r + 1) (1 + 3 ^ r * j) : ℕ) : ℤ) ≡
      ((m * (2 * 3 ^ (r - 1) * qj) : ℕ) : ℤ) [ZMOD (2 * 3 ^ (2 * r + 1 - 1) : ℕ)] :=
    Int.natCast_modEq_iff.mpr ((dlog3Pow_eq_of_pow_modEq (by omega) (ndvd3_one_add hr) hpow).mul_left m)
  refine (eZ_modEq (by positivity) (by simpa [Nat.cast_mul] using hd)).trans ?_
  rw [show 2 * 3 ^ (2 * r + 1 - 1) = 3 ^ (r + 1) * (2 * 3 ^ (r - 1)) by
        rw [show 2 * r + 1 - 1 = (r + 1) + (r - 1) by omega, pow_add]; ring,
    show (m : ℤ) * (2 * 3 ^ (r - 1) * (qj : ℤ)) = ((2 * 3 ^ (r - 1) : ℕ) : ℤ) * ((m : ℤ) * qj) by push_cast; ring]
  exact eZ_div_mul _ _ (by positivity) _

/-- Unified exact 3-adic Postnikov stationary-phase formula for ALL `M ≥ 2` and `k ≥ 1`. -/
theorem syracuseKStepKernel_postnikov_exact
    (M k : ℕ) (hM : 2 ≤ M) (hk : 1 ≤ k)
    (m : ℕ) (hm : m ∈ primModes3Pow M) (m' : ℕ) (hm' : m' ∈ primModes3Pow (M + k))
    (w₀ : ℕ) (hw₀ : w₀ ∈ unitMod3Pow M)
    (hcrit : (w₀ : ℤ) * ((m' : ℤ) - (3 : ℤ) ^ k * m) ≡ (m : ℤ) [ZMOD (3 ^ M : ℤ)]) :
    syracuseKStepKernel M k 1 m' m =
      (postnikovEps M m / (2 * (((3 : ℝ) ^ (((M : ℝ) - 2) / 2) : ℝ) : ℂ))) *
        chi3Pow M m w₀ * starRingEnd ℂ (chi3Pow (M + k) m' ((3 ^ k * w₀ + 1) % 3 ^ (M + k))) := by
  have hm3 := (mem_primModes3Pow_iff.mp hm).2; have hm'3 := (mem_primModes3Pow_iff.mp hm').2
  have hw₀3 := (mem_unitMod3Pow_iff.mp hw₀).2
  unfold syracuseKStepKernel; simp_rw [kernelTerm_eq_raw]
  rcases Nat.even_or_odd M with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hMeq : M = 2 * r := by omega
    have hr1 : 1 ≤ r := by omega
    have hinnerE : ∀ w₁ ∈ unitMod3Pow r,
        ∑ t ∈ Finset.range (3 ^ (M - r)), kernelTerm M k m' m ((w₁ * (1 + 3 ^ r * t)) % 3 ^ M) =
        if w₁ = w₀ % 3 ^ r then ((3 ^ r : ℕ) : ℂ) * kernelTerm M k m' m w₀ else 0 := fun w₁ hw₁ => by
      have hw₁m := mem_unitMod3Pow_iff.mp hw₁
      rw [coset_sum_lin_eval M k r m' m w₁ (by omega) hk hr1 (by omega) (by omega) hw₁m.2, show M - r = r by omega]
      have hw₀m := mem_unitMod3Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), ndvd3_mod hr1 hw₀3⟩
      have hw₀c : ((w₀ % 3 ^ r : ℕ) : ℤ) * ((m' : ℤ) - (3 : ℤ) ^ k * m) ≡ m [ZMOD 3 ^ r] :=
        ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq w₀ (3 ^ r))).mul_right _).trans (hcrit.of_dvd (int_pow3_dvd (by omega)))
      have hiff : ((w₁ : ℤ) * ((m' : ℤ) - (3 : ℤ) ^ k * m) ≡ m [ZMOD 3 ^ r]) ↔ w₁ = w₀ % 3 ^ r :=
        ⟨fun hc => (postnikov_critical_point_exists_unique r k hr1 hk m m' hm3 hm'3).unique ⟨hw₁, hc⟩ ⟨hw₀m, hw₀c⟩, fun h => h ▸ hw₀c⟩
      by_cases heq : w₁ = w₀ % 3 ^ r
      · have hker : kernelTerm M k m' m w₀ = kernelTerm M k m' m w₁ :=
          kernelTerm_eq_crit_coset (by omega) hk hr1 (by omega) (by omega)
            hw₁m.2 (heq ▸ Nat.mod_modEq w₀ (3 ^ r)) (by rw [show M - r = r by omega]; exact hiff.mpr heq)
        rw [ite_eq_left (hiff.mpr heq), ite_eq_left heq, hker]
      · rw [ite_eq_right (mt hiff.mp heq), ite_eq_right heq]
    rw [sum_unitMod3Pow_coset M r hr1 (by omega), Finset.sum_congr rfl hinnerE,
      Finset.sum_ite_eq', ite_eq_left (mem_unitMod3Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), ndvd3_mod hr1 hw₀3⟩)]
    have hrpow : (3 : ℝ) ^ (((M : ℝ) - 2) / 2) = ((3 ^ (r - 1) : ℕ) : ℝ) := by
      rw [show ((M : ℝ) - 2) / 2 = ((r - 1 : ℕ) : ℝ) by rw [hMeq, Nat.cast_sub hr1]; push_cast; ring,
        Real.rpow_natCast]; push_cast; rfl
    rw [show postnikovEps M m = 1 by simp [postnikovEps, hMeq], hrpow,
      show 2 * 3 ^ (M - 1) = 3 ^ r * (2 * 3 ^ (r - 1)) by rw [show M - 1 = r + (r - 1) by omega, pow_add]; ring]
    unfold kernelTerm; push_cast
    have h3r_ne : ((3 : ℂ) ^ r) ≠ 0 := pow_ne_zero r (by norm_num)
    have h3rm1_ne : ((3 : ℂ) ^ (r - 1)) ≠ 0 := pow_ne_zero (r - 1) (by norm_num)
    field_simp [h3r_ne, h3rm1_ne]
  · have hMeq : M = 2 * r + 1 := hr
    have hr1 : 1 ≤ r := by omega
    have hinnerO : ∀ w₁ ∈ unitMod3Pow (r + 1),
        ∑ t ∈ Finset.range (3 ^ (M - (r + 1))), kernelTerm M k m' m ((w₁ * (1 + 3 ^ (r + 1) * t)) % 3 ^ M) =
        if w₁ % 3 ^ r = w₀ % 3 ^ r then ((3 ^ r : ℕ) : ℂ) * kernelTerm M k m' m w₁ else 0 := fun w₁ hw₁ => by
      have hw₁m := mem_unitMod3Pow_iff.mp hw₁
      rw [coset_sum_lin_eval M k (r + 1) m' m w₁ (by omega) hk (by omega) (by omega) (by omega) hw₁m.2, show M - (r + 1) = r by omega]
      have hw₀m := mem_unitMod3Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), ndvd3_mod hr1 hw₀3⟩
      have hw₁rm := mem_unitMod3Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), ndvd3_mod hr1 hw₁m.2⟩
      have hw₀c : ((w₀ % 3 ^ r : ℕ) : ℤ) * ((m' : ℤ) - (3 : ℤ) ^ k * m) ≡ m [ZMOD 3 ^ r] :=
        ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq w₀ (3 ^ r))).mul_right _).trans (hcrit.of_dvd (int_pow3_dvd (by omega)))
      have hiff : ((w₁ : ℤ) * ((m' : ℤ) - (3 : ℤ) ^ k * m) ≡ m [ZMOD 3 ^ r]) ↔ w₁ % 3 ^ r = w₀ % 3 ^ r :=
        ⟨fun hc => (postnikov_critical_point_exists_unique r k hr1 hk m m' hm3 hm'3).unique
          ⟨hw₁rm, ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq w₁ (3 ^ r))).mul_right _).trans hc⟩ ⟨hw₀m, hw₀c⟩,
         fun heq => ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq w₁ (3 ^ r)).symm).mul_right _).trans (heq ▸ hw₀c)⟩
      by_cases heq : w₁ % 3 ^ r = w₀ % 3 ^ r
      · rw [ite_eq_left (hiff.mpr heq), ite_eq_left heq]
      · rw [ite_eq_right (mt hiff.mp heq), ite_eq_right heq]
    have hrep : ∀ j ∈ Finset.range 3,
        kernelTerm M k m' m ((w₀ * (1 + 3 ^ r * j)) % 3 ^ (r + 1)) = kernelTerm M k m' m (w₀ * (1 + 3 ^ r * j)) := fun j _ =>
      (kernelTerm_eq_crit_coset (by omega) hk (by omega) (by omega) (by omega)
        (ndvd3_mod (by omega) (ndvd3_mul hw₀3 (ndvd3_one_add hr1))) (Nat.mod_modEq _ _)
        (by rw [show M - (r + 1) = r by omega]
            exact ((Int.natCast_modEq_iff.mpr (((Nat.mod_modEq _ (3 ^ (r + 1))).of_dvd (Nat.pow_dvd_pow 3 (by omega))).trans
              (modEq_of_eq_add_mul (k := w₀ * j) (by ring) : w₀ * (1 + 3 ^ r * j) ≡ w₀ [MOD 3 ^ r]))).mul_right _).trans
              (hcrit.of_dvd (int_pow3_dvd (by omega))))).symm
    rw [sum_unitMod3Pow_coset M (r + 1) (by omega) (by omega), Finset.sum_congr rfl hinnerO,
      ← Finset.sum_filter, coset_triple_sum r w₀ hr1 hw₀3, ← Finset.mul_sum,
      Finset.sum_congr rfl hrep]
    obtain ⟨v, hv⟩ := exists_inv3 (a := uCoeff (r - 1)) (n := r + 1) (by have := (four_pow_three_pow_eq (r - 1)).2; omega)
    obtain ⟨v', hv'⟩ := exists_inv3 (a := uCoeff r) (n := r + 1) (by have := (four_pow_three_pow_eq r).2; omega)
    obtain ⟨d₀, hd₀⟩ := exists_inv3 (a := 3 ^ k * w₀ + 1) (n := r + 1) (ndvd3_3k_add1 hk)
    have hm'_c0 : m' * (w₀ * d₀) ≡ m [MOD 3 ^ (r + 1)] := by
      have h1 : (m' : ℤ) * w₀ ≡ ((3 ^ k * w₀ + 1 : ℕ) : ℤ) * m [ZMOD 3 ^ (r + 1)] := by
        have hc := Int.modEq_iff_dvd.mp (hcrit.of_dvd (int_pow3_dvd (by omega : r + 1 ≤ M)))
        rw [Int.modEq_iff_dvd]
        have he : ((3 ^ k * w₀ + 1 : ℕ) : ℤ) * m - (m' : ℤ) * w₀ =
            -((w₀ : ℤ) * ((m' : ℤ) - (3 : ℤ) ^ k * m) - m) := by push_cast; ring
        rw [he]; exact dvd_neg.mpr (by convert hc.neg_right using 1; ring)
      have hz : (m' : ℤ) * (w₀ * d₀) ≡ m [ZMOD 3 ^ (r + 1)] :=
        calc (m' : ℤ) * (w₀ * d₀) = ((m' : ℤ) * w₀) * d₀ := by ring
          _ ≡ (((3 ^ k * w₀ + 1 : ℕ) : ℤ) * m) * d₀ [ZMOD 3 ^ (r + 1)] := h1.mul_right d₀
          _ = (m : ℤ) * (((3 ^ k * w₀ + 1 : ℕ) : ℤ) * d₀) := by ring
          _ ≡ (m : ℤ) * 1 [ZMOD 3 ^ (r + 1)] := (Int.natCast_modEq_iff.mpr hd₀).mul_left m
          _ = m := mul_one _
      exact Int.natCast_modEq_iff.mp (by simpa [Nat.cast_mul] using hz)
    have hu_k : uCoeff (r + k - 1) * v' ≡ 1 [MOD 3 ^ (M - r)] := by
      rw [show M - r = r + 1 by omega, show r + k - 1 = r + (k - 1) by omega]
      exact ((uCoeff_congr_add r (k - 1)).mul_right v').trans hv'
    have hsum_eq : ∀ j ∈ Finset.range 3,
        kernelTerm M k m' m (w₀ * (1 + 3 ^ r * j)) =
        kernelTerm M k m' m w₀ *
          eZ (3 ^ (r + 1)) ((m : ℤ) * ((v * j + if j = 2 then 2 * 3 ^ r else 0 : ℕ) - (v' * j : ℕ))) := fun j hj => by
      unfold kernelTerm
      have h1 : chi3Pow M m (1 + 3 ^ r * j) =
          eZ (3 ^ (r + 1)) ((m : ℤ) * (v * j + if j = 2 then 2 * 3 ^ r else 0 : ℕ)) :=
        hMeq ▸ chi3Pow_odd_j hr1 hv (Finset.mem_range.mp hj)
      have h2 := chi3Pow_affine_shift (by omega) hk hr1 (by omega : r ≤ M) (by omega : M ≤ 2 * r + k)
        (by rwa [show M - r = r + 1 by omega]) hu_k (m' := m') (t := j)
      rw [show M - r = r + 1 by omega] at h2
      have h3 : eZ (3 ^ (r + 1)) ((m' : ℤ) * (w₀ * d₀) * (v' * j)) = eZ (3 ^ (r + 1)) ((m : ℤ) * (v' * j)) :=
        eZ_modEq (by positivity) (by
          have := hm'_c0.mul_right (v' * j)
          have hz := Int.natCast_modEq_iff.mpr this
          simpa [Nat.cast_mul, mul_assoc] using hz)
      have h2' : chi3Pow (M + k) m' ((3 ^ k * (w₀ * (1 + 3 ^ r * j)) + 1) % 3 ^ (M + k)) =
          chi3Pow (M + k) m' ((3 ^ k * w₀ + 1) % 3 ^ (M + k)) * eZ (3 ^ (r + 1)) ((m : ℤ) * (v' * j : ℕ)) := by
        convert h2.trans (congrArg _ h3) using 3; push_cast; rfl
      rw [chi3Pow_mul (by omega) hw₀3 (ndvd3_one_add hr1), h1, h2', map_mul]
      calc _ = chi3Pow M m w₀ * starRingEnd ℂ (chi3Pow (M + k) m' ((3 ^ k * w₀ + 1) % 3 ^ (M + k))) *
                (eZ (3 ^ (r + 1)) ((m : ℤ) * (v * j + if j = 2 then 2 * 3 ^ r else 0 : ℕ)) *
                  starRingEnd ℂ (eZ (3 ^ (r + 1)) ((m : ℤ) * (v' * j : ℕ)))) := by ring
        _ = _ := by rw [eZ_mul_conj]; congr 2; push_cast; ring
    rw [Finset.sum_congr rfl hsum_eq, ← Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hgauss : eZ (3 ^ (r + 1)) ((m : ℤ) * ((v * 0 + if (0 : ℕ) = 2 then 2 * 3 ^ r else 0 : ℕ) - (v' * 0 : ℕ))) +
        eZ (3 ^ (r + 1)) ((m : ℤ) * ((v * 1 + if (1 : ℕ) = 2 then 2 * 3 ^ r else 0 : ℕ) - (v' * 1 : ℕ))) +
        eZ (3 ^ (r + 1)) ((m : ℤ) * ((v * 2 + if (2 : ℕ) = 2 then 2 * 3 ^ r else 0 : ℕ) - (v' * 2 : ℕ))) =
        postnikovEps M m * (Real.sqrt 3 : ℂ) := by
      rw [← odd_gauss_eval M m (by omega) hm3]
      by_cases hM3 : M = 3
      · have hr1' : r = 1 := by omega
        subst hr1'
        have hv1 : (v : ℤ) ≡ 1 [ZMOD 9] := Int.natCast_modEq_iff.mpr (by simpa [show uCoeff 0 = 1 by unfold uCoeff; norm_num] using hv)
        have hv'4 : (v' : ℤ) ≡ 4 [ZMOD 9] := Int.natCast_modEq_iff.mpr <| by
          have : 7 * v' ≡ 1 [MOD 9] := by simpa [show uCoeff 1 = 7 by unfold uCoeff; norm_num] using hv'
          have h1 : 4 * (7 * v') ≡ 4 * 1 [MOD 9] := this.mul_left 4
          have h2 : 4 * (7 * v') ≡ v' [MOD 9] := by
            rw [← mul_assoc]; simpa using (by decide : 4 * 7 ≡ 1 [MOD 9]).mul_right v'
          exact h2.symm.trans (by simpa using h1)
        rw [ite_eq_left hM3]
        have h0 : eZ (3 ^ (1 + 1)) ((m : ℤ) * ((v * 0 + if (0 : ℕ) = 2 then 2 * 3 ^ 1 else 0 : ℕ) - (v' * 0 : ℕ))) = 1 := by
          simp [eZ_zero]
        have h1e : eZ (3 ^ (1 + 1)) ((m : ℤ) * ((v * 1 + if (1 : ℕ) = 2 then 2 * 3 ^ 1 else 0 : ℕ) - (v' * 1 : ℕ))) = eZ 3 (-(m : ℤ)) := by
          have hm1 : (m : ℤ) * ((v : ℤ) - v') ≡ 3 * (-m) [ZMOD 9] :=
            ((hv1.sub hv'4).mul_left (m : ℤ)).trans (Int.modEq_iff_dvd.mpr ⟨0, by ring⟩)
          simpa [show (3 ^ (1 + 1) : ℕ) = 9 by norm_num] using
            (eZ_modEq (by norm_num : 0 < 9) hm1).trans (eZ_div_mul 3 3 (by norm_num) (-(m : ℤ)))
        have h2e : eZ (3 ^ (1 + 1)) ((m : ℤ) * ((v * 2 + if (2 : ℕ) = 2 then 2 * 3 ^ 1 else 0 : ℕ) - (v' * 2 : ℕ))) = 1 := by
          have hm2 : (m : ℤ) * (((v * 2 + 2 * 3 ^ 1 : ℕ) : ℤ) - ((v' * 2 : ℕ) : ℤ)) ≡ 0 [ZMOD 9] := by
            push_cast
            have hd := (((hv1.mul_right 2).add_right 6).sub (hv'4.mul_right 2)).mul_left (m : ℤ)
            have hz : (m : ℤ) * (1 * 2 + 6 - 4 * 2) = 0 := by ring
            rwa [hz] at hd
          have he := (eZ_modEq (by norm_num : 0 < 9) hm2).trans (eZ_zero 9)
          simpa [show (3 ^ (1 + 1) : ℕ) = 9 by norm_num] using he
        rw [h0, h1e, h2e]
      · have hv'_c : (v' : ℤ) ≡ v + 2 * 3 ^ r [ZMOD 3 ^ (r + 1)] := by
          have hu_s := uCoeff_succ_mod_ge1 (r - 1) (by omega)
          rw [show r - 1 + 1 = r by omega, show r - 1 + 2 = r + 1 by omega] at hu_s
          have hu1 := (four_pow_three_pow_eq (r - 1)).2
          have hv3 : v % 3 = 1 := by
            have : uCoeff (r - 1) * v % 3 = 1 % 3 := hv.of_dvd (dvd_pow_self 3 (by omega))
            rw [Nat.mul_mod, hu1, one_mul, Nat.mod_mod] at this; exact this
          obtain ⟨c, hc⟩ : 3 ∣ 2 * uCoeff (r - 1) + v := by omega
          have hchk : uCoeff r * (v + 2 * 3 ^ r) ≡ 1 [MOD 3 ^ (r + 1)] := (hu_s.mul_right _).trans <| by
            rw [show (uCoeff (r - 1) + 3 ^ r) * (v + 2 * 3 ^ r) =
              uCoeff (r - 1) * v + (3 ^ r * (2 * uCoeff (r - 1) + v) + 2 * (3 ^ r) ^ 2) by ring]
            have hsq : 3 ^ (r + 1) ∣ 2 * (3 ^ r) ^ 2 := by
              have hr2 : 2 ≤ r := by omega
              refine ⟨2 * 3 ^ (r - 1), ?_⟩
              rw [show (3 ^ r) ^ 2 = 3 ^ (r + 1) * 3 ^ (r - 1) by rw [← pow_add, ← pow_mul]; congr 1; omega]; ring
            exact (modEq_add_dvd (dvd_add ⟨c, by rw [hc, pow_succ]; ring⟩ hsq)).trans hv
          have hz : (uCoeff r : ℤ) * v' ≡ (uCoeff r : ℤ) * (v + 2 * 3 ^ r) [ZMOD 3 ^ (r + 1)] := by
            have : uCoeff r * v' ≡ uCoeff r * (v + 2 * 3 ^ r) [MOD 3 ^ (r + 1)] := hv'.trans hchk.symm
            exact_mod_cast this
          have hcop : IsCoprime (3 ^ (r + 1) : ℤ) (uCoeff r : ℤ) :=
            Int.isCoprime_iff_nat_coprime.mpr (by
              simpa using (cop3pow (n := r + 1) (by have := (four_pow_three_pow_eq r).2; omega : ¬ (3 ∣ uCoeff r))).symm)
          exact Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left (by convert Int.modEq_iff_dvd.mp hz using 1; ring))
        have he_r : ∀ c : ℤ, eZ (3 ^ (r + 1)) ((3 ^ r : ℤ) * c) = eZ 3 c := fun c => by
          rw [show 3 ^ (r + 1) = 3 * 3 ^ r by rw [pow_succ]; ring]; exact eZ_div_mul 3 (3 ^ r) (by positivity) c
        rw [ite_eq_right hM3]
        have h0 : eZ (3 ^ (r + 1)) ((m : ℤ) * ((v * 0 + if (0 : ℕ) = 2 then 2 * 3 ^ r else 0 : ℕ) - (v' * 0 : ℕ))) = 1 := by
          simp [eZ_zero]
        have hm1' : (m : ℤ) * ((v : ℤ) - v') ≡ (3 ^ r : ℤ) * m [ZMOD (3 ^ (r + 1) : ℤ)] :=
          ((hv'_c.neg.add_left (v : ℤ)).mul_left (m : ℤ)).trans (Int.modEq_iff_dvd.mpr ⟨m, by rw [pow_succ]; ring⟩)
        have hm2' : (m : ℤ) * (((v * 2 + 2 * 3 ^ r : ℕ) : ℤ) - ((v' * 2 : ℕ) : ℤ)) ≡ (3 ^ r : ℤ) * m [ZMOD (3 ^ (r + 1) : ℤ)] := by
          push_cast
          exact (((hv'_c.mul_right 2).neg.add_left ((v : ℤ) * 2 + 2 * 3 ^ r)).mul_left (m : ℤ)).trans
            (Int.modEq_iff_dvd.mpr ⟨m, by rw [pow_succ]; ring⟩)
        have h1e : eZ (3 ^ (r + 1)) ((m : ℤ) * ((v * 1 + if (1 : ℕ) = 2 then 2 * 3 ^ r else 0 : ℕ) - (v' * 1 : ℕ))) = eZ 3 (m : ℤ) := by
          simpa using (eZ_modEq (by positivity) hm1').trans (he_r m)
        have h2e : eZ (3 ^ (r + 1)) ((m : ℤ) * ((v * 2 + if (2 : ℕ) = 2 then 2 * 3 ^ r else 0 : ℕ) - (v' * 2 : ℕ))) = eZ 3 (m : ℤ) := by
          simpa using (eZ_modEq (by positivity) hm2').trans (he_r m)
        rw [h0, h1e, h2e]
    rw [hgauss]
    have hpow_c : (((3 : ℝ) ^ (((M : ℝ) - 2) / 2) : ℝ) : ℂ) * Real.sqrt 3 = ((3 ^ r : ℕ) : ℂ) := by
      exact_mod_cast (by
        rw [show ((M : ℝ) - 2) / 2 = (r : ℝ) - 1 / 2 by rw [hMeq]; push_cast; ring, Real.sqrt_eq_rpow,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), show (r : ℝ) - 1 / 2 + 1 / 2 = (r : ℝ) by ring, Real.rpow_natCast]
        push_cast; rfl : (3 : ℝ) ^ (((M : ℝ) - 2) / 2) * Real.sqrt 3 = ((3 ^ r : ℕ) : ℝ))
    have hpow_ne : (((3 : ℝ) ^ (((M : ℝ) - 2) / 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).ne'
    have h3r_ne : ((3 ^ r : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 3 ^ r).ne'
    rw [show 2 * 3 ^ (M - 1) = 3 ^ r * (2 * 3 ^ r) by rw [show M - 1 = r + r by omega, pow_add]; ring]
    unfold kernelTerm
    have hsc : (1 / ((3 ^ r * (2 * 3 ^ r) : ℕ) : ℂ)) * ((3 ^ r : ℕ) : ℂ) * (postnikovEps M m * Real.sqrt 3) =
        postnikovEps M m / (2 * (((3 : ℝ) ^ (((M : ℝ) - 2) / 2) : ℝ) : ℂ)) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, eq_div_iff (mul_ne_zero (by norm_num) hpow_ne)]
      calc (1 / (((3 ^ r : ℕ) : ℂ) * (2 * ((3 ^ r : ℕ) : ℂ)))) * ((3 ^ r : ℕ) : ℂ) *
            (postnikovEps M m * Real.sqrt 3) * (2 * (((3 : ℝ) ^ (((M : ℝ) - 2) / 2) : ℝ) : ℂ))
          = postnikovEps M m * ((((3 : ℝ) ^ (((M : ℝ) - 2) / 2) : ℝ) : ℂ) * Real.sqrt 3) / ((3 ^ r : ℕ) : ℂ) := by
              field_simp [h3r_ne]
        _ = postnikovEps M m := by rw [hpow_c, mul_div_cancel_right₀ _ h3r_ne]
    calc _ = (1 / ((3 ^ r * (2 * 3 ^ r) : ℕ) : ℂ)) * ((3 ^ r : ℕ) : ℂ) * (postnikovEps M m * Real.sqrt 3) *
              chi3Pow M m w₀ * starRingEnd ℂ (chi3Pow (M + k) m' ((3 ^ k * w₀ + 1) % 3 ^ (M + k))) := by ring
      _ = _ := by rw [hsc]

/-- Exact 3-adic Postnikov stationary-phase formula for the 1-step kernel `G_{M, 1}`. -/
theorem syracuseCouplingG_postnikov_exact
    (M : ℕ) (hM : 2 ≤ M) (m : ℕ) (hm : m ∈ primModes3Pow M) (m' : ℕ) (hm' : m' ∈ primModes3Pow (M + 1))
    (w₀ : ℕ) (hw₀ : w₀ ∈ unitMod3Pow M)
    (hcrit : (w₀ : ℤ) * ((m' : ℤ) - 3 * (m : ℤ)) ≡ (m : ℤ) [ZMOD (3 ^ M : ℤ)]) :
    syracuseCouplingG M 1 m' m =
      (postnikovEps M m / (2 * (((3 : ℝ) ^ (((M : ℝ) - 2) / 2) : ℝ) : ℂ))) *
        chi3Pow M m w₀ * starRingEnd ℂ (chi3Pow (M + 1) m' ((3 * w₀ + 1) % 3 ^ (M + 1))) := by
  rw [syracuseCouplingG_eq_kStep_one]
  simpa using syracuseKStepKernel_postnikov_exact M 1 hM (by omega) m hm m' hm' w₀ hw₀ (by simpa using hcrit)

/-! ## Section 5: Hadamard Flatness, Column Isometry, Row Norm, and k-Step Theorem -/

/-- Exact `k`-step flatness and `C`-scaling covariance for all `M ≥ 2`, `k ≥ 1`, `3 ∤ C`. -/
theorem syracuseKStepKernel_flatness_and_covariance
    (M k : ℕ) (hM : 2 ≤ M) (hk : 1 ≤ k) (C : ℤ) (hC : ¬ ((3 : ℤ) ∣ C))
    (m : ℕ) (hm : m ∈ primModes3Pow M) (m' : ℕ) (hm' : m' ∈ primModes3Pow (M + k)) :
    ‖syracuseKStepKernel M k C m' m‖ = 1 / (2 * (3 : ℝ) ^ (((M : ℝ) - 2) / 2)) ∧
      syracuseKStepKernel M k C m' m =
        chi3Pow M m (C.emod (3 ^ M : ℤ)).toNat *
          starRingEnd ℂ (chi3Pow (M + k) m' (C.emod (3 ^ (M + k) : ℤ)).toNat) *
          syracuseKStepKernel M k 1 m' m := by
  have hcov := syracuseKStepKernel_c_covariance M k (by omega) hk C hC m' m
  refine ⟨?_, hcov⟩
  rw [hcov, norm_mul, norm_mul, norm_chi3Pow, RingHomIsometric.norm_map, norm_chi3Pow, one_mul, one_mul]
  obtain ⟨w₀, ⟨hw₀, hcrit⟩, _⟩ := postnikov_critical_point_exists_unique M k (by omega) hk m m'
    (mem_primModes3Pow_iff.mp hm).2 (mem_primModes3Pow_iff.mp hm').2
  rw [syracuseKStepKernel_postnikov_exact M k hM hk m hm m' hm' w₀ hw₀ hcrit]
  simp [norm_postnikovEps, norm_chi3Pow, Complex.norm_real,
    abs_of_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _)]

/-- Complex Hadamard flatness of `G_{M, c}(m', m)` for all `M ≥ 2` and `3 ∤ c`. -/
theorem syracuseCouplingG_complex_hadamard_flatness
    (M : ℕ) (hM : 2 ≤ M) (c : ℤ) (hc : ¬ ((3 : ℤ) ∣ c))
    (m : ℕ) (hm : m ∈ primModes3Pow M) (m' : ℕ) (hm' : m' ∈ primModes3Pow (M + 1)) :
    ‖syracuseCouplingG M c m' m‖ = 1 / (2 * (3 : ℝ) ^ (((M : ℝ) - 2) / 2)) ∧
      ‖syracuseCouplingG M c m' m‖ ^ 2 = 1 / (4 * (3 : ℝ) ^ (M - 2)) := by
  have hnorm : ‖syracuseCouplingG M c m' m‖ = 1 / (2 * (3 : ℝ) ^ (((M : ℝ) - 2) / 2)) := by
    rw [syracuseCouplingG_eq_kStep_one]
    exact (syracuseKStepKernel_flatness_and_covariance M 1 hM (by omega) c hc m hm m' hm').1
  refine ⟨hnorm, ?_⟩
  rw [hnorm, div_pow, one_pow, mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (((M : ℝ) - 2) / 2)) 2,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
    show (((M : ℝ) - 2) / 2) * ((2 : ℕ) : ℝ) = ((M - 2 : ℕ) : ℝ) by rw [Nat.cast_sub hM]; push_cast; ring,
    Real.rpow_natCast]; norm_num

/-- Exact column isometry `G_M^* G_M = 3 * I` and unit row `ℓ²`-norm squared. -/
theorem syracuseCouplingG_column_isometry_and_row_norm
    (M : ℕ) (hM : 2 ≤ M) (c : ℤ) (hc : ¬ ((3 : ℤ) ∣ c)) :
    (∀ m₁ ∈ primModes3Pow M, ∀ m₂ ∈ primModes3Pow M,
      ∑ m' ∈ primModes3Pow (M + 1),
        starRingEnd ℂ (syracuseCouplingG M c m' m₁) * syracuseCouplingG M c m' m₂ =
      if m₁ = m₂ then 3 else 0) ∧
    (∀ m' ∈ primModes3Pow (M + 1),
      ∑ m ∈ primModes3Pow M, ‖syracuseCouplingG M c m' m‖ ^ 2 = 1) := by
  refine ⟨fun m₁ hm₁ m₂ hm₂ => ?_, fun m' hm' => ?_⟩
  · set q := 2 * 3 ^ (M - 1)
    have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < q).ne'
    let y : ℕ → ℕ := fun w => ((3 * (w : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat
    have hy_mem : ∀ w ∈ unitMod3Pow M, y w ∈ unitMod3Pow (M + 1) := fun w _ =>
      mem_unitMod3Pow_iff.mpr
        ⟨by have hlt := Int.emod_lt_of_pos (3 * (w : ℤ) + c) (by positivity : (0 : ℤ) < 3 ^ (M + 1))
            have hnn := Int.emod_nonneg (3 * (w : ℤ) + c) (by positivity : (3 ^ (M + 1) : ℤ) ≠ 0)
            have hcast : ((3 * (w : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat < 3 ^ (M + 1) := by
              rw [← Int.ofNat_lt]
              have hto : (((3 * (w : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat : ℤ) =
                  (3 * (w : ℤ) + c).emod (3 ^ (M + 1) : ℤ) := Int.toNat_of_nonneg hnn
              rw [hto]; exact_mod_cast hlt
            exact hcast,
         ndvd3_emod_toNat (by omega) _ fun hd => hc ((dvd_add_right (dvd_mul_right (3 : ℤ) w)).mp hd)⟩
    have hy_iff : ∀ k, k ≤ M → ∀ w₁ w₂, (y w₁ : ℤ) ≡ y w₂ [ZMOD 3 ^ (k + 1)] ↔ (w₁ : ℤ) ≡ w₂ [ZMOD 3 ^ k] := fun k hk w₁ w₂ => by
      have h1 : (y w₁ : ℤ) ≡ 3 * (w₁ : ℤ) + c [ZMOD (3 : ℤ) ^ (k + 1)] :=
        (emod_toNat_modEq (M + 1) (3 * (w₁ : ℤ) + c)).of_dvd (int_pow3_dvd (by omega))
      have h2 : (y w₂ : ℤ) ≡ 3 * (w₂ : ℤ) + c [ZMOD (3 : ℤ) ^ (k + 1)] :=
        (emod_toNat_modEq (M + 1) (3 * (w₂ : ℤ) + c)).of_dvd (int_pow3_dvd (by omega))
      refine ⟨fun h => ?_, fun h => h1.trans ((Int.modEq_iff_dvd.mpr
        (by rw [pow_succ']; convert mul_dvd_mul_left (3 : ℤ) (Int.modEq_iff_dvd.mp h) using 1; ring)).trans h2.symm)⟩
      have hd : (3 : ℤ) ^ (k + 1) ∣ 3 * ((w₂ : ℤ) - w₁) := by
        convert Int.modEq_iff_dvd.mp (h1.symm.trans (h.trans h2)) using 1; ring
      rw [pow_succ'] at hd
      exact Int.modEq_iff_dvd.mpr ((mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp hd)
    have hexp : ∑ m' ∈ primModes3Pow (M + 1), starRingEnd ℂ (syracuseCouplingG M c m' m₁) * syracuseCouplingG M c m' m₂ =
        (1 / ((q : ℂ) * q)) * ∑ w₁ ∈ unitMod3Pow M, ∑ w₂ ∈ unitMod3Pow M,
          starRingEnd ℂ (chi3Pow M m₁ w₁) * chi3Pow M m₂ w₂ *
            ((if w₁ = w₂ then ((2 * 3 ^ M : ℕ) : ℂ) else 0) -
             (if w₁ % 3 ^ (M - 1) = w₂ % 3 ^ (M - 1) then (q : ℂ) else 0)) := by
      have ht : ∀ m' ∈ primModes3Pow (M + 1),
          starRingEnd ℂ (syracuseCouplingG M c m' m₁) * syracuseCouplingG M c m' m₂ =
          (1 / ((q : ℂ) * q)) * ∑ w₁ ∈ unitMod3Pow M, ∑ w₂ ∈ unitMod3Pow M,
            starRingEnd ℂ (chi3Pow M m₁ w₁) * chi3Pow M m₂ w₂ *
              (chi3Pow (M + 1) m' (y w₁) * starRingEnd ℂ (chi3Pow (M + 1) m' (y w₂))) := fun m' _ => by
        let a : ℕ → ℂ := fun w => starRingEnd ℂ (chi3Pow M m₁ w)
        let b : ℕ → ℂ := fun w => chi3Pow M m₂ w
        let p : ℕ → ℂ := fun w => chi3Pow (M + 1) m' (y w)
        have hG1 : starRingEnd ℂ (syracuseCouplingG M c m' m₁) = (1 / (q : ℂ)) * ∑ w₁ ∈ unitMod3Pow M, a w₁ * p w₁ := by
          unfold syracuseCouplingG
          have hqconj : starRingEnd ℂ (1 / ((2 * 3 ^ (M - 1) : ℕ) : ℂ)) = 1 / (q : ℂ) := by
            rw [map_div₀, map_one, map_natCast]
          rw [map_mul, hqconj, map_sum]
          exact congrArg ((1 / (q : ℂ)) * ·) (Finset.sum_congr rfl fun w₁ _ => by
            dsimp only [a, p, y]; rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply])
        have hG2 : syracuseCouplingG M c m' m₂ = (1 / (q : ℂ)) * ∑ w₂ ∈ unitMod3Pow M, b w₂ * starRingEnd ℂ (p w₂) := rfl
        have hstep : starRingEnd ℂ (syracuseCouplingG M c m' m₁) * syracuseCouplingG M c m' m₂ =
            (1 / ((q : ℂ) * q)) * ((∑ w₁ ∈ unitMod3Pow M, a w₁ * p w₁) *
              (∑ w₂ ∈ unitMod3Pow M, b w₂ * starRingEnd ℂ (p w₂))) := by
          rw [hG1, hG2, mul_mul_mul_comm, one_div_mul_one_div]
        rw [hstep, Finset.sum_mul_sum]
        refine congrArg ((1 / ((q : ℂ) * q)) * ·) (Finset.sum_congr rfl fun w₁ _ =>
          Finset.sum_congr rfl fun w₂ _ => ?_)
        exact mul_mul_mul_comm (a w₁) (p w₁) (b w₂) (starRingEnd ℂ (p w₂))
      rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w₁ hw₁ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w₂ hw₂ => ?_
      rw [← Finset.mul_sum, chi3Pow_prim_orthog (M + 1) (y w₁) (y w₂) (by omega) (hy_mem w₁ hw₁) (hy_mem w₂ hw₂)]
      simp only [Nat.add_sub_cancel, show M + 1 - 2 = M - 1 by omega]
      have h1 := mem_unitMod3Pow_iff.mp hw₁; have h2 := mem_unitMod3Pow_iff.mp hw₂
      have heq_iff : y w₁ = y w₂ ↔ w₁ = w₂ := ⟨fun heq => by
        have hm := (hy_iff M (le_refl M) w₁ w₂).mp (by rw [heq])
        change _ = _ at hm
        rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast h1.1), Int.emod_eq_of_lt (by omega) (by exact_mod_cast h2.1)] at hm
        exact_mod_cast hm, fun h => by rw [h]⟩
      have hpr_iff : y w₁ % 3 ^ M = y w₂ % 3 ^ M ↔ w₁ % 3 ^ (M - 1) = w₂ % 3 ^ (M - 1) := by
        have h := hy_iff (M - 1) (by omega) w₁ w₂
        rw [show M - 1 + 1 = M by omega] at h
        have hc1 : (y w₁ % 3 ^ M = y w₂ % 3 ^ M) ↔ ((y w₁ : ℤ) ≡ (y w₂ : ℤ) [ZMOD (3 : ℤ) ^ M]) := by
          change (y w₁ ≡ y w₂ [MOD 3 ^ M]) ↔ _
          rw [← Int.natCast_modEq_iff]; push_cast; rfl
        have hc2 : (w₁ % 3 ^ (M - 1) = w₂ % 3 ^ (M - 1)) ↔ ((w₁ : ℤ) ≡ (w₂ : ℤ) [ZMOD (3 : ℤ) ^ (M - 1)]) := by
          change (w₁ ≡ w₂ [MOD 3 ^ (M - 1)]) ↔ _
          rw [← Int.natCast_modEq_iff]; push_cast; rfl
        exact hc1.trans (h.trans hc2.symm)
      simp [heq_iff, hpr_iff, q]
    rw [hexp]; simp_rw [mul_sub, Finset.sum_sub_distrib]
    have ht1 : ∑ w₁ ∈ unitMod3Pow M, ∑ w₂ ∈ unitMod3Pow M,
        starRingEnd ℂ (chi3Pow M m₁ w₁) * chi3Pow M m₂ w₂ * (if w₁ = w₂ then ((2 * 3 ^ M : ℕ) : ℂ) else 0) =
        if m₁ = m₂ then 3 * (q : ℂ) * q else 0 := by
      have hrow : ∀ w₁ ∈ unitMod3Pow M, ∑ w₂ ∈ unitMod3Pow M,
          starRingEnd ℂ (chi3Pow M m₁ w₁) * chi3Pow M m₂ w₂ * (if w₁ = w₂ then ((2 * 3 ^ M : ℕ) : ℂ) else 0) =
          ((2 * 3 ^ M : ℕ) : ℂ) * (starRingEnd ℂ (chi3Pow M m₁ w₁) * chi3Pow M m₂ w₁) := fun w₁ hw₁ => by
        have hstep : ∀ w₂ ∈ unitMod3Pow M,
            starRingEnd ℂ (chi3Pow M m₁ w₁) * chi3Pow M m₂ w₂ * (if w₁ = w₂ then ((2 * 3 ^ M : ℕ) : ℂ) else 0) =
            if w₂ = w₁ then ((2 * 3 ^ M : ℕ) : ℂ) * (starRingEnd ℂ (chi3Pow M m₁ w₁) * chi3Pow M m₂ w₁) else 0 :=
          fun w₂ _ => by
            by_cases h : w₂ = w₁
            · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
            · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
        rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq', ite_eq_left hw₁]
      rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum,
        chi3Pow_char_orthog M m₁ m₂ (by omega) (mem_primModes3Pow_iff.mp hm₁).1 (mem_primModes3Pow_iff.mp hm₂).1,
        show ((2 * 3 ^ M : ℕ) : ℂ) = 3 * (q : ℂ) by dsimp [q]; cases M with | zero => omega | succ k => push_cast [pow_succ]; ring]
      by_cases hm12 : m₁ = m₂
      · rw [ite_eq_left hm12, ite_eq_left hm12]
      · rw [ite_eq_right hm12, ite_eq_right hm12, mul_zero]
    have ht2 : ∑ w₁ ∈ unitMod3Pow M, ∑ w₂ ∈ unitMod3Pow M,
        starRingEnd ℂ (chi3Pow M m₁ w₁) * chi3Pow M m₂ w₂ * (if w₁ % 3 ^ (M - 1) = w₂ % 3 ^ (M - 1) then (q : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun w₁ hw₁ => by
        have hw₁3 := (mem_unitMod3Pow_iff.mp hw₁).2
        obtain ⟨v, hv⟩ := exists_inv3 (a := uCoeff (M - 2)) (n := 1) (by have := (four_pow_three_pow_eq (M - 2)).2; omega)
        have hvan : ∑ w₂ ∈ (unitMod3Pow M).filter (fun w₂ => w₁ % 3 ^ (M - 1) = w₂ % 3 ^ (M - 1)), chi3Pow M m₂ w₂ = 0 := by
          have hfilt : (unitMod3Pow M).filter (fun w₂ => w₁ % 3 ^ (M - 1) = w₂ % 3 ^ (M - 1)) =
              (unitMod3Pow M).filter (fun w₂ => w₂ % 3 ^ (M - 1) = w₁ % 3 ^ (M - 1)) := by ext; simp [eq_comm]
          rw [hfilt]
          have htrip := coset_triple_sum (M - 1) w₁ (by omega) hw₁3 (chi3Pow M m₂)
          rw [show M - 1 + 1 = M by omega] at htrip
          have hterm_j : ∀ j ∈ Finset.range 3,
              chi3Pow M m₂ ((w₁ * (1 + 3 ^ (M - 1) * j)) % 3 ^ M) =
              chi3Pow M m₂ w₁ * eZ 3 ((m₂ : ℤ) * v * (j : ℤ)) := fun j _ => by
            have hndj := ndvd3_one_add (s := M - 1) (t := j) (by omega)
            rw [chi3Pow_mod_eq (by omega) (ndvd3_mod (by omega) (ndvd3_mul hw₁3 hndj)) (Nat.mod_modEq _ _),
              chi3Pow_mul (by omega) hw₁3 hndj]
            congr 1
            have hlin := chi3Pow_one_add_lin (M - 1) M m₂ v j (by omega) (by omega) (by omega)
              (by simpa [show M - (M - 1) = 1 by omega, show M - 1 - 1 = M - 2 by omega] using hv)
            simpa [show M - (M - 1) = 1 by omega] using hlin
          rw [htrip, Finset.sum_congr rfl hterm_j, ← Finset.mul_sum, eZ_geom_sum (by norm_num : 0 < 3)]
          have hnd : ¬ (((3 : ℕ) : ℤ) ∣ (m₂ : ℤ) * v) := fun hd =>
            ndvd3_mul (mem_primModes3Pow_iff.mp hm₂).2 (inv_ndvd3 (by omega) hv) (Int.natCast_dvd_natCast.mp hd)
          rw [ite_eq_right hnd, mul_zero]
        rw [show ∑ w₂ ∈ unitMod3Pow M, starRingEnd ℂ (chi3Pow M m₁ w₁) * chi3Pow M m₂ w₂ *
              (if w₁ % 3 ^ (M - 1) = w₂ % 3 ^ (M - 1) then (q : ℂ) else 0) =
            (starRingEnd ℂ (chi3Pow M m₁ w₁) * q) * ∑ w₂ ∈ (unitMod3Pow M).filter (fun w₂ => w₁ % 3 ^ (M - 1) = w₂ % 3 ^ (M - 1)), chi3Pow M m₂ w₂ by
          rw [Finset.mul_sum, Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring, hvan, mul_zero]
    rw [ht1, ht2, sub_zero]; by_cases hm12 : m₁ = m₂
    · rw [ite_eq_left hm12, ite_eq_left hm12]; field_simp [hq_ne]
    · rw [ite_eq_right hm12, ite_eq_right hm12]; simp
  · rw [Finset.sum_congr rfl fun m hm => (syracuseCouplingG_complex_hadamard_flatness M hM c hc m hm m' hm').2,
      Finset.sum_const, nsmul_eq_mul, card_primModes3Pow M hM]
    push_cast; field_simp [show (4 * (3 : ℝ) ^ (M - 2)) ≠ 0 by positivity]

end CollatzAnalytic
