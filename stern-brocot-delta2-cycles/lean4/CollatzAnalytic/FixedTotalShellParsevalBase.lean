/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.FixedTotalShellAlgebraBase
import Mathlib.Tactic

/-!
# Fixed-Total Shell Dirichlet Spectrum and Primitive Parseval Fibre-Variance Base (`SB #763`, File 2b)

Unconditional formalisation (no additional axioms beyond Mathlib's standard axioms, zero `sorry`,
zero `native_decide`, zero `maxHeartbeats` overrides) for every Artin-primitive odd prime `p`
(`orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)`) and every integer `c` with `p ∤ c`:

1. **Shell Dirichlet Fourier spectrum and odd-`c` invariance (`shellFourierP_c_twist`,
   `shellPrimL2Sq_and_FullL2Sq_c_invariance`):** proves exact phase twist
   `shellFourierP p c n s m = chiPPow p n m (c mod p^n) * shellFourierP p 1 n s m` and invariance
   of `shellPrimL2Sq` and `shellFullL2Sq` across all `p ∤ c`.
2. **Exact Primitive Parseval Difference and Fibre-Variance Identity
   (`shellPrimL2Sq_eq_parseval_diff`, `shellPrimL2Sq_eq_fibre_variance`):** for all `n ≥ 2` and
   `s ≥ n`, expresses `∑_{m ∈ primModesPPow p n} ‖shellFourierP p c n s m‖^2` both as the
   `L²` difference `φ(p^n) ∑ U^2 - φ(p^{n-1}) ∑ (π_{n-1} U)^2` and as the exact fibre variance
   `φ(p^n) ∑_{v mod p^{n-1}} ∑_{r ≡ v} (U(r) - ū(v))^2`.

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
-/

namespace CollatzAnalytic

open Finset Complex
open scoped BigOperators

/-! ## Section 1: Shell Dirichlet Fourier Transform and Odd-`c` Norm Invariance -/

/-- Multiplicative Dirichlet Fourier transform of `U_{p, c, n, s}` at mode `m`. -/
noncomputable def shellFourierP (p : ℕ) (c : ℤ) (n s m : ℕ) : ℂ :=
  ∑ r ∈ unitModPPow p n, (shellProbP p c n s r : ℂ) * chiPPow p n m r

/-- Top-conductor primitive `L²` Fourier energy `∑_{m ∈ primModesPPow p n} ‖Û_{p, c, n, s}(m)‖²`. -/
noncomputable def shellPrimL2Sq (p : ℕ) (c : ℤ) (n s : ℕ) : ℝ :=
  ∑ m ∈ primModesPPow p n, ‖shellFourierP p c n s m‖ ^ 2

/-- Full unit-Haar `L²` norm squared `φ(p^n) * ∑_{r ∈ unitModPPow p n} U_{p, c, n, s}(r)²`. -/
noncomputable def shellFullL2Sq (p : ℕ) (c : ℤ) (n s : ℕ) : ℝ :=
  (phiPPow p n : ℝ) * ∑ r ∈ unitModPPow p n, (shellProbP p c n s r) ^ 2

/-- Exact Poisson random-word top-conductor primitive `L²` baseline
`(p - 1)^2 * p^(n - 2) / choose(s - 1, n - 1)` for `n ≥ 2`. -/
noncomputable def shellRandPrimL2Sq (p n s : ℕ) : ℝ :=
  ((p - 1 : ℝ) ^ 2 * (p : ℝ) ^ (n - 2)) / (Nat.choose (s - 1) (n - 1) : ℝ)

/-- Exact coarse projection of `shellProbP` onto `v ∈ unitModPPow p (n - 1)`. -/
noncomputable def shellProjProbP (p : ℕ) (c : ℤ) (n s v : ℕ) : ℝ :=
  ∑ r ∈ (unitModPPow p n).filter (fun w => w % p ^ (n - 1) = v), shellProbP p c n s r

lemma mul_c_mod_bijection {p : ℕ} (hp : p.Prime) {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c))
    {n : ℕ} (hn : 1 ≤ n) :
    Set.BijOn (fun r : ℕ => ((c * (r : ℤ)).emod (p ^ n : ℤ)).toNat)
      (unitModPPow p n : Set ℕ) (unitModPPow p n : Set ℕ) := by
  have hcop : IsCoprime c (p ^ n : ℤ) := by
    have hcp : IsCoprime c (p : ℤ) :=
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr
        (by simpa using hc) |>.symm
    exact hcp.pow_right
  have hmaps : Set.MapsTo (fun r : ℕ => ((c * (r : ℤ)).emod (p ^ n : ℤ)).toNat)
      (unitModPPow p n : Set ℕ) (unitModPPow p n : Set ℕ) := by
    intro r hr
    obtain ⟨_, hr_nd⟩ := (univP_mem_unitModPPow_iff hp).mp hr
    rw [Finset.mem_coe, univP_mem_unitModPPow_iff hp]
    refine ⟨emod_toNat_lt_pow hp n (c * (r : ℤ)), univP_ndvd_emod_toNat hp hn (c * (r : ℤ)) fun hd => ?_⟩
    have hprime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    rcases hprime.dvd_or_dvd hd with h1 | h2
    · exact hc h1
    · exact hr_nd (Int.natCast_dvd_natCast.mp h2)
  have hinj : Set.InjOn (fun r : ℕ => ((c * (r : ℤ)).emod (p ^ n : ℤ)).toNat)
      (unitModPPow p n : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    dsimp only at heq
    obtain ⟨h1_lt, _⟩ := (univP_mem_unitModPPow_iff hp).mp hr₁
    obtain ⟨h2_lt, _⟩ := (univP_mem_unitModPPow_iff hp).mp hr₂
    have hcong : c * (r₁ : ℤ) ≡ c * (r₂ : ℤ) [ZMOD (p ^ n : ℤ)] := by
      have h1 := univP_emod_toNat_modEq hp n (c * (r₁ : ℤ))
      have h2 := univP_emod_toNat_modEq hp n (c * (r₂ : ℤ))
      rw [heq] at h1
      exact h1.symm.trans h2
    have hcancel := int_modEq_cancel_left_of_coprime hcop hcong
    have hnat : r₁ ≡ r₂ [MOD p ^ n] := Int.natCast_modEq_iff.mp hcancel
    simpa [Nat.ModEq, Nat.mod_eq_of_lt h1_lt, Nat.mod_eq_of_lt h2_lt] using hnat
  exact ⟨hmaps, hinj, Finset.surjOn_of_injOn_of_card_le _ hmaps hinj le_rfl⟩

/-- Exact odd-`c` Fourier phase twist: `Û_{p, c, n, s}(m) = χ_m(c mod p^n) * Û_{p, 1, n, s}(m)`. -/
theorem shellFourierP_c_twist {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n s : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    shellFourierP p c n s m =
      chiPPow p n m (c.emod (p ^ n : ℤ)).toNat * shellFourierP p 1 n s m := by
  unfold shellFourierP
  rw [Finset.mul_sum]
  have hbij := mul_c_mod_bijection hp hc hn
  have hhc : ¬ (p ∣ (c.emod (p ^ n : ℤ)).toNat) := univP_ndvd_emod_toNat hp hn c hc
  symm
  refine Finset.sum_nbij (fun r : ℕ => ((c * (r : ℤ)).emod (p ^ n : ℤ)).toNat)
    (fun r hr => Finset.mem_coe.mp (hbij.mapsTo hr))
    hbij.injOn hbij.surjOn fun r hr => ?_
  have hr_nd : ¬ (p ∣ r) := ((univP_mem_unitModPPow_iff hp).mp hr).2
  have hprob : shellProbP p c n s ((c * (r : ℤ)).emod (p ^ n : ℤ)).toNat = shellProbP p 1 n s r := by
    unfold shellProbP; rw [shellCountP_c_twist_conjugacy hp hp_odd hc hn hr]
  have hchi : chiPPow p n m ((c * (r : ℤ)).emod (p ^ n : ℤ)).toNat =
      chiPPow p n m (c.emod (p ^ n : ℤ)).toNat * chiPPow p n m r := by
    have hcong : ((c.emod (p ^ n : ℤ)).toNat : ℕ) * r ≡
        ((c * (r : ℤ)).emod (p ^ n : ℤ)).toNat [MOD p ^ n] := by
      refine Int.natCast_modEq_iff.mp ?_
      rw [Nat.cast_mul]
      calc (((c.emod (p ^ n : ℤ)).toNat : ℤ) * (r : ℤ))
          ≡ c * (r : ℤ) [ZMOD (p ^ n : ℤ)] := (univP_emod_toNat_modEq hp n c).mul_right _
        _ ≡ (((c * (r : ℤ)).emod (p ^ n : ℤ)).toNat : ℤ) [ZMOD (p ^ n : ℤ)] :=
              (univP_emod_toNat_modEq hp n _).symm
    rw [← univP_chiPPow_mul hp hp_odd hord hn hhc hr_nd]
    exact (univP_chiPPow_mod_eq hp hp_odd hord hn (univP_ndvd_mul hp hhc hr_nd) hcong).symm
  rw [hprob, hchi]; ring

/-- Exact odd-`c` invariance of `shellPrimL2Sq` and `shellFullL2Sq` for all `p ∤ c`. -/
theorem shellPrimL2Sq_and_FullL2Sq_c_invariance {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n s : ℕ} (hn : 1 ≤ n) :
    shellPrimL2Sq p c n s = shellPrimL2Sq p 1 n s ∧
    shellFullL2Sq p c n s = shellFullL2Sq p 1 n s := by
  constructor
  · unfold shellPrimL2Sq
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [shellFourierP_c_twist hp hp_odd hord hc hn m, norm_mul, univP_norm_chiPPow, one_mul]
  · unfold shellFullL2Sq
    congr 1
    have hbij := mul_c_mod_bijection hp hc hn
    symm
    refine Finset.sum_nbij (fun r : ℕ => ((c * (r : ℤ)).emod (p ^ n : ℤ)).toNat)
      (fun r hr => Finset.mem_coe.mp (hbij.mapsTo hr))
      hbij.injOn hbij.surjOn fun r hr => ?_
    unfold shellProbP; rw [shellCountP_c_twist_conjugacy hp hp_odd hc hn hr]

/-! ## Section 2: Exact Primitive Parseval Difference and Fibre-Variance Identity -/

lemma unitModPPow_fibre_card_eq_p {p n v : ℕ} (hp : p.Prime) (hn : 2 ≤ n)
    (hv : v ∈ unitModPPow p (n - 1)) :
    ((unitModPPow p n).filter (fun w => w % p ^ (n - 1) = v)).card = p := by
  obtain ⟨hv_lt, hv_nd⟩ := (univP_mem_unitModPPow_iff hp).mp hv
  have hpow : p ^ n = p * p ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have heq : (unitModPPow p n).filter (fun w => w % p ^ (n - 1) = v) =
      (Finset.range p).image (fun k => v + k * p ^ (n - 1)) := by
    ext w
    simp only [Finset.mem_filter, univP_mem_unitModPPow_iff hp, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hw_lt, _⟩, hmod⟩
      refine ⟨w / p ^ (n - 1), Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← hpow]), ?_⟩
      have hdiv := Nat.div_add_mod w (p ^ (n - 1))
      rw [hmod] at hdiv; linarith [mul_comm (w / p ^ (n - 1)) (p ^ (n - 1))]
    · rintro ⟨k, hk, rfl⟩
      refine ⟨⟨?_, fun hd => hv_nd ?_⟩, ?_⟩
      · have hle : k + 1 ≤ p := Nat.succ_le_of_lt hk
        have hm := Nat.mul_le_mul_right (p ^ (n - 1)) hle
        rw [add_mul, one_mul, ← hpow] at hm
        omega
      · exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) k)).mp hd
      · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv_lt]
  rw [heq, Finset.card_image_of_injective _ (fun k₁ k₂ h => by
    have hmul : k₁ * p ^ (n - 1) = k₂ * p ^ (n - 1) := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hmul), Finset.card_range]

/-- **Exact Primitive Parseval Difference Identity:** for every Artin-primitive odd prime `p`,
every `n ≥ 2`, and every `s ≥ n`,
`shellPrimL2Sq p c n s = φ(p^n) ∑ U^2 - φ(p^{n-1}) ∑_{v} (π_{n-1} U(v))^2`. -/
theorem shellPrimL2Sq_eq_parseval_diff {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {c : ℤ} {n s : ℕ} (hn : 2 ≤ n) :
    shellPrimL2Sq p c n s =
      shellFullL2Sq p c n s -
        (phiPPow p (n - 1) : ℝ) *
          ∑ v ∈ unitModPPow p (n - 1), (shellProjProbP p c n s v) ^ 2 := by
  have hcomplex : ((shellPrimL2Sq p c n s : ℝ) : ℂ) =
      ((shellFullL2Sq p c n s -
        (phiPPow p (n - 1) : ℝ) *
          ∑ v ∈ unitModPPow p (n - 1), (shellProjProbP p c n s v) ^ 2 : ℝ) : ℂ) := by
    unfold shellPrimL2Sq
    rw [Complex.ofReal_sum]
    have hnorm_sq : ∀ m ∈ primModesPPow p n,
        ((‖shellFourierP p c n s m‖ ^ 2 : ℝ) : ℂ) =
          shellFourierP p c n s m * starRingEnd ℂ (shellFourierP p c n s m) := fun m _ => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [Finset.sum_congr rfl hnorm_sq]
    have hexpand : ∀ m ∈ primModesPPow p n,
        shellFourierP p c n s m * starRingEnd ℂ (shellFourierP p c n s m) =
          ∑ w₁ ∈ unitModPPow p n, ∑ w₂ ∈ unitModPPow p n,
            ((shellProbP p c n s w₁ * shellProbP p c n s w₂ : ℝ) : ℂ) *
              (chiPPow p n m w₁ * starRingEnd ℂ (chiPPow p n m w₂)) := fun m _ => by
      unfold shellFourierP
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
    have hswap : ∀ w₁ ∈ unitModPPow p n,
        ∑ m ∈ primModesPPow p n, ∑ w₂ ∈ unitModPPow p n,
            ((shellProbP p c n s w₁ * shellProbP p c n s w₂ : ℝ) : ℂ) *
              (chiPPow p n m w₁ * starRingEnd ℂ (chiPPow p n m w₂)) =
        ∑ w₂ ∈ unitModPPow p n,
            ((shellProbP p c n s w₁ * shellProbP p c n s w₂ : ℝ) : ℂ) *
              (∑ m ∈ primModesPPow p n, chiPPow p n m w₁ * starRingEnd ℂ (chiPPow p n m w₂)) :=
      fun w₁ _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w₂ _ => by rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl hswap]
    have horth : ∀ w₁ ∈ unitModPPow p n,
        ∑ w₂ ∈ unitModPPow p n,
            ((shellProbP p c n s w₁ * shellProbP p c n s w₂ : ℝ) : ℂ) *
              (∑ m ∈ primModesPPow p n, chiPPow p n m w₁ * starRingEnd ℂ (chiPPow p n m w₂)) =
        ((phiPPow p n : ℝ) * (shellProbP p c n s w₁) ^ 2 : ℂ) -
        ((phiPPow p (n - 1) : ℝ) : ℂ) * (shellProbP p c n s w₁ : ℂ) *
          (∑ w₂ ∈ (unitModPPow p n).filter (fun w₂ => w₂ % p ^ (n - 1) = w₁ % p ^ (n - 1)),
            (shellProbP p c n s w₂ : ℂ)) := fun w₁ hw₁ => by
      have hterm : ∀ w₂ ∈ unitModPPow p n,
          ((shellProbP p c n s w₁ * shellProbP p c n s w₂ : ℝ) : ℂ) *
            (∑ m ∈ primModesPPow p n, chiPPow p n m w₁ * starRingEnd ℂ (chiPPow p n m w₂)) =
          (if w₁ = w₂ then ((phiPPow p n : ℕ) : ℂ) * ((shellProbP p c n s w₁ * shellProbP p c n s w₂ : ℝ) : ℂ) else 0) -
          (if w₂ % p ^ (n - 1) = w₁ % p ^ (n - 1) then
            ((phiPPow p (n - 1) : ℕ) : ℂ) * ((shellProbP p c n s w₁ * shellProbP p c n s w₂ : ℝ) : ℂ) else 0) :=
        fun w₂ hw₂ => by
          rw [chiPPow_prim_orthog hp hp_odd hord n w₁ w₂ hn hw₁ hw₂]
          unfold phiPPow
          have hsub_n : n - 1 - 1 = n - 2 := by omega
          rw [hsub_n]
          by_cases h1 : w₁ = w₂ <;> by_cases h2 : w₁ % p ^ (n - 1) = w₂ % p ^ (n - 1)
          · simp only [h1, ↓reduceIte]; ring
          · exact absurd (h1 ▸ rfl) h2
          · have h2' : w₂ % p ^ (n - 1) = w₁ % p ^ (n - 1) := h2.symm
            rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2']; ring
          · have h2' : w₂ % p ^ (n - 1) ≠ w₁ % p ^ (n - 1) := fun h => h2 h.symm
            rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2']; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_ite_eq _ w₁]
        simp only [hw₁, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_natCast, sq]
      · rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        simp only [Complex.ofReal_mul, Complex.ofReal_natCast]; ring
    rw [Finset.sum_congr rfl horth, Finset.sum_sub_distrib, Complex.ofReal_sub]
    congr 1
    · unfold shellFullL2Sq; rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₁ _ => by simp [Complex.ofReal_pow]
    · have hmaps : ∀ w ∈ unitModPPow p n, w % p ^ (n - 1) ∈ unitModPPow p (n - 1) := fun w hw => by
        obtain ⟨_, hw_nd⟩ := (univP_mem_unitModPPow_iff hp).mp hw
        exact (univP_mem_unitModPPow_iff hp).mpr
          ⟨Nat.mod_lt _ (pow_pos hp.pos _), univP_ndvd_mod (by omega) hw_nd⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hconst : ∀ w₁ ∈ (unitModPPow p n).filter (fun w => w % p ^ (n - 1) = v),
          ((phiPPow p (n - 1) : ℝ) : ℂ) * (shellProbP p c n s w₁ : ℂ) *
            (∑ w₂ ∈ (unitModPPow p n).filter (fun w₂ => w₂ % p ^ (n - 1) = w₁ % p ^ (n - 1)),
              (shellProbP p c n s w₂ : ℂ)) =
          ((phiPPow p (n - 1) : ℝ) : ℂ) * (shellProbP p c n s w₁ : ℂ) *
            (shellProjProbP p c n s v : ℂ) := fun w₁ hw₁ => by
        have hv_eq : w₁ % p ^ (n - 1) = v := (Finset.mem_filter.mp hw₁).2
        rw [hv_eq]; unfold shellProjProbP; rw [Complex.ofReal_sum]
      rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, ← Finset.mul_sum]
      unfold shellProjProbP
      rw [Complex.ofReal_pow, Complex.ofReal_sum, sq, mul_assoc]
  exact Complex.ofReal_injective hcomplex

/-- **Exact Primitive Fibre-Variance Identity:** for every Artin-primitive odd prime `p`,
every `n ≥ 2`, and every `s ≥ n`, `shellPrimL2Sq p c n s` equals `φ(p^n)` times the sum of
within-fibre squared deviations from each mod-`p^{n-1}` fibre mean. -/
theorem shellPrimL2Sq_eq_fibre_variance {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {c : ℤ} {n s : ℕ} (hn : 2 ≤ n) :
    shellPrimL2Sq p c n s =
      (phiPPow p n : ℝ) *
        ∑ v ∈ unitModPPow p (n - 1),
          ∑ r ∈ (unitModPPow p n).filter (fun w => w % p ^ (n - 1) = v),
            (shellProbP p c n s r - shellProjProbP p c n s v / (p : ℝ)) ^ 2 := by
  rw [shellPrimL2Sq_eq_parseval_diff hp hp_odd hord hn]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hphi_mul : (phiPPow p n : ℝ) = (p : ℝ) * (phiPPow p (n - 1) : ℝ) := by
    unfold phiPPow
    have hpow : p ^ (n - 1) = p * p ^ (n - 1 - 1) := by
      conv_lhs => rw [show n - 1 = (n - 1 - 1) + 1 by omega, pow_succ']
    have hnat : (p - 1) * p ^ (n - 1) = p * ((p - 1) * p ^ (n - 1 - 1)) := by
      rw [hpow]; ring
    exact_mod_cast hnat
  have hmaps : ∀ w ∈ unitModPPow p n, w % p ^ (n - 1) ∈ unitModPPow p (n - 1) := fun w hw => by
    obtain ⟨_, hw_nd⟩ := (univP_mem_unitModPPow_iff hp).mp hw
    exact (univP_mem_unitModPPow_iff hp).mpr
      ⟨Nat.mod_lt _ (pow_pos hp.pos _), univP_ndvd_mod (by omega) hw_nd⟩
  have hvar : ∀ v ∈ unitModPPow p (n - 1),
      ∑ r ∈ (unitModPPow p n).filter (fun w => w % p ^ (n - 1) = v),
        (shellProbP p c n s r - shellProjProbP p c n s v / (p : ℝ)) ^ 2 =
      (∑ r ∈ (unitModPPow p n).filter (fun w => w % p ^ (n - 1) = v), (shellProbP p c n s r) ^ 2) -
        (shellProjProbP p c n s v) ^ 2 / (p : ℝ) := fun v hv => by
    have hcard : ((unitModPPow p n).filter (fun w => w % p ^ (n - 1) = v)).card = p :=
      unitModPPow_fibre_card_eq_p hp hn hv
    have hexp : ∀ r ∈ (unitModPPow p n).filter (fun w => w % p ^ (n - 1) = v),
        (shellProbP p c n s r - shellProjProbP p c n s v / (p : ℝ)) ^ 2 =
        (shellProbP p c n s r) ^ 2 -
          (2 * (shellProjProbP p c n s v / (p : ℝ))) * shellProbP p c n s r +
          (shellProjProbP p c n s v / (p : ℝ)) ^ 2 := fun r _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, hcard, nsmul_eq_mul]
    change _ - _ * shellProjProbP p c n s v + _ = _
    field_simp [hp_pos.ne']; ring
  rw [Finset.sum_congr rfl hvar, Finset.sum_sub_distrib, mul_sub]
  congr 1
  · unfold shellFullL2Sq; rw [Finset.sum_fiberwise_of_maps_to hmaps]
  · rw [← Finset.sum_div, hphi_mul]; field_simp [hp_pos.ne']

end CollatzAnalytic

/- APAF Bioinformatics | FixedTotalShellParsevalBase.lean | Approved | 2027-01-01 -/
