import CollatzAnalytic.SyracuseUniversalCharactersBase

/-!
# Syracuse Universal Odd-Prime Hadamard Flatness and Postnikov Base

Extends `CollatzAnalytic.SyracuseUniversalCharactersBase` with unconditional proofs for every
odd prime `p` satisfying `orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)`:
1. `postnikov_critical_pointP_exists_unique`.
2. `quadGaussSumP` and elementary Parseval proof `norm_quadGaussSumP` (`‖G_p(A, B)‖ = √p`
   for all `p ∤ A`, all `B : ℤ`, zero quadratic reciprocity).
3. Unit-modulus `postnikovEpsP` and exact stationary-phase evaluation
   `syracuseKStepKernelP_postnikov_exact` / `syracuseCouplingGP_postnikov_exact` for all
   `M ≥ 2`, `k ≥ 1` (covering `p = 3, M = 3` uniformly).
4. `syracuseKStepKernelP_flatness_and_covariance`, `syracuseCouplingGP_complex_hadamard_flatness`,
   and `syracuseCouplingGP_column_isometry_and_row_norm`.

Pure Mathlib / `Finset.sum` base module for Wave 136 (`SB #758`). Makes no claim that the
Collatz conjecture or Wall 3 (`Q1`) is closed.
-/

namespace CollatzAnalytic
open Finset Complex
open scoped BigOperators
/-! ## Section 1: Critical Point, Gauss Sum Modulus, and Postnikov Prefactor -/

private lemma univP_v0_inv {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) :
    uCoeffP p 0 * (uCoeffP p 0 : ZMod p)⁻¹.val ≡ 1 [MOD p] ∧ ¬ (p ∣ (uCoeffP p 0 : ZMod p)⁻¹.val) := by
  have : NeZero p := ⟨hp.pos.ne'⟩
  have hu0 : ¬ (p ∣ uCoeffP p 0) := (two_pow_totient_p_pow_eq hp hp_odd hord 0).2
  have hinv : uCoeffP p 0 * (uCoeffP p 0 : ZMod p)⁻¹.val ≡ 1 [MOD p] :=
    (ZMod.natCast_eq_natCast_iff _ _ p).mp <| by
      rw [Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val]
      exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr (hp.coprime_iff_not_dvd.mpr hu0).symm)
  exact ⟨hinv, univP_inv_ndvd hp (n := 1) (by omega) (by simpa using hinv)⟩

/-- Universal Postnikov critical point `w₀ ∈ unitModPPow p M`. -/
theorem postnikov_critical_pointP_exists_unique {p : ℕ} (hp : p.Prime)
    (M k : ℕ) (hM : 1 ≤ M) (hk : 1 ≤ k) (m m' : ℕ) (hm : ¬ (p ∣ m)) (hm' : ¬ (p ∣ m')) :
    ∃! w₀, w₀ ∈ unitModPPow p M ∧ (w₀ : ℤ) * ((m' : ℤ) - (p : ℤ) ^ k * m) ≡ m [ZMOD (p ^ M : ℤ)] := by
  set a : ℤ := (m' : ℤ) - (p : ℤ) ^ k * m
  have ha : ¬ ((p : ℤ) ∣ a) := fun hd => hm' <| Int.natCast_dvd_natCast.mp <| by
    rw [show (m' : ℤ) = a + (p : ℤ) ^ k * m by dsimp [a]; ring]
    exact dvd_add hd (dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) _)
  set aN := (a.emod (p ^ M : ℤ)).toNat; have haN := univP_ndvd_emod_toNat hp hM a ha
  obtain ⟨v, hv⟩ := univP_exists_inv hp (a := aN) (n := M) haN; set w₀ := (m * v) % p ^ M
  have hw₀_mem : w₀ ∈ unitModPPow p M := (univP_mem_unitModPPow_iff hp).mpr
    ⟨Nat.mod_lt _ (pow_pos hp.pos M), univP_ndvd_mod hM (univP_ndvd_mul hp hm (univP_inv_ndvd hp hM hv))⟩
  have hw₀_eq : (w₀ : ℤ) * a ≡ (m : ℤ) [ZMOD (p ^ M : ℤ)] :=
    calc (w₀ : ℤ) * a ≡ ((m : ℤ) * v) * aN [ZMOD (p ^ M : ℤ)] :=
          (Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)).mul (univP_emod_toNat_modEq hp M a).symm
      _ = (m : ℤ) * ((aN : ℤ) * v) := by ring
      _ ≡ (m : ℤ) * 1 [ZMOD (p ^ M : ℤ)] := (Int.natCast_modEq_iff.mpr hv).mul_left _
      _ = (m : ℤ) := mul_one _
  refine ⟨w₀, ⟨hw₀_mem, hw₀_eq⟩, fun w ⟨hw_mem, hw_eq⟩ => ?_⟩
  have h1 := (univP_mem_unitModPPow_iff hp).mp hw_mem; have h2 := (univP_mem_unitModPPow_iff hp).mp hw₀_mem
  have hcop : IsCoprime ((p : ℤ) ^ M) a := IsCoprime.pow_left <| by
    obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_nat_coprime.mpr
      (by simpa using hp.coprime_iff_not_dvd.mpr haN : Nat.Coprime (Int.natAbs p) (Int.natAbs aN))
    obtain ⟨t, ht⟩ : (p : ℤ) ∣ a - aN := Int.modEq_iff_dvd.mp
      ((univP_emod_toNat_modEq hp M a).of_dvd (by simpa [pow_one] using univP_int_pow_dvd (p := p) hM))
    exact ⟨x - y * t, y, by linear_combination hxy + y * ht⟩
  have hmod : (w : ℤ) % (p ^ M : ℤ) = (w₀ : ℤ) % (p ^ M : ℤ) := Int.modEq_iff_dvd.mpr <|
    hcop.dvd_of_dvd_mul_right (by simpa [sub_mul] using Int.modEq_iff_dvd.mp (hw_eq.sub hw₀_eq))
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg w) (by exact_mod_cast h1.1),
    Int.emod_eq_of_lt (Int.natCast_nonneg w₀) (by exact_mod_cast h2.1)] at hmod
  exact_mod_cast hmod

/-- Quadratic Gauss sum `∑_{j=0}^{p-1} e_p(A j^2 + B j)`. -/
noncomputable def quadGaussSumP (p : ℕ) (A B : ℤ) : ℂ :=
  ∑ j ∈ Finset.range p, eZ p (A * (j : ℤ) ^ 2 + B * (j : ℤ))

/-- Elementary Parseval proof that `‖quadGaussSumP p A B‖ = √p` for every odd prime `p`,
every `A : ℤ` with `p ∤ A`, and every `B : ℤ`. -/
theorem norm_quadGaussSumP {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (A B : ℤ) (hA : ¬ ((p : ℤ) ∣ A)) :
    ‖quadGaussSumP p A B‖ = Real.sqrt (p : ℝ) := by
  have hp_pos : 0 < p := hp.pos
  have hsq_c : quadGaussSumP p A B * starRingEnd ℂ (quadGaussSumP p A B) = (p : ℂ) := by
    unfold quadGaussSumP; rw [map_sum, Finset.sum_mul_sum]
    have hre : ∀ l ∈ Finset.range p,
        ∑ j ∈ Finset.range p, eZ p (A * (j : ℤ) ^ 2 + B * (j : ℤ)) *
          starRingEnd ℂ (eZ p (A * (l : ℤ) ^ 2 + B * (l : ℤ))) =
        ∑ d ∈ Finset.range p, eZ p (A * (d : ℤ) ^ 2 + B * (d : ℤ)) * eZ p ((2 * A * (d : ℤ)) * l) :=
      fun l hl => (Finset.sum_nbij (fun d => (l + d) % p)
        (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hp_pos))
        (fun d₁ hd₁ d₂ hd₂ heq => by
          simp only [Finset.mem_coe, Finset.mem_range] at hd₁ hd₂
          simpa [Nat.ModEq, Nat.mod_eq_of_lt hd₁, Nat.mod_eq_of_lt hd₂] using
            Nat.ModEq.add_left_cancel' l (show l + d₁ ≡ l + d₂ [MOD p] from heq))
        (fun j hj => by
          rw [Finset.mem_coe, Finset.mem_range] at hj; have hl_lt := Finset.mem_range.mp hl
          refine ⟨(j + p - l) % p, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hp_pos)), ?_⟩
          dsimp only; rw [show (l + (j + p - l) % p) % p = (l + (j + p - l)) % p from (Nat.mod_modEq _ _).add_left l,
            show l + (j + p - l) = j + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj])
        (fun d _ => by
          rw [eZ_mul_conj, ← eZ_add]; apply eZ_modEq hp_pos
          have hm : (((l + d) % p : ℕ) : ℤ) ≡ (l : ℤ) + d [ZMOD (p : ℤ)] := Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
          have h1 := (((hm.pow 2).mul_left A).add (hm.mul_left B)).sub_right (A * (l : ℤ) ^ 2 + B * l)
          rw [show (A * (d : ℤ) ^ 2 + B * d) + (2 * A * d) * l =
            A * ((l : ℤ) + d) ^ 2 + B * ((l : ℤ) + d) - (A * (l : ℤ) ^ 2 + B * l) by ring]
          exact h1.symm)).symm
    rw [Finset.sum_comm, Finset.sum_congr rfl hre, Finset.sum_comm]
    have hinner : ∀ d ∈ Finset.range p,
        ∑ l ∈ Finset.range p, eZ p (A * (d : ℤ) ^ 2 + B * d) * eZ p ((2 * A * (d : ℤ)) * l) =
        if d = 0 then (p : ℂ) else 0 := fun d hd => by
      rw [← Finset.mul_sum, eZ_geom_sum hp_pos]
      have hiff : (p : ℤ) ∣ 2 * A * (d : ℤ) ↔ d = 0 := ⟨fun h => by
        have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have h2 : ¬ ((p : ℤ) ∣ 2) := fun hd2 => univP_ndvd_two hp hp_odd (Int.natCast_dvd_natCast.mp hd2)
        exact Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.mp
          ((hpi.dvd_or_dvd h).resolve_left fun h2A => (hpi.dvd_or_dvd h2A).elim h2 hA)) (Finset.mem_range.mp hd),
        by rintro rfl; simp⟩
      by_cases h0 : d = 0
      · rw [ite_eq_left (hiff.mpr h0), ite_eq_left h0, h0]; simp [eZ_zero]
      · rw [ite_eq_right (mt hiff.mp h0), ite_eq_right h0, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hp_pos)]
  have hsq_r : ‖quadGaussSumP p A B‖ ^ 2 = (p : ℝ) := by
    have hc : ((‖quadGaussSumP p A B‖ ^ 2 : ℝ) : ℂ) = (p : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm, hsq_c]
    exact_mod_cast hc
  rw [← hsq_r, Real.sqrt_sq (norm_nonneg _)]

/-- Universal unit-modulus Postnikov stationary-phase prefactor `ε_{p, M}(m)`. -/
noncomputable def postnikovEpsP (p M m : ℕ) : ℂ :=
  if M % 2 = 0 then 1
  else
    let r := M / 2; let v0 := (uCoeffP p 0 : ZMod p)⁻¹.val
    let half := (p + 1) / 2; let delta := (uCoeffP p r - uCoeffP p (r - 1)) / p ^ r
    (Real.sqrt (p : ℝ) : ℂ)⁻¹ * quadGaussSumP p (-(m : ℤ) * (half : ℤ) * v0) ((m : ℤ) * ((v0 : ℤ) ^ 2 * delta + half))

/-- Unit modulus `‖postnikovEpsP p M m‖ = 1` for every odd Artin-primitive prime `p`,
every `M : ℕ`, and every `m` with `p ∤ m` (including `p = 3, M = 3`). -/
theorem norm_postnikovEpsP {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (M m : ℕ) (hm : ¬ (p ∣ m)) : ‖postnikovEpsP p M m‖ = 1 := by
  unfold postnikovEpsP; split_ifs; · simp
  have hhalf : ¬ (p ∣ (p + 1) / 2) := fun hd => hp.not_dvd_one <| (Nat.dvd_add_right (dvd_refl p)).mp <| by
    rw [show p + 1 = 2 * ((p + 1) / 2) by omega]; exact dvd_mul_of_dvd_right hd 2
  have hA : ¬ ((p : ℤ) ∣ -(m : ℤ) * ((p + 1) / 2 : ℕ) * ((uCoeffP p 0 : ZMod p)⁻¹.val : ℕ)) := fun hd =>
    univP_ndvd_mul hp (univP_ndvd_mul hp hm hhalf) (univP_v0_inv hp hp_odd hord).2 <|
      Int.natCast_dvd_natCast.mp (by convert dvd_neg.mpr hd using 1; push_cast; ring)
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_quadGaussSumP hp hp_odd _ _ hA, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp.pos))]
/-! ## Section 2: Coset Linearisation, Quadratic Expansion, and Postnikov Exact Formula -/
private lemma univP_bernoulli (n x : ℕ) : 1 + n * x ≤ (1 + x) ^ n := by
  induction n with | zero => simp | succ n ih =>
    rw [pow_succ]; exact le_trans (show 1 + (n + 1) * x ≤ (1 + n * x) * (1 + x) by
      have : (1 + n * x) * (1 + x) = 1 + (n + 1) * x + n * x ^ 2 := by ring
      omega) (Nat.mul_le_mul_right _ ih)
private lemma univP_one_add_pow_quad {p : ℕ} (r a q : ℕ) (hr : 1 ≤ r) :
    (1 + p ^ r * a) ^ q ≡ 1 + p ^ r * (a * q) + p ^ (2 * r) * (a ^ 2 * (q * (q - 1) / 2)) [MOD p ^ (2 * r + 1)] := by
  induction q with | zero => simp [Nat.ModEq] | succ q ih =>
    have htri : (q + 1) * q / 2 = q * (q - 1) / 2 + q := by
      rw [show (q + 1) * q = q * (q - 1) + 2 * q by cases q with | zero => simp | succ k => simp; ring,
        Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    refine (pow_succ (1 + p ^ r * a) q ▸ ih.mul_right (1 + p ^ r * a)).trans ?_
    rw [Nat.add_sub_cancel, show (1 + p ^ r * (a * q) + p ^ (2 * r) * (a ^ 2 * (q * (q - 1) / 2))) * (1 + p ^ r * a) =
        (1 + p ^ r * (a * (q + 1)) + p ^ (2 * r) * (a ^ 2 * ((q + 1) * q / 2))) + p ^ (3 * r) * (a ^ 3 * (q * (q - 1) / 2)) by
      rw [htri, show p ^ (3 * r) = p ^ (2 * r) * p ^ r by rw [← pow_add]; congr 1; omega,
        show p ^ (2 * r) = p ^ r * p ^ r by rw [← pow_add]; congr 1; omega]; ring]
    exact modEq_add_dvd (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by omega)) _)
private lemma univP_uCoeffP_succ_decomp {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (k : ℕ) :
    uCoeffP p (k + 1) = uCoeffP p k + p ^ (k + 1) * ((uCoeffP p (k + 1) - uCoeffP p k) / p ^ (k + 1)) := by
  have hk0 := (two_pow_totient_p_pow_eq hp hp_odd hord k).1; have hk1 := (two_pow_totient_p_pow_eq hp hp_odd hord (k + 1)).1
  rw [show k + 1 + 1 = k + 2 by omega] at hk1
  have hpow : 1 + p ^ (k + 2) * uCoeffP p (k + 1) = (1 + p ^ (k + 1) * uCoeffP p k) ^ p := by
    rw [← hk1, show 2 ^ ((p - 1) * p ^ (k + 1)) = (2 ^ ((p - 1) * p ^ k)) ^ p by rw [pow_succ p k, ← mul_assoc, pow_mul], hk0]
  have hge := univP_bernoulli p (p ^ (k + 1) * uCoeffP p k)
  rw [show p * (p ^ (k + 1) * uCoeffP p k) = p ^ (k + 2) * uCoeffP p k by rw [pow_succ]; ring] at hge
  have hle : uCoeffP p k ≤ uCoeffP p (k + 1) := Nat.le_of_mul_le_mul_left
    (by omega : p ^ (k + 2) * uCoeffP p k ≤ p ^ (k + 2) * uCoeffP p (k + 1)) (pow_pos hp.pos _)
  have := Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hle).mp (uCoeffP_congr_add hp hp_odd hord k 1).symm); omega
private noncomputable def univP_kernelTerm (p M k m' m w : ℕ) : ℂ :=
  chiPPow p M m w * starRingEnd ℂ (chiPPow p (M + k) m' ((p ^ k * w + 1) % p ^ (M + k)))
private lemma univP_kernelTerm_eq_raw {p : ℕ} (M k m' m w : ℕ) :
    chiPPow p M m w * starRingEnd ℂ (chiPPow p (M + k) m' ((p ^ k * (w : ℤ) + 1).emod (p ^ (M + k) : ℤ)).toNat) =
    univP_kernelTerm p M k m' m w := by
  unfold univP_kernelTerm
  rw [show (p ^ k * (w : ℤ) + 1) = ((p ^ k * w + 1 : ℕ) : ℤ) by push_cast; rfl, univP_nat_emod_toNat]

private lemma univP_kernelTerm_mod_eq {p M k m' m w₁ w₂ : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 1 ≤ M) (hk : 1 ≤ k) (hw₁ : ¬ (p ∣ w₁))
    (h : w₁ ≡ w₂ [MOD p ^ M]) : univP_kernelTerm p M k m' m w₁ = univP_kernelTerm p M k m' m w₂ := by
  unfold univP_kernelTerm
  have h1 : p ^ k * w₁ + 1 ≡ p ^ k * w₂ + 1 [MOD p ^ (M + k)] := by
    simpa [show p ^ k * p ^ M = p ^ (M + k) by rw [← pow_add]; congr 1; omega] using (h.mul_left' (p ^ k)).add_right 1
  rw [univP_chiPPow_mod_eq hp hp_odd hord hM hw₁ h,
    univP_chiPPow_mod_eq hp hp_odd hord (by omega) (univP_ndvd_mod (by omega) (univP_ndvd_pk_add1 hp hk))
      ((Nat.mod_modEq _ _).trans (h1.trans (Nat.mod_modEq _ _).symm))]

private lemma univP_chiPPow_affine_shift {p M k s m' w₁ d t v : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hk : 1 ≤ k) (hs : 1 ≤ s) (hsM : s ≤ M)
    (h2s : M ≤ 2 * s + k) (hd : (p ^ k * w₁ + 1) * d ≡ 1 [MOD p ^ (M - s)])
    (hv : uCoeffP p (s + k - 1) * v ≡ 1 [MOD p ^ (M - s)]) :
    chiPPow p (M + k) m' ((p ^ k * (w₁ * (1 + p ^ s * t)) + 1) % p ^ (M + k)) =
      chiPPow p (M + k) m' ((p ^ k * w₁ + 1) % p ^ (M + k)) * eZ (p ^ (M - s)) ((m' : ℤ) * (w₁ * d) * (v * t)) := by
  have harg : p ^ k * (w₁ * (1 + p ^ s * t)) + 1 ≡
      (p ^ k * w₁ + 1) * (1 + p ^ (s + k) * (w₁ * d * t)) [MOD p ^ (M + k)] := by
    rw [show p ^ k * (w₁ * (1 + p ^ s * t)) + 1 = (p ^ k * w₁ + 1) + p ^ (s + k) * (w₁ * t) by rw [pow_add]; ring,
      show (p ^ k * w₁ + 1) * (1 + p ^ (s + k) * (w₁ * d * t)) =
          (p ^ k * w₁ + 1) + p ^ (s + k) * (((p ^ k * w₁ + 1) * d) * (w₁ * t)) by ring]
    have hmul := (hd.symm.mul_right (w₁ * t)).mul_left' (p ^ (s + k))
    rw [show p ^ (s + k) * p ^ (M - s) = p ^ (M + k) by rw [← pow_add]; congr 1; omega] at hmul
    simpa using hmul.add_left (p ^ k * w₁ + 1)
  rw [univP_chiPPow_mod_eq hp hp_odd hord (by omega)
        (univP_ndvd_mod (by omega) (univP_ndvd_pk_add1 hp hk)) ((Nat.mod_modEq _ _).trans harg),
    univP_chiPPow_mul hp hp_odd hord (by omega) (univP_ndvd_pk_add1 hp hk) (univP_ndvd_one_add hp (by omega)),
    univP_chiPPow_mod_eq hp hp_odd hord (by omega) (univP_ndvd_mod (by omega) (univP_ndvd_pk_add1 hp hk)) (Nat.mod_modEq _ _),
    chiPPow_one_add_lin hp hp_odd hord (s + k) (M + k) m' v (w₁ * d * t) (by omega) (by omega) (by omega)
      (by rwa [show M + k - (s + k) = M - s by omega]), show M + k - (s + k) = M - s by omega]
  congr 2; push_cast; ring
private lemma univP_kernelTerm_coset_lin {p M k s m' m w₁ d v t : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 1 ≤ M) (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hsM : s ≤ M) (h2s : M ≤ 2 * s) (hw₁ : ¬ (p ∣ w₁))
    (hv : uCoeffP p (s - 1) * v ≡ 1 [MOD p ^ (M - s)]) (hd : (p ^ k * w₁ + 1) * d ≡ 1 [MOD p ^ (M - s)]) :
    univP_kernelTerm p M k m' m (w₁ * (1 + p ^ s * t)) =
      univP_kernelTerm p M k m' m w₁ * eZ (p ^ (M - s)) (((m : ℤ) - m' * w₁ * d) * v * t) := by
  have hu_k : uCoeffP p (s + k - 1) * v ≡ 1 [MOD p ^ (M - s)] := by
    rw [show s + k - 1 = (s - 1) + k by omega]
    exact (((uCoeffP_congr_add hp hp_odd hord (s - 1) k).of_dvd (Nat.pow_dvd_pow p (by omega))).mul_right v).trans hv
  unfold univP_kernelTerm
  rw [univP_chiPPow_mul hp hp_odd hord hM hw₁ (univP_ndvd_one_add hp hs),
    chiPPow_one_add_lin hp hp_odd hord s M m v t hs hsM h2s hv,
    univP_chiPPow_affine_shift hp hp_odd hord hk hs hsM (by omega) hd hu_k, map_mul, eZ_conj]
  calc _ = chiPPow p M m w₁ * starRingEnd ℂ (chiPPow p (M + k) m' ((p ^ k * w₁ + 1) % p ^ (M + k))) *
            (eZ (p ^ (M - s)) ((m : ℤ) * v * t) * eZ (p ^ (M - s)) (-((m' : ℤ) * (w₁ * d) * (v * t)))) := by ring
    _ = _ := by rw [← eZ_add]; congr 2; ring
private lemma univP_crit_iff_phase_dvd {p q k m' m w₁ d v : ℕ} (hv_cop : IsCoprime (v : ℤ) (q : ℤ))
    (hd : ((p ^ k * w₁ + 1 : ℕ) : ℤ) * d ≡ 1 [ZMOD (q : ℤ)]) :
    (q : ℤ) ∣ ((m : ℤ) - m' * w₁ * d) * v ↔ (w₁ : ℤ) * ((m' : ℤ) - (p : ℤ) ^ k * m) ≡ m [ZMOD (q : ℤ)] := by
  constructor
  · intro h
    have h2 : (m : ℤ) ≡ m' * w₁ * d [ZMOD q] := Int.modEq_iff_dvd.mpr (by convert (hv_cop.symm.dvd_of_dvd_mul_right h).neg_right using 1; ring)
    have h3 : ((p ^ k * w₁ + 1 : ℕ) : ℤ) * m ≡ m' * w₁ [ZMOD q] := (h2.mul_left _).trans (by
      rw [show ((p ^ k * w₁ + 1 : ℕ) : ℤ) * ((m' : ℤ) * w₁ * d) = ((m' : ℤ) * w₁) * (((p ^ k * w₁ + 1 : ℕ) : ℤ) * d) by ring]
      simpa using hd.mul_left ((m' : ℤ) * w₁))
    rw [Int.modEq_iff_dvd] at h3 ⊢; convert h3.neg_right using 1; push_cast; ring
  · intro h
    have h3 : ((p ^ k * w₁ + 1 : ℕ) : ℤ) * m ≡ m' * w₁ [ZMOD q] := by rw [Int.modEq_iff_dvd] at h ⊢; convert h.neg_right using 1; push_cast; ring
    have h2 : (m : ℤ) ≡ m' * w₁ * d [ZMOD q] := calc (m : ℤ) = (m : ℤ) * 1 := (mul_one _).symm
      _ ≡ (m : ℤ) * (((p ^ k * w₁ + 1 : ℕ) : ℤ) * d) [ZMOD q] := hd.symm.mul_left _
      _ = (((p ^ k * w₁ + 1 : ℕ) : ℤ) * m) * d := by ring
      _ ≡ ((m' : ℤ) * w₁) * d [ZMOD q] := h3.mul_right d
    exact dvd_mul_of_dvd_left (by convert (Int.modEq_iff_dvd.mp h2).neg_right using 1; ring) _
private lemma univP_kernelTerm_eq_crit_coset {p M k s m' m w₁ w₂ : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 1 ≤ M) (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hsM : s ≤ M) (h2s : M ≤ 2 * s) (hw₁ : ¬ (p ∣ w₁)) (hcong : w₁ ≡ w₂ [MOD p ^ s])
    (hcrit : (w₁ : ℤ) * ((m' : ℤ) - (p : ℤ) ^ k * m) ≡ m [ZMOD (p ^ (M - s) : ℤ)]) :
    univP_kernelTerm p M k m' m w₂ = univP_kernelTerm p M k m' m w₁ := by
  obtain ⟨v, hv⟩ := univP_exists_inv hp (a := uCoeffP p (s - 1)) (n := M - s) (two_pow_totient_p_pow_eq hp hp_odd hord (s - 1)).2
  obtain ⟨d, hd⟩ := univP_exists_inv hp (a := p ^ k * w₁ + 1) (n := M - s) (univP_ndvd_pk_add1 hp hk)
  obtain ⟨vinv, hvinv⟩ := univP_exists_inv hp (a := w₁) (n := M) hw₁
  have h1 : vinv * w₂ ≡ 1 [MOD p ^ s] := (hcong.symm.mul_left vinv).trans (by rw [mul_comm]; exact hvinv.of_dvd (Nat.pow_dvd_pow p hsM))
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (univP_mul_pos_modEq1 hp hs h1)).mp h1.symm
  have hw2 : w₁ * (1 + p ^ s * t) ≡ w₂ [MOD p ^ M] := by
    rw [show 1 + p ^ s * t = vinv * w₂ by have := univP_mul_pos_modEq1 hp hs h1; omega, ← mul_assoc]; simpa using hvinv.mul_right w₂
  rw [← univP_kernelTerm_mod_eq hp hp_odd hord hM hk (univP_ndvd_mul hp hw₁ (univP_ndvd_one_add hp hs)) hw2,
    univP_kernelTerm_coset_lin hp hp_odd hord hM hk hs hsM h2s hw₁ hv hd,
    (eZ_eq_one_iff (pow_pos hp.pos _) _).mpr (dvd_mul_of_dvd_left
      ((univP_crit_iff_phase_dvd (univP_isCoprime_inv hp hv) (Int.natCast_modEq_iff.mpr hd)).mpr hcrit) _), mul_one]

private lemma univP_sum_unitModPPow_coset {p : ℕ} (hp : p.Prime) (M s : ℕ) (hs : 1 ≤ s) (hsM : s ≤ M) (f : ℕ → ℂ) :
    ∑ w ∈ unitModPPow p M, f w =
      ∑ w₁ ∈ unitModPPow p s, ∑ t ∈ Finset.range (p ^ (M - s)), f ((w₁ * (1 + p ^ s * t)) % p ^ M) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_nbij (fun q : ℕ × ℕ => (q.1 * (1 + p ^ s * q.2)) % p ^ M)
    (fun ⟨w₁, t⟩ hq => by
      simp only [Finset.mem_product, univP_mem_unitModPPow_iff hp, Finset.mem_range] at hq ⊢
      exact ⟨Nat.mod_lt _ (pow_pos hp.pos M), univP_ndvd_mod (by omega) (univP_ndvd_mul hp hq.1.2 (univP_ndvd_one_add hp hs))⟩)
    (fun ⟨w₁, t₁⟩ hq₁ ⟨w₂, t₂⟩ hq₂ heq => by
      simp only [Finset.mem_coe, Finset.mem_product, univP_mem_unitModPPow_iff hp, Finset.mem_range] at hq₁ hq₂
      have hcong : w₁ * (1 + p ^ s * t₁) ≡ w₂ * (1 + p ^ s * t₂) [MOD p ^ M] := heq
      have hws : ∀ w t, w * (1 + p ^ s * t) ≡ w [MOD p ^ s] := fun w t => modEq_of_eq_add_mul (k := w * t) (by ring)
      have hw_eq : w₁ = w₂ := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hq₁.1.1, Nat.mod_eq_of_lt hq₂.1.1] using
          (hws w₁ t₁).symm.trans ((hcong.of_dvd (Nat.pow_dvd_pow p hsM)).trans (hws w₂ t₂))
      subst hw_eq
      have h12 := Nat.ModEq.add_left_cancel' 1 (Nat.ModEq.cancel_left_of_coprime (univP_cop_pow hp hq₁.1.2).symm hcong)
      rw [← univP_pow_sub hsM] at h12
      exact Prod.ext rfl (by simpa [Nat.ModEq, Nat.mod_eq_of_lt hq₁.2, Nat.mod_eq_of_lt hq₂.2] using
        modEq_mul_left_cancel (pow_pos hp.pos s) h12))
    (fun w hw => by
      rw [Finset.mem_coe, univP_mem_unitModPPow_iff hp] at hw
      set w₁ := w % p ^ s; have hw₁_nd := univP_ndvd_mod hs hw.2
      obtain ⟨v, hv⟩ := univP_exists_inv hp (a := w₁) (n := M) hw₁_nd
      have h1 : v * w ≡ 1 [MOD p ^ s] := ((Nat.mod_modEq w (p ^ s)).symm.mul_left v).trans
        (by rw [mul_comm]; exact hv.of_dvd (Nat.pow_dvd_pow p hsM))
      obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' (univP_mul_pos_modEq1 hp hs h1)).mp h1.symm
      refine ⟨(w₁, q % p ^ (M - s)), Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨(univP_mem_unitModPPow_iff hp).mpr ⟨Nat.mod_lt _ (pow_pos hp.pos s), hw₁_nd⟩,
          Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos (M - s)))⟩), ?_⟩
      have hmod := (Nat.mod_modEq q (p ^ (M - s))).mul_left' (p ^ s); rw [univP_pow_sub hsM] at hmod
      have hc : w₁ * (1 + p ^ s * (q % p ^ (M - s))) ≡ w [MOD p ^ M] :=
        (((show 1 + p ^ s * q = v * w by have := univP_mul_pos_modEq1 hp hs h1; omega) ▸ hmod.add_left 1).mul_left w₁).trans
          (by rw [← mul_assoc]; simpa using hv.mul_right w)
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hw.1] using hc)
    (fun _ _ => rfl)).symm
private lemma univP_coset_fibre_sum {p : ℕ} (hp : p.Prime) (s w₀ : ℕ) (hs : 1 ≤ s) (hw₀ : ¬ (p ∣ w₀)) (f : ℕ → ℂ) :
    ∑ w₁ ∈ (unitModPPow p (s + 1)).filter (fun w₁ => w₁ % p ^ s = w₀ % p ^ s), f w₁ =
      ∑ j ∈ Finset.range p, f ((w₀ * (1 + p ^ s * j)) % p ^ (s + 1)) :=
  (Finset.sum_nbij (fun j => (w₀ * (1 + p ^ s * j)) % p ^ (s + 1))
    (fun j _ => by
      rw [Finset.mem_filter, univP_mem_unitModPPow_iff hp]
      refine ⟨⟨Nat.mod_lt _ (pow_pos hp.pos (s + 1)), univP_ndvd_mod (by omega) (univP_ndvd_mul hp hw₀ (univP_ndvd_one_add hp hs))⟩, ?_⟩
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega))]; exact modEq_of_eq_add_mul (k := w₀ * j) (by ring))
    (fun j₁ hj₁ j₂ hj₂ heq => by
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      have h12 := Nat.ModEq.add_left_cancel' 1 (Nat.ModEq.cancel_left_of_coprime (univP_cop_pow hp hw₀).symm heq)
      rw [pow_succ] at h12
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] using modEq_mul_left_cancel (pow_pos hp.pos s) h12)
    (fun w₁ hw₁ => by
      rw [Finset.mem_coe, Finset.mem_filter, univP_mem_unitModPPow_iff hp] at hw₁
      obtain ⟨v, hv⟩ := univP_exists_inv hp (a := w₀) (n := s + 1) hw₀
      have h1 : v * w₁ ≡ 1 [MOD p ^ s] := ((show w₁ ≡ w₀ [MOD p ^ s] from hw₁.2).mul_left v).trans
        (by rw [mul_comm]; exact hv.of_dvd (Nat.pow_dvd_pow p (by omega)))
      obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' (univP_mul_pos_modEq1 hp hs h1)).mp h1.symm
      refine ⟨q % p, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)), ?_⟩
      have hmod := (Nat.mod_modEq q p).mul_left' (p ^ s); rw [← pow_succ] at hmod
      have hc : w₀ * (1 + p ^ s * (q % p)) ≡ w₁ [MOD p ^ (s + 1)] :=
        (((show 1 + p ^ s * q = v * w₁ by have := univP_mul_pos_modEq1 hp hs h1; omega) ▸ hmod.add_left 1).mul_left w₀).trans
          (by rw [← mul_assoc]; simpa using hv.mul_right w₁)
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hw₁.1.1] using hc)
    (fun _ _ => rfl)).symm

private lemma univP_coset_sum_lin_eval {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (M k s m' m w₁ : ℕ) (hM : 1 ≤ M) (hk : 1 ≤ k) (hs : 1 ≤ s) (hsM : s ≤ M) (h2s : M ≤ 2 * s) (hw₁ : ¬ (p ∣ w₁)) :
    ∑ t ∈ Finset.range (p ^ (M - s)), univP_kernelTerm p M k m' m ((w₁ * (1 + p ^ s * t)) % p ^ M) =
    if (w₁ : ℤ) * ((m' : ℤ) - (p : ℤ) ^ k * m) ≡ m [ZMOD (p ^ (M - s) : ℤ)] then
      ((p ^ (M - s) : ℕ) : ℂ) * univP_kernelTerm p M k m' m w₁ else 0 := by
  obtain ⟨v, hv⟩ := univP_exists_inv hp (a := uCoeffP p (s - 1)) (n := M - s) (two_pow_totient_p_pow_eq hp hp_odd hord (s - 1)).2
  obtain ⟨d, hd⟩ := univP_exists_inv hp (a := p ^ k * w₁ + 1) (n := M - s) (univP_ndvd_pk_add1 hp hk)
  rw [Finset.sum_congr rfl fun t _ => by
        rw [univP_kernelTerm_mod_eq hp hp_odd hord hM hk (univP_ndvd_mod hM (univP_ndvd_mul hp hw₁ (univP_ndvd_one_add hp hs))) (Nat.mod_modEq _ _),
          univP_kernelTerm_coset_lin hp hp_odd hord hM hk hs hsM h2s hw₁ hv hd],
    ← Finset.mul_sum, eZ_geom_sum (pow_pos hp.pos _)]
  have hiff := univP_crit_iff_phase_dvd (univP_isCoprime_inv hp hv) (Int.natCast_modEq_iff.mpr hd) (m' := m') (m := m)
  by_cases hc : (w₁ : ℤ) * ((m' : ℤ) - (p : ℤ) ^ k * m) ≡ m [ZMOD (p ^ (M - s) : ℤ)]
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]; ring
  · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]; ring

private def univP_cCorr (p v j : ℕ) : ℕ := ((p - 1) * ((p + 1) / 2) * (v * j * j + (p - 1) * j)) % p

private lemma univP_cCorr_modEq {p v w j : ℕ} (hp : p.Prime) (hvw : (v : ℤ) ≡ (w : ℤ) [ZMOD (p : ℤ)]) :
    (univP_cCorr p v j : ℤ) ≡ -(((p + 1) / 2 : ℕ) : ℤ) * ((w : ℤ) * (j : ℤ) ^ 2 - j) [ZMOD (p : ℤ)] := by
  have hpm : ((p - 1 : ℕ) : ℤ) ≡ -1 [ZMOD (p : ℤ)] := Int.modEq_iff_dvd.mpr ⟨-1, by have := hp.pos; omega⟩
  have h1 : (univP_cCorr p v j : ℤ) ≡ (((p - 1) * ((p + 1) / 2) * (v * j * j + (p - 1) * j) : ℕ) : ℤ) [ZMOD (p : ℤ)] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
  have h2 := (hpm.mul_right (((p + 1) / 2 : ℕ) : ℤ)).mul (((hvw.mul_right (j : ℤ)).mul_right (j : ℤ)).add (hpm.mul_right (j : ℤ)))
  have h2' : (((p - 1) * ((p + 1) / 2) * (v * j * j + (p - 1) * j) : ℕ) : ℤ) ≡
      (-1 : ℤ) * ((p + 1) / 2 : ℕ) * ((w : ℤ) * j * j + (-1 : ℤ) * j) [ZMOD (p : ℤ)] := by simpa [Nat.cast_mul, Nat.cast_add] using h2
  have he : (-1 : ℤ) * ((p + 1) / 2 : ℕ) * ((w : ℤ) * j * j + (-1 : ℤ) * j) = -(((p + 1) / 2 : ℕ) : ℤ) * ((w : ℤ) * (j : ℤ) ^ 2 - j) := by ring
  exact h1.trans (he ▸ h2')
private lemma univP_chiPPow_odd_j {p r m v j : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hr : 1 ≤ r) (hv : uCoeffP p (r - 1) * v ≡ 1 [MOD p ^ (r + 1)]) :
    chiPPow p (2 * r + 1) m (1 + p ^ r * j) = eZ (p ^ (r + 1)) ((m : ℤ) * (v * j + p ^ r * univP_cCorr p v j : ℕ)) := by
  set a := uCoeffP p (r - 1); set half := (p + 1) / 2; set cj := univP_cCorr p v j; set qj := v * j + p ^ r * cj
  have h2half : (2 : ℤ) * (half : ℤ) ≡ 1 [ZMOD (p : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-1, by have h : 2 * half = p + 1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp ⟨(p + 1) / 2, by omega⟩); omega⟩
  have hav_p : (a : ℤ) * (v : ℤ) ≡ 1 [ZMOD (p : ℤ)] := Int.natCast_modEq_iff.mpr (hv.of_dvd (dvd_pow_self p (by omega)))
  have hcj_z := univP_cCorr_modEq hp (Int.ModEq.refl (v : ℤ)) (j := j)
  have hqj_z : (qj : ℤ) ≡ (v : ℤ) * j [ZMOD (p : ℤ)] := Int.modEq_iff_dvd.mpr ⟨-(p ^ (r - 1) * cj : ℤ), by
    push_cast [qj]; rw [show (p : ℤ) ^ r = (p : ℤ) * (p : ℤ) ^ (r - 1) by cases r with | zero => omega | succ k => simp [pow_succ, mul_comm]]; ring⟩
  have h2sum_p : (p : ℤ) ∣ 2 * (((a * cj + a ^ 2 * (qj * (qj - 1) / 2) : ℕ) : ℤ)) := by
    have hmul : 2 * (qj * (qj - 1) / 2) = qj * (qj - 1) := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self qj))
    have hqsub : ((qj * (qj - 1) : ℕ) : ℤ) = (qj : ℤ) * ((qj : ℤ) - 1) := by cases qj with | zero => simp | succ k => push_cast; ring
    have hcast : 2 * (((a * cj + a ^ 2 * (qj * (qj - 1) / 2) : ℕ) : ℤ)) = 2 * (a : ℤ) * cj + (a : ℤ) ^ 2 * ((qj : ℤ) * ((qj : ℤ) - 1)) := by
      have heq : 2 * (a * cj + a ^ 2 * (qj * (qj - 1) / 2)) = 2 * a * cj + a ^ 2 * (qj * (qj - 1)) := by
        calc _ = 2 * a * cj + a ^ 2 * (2 * (qj * (qj - 1) / 2)) := by ring
          _ = _ := by rw [hmul]
      rw [← Nat.cast_ofNat, ← Nat.cast_mul, heq, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hqsub]; push_cast; ring
    have ht1 : 2 * (a : ℤ) * cj ≡ -((a : ℤ) * v) * (j : ℤ) ^ 2 + (a : ℤ) * j [ZMOD (p : ℤ)] :=
      calc 2 * (a : ℤ) * cj ≡ 2 * (a : ℤ) * (-(half : ℤ) * ((v : ℤ) * (j : ℤ) ^ 2 - j)) [ZMOD (p : ℤ)] := hcj_z.mul_left _
        _ = -(2 * (half : ℤ)) * ((a : ℤ) * v * (j : ℤ) ^ 2 - (a : ℤ) * j) := by ring
        _ ≡ (-1 : ℤ) * ((a : ℤ) * v * (j : ℤ) ^ 2 - (a : ℤ) * j) [ZMOD (p : ℤ)] := h2half.neg.mul_right _
        _ = _ := by ring
    have ht2 : (a : ℤ) ^ 2 * ((qj : ℤ) * ((qj : ℤ) - 1)) ≡ ((a : ℤ) * v) * (j : ℤ) ^ 2 - (a : ℤ) * j [ZMOD (p : ℤ)] :=
      calc (a : ℤ) ^ 2 * ((qj : ℤ) * ((qj : ℤ) - 1))
          ≡ (a : ℤ) ^ 2 * (((v : ℤ) * j) * ((v : ℤ) * j - 1)) [ZMOD (p : ℤ)] := (hqj_z.mul (hqj_z.sub_right 1)).mul_left _
        _ = ((a : ℤ) * v) * (((a : ℤ) * v) * (j : ℤ) ^ 2 - (a : ℤ) * j) := by ring
        _ ≡ 1 * (1 * (j : ℤ) ^ 2 - (a : ℤ) * j) [ZMOD (p : ℤ)] := hav_p.mul ((hav_p.mul_right _).sub_right _)
        _ = 1 * (j : ℤ) ^ 2 - (a : ℤ) * j := by ring
        _ ≡ ((a : ℤ) * v) * (j : ℤ) ^ 2 - (a : ℤ) * j [ZMOD (p : ℤ)] := (hav_p.symm.mul_right _).sub_right _
    have h0 : 2 * (a : ℤ) * cj + (a : ℤ) ^ 2 * ((qj : ℤ) * ((qj : ℤ) - 1)) ≡ 0 [ZMOD (p : ℤ)] :=
      (by ring : -((a : ℤ) * v) * (j : ℤ) ^ 2 + (a : ℤ) * j + (((a : ℤ) * v) * (j : ℤ) ^ 2 - (a : ℤ) * j) = 0) ▸ (ht1.add ht2)
    rw [hcast]; simpa using Int.modEq_iff_dvd.mp h0.symm
  obtain ⟨t, ht⟩ : p ∣ a * cj + a ^ 2 * (qj * (qj - 1) / 2) := Int.natCast_dvd_natCast.mp
    ((Int.isCoprime_iff_nat_coprime.mpr
      (by simpa using hp.coprime_iff_not_dvd.mpr (univP_ndvd_two hp hp_odd) : Nat.Coprime (Int.natAbs p) (Int.natAbs 2))).dvd_of_dvd_mul_left h2sum_p)
  have hcoeff : a * qj + p ^ r * (a ^ 2 * (qj * (qj - 1) / 2)) ≡ j [MOD p ^ (r + 1)] := by
    rw [show a * qj + p ^ r * (a ^ 2 * (qj * (qj - 1) / 2)) = (a * v) * j + p ^ (r + 1) * t by
      calc _ = (a * v) * j + p ^ r * (a * cj + a ^ 2 * (qj * (qj - 1) / 2)) := by dsimp [qj]; ring
        _ = (a * v) * j + p ^ r * (p * t) := by rw [ht]
        _ = _ := by rw [pow_succ]; ring]
    exact (modEq_add_dvd (dvd_mul_right _ _)).trans (by simpa using hv.mul_right j)
  have hpow : 2 ^ ((p - 1) * p ^ (r - 1) * qj) ≡ 1 + p ^ r * j [MOD p ^ (2 * r + 1)] := by
    rw [univP_two_pow_totient_mul hp hp_odd hord, show r - 1 + 1 = r by omega]
    have hm := hcoeff.mul_left' (p ^ r); rw [show p ^ r * p ^ (r + 1) = p ^ (2 * r + 1) by rw [← pow_add]; congr 1; omega] at hm
    have hqeq : 1 + p ^ r * (a * qj) + p ^ (2 * r) * (a ^ 2 * (qj * (qj - 1) / 2)) =
        1 + p ^ r * (a * qj + p ^ r * (a ^ 2 * (qj * (qj - 1) / 2))) := by
      rw [show p ^ (2 * r) = p ^ r * p ^ r by rw [← pow_add]; congr 1; omega]; ring
    exact (univP_one_add_pow_quad r a qj hr).trans (hqeq ▸ hm.add_left 1)
  have hpos_odd : 0 < (p - 1) * p ^ (2 * r + 1 - 1) := Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
  have hpos_r1 : 0 < (p - 1) * p ^ (r - 1) := Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
  unfold chiPPow
  have hd_mod : ((m * dlogPPow p (2 * r + 1) (1 + p ^ r * j) : ℕ) : ℤ) ≡
      ((m * ((p - 1) * p ^ (r - 1) * qj) : ℕ) : ℤ) [ZMOD ((p - 1) * p ^ (2 * r + 1 - 1) : ℕ)] :=
    Int.natCast_modEq_iff.mpr ((univP_dlogPPow_eq_of_pow_modEq hp hp_odd hord (by omega)
      (univP_ndvd_one_add hp hr) hpow).mul_left m)
  refine (eZ_modEq hpos_odd (by simpa [Nat.cast_mul] using hd_mod)).trans ?_
  have hd_eq : (p - 1) * p ^ (2 * r + 1 - 1) = p ^ (r + 1) * ((p - 1) * p ^ (r - 1)) := by
    rw [show 2 * r + 1 - 1 = (r + 1) + (r - 1) by omega, pow_add]; ring
  rw [hd_eq, show (m : ℤ) * ((p - 1 : ℕ) * (p : ℤ) ^ (r - 1) * qj) = (((p - 1) * p ^ (r - 1) : ℕ) : ℤ) * ((m : ℤ) * qj) by push_cast; ring]
  exact eZ_div_mul _ _ hpos_r1 _

/-- Unified exact universal Postnikov stationary-phase formula for all odd Artin-primitive
primes `p`, all `M ≥ 2`, and all `k ≥ 1` (covering `p = 3, M = 3` uniformly). -/
theorem syracuseKStepKernelP_postnikov_exact {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (M k : ℕ) (hM : 2 ≤ M) (hk : 1 ≤ k)
    (m : ℕ) (hm : m ∈ primModesPPow p M) (m' : ℕ) (hm' : m' ∈ primModesPPow p (M + k))
    (w₀ : ℕ) (hw₀ : w₀ ∈ unitModPPow p M)
    (hcrit : (w₀ : ℤ) * ((m' : ℤ) - (p : ℤ) ^ k * m) ≡ (m : ℤ) [ZMOD (p ^ M : ℤ)]) :
    syracuseKStepKernelP p M k 1 m' m =
      (postnikovEpsP p M m / (((p - 1 : ℕ) : ℂ) * (((p : ℝ) ^ (((M : ℝ) - 2) / 2) : ℝ) : ℂ))) *
        chiPPow p M m w₀ * starRingEnd ℂ (chiPPow p (M + k) m' ((p ^ k * w₀ + 1) % p ^ (M + k))) := by
  have hm_nd := (univP_mem_primModesPPow_iff.mp hm).2; have hm'_nd := (univP_mem_primModesPPow_iff.mp hm').2
  have hw₀_nd := ((univP_mem_unitModPPow_iff hp).mp hw₀).2
  have hpm1_ne : ((p - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show p - 1 ≠ 0 by have := hp.two_le; omega)
  unfold syracuseKStepKernelP; simp_rw [univP_kernelTerm_eq_raw]
  rcases Nat.even_or_odd M with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hMeq : M = 2 * r := by omega
    have hr1 : 1 ≤ r := by omega
    have hMr : M - r = r := by omega
    have hinnerE : ∀ w₁ ∈ unitModPPow p r,
        ∑ t ∈ Finset.range (p ^ (M - r)), univP_kernelTerm p M k m' m ((w₁ * (1 + p ^ r * t)) % p ^ M) =
        if w₁ = w₀ % p ^ r then ((p ^ r : ℕ) : ℂ) * univP_kernelTerm p M k m' m w₀ else 0 := fun w₁ hw₁ => by
      have hw₁m := (univP_mem_unitModPPow_iff hp).mp hw₁
      rw [univP_coset_sum_lin_eval hp hp_odd hord M k r m' m w₁ (by omega) hk hr1 (by omega) (by omega) hw₁m.2, hMr]
      have hw₀m := (univP_mem_unitModPPow_iff hp).mpr ⟨Nat.mod_lt _ (pow_pos hp.pos r), univP_ndvd_mod hr1 hw₀_nd⟩
      have hw₀c : ((w₀ % p ^ r : ℕ) : ℤ) * ((m' : ℤ) - (p : ℤ) ^ k * m) ≡ m [ZMOD p ^ r] :=
        ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq w₀ (p ^ r))).mul_right _).trans (hcrit.of_dvd (univP_int_pow_dvd (by omega)))
      have hiff : ((w₁ : ℤ) * ((m' : ℤ) - (p : ℤ) ^ k * m) ≡ m [ZMOD p ^ r]) ↔ w₁ = w₀ % p ^ r :=
        ⟨fun hc => (postnikov_critical_pointP_exists_unique hp r k hr1 hk m m' hm_nd hm'_nd).unique ⟨hw₁, hc⟩ ⟨hw₀m, hw₀c⟩, fun h => h ▸ hw₀c⟩
      by_cases heq : w₁ = w₀ % p ^ r
      · have hker : univP_kernelTerm p M k m' m w₀ = univP_kernelTerm p M k m' m w₁ :=
          univP_kernelTerm_eq_crit_coset hp hp_odd hord (by omega) hk hr1 (by omega) (by omega) hw₁m.2
            (heq ▸ Nat.mod_modEq w₀ (p ^ r)) (by rw [hMr]; exact hiff.mpr heq)
        rw [ite_eq_left (hiff.mpr heq), ite_eq_left heq, hker]
      · rw [ite_eq_right (mt hiff.mp heq), ite_eq_right heq]
    rw [univP_sum_unitModPPow_coset hp M r hr1 (by omega), Finset.sum_congr rfl hinnerE,
      Finset.sum_ite_eq', ite_eq_left ((univP_mem_unitModPPow_iff hp).mpr ⟨Nat.mod_lt _ (pow_pos hp.pos r), univP_ndvd_mod hr1 hw₀_nd⟩)]
    have hrpow : (p : ℝ) ^ (((M : ℝ) - 2) / 2) = ((p ^ (r - 1) : ℕ) : ℝ) := by
      rw [show ((M : ℝ) - 2) / 2 = ((r - 1 : ℕ) : ℝ) by rw [hMeq, Nat.cast_sub hr1]; push_cast; ring, Real.rpow_natCast]; push_cast; rfl
    rw [show postnikovEpsP p M m = 1 by simp [postnikovEpsP, hMeq], hrpow,
      show (p - 1) * p ^ (M - 1) = p ^ r * ((p - 1) * p ^ (r - 1)) by rw [show M - 1 = r + (r - 1) by omega, pow_add]; ring]
    unfold univP_kernelTerm; push_cast
    field_simp [pow_ne_zero r (by exact_mod_cast hp.pos.ne' : (p : ℂ) ≠ 0),
      pow_ne_zero (r - 1) (by exact_mod_cast hp.pos.ne' : (p : ℂ) ≠ 0), hpm1_ne]
  · have hMeq : M = 2 * r + 1 := hr
    have hr1 : 1 ≤ r := by omega
    have hinnerO : ∀ w₁ ∈ unitModPPow p (r + 1),
        ∑ t ∈ Finset.range (p ^ (M - (r + 1))), univP_kernelTerm p M k m' m ((w₁ * (1 + p ^ (r + 1) * t)) % p ^ M) =
        if w₁ % p ^ r = w₀ % p ^ r then ((p ^ r : ℕ) : ℂ) * univP_kernelTerm p M k m' m w₁ else 0 := fun w₁ hw₁ => by
      have hw₁m := (univP_mem_unitModPPow_iff hp).mp hw₁
      rw [univP_coset_sum_lin_eval hp hp_odd hord M k (r + 1) m' m w₁ (by omega) hk (by omega) (by omega) (by omega) hw₁m.2, show M - (r + 1) = r by omega]
      have hw₀m := (univP_mem_unitModPPow_iff hp).mpr ⟨Nat.mod_lt _ (pow_pos hp.pos r), univP_ndvd_mod hr1 hw₀_nd⟩
      have hw₁rm := (univP_mem_unitModPPow_iff hp).mpr ⟨Nat.mod_lt _ (pow_pos hp.pos r), univP_ndvd_mod hr1 hw₁m.2⟩
      have hw₀c : ((w₀ % p ^ r : ℕ) : ℤ) * ((m' : ℤ) - (p : ℤ) ^ k * m) ≡ m [ZMOD p ^ r] :=
        ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq w₀ (p ^ r))).mul_right _).trans (hcrit.of_dvd (univP_int_pow_dvd (by omega)))
      have hiff : ((w₁ : ℤ) * ((m' : ℤ) - (p : ℤ) ^ k * m) ≡ m [ZMOD p ^ r]) ↔ w₁ % p ^ r = w₀ % p ^ r :=
        ⟨fun hc => (postnikov_critical_pointP_exists_unique hp r k hr1 hk m m' hm_nd hm'_nd).unique
          ⟨hw₁rm, ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq w₁ (p ^ r))).mul_right _).trans hc⟩ ⟨hw₀m, hw₀c⟩,
         fun heq => ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq w₁ (p ^ r)).symm).mul_right _).trans (heq ▸ hw₀c)⟩
      by_cases heq : w₁ % p ^ r = w₀ % p ^ r <;> [rw [ite_eq_left (hiff.mpr heq), ite_eq_left heq]; rw [ite_eq_right (mt hiff.mp heq), ite_eq_right heq]]
    have hrep : ∀ j ∈ Finset.range p,
        univP_kernelTerm p M k m' m ((w₀ * (1 + p ^ r * j)) % p ^ (r + 1)) = univP_kernelTerm p M k m' m (w₀ * (1 + p ^ r * j)) := fun j _ =>
      (univP_kernelTerm_eq_crit_coset hp hp_odd hord (by omega) hk (by omega) (by omega) (by omega)
        (univP_ndvd_mod (by omega) (univP_ndvd_mul hp hw₀_nd (univP_ndvd_one_add hp hr1))) (Nat.mod_modEq _ _)
        (by rw [show M - (r + 1) = r by omega]
            exact ((Int.natCast_modEq_iff.mpr (((Nat.mod_modEq _ (p ^ (r + 1))).of_dvd (Nat.pow_dvd_pow p (by omega))).trans
              (modEq_of_eq_add_mul (k := w₀ * j) (by ring) : w₀ * (1 + p ^ r * j) ≡ w₀ [MOD p ^ r]))).mul_right _).trans
              (hcrit.of_dvd (univP_int_pow_dvd (by omega))))).symm
    rw [univP_sum_unitModPPow_coset hp M (r + 1) (by omega) (by omega), Finset.sum_congr rfl hinnerO,
      ← Finset.sum_filter, univP_coset_fibre_sum hp r w₀ hr1 hw₀_nd, ← Finset.mul_sum, Finset.sum_congr rfl hrep]
    obtain ⟨v, hv⟩ := univP_exists_inv hp (a := uCoeffP p (r - 1)) (n := r + 1) (two_pow_totient_p_pow_eq hp hp_odd hord (r - 1)).2
    obtain ⟨v', hv'⟩ := univP_exists_inv hp (a := uCoeffP p r) (n := r + 1) (two_pow_totient_p_pow_eq hp hp_odd hord r).2
    obtain ⟨d₀, hd₀⟩ := univP_exists_inv hp (a := p ^ k * w₀ + 1) (n := r + 1) (univP_ndvd_pk_add1 hp hk)
    have hm'_c0 : m' * (w₀ * d₀) ≡ m [MOD p ^ (r + 1)] := by
      have h1 : (m' : ℤ) * w₀ ≡ ((p ^ k * w₀ + 1 : ℕ) : ℤ) * m [ZMOD p ^ (r + 1)] := by
        rw [Int.modEq_iff_dvd]; convert Int.modEq_iff_dvd.mp (hcrit.of_dvd (univP_int_pow_dvd (by omega : r + 1 ≤ M))) using 1; push_cast; ring
      exact Int.natCast_modEq_iff.mp (by
        simpa [Nat.cast_mul] using (calc (m' : ℤ) * (w₀ * d₀) = ((m' : ℤ) * w₀) * d₀ := by ring
          _ ≡ (((p ^ k * w₀ + 1 : ℕ) : ℤ) * m) * d₀ [ZMOD p ^ (r + 1)] := h1.mul_right d₀
          _ = (m : ℤ) * (((p ^ k * w₀ + 1 : ℕ) : ℤ) * d₀) := by ring
          _ ≡ (m : ℤ) * 1 [ZMOD p ^ (r + 1)] := (Int.natCast_modEq_iff.mpr hd₀).mul_left m
          _ = m := mul_one _))
    have hu_k : uCoeffP p (r + k - 1) * v' ≡ 1 [MOD p ^ (M - r)] := by
      rw [show M - r = r + 1 by omega, show r + k - 1 = r + (k - 1) by omega]
      exact ((uCoeffP_congr_add hp hp_odd hord r (k - 1)).mul_right v').trans hv'
    set delta := (uCoeffP p r - uCoeffP p (r - 1)) / p ^ r
    have huc : uCoeffP p r = uCoeffP p (r - 1) + p ^ r * delta := by
      have h := univP_uCoeffP_succ_decomp hp hp_odd hord (r - 1); rwa [show r - 1 + 1 = r by omega] at h
    have hv'_z : (v' : ℤ) ≡ (v : ℤ) - (p ^ r : ℤ) * (v : ℤ) ^ 2 * delta [ZMOD (p ^ (r + 1) : ℤ)] := by
      have hav : (uCoeffP p (r - 1) : ℤ) * v ≡ 1 [ZMOD (p ^ (r + 1) : ℤ)] := Int.natCast_modEq_iff.mpr hv
      obtain ⟨q, hq⟩ : (p : ℤ) ∣ 1 - (uCoeffP p (r - 1) : ℤ) * v := by
        simpa using Int.modEq_iff_dvd.mp (hav.of_dvd (by simp))
      have ht1 : (p : ℤ) ^ (r + 1) ∣ (p ^ r : ℤ) * v * delta * (1 - (uCoeffP p (r - 1) : ℤ) * v) :=
        ⟨(v : ℤ) * delta * q, by rw [hq, pow_succ]; ring⟩
      have ht2 : (p : ℤ) ^ (r + 1) ∣ (p ^ (2 * r) : ℤ) * (v : ℤ) ^ 2 * (delta : ℤ) ^ 2 :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (univP_int_pow_dvd (by omega)) _) _
      have hprod : (uCoeffP p r : ℤ) * ((v : ℤ) - (p ^ r : ℤ) * (v : ℤ) ^ 2 * delta) ≡ 1 [ZMOD (p ^ (r + 1) : ℤ)] :=
        (Int.modEq_iff_dvd.mpr (by
          rw [huc]; push_cast
          have he : (uCoeffP p (r - 1) : ℤ) * v - ((uCoeffP p (r - 1) : ℤ) + (p : ℤ) ^ r * delta) * ((v : ℤ) - (p : ℤ) ^ r * (v : ℤ) ^ 2 * delta) =
              (p : ℤ) ^ (2 * r) * (v : ℤ) ^ 2 * (delta : ℤ) ^ 2 - (p : ℤ) ^ r * v * delta * (1 - (uCoeffP p (r - 1) : ℤ) * v) := by
            rw [show (p : ℤ) ^ (2 * r) = (p : ℤ) ^ r * (p : ℤ) ^ r by rw [← pow_add]; congr 1; omega]; ring
          rw [he]; exact dvd_sub ht2 ht1)).trans hav
      have hz := (Int.natCast_modEq_iff.mpr hv').trans hprod.symm
      have hcop : IsCoprime (uCoeffP p r : ℤ) ((p : ℤ) ^ (r + 1)) :=
        (Int.isCoprime_iff_nat_coprime.mpr (univP_cop_pow hp (two_pow_totient_p_pow_eq hp hp_odd hord r).2))
      refine Int.modEq_iff_dvd.mpr (hcop.symm.dvd_of_dvd_mul_left ?_)
      have hd : (p : ℤ) ^ (r + 1) ∣ (uCoeffP p r : ℤ) * ((v : ℤ) - (p : ℤ) ^ r * (v : ℤ) ^ 2 * delta) - (uCoeffP p r : ℤ) * (v' : ℤ) := by
        simpa [Nat.cast_pow, Nat.cast_mul] using Int.modEq_iff_dvd.mp hz
      rwa [← mul_sub] at hd
    set v0 := (uCoeffP p 0 : ZMod p)⁻¹.val; set half := (p + 1) / 2
    have hv_v0 : (v : ℤ) ≡ (v0 : ℤ) [ZMOD (p : ℤ)] := Int.natCast_modEq_iff.mpr <|
      Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr (two_pow_totient_p_pow_eq hp hp_odd hord 0).2) <|
        (((by simpa [zero_add, pow_one] using uCoeffP_congr_add hp hp_odd hord 0 (r - 1) : uCoeffP p (r - 1) ≡ uCoeffP p 0 [MOD p]).symm.mul_right v).trans
          (hv.of_dvd (dvd_pow_self p (by omega)))).trans (univP_v0_inv hp hp_odd hord).1.symm
    set Aodd : ℤ := -(m : ℤ) * half * v0; set Bodd : ℤ := (m : ℤ) * ((v0 : ℤ) ^ 2 * delta + half)
    have hsum_eq : ∀ j ∈ Finset.range p,
        univP_kernelTerm p M k m' m (w₀ * (1 + p ^ r * j)) = univP_kernelTerm p M k m' m w₀ * eZ p (Aodd * (j : ℤ) ^ 2 + Bodd * j) := fun j _ => by
      unfold univP_kernelTerm
      have h1 : chiPPow p M m (1 + p ^ r * j) = eZ (p ^ (r + 1)) ((m : ℤ) * (v * j + p ^ r * univP_cCorr p v j : ℕ)) :=
        hMeq ▸ univP_chiPPow_odd_j hp hp_odd hord hr1 hv
      have h2 := univP_chiPPow_affine_shift hp hp_odd hord hk hr1 (by omega : r ≤ M) (by omega : M ≤ 2 * r + k)
        (by rwa [show M - r = r + 1 by omega]) hu_k (m' := m') (t := j)
      rw [show M - r = r + 1 by omega] at h2
      have h3 : eZ (p ^ (r + 1)) ((m' : ℤ) * (w₀ * d₀) * (v' * j)) = eZ (p ^ (r + 1)) ((m : ℤ) * (v' * j)) :=
        eZ_modEq (pow_pos hp.pos _) (by simpa [Nat.cast_mul, mul_assoc] using Int.natCast_modEq_iff.mpr (hm'_c0.mul_right (v' * j)))
      have h2' : chiPPow p (M + k) m' ((p ^ k * (w₀ * (1 + p ^ r * j)) + 1) % p ^ (M + k)) =
          chiPPow p (M + k) m' ((p ^ k * w₀ + 1) % p ^ (M + k)) * eZ (p ^ (r + 1)) ((m : ℤ) * (v' * j : ℕ)) := by
        convert h2.trans (congrArg _ h3) using 3; push_cast; rfl
      rw [univP_chiPPow_mul hp hp_odd hord (by omega) hw₀_nd (univP_ndvd_one_add hp hr1), h1, h2', map_mul]
      have hpoly_p : (m : ℤ) * ((v : ℤ) ^ 2 * delta * j + univP_cCorr p v j) ≡ Aodd * (j : ℤ) ^ 2 + Bodd * j [ZMOD (p : ℤ)] := by
        have hsum := ((((hv_v0.pow 2).mul_right (delta : ℤ)).mul_right (j : ℤ)).add (univP_cCorr_modEq hp hv_v0 (j := j))).mul_left (m : ℤ)
        have he : (m : ℤ) * ((v0 : ℤ) ^ 2 * delta * j + -(half : ℤ) * ((v0 : ℤ) * (j : ℤ) ^ 2 - j)) = Aodd * (j : ℤ) ^ 2 + Bodd * j := by dsimp [Aodd, Bodd, half]; ring
        exact he ▸ hsum
      have hphase : eZ (p ^ (r + 1)) ((m : ℤ) * (v * j + p ^ r * univP_cCorr p v j : ℕ)) *
            starRingEnd ℂ (eZ (p ^ (r + 1)) ((m : ℤ) * (v' * j : ℕ))) = eZ p (Aodd * (j : ℤ) ^ 2 + Bodd * j) := by
        rw [eZ_mul_conj]
        have hsub1 : (m : ℤ) * ((v * j + p ^ r * univP_cCorr p v j : ℕ) : ℤ) - (m : ℤ) * ((v' * j : ℕ) : ℤ) ≡
            ((p ^ r : ℕ) : ℤ) * ((m : ℤ) * ((v : ℤ) ^ 2 * delta * j + univP_cCorr p v j)) [ZMOD (p ^ (r + 1) : ℕ)] := by
          convert ((hv'_z.mul_right (j : ℤ)).neg.add_left ((v : ℤ) * j + (p ^ r : ℤ) * univP_cCorr p v j)).mul_left (m : ℤ) using 1 <;> push_cast <;> ring
        have hsub2 : ((p ^ r : ℕ) : ℤ) * ((m : ℤ) * ((v : ℤ) ^ 2 * delta * j + univP_cCorr p v j)) ≡
            ((p ^ r : ℕ) : ℤ) * (Aodd * (j : ℤ) ^ 2 + Bodd * j) [ZMOD (p ^ (r + 1) : ℕ)] := by
          obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hpoly_p
          refine Int.modEq_iff_dvd.mpr ⟨t, ?_⟩
          rw [Nat.cast_pow, pow_succ, ← mul_sub, show (j : ℤ) ^ 1 * j = (j : ℤ) ^ 2 by ring,
            show (p : ℤ) ^ r * (Aodd * (j : ℤ) ^ 2 + Bodd * j - (m : ℤ) * ((v : ℤ) ^ 2 * delta * j + univP_cCorr p v j)) =
              (p : ℤ) ^ r * ((p : ℤ) * t) from congrArg _ ht]; push_cast; ring
        refine (eZ_modEq (pow_pos hp.pos _) (hsub1.trans hsub2)).trans ?_
        rw [show p ^ (r + 1) = p * p ^ r by rw [pow_succ]; ring]; exact eZ_div_mul p (p ^ r) (pow_pos hp.pos _) _
      calc _ = chiPPow p M m w₀ * starRingEnd ℂ (chiPPow p (M + k) m' ((p ^ k * w₀ + 1) % p ^ (M + k))) *
                (eZ (p ^ (r + 1)) ((m : ℤ) * (v * j + p ^ r * univP_cCorr p v j : ℕ)) *
                  starRingEnd ℂ (eZ (p ^ (r + 1)) ((m : ℤ) * (v' * j : ℕ)))) := by ring
        _ = _ := by rw [hphase]
    rw [Finset.sum_congr rfl hsum_eq, ← Finset.mul_sum]
    have hsqrt_ne : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp.pos))
    have hgauss_eq : ∑ j ∈ Finset.range p, eZ p (Aodd * (j : ℤ) ^ 2 + Bodd * j) = postnikovEpsP p M m * (Real.sqrt (p : ℝ) : ℂ) := by
      have heps : postnikovEpsP p M m = (Real.sqrt (p : ℝ) : ℂ)⁻¹ * quadGaussSumP p Aodd Bodd := by
        simp [postnikovEpsP, show M % 2 ≠ 0 by omega, show M / 2 = r by omega, Aodd, Bodd, v0, half, delta]
      rw [heps, mul_comm _ (Real.sqrt (p : ℝ) : ℂ), ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]; rfl
    rw [hgauss_eq]
    have hpow_c : (((p : ℝ) ^ (((M : ℝ) - 2) / 2) : ℝ) : ℂ) * Real.sqrt (p : ℝ) = ((p ^ r : ℕ) : ℂ) := by
      exact_mod_cast (by
        rw [show ((M : ℝ) - 2) / 2 = (r : ℝ) - 1 / 2 by rw [hMeq]; push_cast; ring, Real.sqrt_eq_rpow,
          ← Real.rpow_add (by exact_mod_cast hp.pos : (0 : ℝ) < p), show (r : ℝ) - 1 / 2 + 1 / 2 = (r : ℝ) by ring, Real.rpow_natCast]
        push_cast; rfl : (p : ℝ) ^ (((M : ℝ) - 2) / 2) * Real.sqrt (p : ℝ) = ((p ^ r : ℕ) : ℝ))
    have hpow_ne : (((p : ℝ) ^ (((M : ℝ) - 2) / 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos : (0 : ℝ) < p) _).ne'
    have hpr_ne : ((p ^ r : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos r).ne'
    rw [show (p - 1) * p ^ (M - 1) = p ^ r * ((p - 1) * p ^ r) by rw [show M - 1 = r + r by omega, pow_add]; ring]
    unfold univP_kernelTerm
    have hsc : (1 / ((p ^ r * ((p - 1) * p ^ r) : ℕ) : ℂ)) * ((p ^ r : ℕ) : ℂ) * (postnikovEpsP p M m * Real.sqrt (p : ℝ)) =
        postnikovEpsP p M m / (((p - 1 : ℕ) : ℂ) * (((p : ℝ) ^ (((M : ℝ) - 2) / 2) : ℝ) : ℂ)) := by
      rw [Nat.cast_mul, Nat.cast_mul, eq_div_iff (mul_ne_zero hpm1_ne hpow_ne)]
      calc _ = postnikovEpsP p M m * ((((p : ℝ) ^ (((M : ℝ) - 2) / 2) : ℝ) : ℂ) * Real.sqrt (p : ℝ)) / ((p ^ r : ℕ) : ℂ) := by
            field_simp [hpr_ne, hpm1_ne]
        _ = postnikovEpsP p M m := by rw [hpow_c, mul_div_cancel_right₀ _ hpr_ne]
    calc _ = (1 / ((p ^ r * ((p - 1) * p ^ r) : ℕ) : ℂ)) * ((p ^ r : ℕ) : ℂ) * (postnikovEpsP p M m * Real.sqrt (p : ℝ)) *
              chiPPow p M m w₀ * starRingEnd ℂ (chiPPow p (M + k) m' ((p ^ k * w₀ + 1) % p ^ (M + k))) := by ring
      _ = _ := by rw [hsc]

/-- Exact universal Postnikov stationary-phase formula for `G_M^{(p)}`. -/
theorem syracuseCouplingGP_postnikov_exact {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (M : ℕ) (hM : 2 ≤ M)
    (m : ℕ) (hm : m ∈ primModesPPow p M) (m' : ℕ) (hm' : m' ∈ primModesPPow p (M + 1))
    (w₀ : ℕ) (hw₀ : w₀ ∈ unitModPPow p M)
    (hcrit : (w₀ : ℤ) * ((m' : ℤ) - (p : ℤ) * m) ≡ (m : ℤ) [ZMOD (p ^ M : ℤ)]) :
    syracuseCouplingGP p M 1 m' m =
      (postnikovEpsP p M m / (((p - 1 : ℕ) : ℂ) * (((p : ℝ) ^ (((M : ℝ) - 2) / 2) : ℝ) : ℂ))) *
        chiPPow p M m w₀ * starRingEnd ℂ (chiPPow p (M + 1) m' ((p * w₀ + 1) % p ^ (M + 1))) := by
  rw [univP_syracuseCouplingGP_eq_kStep_one]
  simpa using syracuseKStepKernelP_postnikov_exact hp hp_odd hord M 1 hM (by omega) m hm m' hm' w₀ hw₀ (by simpa using hcrit)
/-! ## Section 3: Hadamard Flatness, Column Isometry, and Row Norm -/
/-- Exact universal `k`-step flatness and `C`-scaling covariance for all `M ≥ 2`, `k ≥ 1`, `p ∤ C`. -/
theorem syracuseKStepKernelP_flatness_and_covariance {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (M k : ℕ) (hM : 2 ≤ M) (hk : 1 ≤ k)
    (C : ℤ) (hC : ¬ ((p : ℤ) ∣ C)) (m : ℕ) (hm : m ∈ primModesPPow p M) (m' : ℕ) (hm' : m' ∈ primModesPPow p (M + k)) :
    ‖syracuseKStepKernelP p M k C m' m‖ = 1 / ((p - 1 : ℝ) * (p : ℝ) ^ (((M : ℝ) - 2) / 2)) ∧
      syracuseKStepKernelP p M k C m' m = chiPPow p M m (C.emod (p ^ M : ℤ)).toNat *
        starRingEnd ℂ (chiPPow p (M + k) m' (C.emod (p ^ (M + k) : ℤ)).toNat) * syracuseKStepKernelP p M k 1 m' m := by
  have hcov := syracuseKStepKernelP_c_covariance hp hp_odd hord M k (by omega) hk C hC m' m
  refine ⟨?_, hcov⟩
  rw [hcov, norm_mul, norm_mul, univP_norm_chiPPow, RingHomIsometric.norm_map, univP_norm_chiPPow, one_mul, one_mul]
  obtain ⟨w₀, ⟨hw₀, hcrit⟩, _⟩ := postnikov_critical_pointP_exists_unique hp M k (by omega) hk m m'
    (univP_mem_primModesPPow_iff.mp hm).2 (univP_mem_primModesPPow_iff.mp hm').2
  rw [syracuseKStepKernelP_postnikov_exact hp hp_odd hord M k hM hk m hm m' hm' w₀ hw₀ hcrit,
    norm_mul, norm_mul, norm_div, norm_postnikovEpsP hp hp_odd hord M m (univP_mem_primModesPPow_iff.mp hm).2,
    univP_norm_chiPPow, RingHomIsometric.norm_map, univP_norm_chiPPow, mul_one, mul_one, norm_mul,
    Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos : (0 : ℝ) < p) _).le,
    Nat.cast_sub hp.pos, Nat.cast_one]

/-- Complex Hadamard flatness of `G_M^{(p)}(c, m', m)` for all `M ≥ 2` and `p ∤ c`. -/
theorem syracuseCouplingGP_complex_hadamard_flatness {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (M : ℕ) (hM : 2 ≤ M)
    (c : ℤ) (hc : ¬ ((p : ℤ) ∣ c)) (m : ℕ) (hm : m ∈ primModesPPow p M) (m' : ℕ) (hm' : m' ∈ primModesPPow p (M + 1)) :
    ‖syracuseCouplingGP p M c m' m‖ = 1 / ((p - 1 : ℝ) * (p : ℝ) ^ (((M : ℝ) - 2) / 2)) ∧
      ‖syracuseCouplingGP p M c m' m‖ ^ 2 = 1 / ((p - 1 : ℝ) ^ 2 * (p : ℝ) ^ (M - 2)) := by
  have hnorm : ‖syracuseCouplingGP p M c m' m‖ = 1 / ((p - 1 : ℝ) * (p : ℝ) ^ (((M : ℝ) - 2) / 2)) := by
    rw [univP_syracuseCouplingGP_eq_kStep_one]
    exact (syracuseKStepKernelP_flatness_and_covariance hp hp_odd hord M 1 hM (by omega) c hc m hm m' hm').1
  refine ⟨hnorm, by
    rw [hnorm, div_pow, one_pow, mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (((M : ℝ) - 2) / 2)) 2,
      ← Real.rpow_mul (by exact_mod_cast hp.pos.le : (0 : ℝ) ≤ p),
      show (((M : ℝ) - 2) / 2) * ((2 : ℕ) : ℝ) = ((M - 2 : ℕ) : ℝ) by rw [Nat.cast_sub hM]; push_cast; ring, Real.rpow_natCast]⟩

/-- Exact column isometry `(G_M^{(p)})^* G_M^{(p)} = p * I` and unit row `ℓ²`-norm squared. -/
theorem syracuseCouplingGP_column_isometry_and_row_norm {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (M : ℕ) (hM : 2 ≤ M) (c : ℤ) (hc : ¬ ((p : ℤ) ∣ c)) :
    (∀ m₁ ∈ primModesPPow p M, ∀ m₂ ∈ primModesPPow p M,
      ∑ m' ∈ primModesPPow p (M + 1), starRingEnd ℂ (syracuseCouplingGP p M c m' m₁) * syracuseCouplingGP p M c m' m₂ =
      if m₁ = m₂ then (p : ℂ) else 0) ∧
    (∀ m' ∈ primModesPPow p (M + 1), ∑ m ∈ primModesPPow p M, ‖syracuseCouplingGP p M c m' m‖ ^ 2 = 1) := by
  refine ⟨fun m₁ hm₁ m₂ hm₂ => ?_, fun m' hm' => ?_⟩
  · set q := (p - 1) * p ^ (M - 1)
    have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)).ne'
    let y : ℕ → ℕ := fun w => ((p * (w : ℤ) + c).emod (p ^ (M + 1) : ℤ)).toNat
    have hy_mem : ∀ w ∈ unitModPPow p M, y w ∈ unitModPPow p (M + 1) := fun w _ => (univP_mem_unitModPPow_iff hp).mpr
      ⟨by have hnn := Int.emod_nonneg (p * (w : ℤ) + c) (pow_ne_zero (M + 1) (by exact_mod_cast hp.pos.ne' : (p : ℤ) ≠ 0))
          have hlt := Int.emod_lt_of_pos (p * (w : ℤ) + c) (pow_pos (by exact_mod_cast hp.pos : (0 : ℤ) < p) (M + 1))
          exact (Int.toNat_lt hnn).mpr (by exact_mod_cast hlt),
       univP_ndvd_emod_toNat hp (by omega) _ fun hd => hc ((dvd_add_right (dvd_mul_right (p : ℤ) w)).mp hd)⟩
    have hy_iff : ∀ k, k ≤ M → ∀ w₁ w₂, (y w₁ : ℤ) ≡ y w₂ [ZMOD p ^ (k + 1)] ↔ (w₁ : ℤ) ≡ w₂ [ZMOD p ^ k] := fun k hk w₁ w₂ => by
      have h1 := (univP_emod_toNat_modEq hp (M + 1) (p * (w₁ : ℤ) + c)).of_dvd (univP_int_pow_dvd (by omega : k + 1 ≤ M + 1))
      have h2 := (univP_emod_toNat_modEq hp (M + 1) (p * (w₂ : ℤ) + c)).of_dvd (univP_int_pow_dvd (by omega : k + 1 ≤ M + 1))
      refine ⟨fun h => ?_, fun h => h1.trans ((Int.modEq_iff_dvd.mpr
        (by rw [pow_succ']; convert mul_dvd_mul_left (p : ℤ) (Int.modEq_iff_dvd.mp h) using 1; ring)).trans h2.symm)⟩
      have hd : (p : ℤ) ^ (k + 1) ∣ p * ((w₂ : ℤ) - w₁) := by convert Int.modEq_iff_dvd.mp (h1.symm.trans (h.trans h2)) using 1; ring
      rw [pow_succ'] at hd; exact Int.modEq_iff_dvd.mpr ((mul_dvd_mul_iff_left (by exact_mod_cast hp.pos.ne' : (p : ℤ) ≠ 0)).mp hd)
    have hexp : ∑ m' ∈ primModesPPow p (M + 1), starRingEnd ℂ (syracuseCouplingGP p M c m' m₁) * syracuseCouplingGP p M c m' m₂ =
        (1 / ((q : ℂ) * q)) * ∑ w₁ ∈ unitModPPow p M, ∑ w₂ ∈ unitModPPow p M,
          starRingEnd ℂ (chiPPow p M m₁ w₁) * chiPPow p M m₂ w₂ *
            ((if w₁ = w₂ then (((p - 1) * p ^ M : ℕ) : ℂ) else 0) -
             (if w₁ % p ^ (M - 1) = w₂ % p ^ (M - 1) then (q : ℂ) else 0)) := by
      have ht : ∀ m' ∈ primModesPPow p (M + 1),
          starRingEnd ℂ (syracuseCouplingGP p M c m' m₁) * syracuseCouplingGP p M c m' m₂ =
          (1 / ((q : ℂ) * q)) * ∑ w₁ ∈ unitModPPow p M, ∑ w₂ ∈ unitModPPow p M,
            starRingEnd ℂ (chiPPow p M m₁ w₁) * chiPPow p M m₂ w₂ *
              (chiPPow p (M + 1) m' (y w₁) * starRingEnd ℂ (chiPPow p (M + 1) m' (y w₂))) := fun m' _ => by
        let a : ℕ → ℂ := fun w => starRingEnd ℂ (chiPPow p M m₁ w); let b : ℕ → ℂ := fun w => chiPPow p M m₂ w
        let f : ℕ → ℂ := fun w => chiPPow p (M + 1) m' (y w)
        have hG1 : starRingEnd ℂ (syracuseCouplingGP p M c m' m₁) = (1 / (q : ℂ)) * ∑ w₁ ∈ unitModPPow p M, a w₁ * f w₁ := by
          unfold syracuseCouplingGP
          rw [map_mul, show starRingEnd ℂ (1 / (((p - 1) * p ^ (M - 1) : ℕ) : ℂ)) = 1 / (q : ℂ) by rw [map_div₀, map_one, map_natCast], map_sum]
          exact congrArg ((1 / (q : ℂ)) * ·) (Finset.sum_congr rfl fun _ _ => by dsimp only [a, f, y]; rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply])
        rw [hG1, show syracuseCouplingGP p M c m' m₂ = (1 / (q : ℂ)) * ∑ w₂ ∈ unitModPPow p M, b w₂ * starRingEnd ℂ (f w₂) from rfl,
          mul_mul_mul_comm, one_div_mul_one_div, Finset.sum_mul_sum]
        exact congrArg ((1 / ((q : ℂ) * q)) * ·) (Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => mul_mul_mul_comm (a w₁) (f w₁) (b w₂) (starRingEnd ℂ (f w₂)))
      rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w₁ hw₁ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w₂ hw₂ => ?_
      rw [← Finset.mul_sum, chiPPow_prim_orthog hp hp_odd hord (M + 1) (y w₁) (y w₂) (by omega) (hy_mem w₁ hw₁) (hy_mem w₂ hw₂)]
      simp only [Nat.add_sub_cancel, show M + 1 - 2 = M - 1 by omega]
      have h1 := (univP_mem_unitModPPow_iff hp).mp hw₁; have h2 := (univP_mem_unitModPPow_iff hp).mp hw₂
      have heq_iff : y w₁ = y w₂ ↔ w₁ = w₂ := ⟨fun heq => by
        have hm := (hy_iff M (le_refl M) w₁ w₂).mp (by rw [heq]); change _ = _ at hm
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg w₁) (by exact_mod_cast h1.1), Int.emod_eq_of_lt (Int.natCast_nonneg w₂) (by exact_mod_cast h2.1)] at hm
        exact_mod_cast hm, fun h => by rw [h]⟩
      have hpr_iff : y w₁ % p ^ M = y w₂ % p ^ M ↔ w₁ % p ^ (M - 1) = w₂ % p ^ (M - 1) := by
        have h := hy_iff (M - 1) (by omega) w₁ w₂; rw [show M - 1 + 1 = M by omega] at h
        exact ((show (y w₁ % p ^ M = y w₂ % p ^ M) ↔ (y w₁ : ℤ) ≡ y w₂ [ZMOD p ^ M] by
          rw [show (y w₁ % p ^ M = y w₂ % p ^ M) ↔ y w₁ ≡ y w₂ [MOD p ^ M] from Iff.rfl, ← Int.natCast_modEq_iff]; push_cast; rfl).trans h).trans
          (show (w₁ % p ^ (M - 1) = w₂ % p ^ (M - 1)) ↔ (w₁ : ℤ) ≡ w₂ [ZMOD p ^ (M - 1)] by
            rw [show (w₁ % p ^ (M - 1) = w₂ % p ^ (M - 1)) ↔ w₁ ≡ w₂ [MOD p ^ (M - 1)] from Iff.rfl, ← Int.natCast_modEq_iff]; push_cast; rfl).symm
      simp [heq_iff, hpr_iff, q]
    rw [hexp]; simp_rw [mul_sub, Finset.sum_sub_distrib]
    have ht1 : ∑ w₁ ∈ unitModPPow p M, ∑ w₂ ∈ unitModPPow p M,
        starRingEnd ℂ (chiPPow p M m₁ w₁) * chiPPow p M m₂ w₂ * (if w₁ = w₂ then (((p - 1) * p ^ M : ℕ) : ℂ) else 0) =
        if m₁ = m₂ then (p : ℂ) * (q : ℂ) * q else 0 := by
      have hrow : ∀ w₁ ∈ unitModPPow p M, ∑ w₂ ∈ unitModPPow p M,
          starRingEnd ℂ (chiPPow p M m₁ w₁) * chiPPow p M m₂ w₂ * (if w₁ = w₂ then (((p - 1) * p ^ M : ℕ) : ℂ) else 0) =
          (((p - 1) * p ^ M : ℕ) : ℂ) * (starRingEnd ℂ (chiPPow p M m₁ w₁) * chiPPow p M m₂ w₁) := fun w₁ hw₁ => by
        have hstep : ∀ w₂ ∈ unitModPPow p M,
            starRingEnd ℂ (chiPPow p M m₁ w₁) * chiPPow p M m₂ w₂ * (if w₁ = w₂ then (((p - 1) * p ^ M : ℕ) : ℂ) else 0) =
            if w₂ = w₁ then (((p - 1) * p ^ M : ℕ) : ℂ) * (starRingEnd ℂ (chiPPow p M m₁ w₁) * chiPPow p M m₂ w₁) else 0 := fun w₂ _ => by
          by_cases h : w₂ = w₁
          · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
          · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
        rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq', ite_eq_left hw₁]
      rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum,
        chiPPow_char_orthog hp hp_odd hord M m₁ m₂ (by omega) (univP_mem_primModesPPow_iff.mp hm₁).1 (univP_mem_primModesPPow_iff.mp hm₂).1,
        show (((p - 1) * p ^ M : ℕ) : ℂ) = (p : ℂ) * (q : ℂ) by dsimp [q]; cases M with | zero => omega | succ k => push_cast [pow_succ]; ring]
      split_ifs <;> ring
    have ht2 : ∑ w₁ ∈ unitModPPow p M, ∑ w₂ ∈ unitModPPow p M,
        starRingEnd ℂ (chiPPow p M m₁ w₁) * chiPPow p M m₂ w₂ * (if w₁ % p ^ (M - 1) = w₂ % p ^ (M - 1) then (q : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun w₁ hw₁ => by
        have hw₁p := ((univP_mem_unitModPPow_iff hp).mp hw₁).2
        obtain ⟨v, hv⟩ := univP_exists_inv hp (a := uCoeffP p (M - 2)) (n := 1) (two_pow_totient_p_pow_eq hp hp_odd hord (M - 2)).2
        have hvan : ∑ w₂ ∈ (unitModPPow p M).filter (fun w₂ => w₁ % p ^ (M - 1) = w₂ % p ^ (M - 1)), chiPPow p M m₂ w₂ = 0 := by
          rw [show (unitModPPow p M).filter (fun w₂ => w₁ % p ^ (M - 1) = w₂ % p ^ (M - 1)) =
            (unitModPPow p M).filter (fun w₂ => w₂ % p ^ (M - 1) = w₁ % p ^ (M - 1)) by ext; simp [eq_comm]]
          have hfib := univP_coset_fibre_sum hp (M - 1) w₁ (by omega) hw₁p (chiPPow p M m₂)
          rw [show M - 1 + 1 = M by omega] at hfib
          have hj_eq : ∀ j ∈ Finset.range p, chiPPow p M m₂ ((w₁ * (1 + p ^ (M - 1) * j)) % p ^ M) =
              chiPPow p M m₂ w₁ * eZ p (((m₂ : ℤ) * v) * (j : ℤ)) := fun j _ => by
            have hndj := univP_ndvd_one_add hp (s := M - 1) (t := j) (by omega)
            rw [univP_chiPPow_mod_eq hp hp_odd hord (by omega) (univP_ndvd_mod (by omega) (univP_ndvd_mul hp hw₁p hndj)) (Nat.mod_modEq _ _),
              univP_chiPPow_mul hp hp_odd hord (by omega) hw₁p hndj]
            congr 1; simpa [show M - (M - 1) = 1 by omega] using chiPPow_one_add_lin hp hp_odd hord (M - 1) M m₂ v j (by omega) (by omega) (by omega)
              (by simpa [show M - (M - 1) = 1 by omega, show M - 1 - 1 = M - 2 by omega] using hv)
          rw [hfib, Finset.sum_congr rfl hj_eq, ← Finset.mul_sum, eZ_geom_sum hp.pos, ite_eq_right (fun hd =>
            univP_ndvd_mul hp (univP_mem_primModesPPow_iff.mp hm₂).2 (univP_inv_ndvd hp (by omega) hv)
              (Int.natCast_dvd_natCast.mp (by simpa [Nat.cast_mul] using hd))), mul_zero]
        rw [show ∑ w₂ ∈ unitModPPow p M, starRingEnd ℂ (chiPPow p M m₁ w₁) * chiPPow p M m₂ w₂ *
              (if w₁ % p ^ (M - 1) = w₂ % p ^ (M - 1) then (q : ℂ) else 0) =
            (starRingEnd ℂ (chiPPow p M m₁ w₁) * q) * ∑ w₂ ∈ (unitModPPow p M).filter (fun w₂ => w₁ % p ^ (M - 1) = w₂ % p ^ (M - 1)), chiPPow p M m₂ w₂ by
          rw [Finset.mul_sum, Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring, hvan, mul_zero]
    rw [ht1, ht2, sub_zero]; split_ifs <;> [field_simp [hq_ne]; simp]
  · rw [Finset.sum_congr rfl fun m hm => (syracuseCouplingGP_complex_hadamard_flatness hp hp_odd hord M hM c hc m hm m' hm').2,
      Finset.sum_const, nsmul_eq_mul, card_primModesPPow p M hp hM]
    push_cast; rw [Nat.cast_sub hp.pos, Nat.cast_one]
    have hpm1_ne : (p - 1 : ℝ) ≠ 0 := by have := hp.two_le; linarith [show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast this]
    have hp_ne : (p : ℝ) ^ (M - 2) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.pos.ne')
    field_simp [hpm1_ne, hp_ne]
end CollatzAnalytic
-- APAF Bioinformatics | SyracuseUniversalHadamardPostnikovBase.lean | Approved | 2026-12-31
