/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PadicMellinShiftAutocorrBase

/-!
# Exact `H_1`-Coset Rank-1 Tensor Factorisation & `G_0` Elimination (`SB-735` Module 1 of 4)

Unconditional, non-closing finite-ring coset tensor factorisation and `G_0` elimination for all
odd primes `p ≥ 3`, all `M = m + 1 ≥ 2`, all `w ∈ (0, 1)`, and all lags `r : ℕ`
(`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`; zero `MeasureTheory`,
zero `Padic`, zero legacy `#613`/`#614`/`#689` hub imports, zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats`).

Coset orientation matches `UnitCycles` and `SB-734`: `y = 2^{-s} h` (`1 ≤ s ≤ d₁`, `h ∈ H_1`),
giving `(K_p f)(2^{-s} h) = w^{s-1} Φ(h)` with `Φ = K_rad(E_1 f) ∈ L²_prim(H_1)`.
-/

namespace CollatzAnalytic.PadicH1CosetTensorEliminationBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovWindowedParsevalCarryShellBase
open CollatzAnalytic.OddPrimeLqCollisionTrichotomyBase
open CollatzAnalytic.PadicMellinFactorisationBase
open CollatzAnalytic.PadicMellinShiftAutocorrBase

/-! ## 1. Ring Homomorphisms, Subgroup `H_1`, and Primitive Space `L²_prim(H_1)` -/
/-- Canonical reduction ring homomorphism `ZMod (p ^ M) →+* ZMod p` for `M ≥ 1`. -/
def modPCast {p M : ℕ} (hM : 1 ≤ M) : ZMod (p ^ M) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
lemma modPCast_two {p M : ℕ} (hM : 1 ≤ M) : modPCast (p := p) hM (2 : ZMod (p ^ M)) = 2 :=
  map_ofNat (modPCast hM) 2
lemma modPCast_twoUnit {p M : ℕ} [NeZero (p ^ M)] (hM : 1 ≤ M) (hp_odd : p % 2 = 1) :
    modPCast hM ((twoUnit p M hp_odd : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) = 2 :=
  modPCast_two hM
lemma isUnit_two_pow_mod_p {p : ℕ} (hp_odd : p % 2 = 1) (s : ℕ) : IsUnit ((2 : ZMod p) ^ s) :=
  ((ZMod.isUnit_iff_coprime 2 p).mpr (by simpa [pow_one] using coprime_two_pow_p_pow hp_odd 1 1)).pow s
lemma two_pow_ordTwoModPow_one_mod_p {p : ℕ} [NeZero p] [NeZero (p ^ 1)] (hp_odd : p % 2 = 1) :
    (2 : ZMod p) ^ ordTwoModPow p 1 hp_odd = 1 := by
  rw [ordTwoModPow_one_eq_orderOfTwoModP, orderOfTwoModP, pow_orderOf_eq_one]

lemma two_pow_mod_p_eq_one_iff_ord_dvd {p n : ℕ} [NeZero p] [NeZero (p ^ 1)] (hp_odd : p % 2 = 1) :
    (2 : ZMod p) ^ n = 1 ↔ ordTwoModPow p 1 hp_odd ∣ n := by
  rw [ordTwoModPow_one_eq_orderOfTwoModP, orderOfTwoModP]
  exact ⟨orderOf_dvd_of_pow_eq_one, fun ⟨q, hq⟩ => by rw [hq, pow_mul, pow_orderOf_eq_one, one_pow]⟩

/-- Principal congruence subgroup `H_1 = {u ∈ (ZMod (p ^ M))ˣ : u ≡ 1 (mod p)}` (`M ≥ 1`), `⊤` at `M = 0`. -/
def h1Subgroup (p M : ℕ) [NeZero (p ^ M)] : Subgroup (ZMod (p ^ M))ˣ :=
  if hM : M = 0 then ⊤ else (Units.map (ZMod.castHom (dvd_pow_self p hM) (ZMod p)).toMonoidHom).ker

lemma mem_h1Subgroup_iff {p M : ℕ} [NeZero (p ^ M)] (hM : 1 ≤ M) (u : (ZMod (p ^ M))ˣ) :
    u ∈ h1Subgroup p M ↔ modPCast hM (u : ZMod (p ^ M)) = 1 := by
  have hne : M ≠ 0 := by omega
  simp only [h1Subgroup, hne, ↓reduceDIte, MonoidHom.mem_ker, Units.ext_iff, Units.val_one]; rfl

/-- Normalised Haar inner product on `h1Subgroup p M`. -/
def h1Inner {p M : ℕ} [NeZero (p ^ M)] (Φ Ψ : h1Subgroup p M → ℂ) : ℂ :=
  ((Fintype.card (h1Subgroup p M) : ℂ)⁻¹) * ∑ h : h1Subgroup p M, Φ h * star (Ψ h)

/-- Normalised Haar squared norm on `h1Subgroup p M`. -/
def h1NormSq {p M : ℕ} [NeZero (p ^ M)] (Φ : h1Subgroup p M → ℂ) : ℝ :=
  (Fintype.card (h1Subgroup p M) : ℝ)⁻¹ * ∑ h : h1Subgroup p M, ‖Φ h‖ ^ 2

lemma h1Inner_self_eq_h1NormSq {p M : ℕ} [NeZero (p ^ M)] (Φ : h1Subgroup p M → ℂ) :
    h1Inner Φ Φ = (h1NormSq Φ : ℂ) := by
  unfold h1Inner h1NormSq; push_cast; congr 1
  exact Finset.sum_congr rfl fun _ _ => by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Primitive subspace `L²_prim(H_1)`: zero mean on every `mod p^{M-1}` fibre (`M ≥ 3`), total mean zero (`M ≤ 2`). -/
def l2PrimH1 (p M : ℕ) [NeZero (p ^ M)] (Phi : h1Subgroup p M → ℂ) : Prop :=
  if _ : 3 ≤ M then
    ∀ h₀ : (ZMod (p ^ (M - 1)))ˣ,
      ∑ u ∈ Finset.univ.filter (fun u : h1Subgroup p M =>
        (ZMod.cast ((u : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) : ZMod (p ^ (M - 1))) = (h₀ : ZMod (p ^ (M - 1)))), Phi u = 0
  else ∑ u : h1Subgroup p M, Phi u = 0

lemma norm_h1Inner_comp_equiv_le {p M : ℕ} [NeZero (p ^ M)]
    (Φ : h1Subgroup p M → ℂ) (ψ : h1Subgroup p M → h1Subgroup p M) (hψ : Function.Bijective ψ) :
    ‖h1Inner (Φ ∘ ψ) Φ‖ ≤ h1NormSq Φ := by
  have hsum_eq : ∑ h : h1Subgroup p M, ‖Φ (ψ h)‖ ^ 2 = ∑ h : h1Subgroup p M, ‖Φ h‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.ofBijective ψ hψ) _ _ (fun _ => rfl)
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (h1Subgroup p M)) (fun h => ‖Φ (ψ h)‖) (fun h => ‖Φ h‖)
  rw [hsum_eq, ← sq] at hsq
  have hcs := le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold h1Inner h1NormSq; rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ => by simp).trans hcs))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-! ## 2. Element `2^{d₁} ∈ H_1`, Coset Parametrisation, and Radial Operator `K_rad` -/

/-- The element `2^{d₁}` viewed inside `h1Subgroup p M`. -/
def twoPowD1H1 (p M : ℕ) [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ M)] (hM : 1 ≤ M) (hp_odd : p % 2 = 1) : h1Subgroup p M :=
  ⟨twoUnit p M hp_odd ^ ordTwoModPow p 1 hp_odd, (mem_h1Subgroup_iff hM _).mpr <| by
    rw [Units.val_pow_eq_pow_val, map_pow, modPCast_twoUnit hM hp_odd, two_pow_ordTwoModPow_one_mod_p hp_odd]⟩

/-- Radial operator `(K_rad ψ)(h) = √p (1 - w) / (1 - w^{d_M}) * ∑_{j < d_M / d₁} w^{j d₁} ψ(2^{j d₁} h)`. -/
def kRadOp (p M : ℕ) [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ M)] (hM : 1 ≤ M) (hp_odd : p % 2 = 1) (w : ℝ)
    (psi : h1Subgroup p M → ℂ) (h : h1Subgroup p M) : ℂ :=
  let d₁ := ordTwoModPow p 1 hp_odd
  let dCod := ordTwoModPow p M hp_odd
  (((Real.sqrt p * (1 - w) / (1 - w ^ dCod)) : ℝ) : ℂ) *
    ∑ j ∈ Finset.range (dCod / d₁), (((w ^ (j * d₁)) : ℝ) : ℂ) * psi (twoPowD1H1 p M hM hp_odd ^ j * h)

/-- Membership in `⟨2⟩ H_1`: `u mod p` lies in `{2^{-s} : 1 ≤ s ≤ d₁}`. -/
def inTwoMulH1 (p M : ℕ) [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ M)] (hM : 1 ≤ M) (hp_odd : p % 2 = 1) (u : (ZMod (p ^ M))ˣ) : Prop :=
  ∃ s ∈ Finset.Icc 1 (ordTwoModPow p 1 hp_odd), modPCast hM (u : ZMod (p ^ M)) = ((2 : ZMod p) ^ s)⁻¹

/-- Inverse-power coset element `2^{-s} * h ∈ (ZMod (p ^ M))ˣ`. -/
def cosetElem (p M : ℕ) [NeZero (p ^ M)] (hp_odd : p % 2 = 1) (s : ℕ) (h : h1Subgroup p M) : (ZMod (p ^ M))ˣ :=
  (twoUnit p M hp_odd ^ s)⁻¹ * (h : (ZMod (p ^ M))ˣ)

lemma modPCast_cosetElem {p M : ℕ} [NeZero p] [NeZero (p ^ M)] (hM : 1 ≤ M) (hp_odd : p % 2 = 1) (s : ℕ) (h : h1Subgroup p M) :
    modPCast hM (cosetElem p M hp_odd s h : ZMod (p ^ M)) = ((2 : ZMod p) ^ s)⁻¹ := by
  have hh : modPCast hM (h.1 : ZMod (p ^ M)) = 1 := (mem_h1Subgroup_iff hM h.1).mp h.2
  have hmul : (2 : ZMod p) ^ s * modPCast hM (((twoUnit p M hp_odd ^ s)⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) = 1 := by
    have h1 : modPCast hM ((twoUnit p M hp_odd ^ s : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) *
        modPCast hM (((twoUnit p M hp_odd ^ s)⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rwa [Units.val_pow_eq_pow_val, map_pow, modPCast_twoUnit hM hp_odd] at h1
  unfold cosetElem
  rw [Units.val_mul, map_mul, hh, mul_one, ← one_mul (modPCast hM _),
    ← ZMod.inv_mul_of_unit _ (isUnit_two_pow_mod_p hp_odd s), mul_assoc, hmul, mul_one]

lemma two_pow_inv_inj_Icc {p : ℕ} [NeZero p] [NeZero (p ^ 1)] (hp_odd : p % 2 = 1)
    {s₁ s₂ : ℕ} (h1 : s₁ ∈ Finset.Icc 1 (ordTwoModPow p 1 hp_odd)) (h2 : s₂ ∈ Finset.Icc 1 (ordTwoModPow p 1 hp_odd))
    (heq : ((2 : ZMod p) ^ s₁)⁻¹ = ((2 : ZMod p) ^ s₂)⁻¹) : s₁ = s₂ := by
  have ⟨hs1a, hs1b⟩ := Finset.mem_Icc.mp h1; have ⟨hs2a, hs2b⟩ := Finset.mem_Icc.mp h2
  have hpow : (2 : ZMod p) ^ s₁ = (2 : ZMod p) ^ s₂ := by
    have hm := congrArg (· * ((2 : ZMod p) ^ s₁ * (2 : ZMod p) ^ s₂)) heq
    have hu1 := ZMod.inv_mul_of_unit _ (isUnit_two_pow_mod_p hp_odd s₁)
    have hu2 := ZMod.inv_mul_of_unit _ (isUnit_two_pow_mod_p hp_odd s₂)
    calc (2 : ZMod p) ^ s₁ = ((2 : ZMod p) ^ s₂)⁻¹ * ((2 : ZMod p) ^ s₁ * (2 : ZMod p) ^ s₂) := by rw [mul_left_comm, hu2, mul_one]
      _ = ((2 : ZMod p) ^ s₁)⁻¹ * ((2 : ZMod p) ^ s₁ * (2 : ZMod p) ^ s₂) := hm.symm
      _ = (2 : ZMod p) ^ s₂ := by rw [← mul_assoc, hu1, one_mul]
  have hdvd : ∀ {a b : ℕ}, a ≤ b → b - a < ordTwoModPow p 1 hp_odd → (2 : ZMod p) ^ a = (2 : ZMod p) ^ b → a = b :=
    fun {a b} hab hlt hp_eq => by
      by_contra hne
      have h1p : (2 : ZMod p) ^ (b - a) = 1 := (isUnit_two_pow_mod_p hp_odd a).mul_left_cancel
        (by rw [← pow_add, Nat.add_sub_of_le hab, mul_one, hp_eq])
      exact absurd (Nat.le_of_dvd (by omega) ((two_pow_mod_p_eq_one_iff_ord_dvd hp_odd).mp h1p)) (not_le_of_gt hlt)
  rcases le_total s₁ s₂ with hle | hle
  · exact hdvd hle (by omega) hpow
  · exact (hdvd hle (by omega) hpow.symm).symm

lemma cosetElem_injective {p M : ℕ} [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ M)] (hM : 1 ≤ M) (hp_odd : p % 2 = 1)
    {s₁ s₂ : ℕ} (hs1 : s₁ ∈ Finset.Icc 1 (ordTwoModPow p 1 hp_odd)) (hs2 : s₂ ∈ Finset.Icc 1 (ordTwoModPow p 1 hp_odd))
    {h₁ h₂ : h1Subgroup p M} (heq : cosetElem p M hp_odd s₁ h₁ = cosetElem p M hp_odd s₂ h₂) : s₁ = s₂ ∧ h₁ = h₂ := by
  have hs : s₁ = s₂ := two_pow_inv_inj_Icc hp_odd hs1 hs2 <| by
    have := congrArg (fun u : (ZMod (p ^ M))ˣ => modPCast hM (u : ZMod (p ^ M))) heq
    rwa [modPCast_cosetElem hM hp_odd, modPCast_cosetElem hM hp_odd] at this
  subst hs; exact ⟨rfl, Subtype.ext (mul_left_cancel heq)⟩

lemma exists_cosetElem_of_inTwoMulH1 {p M : ℕ} [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ M)] (hM : 1 ≤ M) (hp_odd : p % 2 = 1)
    {u : (ZMod (p ^ M))ˣ} (hu : inTwoMulH1 p M hM hp_odd u) :
    ∃ s ∈ Finset.Icc 1 (ordTwoModPow p 1 hp_odd), ∃ h : h1Subgroup p M, cosetElem p M hp_odd s h = u := by
  obtain ⟨s, hs, hcast⟩ := hu
  refine ⟨s, hs, ⟨twoUnit p M hp_odd ^ s * u, (mem_h1Subgroup_iff hM _).mpr ?_⟩, by simp [cosetElem]⟩
  rw [Units.val_mul, map_mul, Units.val_pow_eq_pow_val, map_pow, modPCast_twoUnit hM hp_odd, hcast,
    ZMod.mul_inv_of_unit _ (isUnit_two_pow_mod_p hp_odd s)]

private lemma modPCast_ecEmbed_one {p m : ℕ} [NeZero p] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (hp : p.Prime) (hc1 : ¬ ((p : ℤ) ∣ 1)) (y : (ZMod (p ^ m))ˣ) :
    modPCast (Nat.succ_pos m) ((ecEmbed p 1 m hp hc1 y : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1))) = 1 := by
  rw [ecEmbed_val]; push_cast; simp

private lemma twoUnit_pow_cosetElem_mul {p M : ℕ} [NeZero (p ^ M)] (hp_odd : p % 2 = 1)
    {n s : ℕ} (hle : s ≤ n) (h : h1Subgroup p M) :
    twoUnit p M hp_odd ^ n * cosetElem p M hp_odd s h = twoUnit p M hp_odd ^ (n - s) * h.1 := by
  dsimp only [cosetElem]
  rw [show n = (n - s) + s by omega, pow_add, mul_assoc, ← mul_assoc _ _ h.1, mul_inv_cancel, one_mul]; congr 2; omega

private lemma ecOp_two_pow_eq_zero_of_not_dvd {p m k : ℕ} [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc1 : ¬ ((p : ℤ) ∣ 1)) (f : (ZMod (p ^ m))ˣ → ℂ)
    (h : h1Subgroup p (m + 1)) (hnd : ¬ ordTwoModPow p 1 hp_odd ∣ k) :
    ecOp p 1 m hp hc1 f (twoUnit p (m + 1) hp_odd ^ k * h.1) = 0 := by
  refine ecOp_eq_zero_of_not_mem hp hc1 f fun hmem => ?_
  rcases Finset.mem_image.mp hmem with ⟨y, _, hy⟩
  have hh : modPCast (Nat.succ_pos m) (h.1 : ZMod (p ^ (m + 1))) = 1 := (mem_h1Subgroup_iff (Nat.succ_pos m) h.1).mp h.2
  have hc := modPCast_ecEmbed_one hp hc1 y
  rw [hy, Units.val_mul, map_mul, Units.val_pow_eq_pow_val, map_pow, modPCast_twoUnit (Nat.succ_pos m) hp_odd, hh, mul_one] at hc
  exact hnd ((two_pow_mod_p_eq_one_iff_ord_dvd hp_odd).mp hc)

/-! ## 3. Support Vanishing, Rank-1 Tensor Factorisation, and `K_rad ∘ E_1 ∈ L²_prim(H_1)` -/

/-- **Support vanishing outside `⟨2⟩ H_1`:** for `c = 1`, `K_p f` vanishes at every unit outside `⟨2⟩ H_1`. -/
theorem kpOp_eq_zero_outside_two_mul_h1 {p m : ℕ} [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc1 : ¬ ((p : ℤ) ∣ 1)) (w : ℝ) (f : (ZMod (p ^ m))ˣ → ℂ)
    {u : (ZMod (p ^ (m + 1)))ˣ} (hu : ¬ inTwoMulH1 p (m + 1) (Nat.succ_pos m) hp_odd u) :
    kpOp p 1 m hp hp_odd hc1 w f u = 0 := by
  unfold kpOp mwOp; dsimp only; rw [Finset.sum_eq_zero, mul_zero]; intro n _
  suffices ecOp p 1 m hp hc1 f (twoUnit p (m + 1) hp_odd ^ (n + 1) * u) = 0 by rw [this, mul_zero]
  refine ecOp_eq_zero_of_not_mem hp hc1 f fun hmem => ?_
  rcases Finset.mem_image.mp hmem with ⟨y, _, hy⟩
  set d₁ := ordTwoModPow p 1 hp_odd
  set s := (n + 1) % d₁ + if (n + 1) % d₁ = 0 then d₁ else 0
  have hs_mem : s ∈ Finset.Icc 1 d₁ := Finset.mem_Icc.mpr <| by
    have hlt : (n + 1) % d₁ < d₁ := Nat.mod_lt (n + 1) (ordTwoModPow_pos p 1 hp_odd)
    dsimp only [s]; split_ifs <;> omega
  have hmul : (2 : ZMod p) ^ (n + 1) * modPCast (Nat.succ_pos m) (u : ZMod (p ^ (m + 1))) = 1 := by
    have hc := modPCast_ecEmbed_one hp hc1 y
    rwa [hy, Units.val_mul, map_mul, Units.val_pow_eq_pow_val, map_pow, modPCast_twoUnit (Nat.succ_pos m) hp_odd] at hc
  have h2s : (2 : ZMod p) ^ s = (2 : ZMod p) ^ (n + 1) := by
    have hmod : (2 : ZMod p) ^ (n + 1) = (2 : ZMod p) ^ ((n + 1) % d₁) := by
      conv_lhs => rw [← Nat.div_add_mod (n + 1) d₁]
      rw [pow_add, pow_mul, two_pow_ordTwoModPow_one_mod_p hp_odd, one_pow, one_mul]
    rw [hmod]; dsimp only [s]; split_ifs with h0
    · rw [h0, zero_add, pow_zero, two_pow_ordTwoModPow_one_mod_p hp_odd]
    · rw [add_zero]
  exact hu ⟨s, hs_mem, by
    rw [← one_mul (modPCast _ _), ← ZMod.inv_mul_of_unit _ (isUnit_two_pow_mod_p hp_odd s), mul_assoc, h2s, hmul, mul_one]⟩

/-- **Exact coset-slice identification:** `(K_p f)(2^{-1} h) = (K_rad (E_1 f))(h)` for all `h ∈ H_1`. -/
theorem kpOp_coset_slice_eq_kRadOp_ec {p m : ℕ} [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc1 : ¬ ((p : ℤ) ∣ 1)) (w : ℝ) (f : (ZMod (p ^ m))ˣ → ℂ)
    (h : h1Subgroup p (m + 1)) :
    kpOp p 1 m hp hp_odd hc1 w f (cosetElem p (m + 1) hp_odd 1 h) =
      kRadOp p (m + 1) (Nat.succ_pos m) hp_odd w (fun u => ecOp p 1 m hp hc1 f u.1) h := by
  set d₁ := ordTwoModPow p 1 hp_odd; set dCod := ordTwoModPow p (m + 1) hp_odd
  have hd1_pos : 0 < d₁ := ordTwoModPow_pos p 1 hp_odd
  have hqd : (dCod / d₁) * d₁ = dCod := Nat.div_mul_cancel (ordTwoModPow_one_dvd_succ hp_odd)
  unfold kpOp mwOp kRadOp; dsimp only; congr 1
  simp_rw [show ∀ n, twoUnit p (m + 1) hp_odd ^ (n + 1) * cosetElem p (m + 1) hp_odd 1 h =
      twoUnit p (m + 1) hp_odd ^ n * h.1 from fun n => by simpa using twoUnit_pow_cosetElem_mul hp_odd (Nat.succ_pos n) h]
  rw [← Finset.sum_filter_of_ne (p := fun n => d₁ ∣ n) (fun n _ hne => by
    by_contra hnd; exact hne (by rw [ecOp_two_pow_eq_zero_of_not_dvd hp hp_odd hc1 f h hnd, mul_zero]))]
  refine Finset.sum_nbij' (fun n => n / d₁) (fun j => j * d₁)
    (fun n hn => Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by have := Finset.mem_range.mp (Finset.mem_filter.mp hn).1; nlinarith)))
    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; nlinarith), dvd_mul_left d₁ j⟩)
    (fun n hn => Nat.div_mul_cancel (Finset.mem_filter.mp hn).2) (fun j _ => Nat.mul_div_cancel j hd1_pos)
    (fun n hn => by
      have hdiv : n / d₁ * d₁ = n := Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
      congr 1
      · change (((w ^ n : ℝ) : ℂ)) = (((w ^ (n / d₁ * d₁) : ℝ) : ℂ)); rw [hdiv]
      · refine congrArg (ecOp p 1 m hp hc1 f) ?_
        rw [Subgroup.coe_mul, Subgroup.coe_pow, twoPowD1H1, ← pow_mul, mul_comm d₁ (n / d₁), hdiv])

/-- **Exact `H_1`-coset rank-1 tensor factorisation:** `(K_p f)(2^{-s} h) = w^{s-1} (K_rad (E_1 f))(h)` for `1 ≤ s ≤ d₁`. -/
theorem kpOp_coset_rank1_tensor_factorisation {p m : ℕ} [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc1 : ¬ ((p : ℤ) ∣ 1)) (w : ℝ) (f : (ZMod (p ^ m))ˣ → ℂ)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 (ordTwoModPow p 1 hp_odd)) (h : h1Subgroup p (m + 1)) :
    kpOp p 1 m hp hp_odd hc1 w f (cosetElem p (m + 1) hp_odd s h) =
      ((w ^ (s - 1) : ℝ) : ℂ) * kRadOp p (m + 1) (Nat.succ_pos m) hp_odd w (fun u => ecOp p 1 m hp hc1 f u.1) h := by
  set d₁ := ordTwoModPow p 1 hp_odd; set dCod := ordTwoModPow p (m + 1) hp_odd
  have hstep : ∀ t, 1 ≤ t → t < d₁ →
      kpOp p 1 m hp hp_odd hc1 w f (cosetElem p (m + 1) hp_odd (t + 1) h) =
        (w : ℂ) * kpOp p 1 m hp hp_odd hc1 w f (cosetElem p (m + 1) hp_odd t h) := by
    intro t ht1 htd
    have hmul_u : ∀ n, twoUnit p (m + 1) hp_odd ^ (n + 1) * cosetElem p (m + 1) hp_odd (t + 1) h =
        twoUnit p (m + 1) hp_odd ^ n * cosetElem p (m + 1) hp_odd t h := fun n => by dsimp only [cosetElem]; group
    have hzero_end : ∀ k, k = 0 ∨ k = dCod →
        ecOp p 1 m hp hc1 f (twoUnit p (m + 1) hp_odd ^ k * cosetElem p (m + 1) hp_odd t h) = 0 := by
      intro k hk; refine ecOp_eq_zero_of_not_mem hp hc1 f fun hmem => ?_
      rcases Finset.mem_image.mp hmem with ⟨y, _, hy⟩
      have hc := modPCast_ecEmbed_one hp hc1 y
      rw [hy, Units.val_mul, map_mul, Units.val_pow_eq_pow_val, map_pow,
        modPCast_twoUnit (Nat.succ_pos m) hp_odd, modPCast_cosetElem (Nat.succ_pos m) hp_odd] at hc
      have h2k : (2 : ZMod p) ^ k = 1 := hk.elim (fun h0 => by rw [h0, pow_zero]) fun hd => by
        rw [hd]; exact (two_pow_mod_p_eq_one_iff_ord_dvd hp_odd).mpr (ordTwoModPow_one_dvd_succ hp_odd)
      rw [h2k, one_mul] at hc
      have h2t : (2 : ZMod p) ^ t = 1 := by
        simpa [ZMod.mul_inv_of_unit _ (isUnit_two_pow_mod_p hp_odd t)] using (congrArg ((2 : ZMod p) ^ t * ·) hc).symm
      exact absurd (Nat.le_of_dvd (by omega) ((two_pow_mod_p_eq_one_iff_ord_dvd hp_odd).mp h2t)) (not_le_of_gt htd)
    unfold kpOp mwOp; dsimp only; rw [mul_left_comm (w : ℂ)]; congr 1; simp_rw [hmul_u]
    have hL := Finset.sum_range_succ' (fun n => (((w ^ n : ℝ) : ℂ)) *
      ecOp p 1 m hp hc1 f (twoUnit p (m + 1) hp_odd ^ n * cosetElem p (m + 1) hp_odd t h)) dCod
    have hR := Finset.sum_range_succ (fun n => (((w ^ n : ℝ) : ℂ)) *
      ecOp p 1 m hp hc1 f (twoUnit p (m + 1) hp_odd ^ n * cosetElem p (m + 1) hp_odd t h)) dCod
    rw [hzero_end 0 (Or.inl rfl), mul_zero, add_zero] at hL
    rw [hzero_end dCod (Or.inr rfl), mul_zero, add_zero] at hR
    rw [← hL.symm.trans hR, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [pow_succ, Complex.ofReal_mul]; ring
  obtain ⟨hs1, hs_le⟩ := Finset.mem_Icc.mp hs
  induction s with
  | zero => omega
  | succ t ih =>
    by_cases ht0 : t = 0
    · subst ht0; simpa using kpOp_coset_slice_eq_kRadOp_ec hp hp_odd hc1 w f h
    · rw [hstep t (by omega) (by omega), ih (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) (by omega)]
      simp only [Nat.add_sub_cancel]
      have hw : (w : ℂ) * ((w ^ (t - 1) : ℝ) : ℂ) = ((w ^ t : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1
        conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ t)]
        rw [pow_succ, mul_comm]
      rw [← mul_assoc, hw]

private lemma cast_ecEmbed_one_eq_iff {p m : ℕ} [NeZero p] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (hp : p.Prime) (hm : 1 ≤ m) (hc1 : ¬ ((p : ℤ) ∣ 1)) (y : (ZMod (p ^ m))ˣ) (y₀ : (ZMod (p ^ (m - 1)))ˣ) :
    (ZMod.cast ((ecEmbed p 1 m hp hc1 y : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1))) : ZMod (p ^ m)) =
      ((1 + (p : ℤ) * (y₀.val.val : ℤ) : ℤ) : ZMod (p ^ m)) ↔
    (ZMod.cast (y : ZMod (p ^ m)) : ZMod (p ^ (m - 1))) = (y₀ : ZMod (p ^ (m - 1))) := by
  have hsp : ((p ^ m : ℕ) : ℤ) = (p : ℤ) * ((p ^ (m - 1) : ℕ) : ℤ) := by rw [pow_split_succ hm]; push_cast; rfl
  have hdiff : (((1 + (p : ℤ) * y.val.val) - (1 + (p : ℤ) * y₀.val.val) : ℤ) : ZMod (p ^ m)) = 0 ↔
      (((y.val.val : ℤ) - y₀.val.val : ℤ) : ZMod (p ^ (m - 1))) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd, hsp]
    exact ⟨fun ⟨q, hq⟩ => ⟨q, mul_left_cancel₀ (by exact_mod_cast hp.pos.ne' : (p : ℤ) ≠ 0) (by linarith)⟩,
      fun ⟨q, hq⟩ => ⟨q, by linear_combination (p : ℤ) * hq⟩⟩
  have hcast_eq : (ZMod.cast ((ecEmbed p 1 m hp hc1 y : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1))) : ZMod (p ^ m)) =
      ((1 + (p : ℤ) * (y.val.val : ℤ) : ℤ) : ZMod (p ^ m)) := by
    rw [ecEmbed_val]
    exact (ZMod.castHom_apply (h := pow_dvd_pow p (Nat.le_succ m)) (R := ZMod (p ^ m)) _).symm.trans
      (map_intCast (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))) _)
  rw [hcast_eq, ← sub_eq_zero, ← Int.cast_sub, hdiff, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    ZMod.natCast_zmod_val, ← ZMod.cast_eq_val y.val, sub_eq_zero]

/-- **Primitivity preservation:** for every `f ∈ V_m` (`m ≥ 1`), `K_rad (E_1 f) ∈ L²_prim(H_1)`. -/
theorem kRadOp_ec_mem_l2PrimH1 {p m : ℕ} [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc1 : ¬ ((p : ℤ) ∣ 1)) (hm : 1 ≤ m) (w : ℝ)
    {f : (ZMod (p ^ m))ˣ → ℂ} (hf : inVM p m f) :
    l2PrimH1 p (m + 1) (kRadOp p (m + 1) (Nat.succ_pos m) hp_odd w (fun u => ecOp p 1 m hp hc1 f u.1)) := by
  unfold l2PrimH1 kRadOp; dsimp only
  by_cases h3 : 3 ≤ m + 1
  · simp only [h3, ↓reduceDIte]
    have hm2 : 2 ≤ m := by omega
    have : NeZero (p ^ (m - 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
    have hf' : ∀ y₀ : (ZMod (p ^ (m - 1)))ˣ, ∑ y ∈ Finset.univ.filter (fun y : (ZMod (p ^ m))ˣ =>
        (ZMod.cast (y : ZMod (p ^ m)) : ZMod (p ^ (m - 1))) = (y₀ : ZMod (p ^ (m - 1)))), f y = 0 := by simpa [inVM, hm2] using hf
    change ∀ h₀ : (ZMod (p ^ m))ˣ, ∑ u ∈ Finset.univ.filter (fun u : h1Subgroup p (m + 1) =>
        (ZMod.cast (u.1 : ZMod (p ^ (m + 1))) : ZMod (p ^ m)) = (h₀ : ZMod (p ^ m))), _ = 0
    intro h₀; rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_eq_zero (fun j _ => by
      rw [← Finset.mul_sum]
      set t := twoPowD1H1 p (m + 1) (Nat.succ_pos m) hp_odd ^ j
      let ch : ZMod (p ^ (m + 1)) →+* ZMod (p ^ m) := ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
      let t0 : (ZMod (p ^ m))ˣ := Units.map ch.toMonoidHom t.1
      have hre : ∑ u ∈ Finset.univ.filter (fun u : h1Subgroup p (m + 1) => ch u.1 = (h₀ : ZMod (p ^ m))), ecOp p 1 m hp hc1 f (t * u).1 =
          ∑ v ∈ Finset.univ.filter (fun v : h1Subgroup p (m + 1) => ch v.1 = ((t0 * h₀ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))),
            ecOp p 1 m hp hc1 f v.1 :=
        Finset.sum_nbij' (fun u => t * u) (fun v => t⁻¹ * v)
          (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Subgroup.coe_mul, Units.val_mul, map_mul, (Finset.mem_filter.mp hu).2, Units.val_mul]; rfl⟩)
          (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Subgroup.coe_mul, Units.val_mul, map_mul, (Finset.mem_filter.mp hv).2, Units.val_mul, ← mul_assoc,
              show ch ((t⁻¹ : h1Subgroup p (m + 1)).1 : (ZMod (p ^ (m + 1)))ˣ) * (t0 : ZMod (p ^ m)) = 1 by
                change ch _ * ch _ = 1; rw [← map_mul, ← Units.val_mul,
                  show ((t⁻¹ : h1Subgroup p (m + 1)).1 : (ZMod (p ^ (m + 1)))ˣ) * t.1 = 1 by
                    rw [← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one], Units.val_one, map_one], one_mul]⟩)
          (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => rfl)
      have hfeq : Finset.univ.filter (fun u : h1Subgroup p (m + 1) =>
            (ZMod.cast (u.1 : ZMod (p ^ (m + 1))) : ZMod (p ^ m)) = (h₀ : ZMod (p ^ m))) =
          Finset.univ.filter (fun u : h1Subgroup p (m + 1) => ch u.1 = (h₀ : ZMod (p ^ m))) := by
        ext u; rw [Finset.mem_filter, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, ch, ZMod.castHom_apply]
      rw [hfeq, hre]; set target := t0 * h₀
      suffices ∑ v ∈ Finset.univ.filter (fun v : h1Subgroup p (m + 1) => ch v.1 = (target : ZMod (p ^ m))),
          ecOp p 1 m hp hc1 f v.1 = 0 by rw [this, mul_zero]
      by_cases hmem : ∃ y₀ : (ZMod (p ^ (m - 1)))ˣ, (target : ZMod (p ^ m)) = ((1 + (p : ℤ) * (y₀.val.val : ℤ) : ℤ) : ZMod (p ^ m))
      · obtain ⟨y₀, hy₀⟩ := hmem
        have hsupp := Finset.sum_subset (s₁ := (Finset.univ.filter (fun y : (ZMod (p ^ m))ˣ =>
            (ZMod.cast (y : ZMod (p ^ m)) : ZMod (p ^ (m - 1))) = (y₀ : ZMod (p ^ (m - 1))))).image
            (fun y => (⟨ecEmbed p 1 m hp hc1 y, (mem_h1Subgroup_iff (Nat.succ_pos m) _).mpr (modPCast_ecEmbed_one hp hc1 y)⟩ :
              h1Subgroup p (m + 1))))
          (s₂ := Finset.univ.filter (fun v : h1Subgroup p (m + 1) => ch v.1 = (target : ZMod (p ^ m))))
          (fun v hv => by
            rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ZMod.castHom_apply _).trans <|
              hy₀ ▸ (cast_ecEmbed_one_eq_iff hp hm hc1 y y₀).mpr (Finset.mem_filter.mp hy).2⟩)
          (fun v hv hnot => ecOp_eq_zero_of_not_mem hp hc1 f fun him => by
            rcases Finset.mem_image.mp him with ⟨y, _, hy⟩
            exact hnot (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (cast_ecEmbed_one_eq_iff hp hm hc1 y y₀).mp (by
                rw [hy, ← ZMod.castHom_apply (h := pow_dvd_pow p (Nat.le_succ m)) (R := ZMod (p ^ m)),
                  (Finset.mem_filter.mp hv).2, hy₀])⟩, Subtype.ext hy⟩))
        rw [← hsupp, Finset.sum_image (fun _ _ _ _ h => ecEmbed_injective hp hc1 (congrArg Subtype.val h))]
        simp_rw [ecOp_apply_embed]; rw [← Finset.mul_sum, hf' y₀, mul_zero]
      · refine Finset.sum_eq_zero fun v hv => ecOp_eq_zero_of_not_mem hp hc1 f fun him => ?_
        rcases Finset.mem_image.mp him with ⟨y, _, hy⟩
        let y₀ : (ZMod (p ^ (m - 1)))ˣ := Units.map (ZMod.castHom (pow_dvd_pow p (Nat.sub_le m 1)) (ZMod (p ^ (m - 1)))).toMonoidHom y
        exact hmem ⟨y₀, (Finset.mem_filter.mp hv).2.symm.trans <| (ZMod.castHom_apply _).trans
          (hy ▸ (cast_ecEmbed_one_eq_iff hp hm hc1 y y₀).mpr
            (ZMod.castHom_apply (h := pow_dvd_pow p (Nat.sub_le m 1)) (R := ZMod (p ^ (m - 1))) y.val).symm)⟩), mul_zero]
  · simp only [h3, ↓reduceDIte]
    have hf' : ∑ y : (ZMod (p ^ m))ˣ, f y = 0 := by simpa [inVM, show ¬ 2 ≤ m by omega] using hf
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_eq_zero (fun j _ => by
      rw [← Finset.mul_sum]
      have htr : ∑ u : h1Subgroup p (m + 1), ecOp p 1 m hp hc1 f (twoPowD1H1 p (m + 1) (Nat.succ_pos m) hp_odd ^ j * u).1 =
          ∑ v : h1Subgroup p (m + 1), ecOp p 1 m hp hc1 f v.1 :=
        Fintype.sum_equiv (Equiv.mulLeft (twoPowD1H1 p (m + 1) (Nat.succ_pos m) hp_odd ^ j))
          (fun u => ecOp p 1 m hp hc1 f (twoPowD1H1 p (m + 1) (Nat.succ_pos m) hp_odd ^ j * u).1)
          (fun v => ecOp p 1 m hp hc1 f v.1) (fun _ => rfl)
      rw [htr]
      have hsupp := Finset.sum_subset (s₁ := Finset.univ.image (fun y : (ZMod (p ^ m))ˣ =>
          (⟨ecEmbed p 1 m hp hc1 y, (mem_h1Subgroup_iff (Nat.succ_pos m) _).mpr (modPCast_ecEmbed_one hp hc1 y)⟩ :
            h1Subgroup p (m + 1)))) (s₂ := Finset.univ) (Finset.subset_univ _)
        (fun v _ hnot => ecOp_eq_zero_of_not_mem hp hc1 f fun him => by
          rcases Finset.mem_image.mp him with ⟨y, _, hy⟩
          exact hnot (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, Subtype.ext hy⟩))
      rw [← hsupp, Finset.sum_image (fun _ _ _ _ h => ecEmbed_injective hp hc1 (congrArg Subtype.val h))]
      simp_rw [ecOp_apply_embed]; rw [← Finset.mul_sum, hf', mul_zero, mul_zero]), mul_zero]

/-! ## 4. Active Coset Set, Möbius Dilations, `G_0` Elimination, and `η_M ≤ B_coset` -/

/-- Reduced shift quotient `κ_r = ((2^{r d₁} - 1) / p) mod p`. -/
def kappaRModP (p r : ℕ) [NeZero (p ^ 1)] (hp_odd : p % 2 = 1) : ZMod p :=
  (((2 ^ (r * ordTwoModPow p 1 hp_odd) - 1) / p : ℕ) : ZMod p)

/-- Active coset indices `S_r = {s ∈ [1, d₁] : ∃ σ ∈ [1, d₁], 2^{-s} + κ_r = 2^{-σ} in ZMod p}`. -/
def cosetActiveSet (p r : ℕ) [NeZero p] [NeZero (p ^ 1)] (hp_odd : p % 2 = 1) : Finset ℕ :=
  let d₁ := ordTwoModPow p 1 hp_odd
  (Finset.Icc 1 d₁).filter fun s => ∃ σ ∈ Finset.Icc 1 d₁, ((2 : ZMod p) ^ s)⁻¹ + kappaRModP p r hp_odd = ((2 : ZMod p) ^ σ)⁻¹

lemma mem_cosetActiveSet_iff {p r s : ℕ} [NeZero p] [NeZero (p ^ 1)] (hp_odd : p % 2 = 1) :
    s ∈ cosetActiveSet p r hp_odd ↔ s ∈ Finset.Icc 1 (ordTwoModPow p 1 hp_odd) ∧
      ∃ σ ∈ Finset.Icc 1 (ordTwoModPow p 1 hp_odd), ((2 : ZMod p) ^ s)⁻¹ + kappaRModP p r hp_odd = ((2 : ZMod p) ^ σ)⁻¹ := by
  simp [cosetActiveSet]

/-- Unique image index `σ_r(s) ∈ [1, d₁]` for `s ∈ cosetActiveSet p r hp_odd`. -/
def sigmaCoset (p r s : ℕ) [NeZero p] [NeZero (p ^ 1)] (hp_odd : p % 2 = 1) : ℕ :=
  let d₁ := ordTwoModPow p 1 hp_odd
  if h : ∃ σ ∈ Finset.Icc 1 d₁, ((2 : ZMod p) ^ s)⁻¹ + kappaRModP p r hp_odd = ((2 : ZMod p) ^ σ)⁻¹
  then Classical.choose h else 0

lemma sigmaCoset_spec {p r s : ℕ} [NeZero p] [NeZero (p ^ 1)] (hp_odd : p % 2 = 1) (hs : s ∈ cosetActiveSet p r hp_odd) :
    sigmaCoset p r s hp_odd ∈ Finset.Icc 1 (ordTwoModPow p 1 hp_odd) ∧
      ((2 : ZMod p) ^ s)⁻¹ + kappaRModP p r hp_odd = ((2 : ZMod p) ^ sigmaCoset p r s hp_odd)⁻¹ := by
  have hex := ((mem_cosetActiveSet_iff hp_odd).mp hs).2
  simpa only [sigmaCoset, hex, ↓reduceDIte] using Classical.choose_spec hex

lemma sigmaCoset_eq_of_mem {p r s σ : ℕ} [NeZero p] [NeZero (p ^ 1)] (hp_odd : p % 2 = 1)
    (hσ : σ ∈ Finset.Icc 1 (ordTwoModPow p 1 hp_odd))
    (heq : ((2 : ZMod p) ^ s)⁻¹ + kappaRModP p r hp_odd = ((2 : ZMod p) ^ σ)⁻¹) : sigmaCoset p r s hp_odd = σ := by
  have hex : ∃ τ ∈ Finset.Icc 1 (ordTwoModPow p 1 hp_odd), ((2 : ZMod p) ^ s)⁻¹ + kappaRModP p r hp_odd = ((2 : ZMod p) ^ τ)⁻¹ :=
    ⟨σ, hσ, heq⟩
  have hsp : sigmaCoset p r s hp_odd ∈ Finset.Icc 1 (ordTwoModPow p 1 hp_odd) ∧
      ((2 : ZMod p) ^ s)⁻¹ + kappaRModP p r hp_odd = ((2 : ZMod p) ^ sigmaCoset p r s hp_odd)⁻¹ := by
    simpa only [sigmaCoset, hex, ↓reduceDIte] using Classical.choose_spec hex
  exact two_pow_inv_inj_Icc hp_odd hsp.1 hσ (hsp.2.symm.trans heq)

/-- Exact coset weight coefficient `c_{p,w,r}(s) = w^{(s-1)+(σ_r(s)-1)} / ∑_{j=1}^{d₁} w^{2(j-1)}`. -/
def cosetWeightCoeff (p r s : ℕ) [NeZero p] [NeZero (p ^ 1)] (hp_odd : p % 2 = 1) (w : ℝ) : ℝ :=
  if s ∈ cosetActiveSet p r hp_odd then
    w ^ ((s - 1) + (sigmaCoset p r s hp_odd - 1)) / ∑ j ∈ Finset.Icc 1 (ordTwoModPow p 1 hp_odd), w ^ (2 * (j - 1))
  else 0

lemma cosetWeightCoeff_nonneg {p r s : ℕ} [NeZero p] [NeZero (p ^ 1)] (hp_odd : p % 2 = 1) {w : ℝ} (hw0 : 0 < w) :
    0 ≤ cosetWeightCoeff p r s hp_odd w := by
  unfold cosetWeightCoeff; split_ifs
  · exact div_nonneg (pow_nonneg hw0.le _) (Finset.sum_nonneg fun _ _ => pow_nonneg hw0.le _)
  · exact le_rfl

/-- Exact coset operator-norm envelope `B_coset(p, r, w) = ∑_{s ∈ S_r} c_{p,w,r}(s)`. -/
def bCoset (p r : ℕ) [NeZero p] [NeZero (p ^ 1)] (hp_odd : p % 2 = 1) (w : ℝ) : ℝ :=
  ∑ s ∈ cosetActiveSet p r hp_odd, cosetWeightCoeff p r s hp_odd w

/-- Möbius dilation modulo `p`: `λ_{r,s} = 2^{-s} * (2^{-s} + κ_r)⁻¹` in `ZMod p`. -/
def mobiusDilationModP (p r s : ℕ) [NeZero p] [NeZero (p ^ 1)] (hp_odd : p % 2 = 1) : ZMod p :=
  ((2 : ZMod p) ^ s)⁻¹ * (((2 : ZMod p) ^ s)⁻¹ + kappaRModP p r hp_odd)⁻¹

/-- **Möbius dilation lies in `𝔽_pˣ \ {1}`** whenever `κ_r ≠ 0 (mod p)`. -/
theorem mobiusDilationModP_mem_units_ne_one {p r s : ℕ} [NeZero p] [NeZero (p ^ 1)]
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hκ : kappaRModP p r hp_odd ≠ 0) (hs : s ∈ cosetActiveSet p r hp_odd) :
    IsUnit (mobiusDilationModP p r s hp_odd) ∧ mobiusDilationModP p r s hp_odd ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := (show IsUnit (2 : ZMod p) by simpa [pow_one] using isUnit_two_pow_mod_p hp_odd 1).ne_zero
  have hden : ((2 : ZMod p) ^ s)⁻¹ + kappaRModP p r hp_odd ≠ 0 := by
    rw [(sigmaCoset_spec hp_odd hs).2]; exact inv_ne_zero (pow_ne_zero _ h2ne)
  refine ⟨isUnit_iff_ne_zero.mpr (mul_ne_zero (inv_ne_zero (pow_ne_zero s h2ne)) (inv_ne_zero hden)), ?_⟩
  intro heq; have hm := congrArg (· * (((2 : ZMod p) ^ s)⁻¹ + kappaRModP p r hp_odd)) heq
  unfold mobiusDilationModP at hm; rw [mul_assoc, inv_mul_cancel₀ hden, mul_one, one_mul] at hm
  exact hκ (by linear_combination -hm)

/-- **Möbius dilations are pairwise distinct on `cosetActiveSet`** whenever `κ_r ≠ 0 (mod p)`. -/
theorem mobiusDilationModP_injective_on_active {p r : ℕ} [NeZero p] [NeZero (p ^ 1)]
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hκ : kappaRModP p r hp_odd ≠ 0)
    {s₁ s₂ : ℕ} (hs1 : s₁ ∈ cosetActiveSet p r hp_odd) (hs2 : s₂ ∈ cosetActiveSet p r hp_odd)
    (heq : mobiusDilationModP p r s₁ hp_odd = mobiusDilationModP p r s₂ hp_odd) : s₁ = s₂ := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := (show IsUnit (2 : ZMod p) by simpa [pow_one] using isUnit_two_pow_mod_p hp_odd 1).ne_zero
  set a := ((2 : ZMod p) ^ s₁)⁻¹; set b := ((2 : ZMod p) ^ s₂)⁻¹; set κ := kappaRModP p r hp_odd
  have ha : a + κ ≠ 0 := by rw [(sigmaCoset_spec hp_odd hs1).2]; exact inv_ne_zero (pow_ne_zero _ h2ne)
  have hb : b + κ ≠ 0 := by rw [(sigmaCoset_spec hp_odd hs2).2]; exact inv_ne_zero (pow_ne_zero _ h2ne)
  have hcross : a * (b + κ) = b * (a + κ) := by
    have hm := congrArg (· * ((a + κ) * (b + κ))) heq; unfold mobiusDilationModP at hm
    calc a * (b + κ) = a * (a + κ)⁻¹ * ((a + κ) * (b + κ)) := by rw [mul_assoc, ← mul_assoc (a + κ)⁻¹, inv_mul_cancel₀ ha, one_mul]
      _ = b * (b + κ)⁻¹ * ((a + κ) * (b + κ)) := hm
      _ = b * (a + κ) := by rw [mul_comm (a + κ) (b + κ), mul_assoc, ← mul_assoc (b + κ)⁻¹, inv_mul_cancel₀ hb, one_mul]
  exact two_pow_inv_inj_Icc hp_odd ((mem_cosetActiveSet_iff hp_odd).mp hs1).1 ((mem_cosetActiveSet_iff hp_odd).mp hs2).1
    (mul_right_cancel₀ hκ (by linear_combination hcross))

private lemma modPCast_shiftArg_coset {p M r s : ℕ} [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ M)]
    (hM : 1 ≤ M) (hp_odd : p % 2 = 1) (h : h1Subgroup p M) :
    modPCast hM (shiftArg p 1 M (r * ordTwoModPow p 1 hp_odd) (cosetElem p M hp_odd s h)) =
      ((2 : ZMod p) ^ s)⁻¹ + kappaRModP p r hp_odd := by
  unfold shiftArg shiftQuot kappaRModP
  rw [map_add, map_mul, map_mul, map_pow, Int.cast_one, map_one, mul_one, modPCast_two hM, modPCast_cosetElem hM hp_odd, map_natCast,
    show (2 : ZMod p) ^ (r * ordTwoModPow p 1 hp_odd) = 1 by rw [mul_comm, pow_mul, two_pow_ordTwoModPow_one_mod_p hp_odd, one_pow],
    one_mul, add_comm]

private lemma isUnit_of_modPCast_eq_one {p M : ℕ} [NeZero p] [NeZero (p ^ M)] (hp : p.Prime) (hM : 1 ≤ M)
    {x : ZMod (p ^ M)} (hx : modPCast hM x = 1) : IsUnit x := by
  have : Fact p.Prime := ⟨hp⟩
  have hnd : ¬ p ∣ x.val := fun hd => one_ne_zero (by
    calc (1 : ZMod p) = modPCast hM (x.val : ZMod (p ^ M)) := by rw [ZMod.natCast_zmod_val, hx]
      _ = (x.val : ZMod p) := map_natCast _ _
      _ = 0 := (ZMod.natCast_eq_zero_iff x.val p).mpr hd)
  rw [← ZMod.natCast_zmod_val x]
  exact (ZMod.isUnit_iff_coprime x.val (p ^ M)).mpr ((hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right M)

/-- Unitary affine shift `ψ_{r,s} : H_1 → H_1` induced by `shiftArg` on active coset `s ∈ S_r`. -/
def cosetShiftMap (p M r s : ℕ) [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ M)]
    (hp : p.Prime) (hM : 1 ≤ M) (hp_odd : p % 2 = 1) (hs : s ∈ cosetActiveSet p r hp_odd) (h : h1Subgroup p M) : h1Subgroup p M :=
  let σ := sigmaCoset p r s hp_odd
  let val := (2 : ZMod (p ^ M)) ^ σ * shiftArg p 1 M (r * ordTwoModPow p 1 hp_odd) (cosetElem p M hp_odd s h)
  have hcast : modPCast hM val = 1 := by
    rw [map_mul, map_pow, modPCast_two hM, modPCast_shiftArg_coset hM hp_odd h, (sigmaCoset_spec hp_odd hs).2, ZMod.mul_inv_of_unit _ (isUnit_two_pow_mod_p hp_odd σ)]
  ⟨(isUnit_of_modPCast_eq_one hp hM hcast).unit, (mem_h1Subgroup_iff hM _).mpr hcast⟩

lemma cosetShiftMap_bijective {p M r s : ℕ} [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ M)]
    (hp : p.Prime) (hM : 1 ≤ M) (hp_odd : p % 2 = 1) (hs : s ∈ cosetActiveSet p r hp_odd) :
    Function.Bijective (cosetShiftMap p M r s hp hM hp_odd hs) := by
  refine Finite.injective_iff_bijective.mp fun h₁ h₂ heq => ?_
  have hv := congrArg (fun u : h1Subgroup p M => ((u : (ZMod (p ^ M))ˣ) : ZMod (p ^ M))) heq
  dsimp only [cosetShiftMap] at hv; rw [IsUnit.unit_spec, IsUnit.unit_spec] at hv
  have h2u : IsUnit (2 : ZMod (p ^ M)) := (twoUnit p M hp_odd).isUnit
  have harg := (h2u.pow (sigmaCoset p r s hp_odd)).mul_left_cancel hv; unfold shiftArg at harg
  exact Subtype.ext (mul_left_cancel (Units.ext ((h2u.pow (r * ordTwoModPow p 1 hp_odd)).mul_left_cancel (add_left_cancel harg))))

private lemma cosetShiftMap_shiftArg_eq {p M r s : ℕ} [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ M)]
    (hp : p.Prime) (hM : 1 ≤ M) (hp_odd : p % 2 = 1) (hs : s ∈ cosetActiveSet p r hp_odd) (h : h1Subgroup p M) :
    ∃ hu : IsUnit (shiftArg p 1 M (r * ordTwoModPow p 1 hp_odd) (cosetElem p M hp_odd s h)),
      hu.unit = cosetElem p M hp_odd (sigmaCoset p r s hp_odd) (cosetShiftMap p M r s hp hM hp_odd hs h) := by
  set σ := sigmaCoset p r s hp_odd; set h' := cosetShiftMap p M r s hp hM hp_odd hs h
  have heq : shiftArg p 1 M (r * ordTwoModPow p 1 hp_odd) (cosetElem p M hp_odd s h) =
      ((cosetElem p M hp_odd σ h' : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) := by
    have hval : (h'.1 : ZMod (p ^ M)) = (2 : ZMod (p ^ M)) ^ σ * shiftArg p 1 M (r * ordTwoModPow p 1 hp_odd) (cosetElem p M hp_odd s h) :=
      IsUnit.unit_spec _
    change _ = (((twoUnit p M hp_odd ^ σ)⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) * (h'.1 : ZMod (p ^ M))
    rw [hval, ← mul_assoc, show (((twoUnit p M hp_odd ^ σ)⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) * (2 : ZMod (p ^ M)) ^ σ = 1 by
      rw [show (2 : ZMod (p ^ M)) ^ σ = ((twoUnit p M hp_odd ^ σ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) by
        rw [Units.val_pow_eq_pow_val]; rfl, ← Units.val_mul, inv_mul_cancel, Units.val_one], one_mul]
  exact ⟨heq ▸ (cosetElem p M hp_odd σ h').isUnit, Units.ext (by rw [IsUnit.unit_spec, heq])⟩

private lemma sum_over_cosets {α : Type*} [AddCommMonoid α] {p m : ℕ}
    [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc1 : ¬ ((p : ℤ) ∣ 1)) (w : ℝ) (f : (ZMod (p ^ m))ˣ → ℂ)
    (F : (ZMod (p ^ (m + 1)))ˣ → α) (hF : ∀ u, kpOp p 1 m hp hp_odd hc1 w f u = 0 → F u = 0) :
    ∑ u : (ZMod (p ^ (m + 1)))ˣ, F u = ∑ s ∈ Finset.Icc 1 (ordTwoModPow p 1 hp_odd), ∑ h : h1Subgroup p (m + 1),
      F (cosetElem p (m + 1) hp_odd s h) := by
  set S := (Finset.Icc 1 (ordTwoModPow p 1 hp_odd) ×ˢ (Finset.univ : Finset (h1Subgroup p (m + 1)))).image
    (fun q => cosetElem p (m + 1) hp_odd q.1 q.2)
  have hsupp : ∑ u : (ZMod (p ^ (m + 1)))ˣ, F u = ∑ u ∈ S, F u := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hnot => hF u <|
      kpOp_eq_zero_outside_two_mul_h1 hp hp_odd hc1 w f fun hi => by
        obtain ⟨s, hs, h, rfl⟩ := exists_cosetElem_of_inTwoMulH1 (Nat.succ_pos m) hp_odd hi
        exact hnot (Finset.mem_image.mpr ⟨(s, h), Finset.mem_product.mpr ⟨hs, Finset.mem_univ _⟩, rfl⟩)
  rw [hsupp, Finset.sum_image (by
    rintro ⟨s₁, h₁⟩ h1 ⟨s₂, h₂⟩ h2 heq
    have ⟨hs, hh⟩ := cosetElem_injective (Nat.succ_pos m) hp_odd (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1 heq
    exact Prod.ext hs hh), Finset.sum_product]

private lemma sum_norm_sq_kpOp_eq_coset_factor {p m : ℕ} [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc1 : ¬ ((p : ℤ) ∣ 1)) (w : ℝ) (f : (ZMod (p ^ m))ˣ → ℂ) :
    ∑ u : (ZMod (p ^ (m + 1)))ˣ, ‖kpOp p 1 m hp hp_odd hc1 w f u‖ ^ 2 =
      (∑ s ∈ Finset.Icc 1 (ordTwoModPow p 1 hp_odd), w ^ (2 * (s - 1))) *
        ∑ h : h1Subgroup p (m + 1), ‖kRadOp p (m + 1) (Nat.succ_pos m) hp_odd w (fun u => ecOp p 1 m hp hc1 f u.1) h‖ ^ 2 := by
  rw [sum_over_cosets hp hp_odd hc1 w f _ (fun _ hz => by rw [hz, norm_zero, sq, mul_zero]), Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => ?_
  rw [kpOp_coset_rank1_tensor_factorisation hp hp_odd hc1 w f hs h, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, ← pow_mul, mul_comm (s - 1) 2]

/-- **Exact `G_0` elimination identity:** for every odd prime `p`, `m ≥ 1`, `w ∈ (0, 1)`, lag `r : ℕ`,
and `f : (ZMod (p ^ m))ˣ → ℂ`, `shiftAutocorrRho` eliminates `G_0` identically on `Φ = K_rad(E_1 f)`. -/
theorem g0_elimination_exact_identity {p m : ℕ} [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc1 : ¬ ((p : ℤ) ∣ 1)) (r : ℕ) (w : ℝ) (f : (ZMod (p ^ m))ˣ → ℂ) :
    let d₁ := ordTwoModPow p 1 hp_odd
    let g := kpOp p 1 m hp hp_odd hc1 w f
    let Φ := kRadOp p (m + 1) (Nat.succ_pos m) hp_odd w (fun u => ecOp p 1 m hp hc1 f u.1)
    shiftAutocorrRho p 1 (m + 1) (r * d₁) g =
      (∑ s ∈ cosetActiveSet p r hp_odd, (cosetWeightCoeff p r s hp_odd w : ℂ) *
        ∑ h : h1Subgroup p (m + 1), if hs : s ∈ cosetActiveSet p r hp_odd then
          Φ (cosetShiftMap p (m + 1) r s hp (Nat.succ_pos m) hp_odd hs h) * star (Φ h) else 0) /
      ((∑ h : h1Subgroup p (m + 1), ‖Φ h‖ ^ 2 : ℝ) : ℂ) := by
  intro d₁ g Φ
  have hφ_ne : ((p ^ (m + 1)).totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (pow_pos hp.pos (m + 1))).ne'
  have hnum : ∑ u : (ZMod (p ^ (m + 1)))ˣ, shiftedTildeOp p 1 (m + 1) (r * d₁) g u * star (g u) =
      ∑ s ∈ cosetActiveSet p r hp_odd, ((w ^ ((s - 1) + (sigmaCoset p r s hp_odd - 1)) : ℝ) : ℂ) *
        ∑ h : h1Subgroup p (m + 1), if hs : s ∈ cosetActiveSet p r hp_odd then
          Φ (cosetShiftMap p (m + 1) r s hp (Nat.succ_pos m) hp_odd hs h) * star (Φ h) else 0 := by
    rw [sum_over_cosets hp hp_odd hc1 w f _ (fun _ hz => by rw [show g _ = 0 from hz, star_zero, mul_zero])]
    have hdrop : ∀ s ∈ Finset.Icc 1 d₁, s ∉ cosetActiveSet p r hp_odd →
        ∑ h : h1Subgroup p (m + 1), shiftedTildeOp p 1 (m + 1) (r * d₁) g (cosetElem p (m + 1) hp_odd s h) *
          star (g (cosetElem p (m + 1) hp_odd s h)) = 0 := fun s hs hns =>
      Finset.sum_eq_zero fun h _ => by
        unfold shiftedTildeOp; split_ifs with hu
        · dsimp only [g]; rw [kpOp_eq_zero_outside_two_mul_h1 hp hp_odd hc1 w f fun ⟨σ, hσ, hc⟩ => by
            rw [hu.unit_spec, modPCast_shiftArg_coset (Nat.succ_pos m) hp_odd h] at hc
            exact hns ((mem_cosetActiveSet_iff hp_odd).mpr ⟨hs, ⟨σ, hσ, hc⟩⟩), zero_mul]
        · rw [zero_mul]
    rw [← Finset.sum_filter_of_ne (p := fun s => s ∈ cosetActiveSet p r hp_odd) (fun s hs hne => by by_contra hns; exact hne (hdrop s hs hns)),
      show (Finset.Icc 1 d₁).filter (fun s => s ∈ cosetActiveSet p r hp_odd) = cosetActiveSet p r hp_odd by
        ext s; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hs => ((mem_cosetActiveSet_iff hp_odd).mp hs).1]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => ?_
    obtain ⟨hu, hu_eq⟩ := cosetShiftMap_shiftArg_eq hp (Nat.succ_pos m) hp_odd hs h
    unfold shiftedTildeOp; rw [dite_eq_left hu, hu_eq, dite_eq_left hs]; dsimp only [g]
    rw [kpOp_coset_rank1_tensor_factorisation hp hp_odd hc1 w f (sigmaCoset_spec hp_odd hs).1,
      kpOp_coset_rank1_tensor_factorisation hp hp_odd hc1 w f ((mem_cosetActiveSet_iff hp_odd).mp hs).1,
      star_mul', Complex.star_def, Complex.conj_ofReal,
      show (((w ^ ((s - 1) + (sigmaCoset p r s hp_odd - 1)) : ℝ) : ℂ)) =
        (((w ^ (sigmaCoset p r s hp_odd - 1) : ℝ) : ℂ)) * (((w ^ (s - 1) : ℝ) : ℂ)) by rw [← Complex.ofReal_mul, ← pow_add, add_comm]]
    ring
  have hden : ((∑ u : (ZMod (p ^ (m + 1)))ˣ, ‖g u‖ ^ 2 : ℝ) : ℂ) =
      ((∑ s ∈ Finset.Icc 1 d₁, w ^ (2 * (s - 1)) : ℝ) : ℂ) * ((∑ h : h1Subgroup p (m + 1), ‖Φ h‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast sum_norm_sq_kpOp_eq_coset_factor hp hp_odd hc1 w f
  unfold shiftAutocorrRho haarInner haarNormSq
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, mul_div_mul_left _ _ (inv_ne_zero hφ_ne),
    hnum, hden, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun s hs => ?_; unfold cosetWeightCoeff; rw [ite_eq_left hs]; push_cast; ring

/-- **Uniform all-`M` coset upper bound `η_M(p, w, r) ≤ B_coset(p, r, w)`** for all `M = m + 1 ≥ 2`, `w > 0`, `r : ℕ`. -/
theorem eta_m_le_bCoset_all_m {p m : ℕ} [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc1 : ¬ ((p : ℤ) ∣ 1)) (r : ℕ) {w : ℝ} (hw0 : 0 < w)
    (f : (ZMod (p ^ m))ˣ → ℂ) (hg_pos : 0 < haarNormSq (kpOp p 1 m hp hp_odd hc1 w f)) :
    ‖shiftAutocorrRho p 1 (m + 1) (r * ordTwoModPow p 1 hp_odd) (kpOp p 1 m hp hp_odd hc1 w f)‖ ≤ bCoset p r hp_odd w := by
  set Φ := kRadOp p (m + 1) (Nat.succ_pos m) hp_odd w (fun u => ecOp p 1 m hp hc1 f u.1)
  have hS_pos : 0 < ∑ h : h1Subgroup p (m + 1), ‖Φ h‖ ^ 2 := by
    have hsum_pos : 0 < ∑ u : (ZMod (p ^ (m + 1)))ˣ, ‖kpOp p 1 m hp hp_odd hc1 w f u‖ ^ 2 := by
      unfold haarNormSq at hg_pos
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos (m + 1))))).mp hg_pos
    rw [sum_norm_sq_kpOp_eq_coset_factor hp hp_odd hc1 w f] at hsum_pos
    exact (mul_pos_iff_of_pos_left (Finset.sum_pos (fun _ _ => pow_pos hw0 _) (Finset.nonempty_Icc.mpr (ordTwoModPow_pos p 1 hp_odd)))).mp hsum_pos
  have hcard_pos : (0 : ℝ) < (Fintype.card (h1Subgroup p (m + 1)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [g0_elimination_exact_identity hp hp_odd hc1 r w f, norm_div, Complex.norm_real, Real.norm_of_nonneg hS_pos.le]
  calc ‖∑ s ∈ cosetActiveSet p r hp_odd, (cosetWeightCoeff p r s hp_odd w : ℂ) *
          ∑ h : h1Subgroup p (m + 1), if hs : s ∈ cosetActiveSet p r hp_odd then
            Φ (cosetShiftMap p (m + 1) r s hp (Nat.succ_pos m) hp_odd hs h) * star (Φ h) else 0‖ /
        ∑ h : h1Subgroup p (m + 1), ‖Φ h‖ ^ 2
      ≤ (∑ s ∈ cosetActiveSet p r hp_odd, cosetWeightCoeff p r s hp_odd w * ∑ h : h1Subgroup p (m + 1), ‖Φ h‖ ^ 2) /
          ∑ h : h1Subgroup p (m + 1), ‖Φ h‖ ^ 2 := by
        refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)) hS_pos.le
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cosetWeightCoeff_nonneg hp_odd hw0)]
        refine mul_le_mul_of_nonneg_left ?_ (cosetWeightCoeff_nonneg hp_odd hw0); simp only [hs, ↓reduceDIte]
        have hcs := norm_h1Inner_comp_equiv_le Φ (cosetShiftMap p (m + 1) r s hp (Nat.succ_pos m) hp_odd hs)
          (cosetShiftMap_bijective hp (Nat.succ_pos m) hp_odd hs)
        unfold h1Inner h1NormSq at hcs; rw [norm_mul, norm_inv, Complex.norm_natCast] at hcs
        exact le_of_mul_le_mul_left hcs (inv_pos.mpr hcard_pos)
    _ = bCoset p r hp_odd w := by rw [← Finset.sum_mul, mul_div_cancel_right₀ _ hS_pos.ne']; rfl

end

end CollatzAnalytic.PadicH1CosetTensorEliminationBase

/- APAF Bioinformatics | PadicH1CosetTensorEliminationBase.lean | Approved | 2026-12-29 -/
