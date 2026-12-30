/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PadicPrimitiveShellRecursionAndSectorDiagonalityBase
import CollatzAnalytic.PadicMellinShiftAutocorrBase

/-!
# Additive-Fourier Laws, Non-Wieferich Diagonal Annihilation, and Coset-Norm Scaling (`SB-740` Module 2 of 4)

Unconditional finite-ring theorems on `(ZMod (p ^ M))ˣ` for odd primes `p ≥ 3`, `c : ℤ` with
`p ∤ c`, `w ∈ (0, 1)`, and all levels `M` (`collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`; zero `MeasureTheory`, zero `Padic`, zero legacy
`#613`/`#614`/`#689`/`ChernoffExpTail` hub imports, zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `maxHeartbeats`).

Coset indexing: `0`-based `a ∈ [0, d₁ - 1]` indexes `y ≡ c * 2^{-(a+1)} (mod p)` (equivalently
`1`-based `s = a + 1 ∈ [1, d₁]`). Thus `‖g_{M, a}‖² = w^{2 a} ‖g_{M, 0}‖²` (`0`-based) equals
`w^{2(s-1)} ‖g_{M, 1}‖²` (`1`-based), and at `p = 3, r = 1` the unique surviving coset pair is
`(1, 0)` in `0`-based indexing (`(2, 1)` in `1`-based indexing).
-/

namespace CollatzAnalytic.PadicAdditiveFourierDiagonalAnnihilationAndCosetNormBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.PadicMellinFactorisationBase
open CollatzAnalytic.PadicMellinShiftAutocorrBase
open CollatzAnalytic.PadicH1CosetTensorEliminationBase
open CollatzAnalytic.PadicTopDigitHyperbolaSectorsBase
open CollatzAnalytic.PadicPrimitiveShellRecursionAndSectorDiagonalityBase

/-! ## 1. Additive Fourier Transform Laws `(A0)`-`(A3)` on `ZMod (p ^ M)` -/

/-- Additive Fourier transform on `(ZMod (p ^ M))ˣ` (`∑ u(r) * star (e_{p^M}(ξ * r))`). -/
def addFT (p M : ℕ) [NeZero (p ^ M)] (u : (ZMod (p ^ M))ˣ → ℂ) (ξ : ZMod (p ^ M)) : ℂ :=
  ∑ r : (ZMod (p ^ M))ˣ, u r * star (eModP (p ^ M) (ξ * (r : ZMod (p ^ M))))

private lemma eModP_cast_eq {a b : ℕ} [NeZero a] [NeZero b] (hab : a = b) (x : ℕ) :
    eModP a (x : ZMod a) = eModP b (x : ZMod b) := by subst hab; rfl

private lemma eModP_mul_factor_left {q r : ℕ} [NeZero q] [NeZero r] [NeZero (q * r)] (n : ℕ) :
    eModP (q * r) ((q * n : ℕ) : ZMod (q * r)) = eModP r (n : ZMod r) := by
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  unfold eModP; congr 1
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mul_mod_mul_left, Nat.cast_mul, Nat.cast_mul]; field_simp [hq_ne]

private lemma eModP_pow_cast_mul {p m : ℕ} [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (η : ℕ) (z : ZMod (p ^ (m + 1))) :
    eModP (p ^ (m + 1)) (((p * η : ℕ) : ZMod (p ^ (m + 1))) * z) =
      eModP (p ^ m) ((η : ZMod (p ^ m)) * ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)) z) := by
  have hpm : p ^ (m + 1) = p * p ^ m := pow_succ' p m
  have : NeZero p := ⟨fun h => NeZero.ne (p ^ (m + 1)) (by simp [h])⟩
  have : NeZero (p * p ^ m) := ⟨hpm ▸ NeZero.ne (p ^ (m + 1))⟩
  rw [show ((p * η : ℕ) : ZMod (p ^ (m + 1))) * z = ((p * (η * z.val) : ℕ) : ZMod (p ^ (m + 1))) by
        conv_lhs => rw [← ZMod.natCast_zmod_val z]
        push_cast; ring,
      show (η : ZMod (p ^ m)) * ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)) z =
          ((η * z.val : ℕ) : ZMod (p ^ m)) by
        conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
        push_cast; rfl]
  exact (eModP_cast_eq hpm (p * (η * z.val))).trans (eModP_mul_factor_left (q := p) (r := p ^ m) (η * z.val))

private lemma eModP_topDigit_eq {p M : ℕ} (hM : 2 ≤ M) [NeZero p] [NeZero (p ^ M)] (ξ : ZMod (p ^ M)) (j : ZMod p) :
    eModP (p ^ M) (ξ * ((j.val * p ^ (M - 1) : ℕ) : ZMod (p ^ M))) = eModP p (modPCast (by omega : 1 ≤ M) ξ * j) := by
  have hpm : p ^ M = p ^ (M - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ M)]
  have : NeZero (p ^ (M - 1)) := ⟨fun h => NeZero.ne (p ^ M) (by rw [hpm, h, zero_mul])⟩
  have : NeZero (p ^ (M - 1) * p) := ⟨hpm ▸ NeZero.ne (p ^ M)⟩
  rw [show ξ * ((j.val * p ^ (M - 1) : ℕ) : ZMod (p ^ M)) = ((p ^ (M - 1) * (ξ.val * j.val) : ℕ) : ZMod (p ^ M)) by
        conv_lhs => rw [← ZMod.natCast_zmod_val ξ]
        push_cast; ring,
      show modPCast (by omega : 1 ≤ M) ξ * j = ((ξ.val * j.val : ℕ) : ZMod p) by
        conv_lhs => rw [← ZMod.natCast_zmod_val ξ, map_natCast, ← ZMod.natCast_zmod_val j]
        push_cast; rfl]
  exact (eModP_cast_eq hpm (p ^ (M - 1) * (ξ.val * j.val))).trans (eModP_mul_factor_left (q := p ^ (M - 1)) (r := p) (ξ.val * j.val))

/-- Exact full additive Parseval identity `(A0)` on `ZMod (p ^ M)`. -/
theorem addFT_parseval_haar (p M : ℕ) [NeZero (p ^ M)] (u : (ZMod (p ^ M))ˣ → ℂ) :
    ∑ ξ : ZMod (p ^ M), ‖addFT p M u ξ‖ ^ 2 = ((p ^ M : ℕ) : ℝ) * ((p ^ M).totient : ℝ) * haarNormSq u := by
  apply Complex.ofReal_injective
  have hφ_ne : ((p ^ M).totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos (p ^ M))).ne'
  have hlhs : ((∑ ξ : ZMod (p ^ M), ‖addFT p M u ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ r₁ : (ZMod (p ^ M))ˣ, ∑ r₂ : (ZMod (p ^ M))ˣ,
        u r₁ * star (u r₂) * ∑ ξ : ZMod (p ^ M), eModP (p ^ M) (((r₂ : ZMod (p ^ M)) - (r₁ : ZMod (p ^ M))) * ξ) := by
    push_cast
    have hstep : ∀ ξ : ZMod (p ^ M), (‖addFT p M u ξ‖ : ℂ) ^ 2 =
        ∑ r₁ : (ZMod (p ^ M))ˣ, ∑ r₂ : (ZMod (p ^ M))ˣ,
          u r₁ * star (u r₂) * eModP (p ^ M) (((r₂ : ZMod (p ^ M)) - (r₁ : ZMod (p ^ M))) * ξ) := fun ξ => by
      rw [show (‖addFT p M u ξ‖ : ℂ) ^ 2 = addFT p M u ξ * star (addFT p M u ξ) by
        rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
      unfold addFT; rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₂ _ => ?_; rw [star_mul', star_star, star_eModP_eq_neg]
      calc _ = u r₁ * star (u r₂) * (eModP (p ^ M) (-(ξ * r₁.val)) * eModP (p ^ M) (ξ * r₂.val)) := by ring
        _ = _ := by rw [eModP_mul_eModP]; congr 2; ring
    rw [Finset.sum_congr rfl fun ξ _ => hstep ξ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  have hrhs : ((((p ^ M : ℕ) : ℝ) * ((p ^ M).totient : ℝ) * haarNormSq u : ℝ) : ℂ) =
      ((p ^ M : ℕ) : ℂ) * ∑ r : (ZMod (p ^ M))ˣ, u r * star (u r) := by
    rw [mul_assoc, show ((p ^ M).totient : ℝ) * haarNormSq u = ∑ r : (ZMod (p ^ M))ˣ, ‖u r‖ ^ 2 by
      unfold haarNormSq; field_simp [hφ_ne]]; push_cast; congr 1
    exact Finset.sum_congr rfl fun _ _ => by rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hlhs, hrhs, Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.sum_eq_single r₁
    (fun r₂ _ hne => by rw [sum_eModP_orthog, ite_eq_right (sub_ne_zero.mpr fun h => hne (Units.ext h)), mul_zero])
    (fun h => absurd (Finset.mem_univ r₁) h), sub_self, sum_eModP_orthog, ite_eq_left rfl, mul_comm]

private lemma card_unitCastDown_fibre_eq_p {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (y : (ZMod (p ^ m))ˣ) :
    (Finset.univ.filter (fun z : (ZMod (p ^ (m + 1)))ˣ => unitCastDown p m z = y)).card = p := by
  have hlt_y := ZMod.val_lt y.val
  have hcop_y : y.val.val.Coprime p := (Nat.coprime_pow_right_iff (by omega : 0 < m) _ _).mp
    ((ZMod.isUnit_iff_coprime y.val.val (p ^ m)).mp (by rw [ZMod.natCast_zmod_val]; exact y.isUnit))
  let lift : Fin p → (ZMod (p ^ (m + 1)))ˣ := fun j =>
    ZMod.unitOfCoprime (y.val.val + j.val * p ^ m) <| (Nat.coprime_pow_right_iff (Nat.succ_pos m) _ p).mpr
      (hp.coprime_iff_not_dvd.mpr fun hd => by
        have h0 : (y.val.val + j.val * p ^ m) % p = 0 := Nat.mod_eq_zero_of_dvd hd
        rw [show y.val.val + j.val * p ^ m = y.val.val + (j.val * p ^ (m - 1)) * p by
          rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hm], Nat.add_mul_mod_self_right] at h0
        exact (hp.coprime_iff_not_dvd.mp hcop_y.symm) (Nat.dvd_of_mod_eq_zero h0)).symm
  have hbij : Finset.univ.filter (fun z : (ZMod (p ^ (m + 1)))ˣ => unitCastDown p m z = y) = Finset.univ.image lift := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]; constructor
    · intro hz
      have hmod : z.val.val ≡ y.val.val [MOD p ^ m] := (ZMod.natCast_eq_natCast_iff _ _ _).mp <| by
        have h1 : ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)) z.val = y.val := congrArg Units.val hz
        rwa [← ZMod.natCast_zmod_val z.val, map_natCast, ← ZMod.natCast_zmod_val y.val] at h1
      have hdiv : z.val.val % p ^ m = y.val.val := by rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt_y] at hmod
      refine ⟨⟨z.val.val / p ^ m, Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact ZMod.val_lt z.val)⟩, Units.ext ?_⟩
      change ((y.val.val + z.val.val / p ^ m * p ^ m : ℕ) : ZMod (p ^ (m + 1))) = (z : ZMod (p ^ (m + 1)))
      rw [show y.val.val + z.val.val / p ^ m * p ^ m = z.val.val by rw [← hdiv, add_comm, mul_comm, Nat.div_add_mod], ZMod.natCast_zmod_val]
    · rintro ⟨j, rfl⟩; apply Units.ext
      change ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)) ((y.val.val + j.val * p ^ m : ℕ) : ZMod (p ^ (m + 1))) = y.val
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
  have hinj : Function.Injective lift := fun j₁ j₂ heq => Fin.ext <| by
    have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp (congrArg Units.val heq)
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by rw [pow_succ]; nlinarith [j₁.isLt]),
      Nat.mod_eq_of_lt (by rw [pow_succ]; nlinarith [j₂.isLt])] at hm
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos m) (Nat.add_left_cancel hm)
  rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma fibreAvg_primShell_zero {p : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hc : ¬ ((p : ℤ) ∣ c)) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (k : ℕ)
    [NeZero (p ^ (k + 1))] [NeZero (p ^ (k + 2))] (y : (ZMod (p ^ (k + 1)))ˣ) :
    fibreAvg p (k + 1) (primShell p c hp hp_odd hc w (k + 1)) y = 0 := by
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hmart := congrFun (fibreAvg_statH_eq_prev hp hp_odd hc hw0 hw1 k) y
  have hpb : fibreAvg p (k + 1) (fibrePullback p (k + 1) (statH p c hp hp_odd hc w k)) y = statH p c hp hp_odd hc w k y := by
    unfold fibreAvg fibrePullback
    rw [Finset.sum_congr rfl fun z hz => congrArg (statH p c hp hp_odd hc w k) (Finset.mem_filter.mp hz).2,
      Finset.sum_const, card_unitCastDown_fibre_eq_p hp (Nat.succ_pos k) y, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hp_ne, one_mul]
  change fibreAvg p (k + 1) (fun z => statH p c hp hp_odd hc w (k + 1) z - fibrePullback p (k + 1) (statH p c hp hp_odd hc w k) z) y = 0
  rw [show ∀ (u v : (ZMod (p ^ (k + 2)))ˣ → ℂ), fibreAvg p (k + 1) (fun z => u z - v z) y = fibreAvg p (k + 1) u y - fibreAvg p (k + 1) v y from
    fun _ _ => by unfold fibreAvg; rw [Finset.sum_sub_distrib, mul_sub], hmart, hpb, sub_self]

/-- Exact imprimitive-frequency vanishing `(A1)`: for every level `M = k + 2 ≥ 2` and `p ∣ ξ.val`,
`addFT p (k + 2) g_{k+2} ξ = 0`. -/
theorem addFT_primShell_eq_zero_of_dvd {p : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (k : ℕ) [NeZero (p ^ (k + 2))]
    (ξ : ZMod (p ^ (k + 2))) (hdvd : p ∣ ξ.val) :
    addFT p (k + 2) (primShell p c hp hp_odd hc w (k + 1)) ξ = 0 := by
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  obtain ⟨η, hη⟩ := hdvd
  have hξ_eq : ξ = ((p * η : ℕ) : ZMod (p ^ (k + 2))) := by rw [← hη, ZMod.natCast_zmod_val]
  unfold addFT; rw [← Finset.sum_fiberwise_of_maps_to (g := unitCastDown p (k + 1)) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [Finset.sum_congr rfl fun z hz => by
        rw [hξ_eq, eModP_pow_cast_mul η z.val,
          show ZMod.castHom (pow_dvd_pow p (Nat.le_succ (k + 1))) (ZMod (p ^ (k + 1))) z.val = y.val from
            congrArg Units.val (Finset.mem_filter.mp hz).2], ← Finset.sum_mul]
  have havg0 := fibreAvg_primShell_zero hp hp_odd hc hw0 hw1 k y
  unfold fibreAvg at havg0; rw [(mul_eq_zero.mp havg0).resolve_left (inv_ne_zero hp_ne), zero_mul]

/-- Exact one-step additive-Fourier pullback `(A2)` for all `M = k + 3 ≥ 3`. -/
theorem addFT_primShell_one_step_pullback {p : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (k : ℕ)
    [NeZero (p ^ (k + 2))] [NeZero (p ^ (k + 3))] (ξ : ZMod (p ^ (k + 3))) :
    let d := ordTwoModPow p (k + 3) hp_odd; let t := twoUnit p (k + 3) hp_odd; let tLow := twoUnit p (k + 2) hp_odd
    let ξLow : ZMod (p ^ (k + 2)) := ZMod.castHom (pow_dvd_pow p (Nat.le_succ (k + 2))) (ZMod (p ^ (k + 2))) ξ
    addFT p (k + 3) (primShell p c hp hp_odd hc w (k + 2)) ξ =
      (((p : ℝ) * (1 - w) / (1 - w ^ d) : ℝ) : ℂ) *
        ∑ s ∈ Finset.range d, ((w ^ s : ℝ) : ℂ) *
          star (eModP (p ^ (k + 3)) (ξ * (c : ZMod (p ^ (k + 3))) * (((t ^ (s + 1))⁻¹ : (ZMod (p ^ (k + 3)))ˣ) : ZMod (p ^ (k + 3))))) *
          addFT p (k + 2) (primShell p c hp hp_odd hc w (k + 1))
            (ξLow * (((tLow ^ (s + 1))⁻¹ : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2)))) := by
  intro d t tLow ξLow; set g := primShell p c hp hp_odd hc w (k + 1)
  have hsqp : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p)]; norm_cast
  have hphase : ∀ (s : ℕ) (x : (ZMod (p ^ (k + 2)))ˣ),
      star (eModP (p ^ (k + 3)) (ξ * ((((t ^ (s + 1))⁻¹ * ecEmbed p c (k + 2) hp hc x : (ZMod (p ^ (k + 3)))ˣ) : ZMod (p ^ (k + 3)))))) =
      star (eModP (p ^ (k + 3)) (ξ * (c : ZMod (p ^ (k + 3))) * (((t ^ (s + 1))⁻¹ : (ZMod (p ^ (k + 3)))ˣ) : ZMod (p ^ (k + 3))))) *
        star (eModP (p ^ (k + 2)) (ξLow * (((tLow ^ (s + 1))⁻¹ : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2))) * x.val)) := fun s x => by
    set iv := (((t ^ (s + 1))⁻¹ : (ZMod (p ^ (k + 3)))ˣ) : ZMod (p ^ (k + 3)))
    set ivL := (((tLow ^ (s + 1))⁻¹ : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2)))
    have hsplit : ξ * (iv * (ecEmbed p c (k + 2) hp hc x : ZMod (p ^ (k + 3)))) =
        ξ * (c : ZMod (p ^ (k + 3))) * iv + ((p * ((ξ * iv).val * x.val.val) : ℕ) : ZMod (p ^ (k + 3))) := by
      rw [ecEmbed_val]; have h1 : ((ξ * iv).val : ZMod (p ^ (k + 3))) = ξ * iv := ZMod.natCast_zmod_val _; push_cast; rw [h1]; ring
    have hcast_iv : ZMod.castHom (pow_dvd_pow p (Nat.le_succ (k + 2))) (ZMod (p ^ (k + 2))) iv = ivL := by
      have hm1 := map_inv (Units.map (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (k + 2))) (ZMod (p ^ (k + 2)))).toMonoidHom) (t ^ (s + 1))
      rw [map_pow, show Units.map (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (k + 2))) (ZMod (p ^ (k + 2)))).toMonoidHom t = tLow from
        Units.ext (map_ofNat (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (k + 2))) (ZMod (p ^ (k + 2)))) 2)] at hm1
      exact congrArg Units.val hm1
    have hlow : eModP (p ^ (k + 3)) ((p * ((ξ * iv).val * x.val.val) : ℕ) : ZMod (p ^ (k + 3))) = eModP (p ^ (k + 2)) (ξLow * ivL * x.val) := by
      have he := eModP_pow_cast_mul (p := p) (m := k + 2) (ξ * iv).val (x.val.val : ZMod (p ^ (k + 3)))
      rw [← show ((p * (ξ * iv).val : ℕ) : ZMod (p ^ (k + 3))) * (x.val.val : ZMod (p ^ (k + 3))) =
          ((p * ((ξ * iv).val * x.val.val) : ℕ) : ZMod (p ^ (k + 3))) by push_cast; ring, he]
      congr 2
      · rw [← map_natCast (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (k + 2))) (ZMod (p ^ (k + 2)))) (ξ * iv).val,
          ZMod.natCast_zmod_val, map_mul, hcast_iv]
      · rw [map_natCast, ZMod.natCast_zmod_val]
    rw [Units.val_mul, hsplit, ← eModP_mul_eModP, hlow, star_mul']
  have hterm : ∀ s : ℕ, ∑ r : (ZMod (p ^ (k + 3)))ˣ,
        ecOp p c (k + 2) hp hc g (t ^ (s + 1) * r) * star (eModP (p ^ (k + 3)) (ξ * r.val)) =
      (Real.sqrt p : ℂ) * star (eModP (p ^ (k + 3)) (ξ * (c : ZMod (p ^ (k + 3))) * (((t ^ (s + 1))⁻¹ : (ZMod (p ^ (k + 3)))ˣ) : ZMod (p ^ (k + 3))))) *
        addFT p (k + 2) g (ξLow * (((tLow ^ (s + 1))⁻¹ : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2)))) := fun s => by
    rw [Fintype.sum_equiv (Equiv.mulLeft (t ^ (s + 1))) _
        (fun z => ecOp p c (k + 2) hp hc g z * star (eModP (p ^ (k + 3)) (ξ * (((t ^ (s + 1))⁻¹ * z : (ZMod (p ^ (k + 3)))ˣ) : ZMod (p ^ (k + 3)))))) (fun r => by simp),
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (ecEmbed p c (k + 2) hp hc)))
        (fun z _ hnz => by rw [ecOp_eq_zero_of_not_mem hp hc g hnz, zero_mul]),
      Finset.sum_image (fun _ _ _ _ h => ecEmbed_injective hp hc h)]
    unfold addFT; rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [ecOp_apply_embed, hphase s x]; ring
  have hkp : addFT p (k + 3) (kpOp p c (k + 2) hp hp_odd hc w g) ξ =
      (((Real.sqrt p * (1 - w) / (1 - w ^ d) : ℝ) : ℂ)) * ∑ s ∈ Finset.range d, ((w ^ s : ℝ) : ℂ) *
        ∑ r : (ZMod (p ^ (k + 3)))ˣ, ecOp p c (k + 2) hp hc g (t ^ (s + 1) * r) * star (eModP (p ^ (k + 3)) (ξ * r.val)) := by
    unfold addFT kpOp mwOp; dsimp only; rw [Finset.mul_sum]; simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hpref : (((Real.sqrt p * (1 - w) / (1 - w ^ d) : ℝ) : ℂ)) * (Real.sqrt p : ℂ) = (((p : ℝ) * (1 - w) / (1 - w ^ d) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul]
    calc _ = ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) * ((1 - w : ℝ) : ℂ) / ((1 - w ^ d : ℝ) : ℂ) := by ring
      _ = _ := by rw [hsqp]; push_cast; rfl
  rw [primShell_recursion_eq_kpOp_of_ge_three hp hp_odd hc hw0 hw1 k]
  change addFT p (k + 3) (kpOp p c (k + 2) hp hp_odd hc w g) ξ = _
  rw [hkp, show ∑ s ∈ Finset.range d, ((w ^ s : ℝ) : ℂ) * ∑ r : (ZMod (p ^ (k + 3)))ˣ,
          ecOp p c (k + 2) hp hc g (t ^ (s + 1) * r) * star (eModP (p ^ (k + 3)) (ξ * r.val)) =
        (Real.sqrt p : ℂ) * ∑ s ∈ Finset.range d, ((w ^ s : ℝ) : ℂ) *
          star (eModP (p ^ (k + 3)) (ξ * (c : ZMod (p ^ (k + 3))) * (((t ^ (s + 1))⁻¹ : (ZMod (p ^ (k + 3)))ˣ) : ZMod (p ^ (k + 3))))) *
          addFT p (k + 2) g (ξLow * (((tLow ^ (s + 1))⁻¹ : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2)))) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [hterm s]; ring, ← mul_assoc, hpref]

/-- Exact top-digit Fourier selection rule `(A3)` linking `addFT` to `topDigitFT` at mode
`modPCast ξ ∈ ZMod p` for all `M ≥ 2`. -/
theorem addFT_topDigit_selection_rule_eq {p M : ℕ} (hp : p.Prime) (hM : 2 ≤ M)
    [NeZero p] [NeZero (p ^ M)] (u : (ZMod (p ^ M))ˣ → ℂ) (ξ : ZMod (p ^ M)) :
    addFT p M u ξ = ∑ y : (ZMod (p ^ M))ˣ,
      star (eModP (p ^ M) (ξ * (y : ZMod (p ^ M)))) * topDigitFT hp hM u y (modPCast (by omega : 1 ≤ M) ξ) := by
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hinv : ∀ j : ZMod p, ∑ y : (ZMod (p ^ M))ˣ,
      u (addTopDigit hp hM y j) * star (eModP (p ^ M) (ξ * (addTopDigit hp hM y j : ZMod (p ^ M)))) = addFT p M u ξ := fun j =>
    Fintype.sum_equiv
      { toFun := fun y => addTopDigit hp hM y j, invFun := fun z => addTopDigit hp hM z (-j)
        left_inv := fun y => by dsimp only; rw [addTopDigit_add, add_neg_cancel, addTopDigit_zero]
        right_inv := fun z => by dsimp only; rw [addTopDigit_add, neg_add_cancel, addTopDigit_zero] } _ _ (fun _ => rfl)
  rw [show addFT p M u ξ = (p : ℂ)⁻¹ * ∑ y : (ZMod (p ^ M))ˣ, ∑ j : ZMod p,
        u (addTopDigit hp hM y j) * star (eModP (p ^ M) (ξ * (addTopDigit hp hM y j : ZMod (p ^ M)))) by
      rw [Finset.sum_comm]; simp_rw [hinv]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hp_ne, one_mul],
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold topDigitFT; rw [mul_left_comm (star (eModP (p ^ M) (ξ * (y : ZMod (p ^ M)))))]; congr 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [addTopDigit_val, mul_add, ← eModP_mul_eModP, star_mul', eModP_topDigit_eq hM ξ j]; ring

/-! ## 2. Non-Wieferich Diagonal Annihilation, Multiplicative Diagonal Lock, and `p = 3, r = 1` -/

/-- Coset-pair affine-shift inner product `I_{a₁, a₂}(r)` in `0`-based indexing `a₁, a₂ ∈ [0, d₁)`. -/
def affineCosetPairIP {p M : ℕ} (hp_odd : p % 2 = 1) (hM : 1 ≤ M)
    [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ M)] (c : ℤ) (r : ℕ) (g : (ZMod (p ^ M))ˣ → ℂ) (a₁ a₂ : ℕ) : ℂ :=
  let k := r * ordTwoModPow p 1 hp_odd
  ((p ^ M).totient : ℂ)⁻¹ * ∑ y : (ZMod (p ^ M))ˣ,
    if modPCast hM (y : ZMod (p ^ M)) = (c : ZMod p) * ((2 : ZMod p) ^ (a₁ + 1))⁻¹ ∧
       modPCast hM (shiftArg p c M k y) = (c : ZMod p) * ((2 : ZMod p) ^ (a₂ + 1))⁻¹
    then g y * star (shiftedTildeOp p c M k g y) else 0

/-- Coset-pair pure multiplicative-shift inner product `J_{a₁, a₂}(r)` in `0`-based indexing. -/
def multCosetPairIP {p M : ℕ} (hp_odd : p % 2 = 1) (hM : 1 ≤ M)
    [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ M)] (c : ℤ) (r : ℕ) (g : (ZMod (p ^ M))ˣ → ℂ) (a₁ a₂ : ℕ) : ℂ :=
  let k := r * ordTwoModPow p 1 hp_odd
  ((p ^ M).totient : ℂ)⁻¹ * ∑ y : (ZMod (p ^ M))ˣ,
    if modPCast hM (y : ZMod (p ^ M)) = (c : ZMod p) * ((2 : ZMod p) ^ (a₁ + 1))⁻¹ ∧
       modPCast hM ((twoUnit p M hp_odd ^ k * y : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) = (c : ZMod p) * ((2 : ZMod p) ^ (a₂ + 1))⁻¹
    then g y * star (g (twoUnit p M hp_odd ^ k * y)) else 0

/-- **Non-Wieferich diagonal annihilation and exact survival rule** for all `M ≥ 1`, `p ∤ c`, `1 ≤ r ≤ p - 1`, and `g`. -/
theorem affine_shift_diag_annihilation_of_non_wieferich {p M r : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M) (hc : ¬ ((p : ℤ) ∣ c))
    [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ 2)] [NeZero (p ^ M)]
    (hnw : ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)) (hr1 : 1 ≤ r) (hr2 : r ≤ p - 1) (g : (ZMod (p ^ M))ˣ → ℂ) :
    let d₁ := ordTwoModPow p 1 hp_odd
    (∀ a : ℕ, affineCosetPairIP hp_odd hM c r g a a = 0) ∧
    (∀ a₁ a₂ : ℕ, ((2 : ZMod p) ^ (a₂ + 1))⁻¹ - ((2 : ZMod p) ^ (a₁ + 1))⁻¹ ≠
        ((shiftQuot p 1 (r * d₁) : ZMod (p ^ 1)).val : ZMod p) → affineCosetPairIP hp_odd hM c r g a₁ a₂ = 0) := by
  have : Fact p.Prime := ⟨hp⟩; intro d₁
  have hc_ne : (c : ZMod p) ≠ 0 := fun h0 => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
  have hsurv : ∀ a₁ a₂ : ℕ, ((2 : ZMod p) ^ (a₂ + 1))⁻¹ - ((2 : ZMod p) ^ (a₁ + 1))⁻¹ ≠
      ((shiftQuot p 1 (r * d₁) : ZMod (p ^ 1)).val : ZMod p) → affineCosetPairIP hp_odd hM c r g a₁ a₂ = 0 := fun a₁ a₂ hne => by
    unfold affineCosetPairIP; dsimp only
    rw [Finset.sum_eq_zero fun y _ => ite_eq_right fun ⟨hy1, hy2⟩ => hne <| by
      have hm : modPCast hM (shiftArg p c M (r * d₁) y) =
          ((shiftQuot p 1 (r * d₁) : ZMod (p ^ 1)).val : ZMod p) * (c : ZMod p) + modPCast hM y.val := by
        unfold shiftArg shiftQuot
        rw [map_add, map_mul, map_mul, map_natCast, map_intCast, map_pow, modPCast_two hM,
          show (2 : ZMod p) ^ (r * d₁) = 1 by rw [mul_comm, pow_mul, two_pow_ordTwoModPow_one_mod_p hp_odd, one_pow],
          one_mul, ZMod.val_natCast, pow_one, ZMod.natCast_mod]
      rw [hy1, hy2] at hm; exact mul_right_cancel₀ hc_ne (by rw [sub_mul]; linear_combination hm), mul_zero]
  exact ⟨fun a => hsurv a a (by rw [sub_self]; exact Ne.symm (shiftQuot_ne_zero_mod_p_of_non_wieferich hp hp_odd hnw hr1 hr2)), hsurv⟩

/-- **Multiplicative-shift off-diagonal vanishing and exact diagonal lock.** -/
theorem mult_shift_offdiag_eq_zero_diag_lock {p M r : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M) (hc : ¬ ((p : ℤ) ∣ c))
    [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ M)] (g : (ZMod (p ^ M))ˣ → ℂ) :
    let d₁ := ordTwoModPow p 1 hp_odd
    (∀ y : (ZMod (p ^ M))ˣ, modPCast hM ((twoUnit p M hp_odd ^ (r * d₁) * y : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) = modPCast hM y.val) ∧
    (∀ a₁ a₂ : ℕ, a₁ < d₁ → a₂ < d₁ → a₁ ≠ a₂ → multCosetPairIP hp_odd hM c r g a₁ a₂ = 0) := by
  have : Fact p.Prime := ⟨hp⟩; intro d₁
  have hlock : ∀ y : (ZMod (p ^ M))ˣ,
      modPCast hM ((twoUnit p M hp_odd ^ (r * d₁) * y : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) = modPCast hM y.val := fun y => by
    rw [Units.val_mul, map_mul, Units.val_pow_eq_pow_val, map_pow, modPCast_twoUnit hM hp_odd,
      show (2 : ZMod p) ^ (r * d₁) = 1 by rw [mul_comm, pow_mul, two_pow_ordTwoModPow_one_mod_p hp_odd, one_pow], one_mul]
  have hc_ne : (c : ZMod p) ≠ 0 := fun h0 => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
  refine ⟨hlock, fun a₁ a₂ h1 h2 hne => ?_⟩; unfold multCosetPairIP; dsimp only
  rw [Finset.sum_eq_zero fun y _ => ite_eq_right fun ⟨hy1, hy2⟩ => hne <| by
    rw [hlock y, hy1] at hy2
    have hs := two_pow_inv_inj_Icc hp_odd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (mul_left_cancel₀ hc_ne hy2); omega, mul_zero]

private lemma ordTwoModPow_three_one : ordTwoModPow 3 1 (by decide) = 2 := by
  have hle : ordTwoModPow 3 1 (by decide) ≤ 2 :=
    Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one (Units.ext (by decide : (2 : ZMod (3 ^ 1)) ^ 2 = 1)))
  have hpos := ordTwoModPow_pos 3 1 (by decide)
  have hval : (2 : ZMod (3 ^ 1)) ^ ordTwoModPow 3 1 (by decide) = 1 := by
    rw [show (2 : ZMod (3 ^ 1)) = (twoUnit 3 1 (by decide) : ZMod (3 ^ 1)) from rfl, ← Units.val_pow_eq_pow_val]
    exact congrArg Units.val (pow_orderOf_eq_one (twoUnit 3 1 (by decide)))
  generalize ordTwoModPow 3 1 (by decide) = o at hle hpos hval ⊢
  interval_cases o <;> first | rfl | exact absurd hval (by decide)

theorem ordTwoModPow_five_one_eq_four : ordTwoModPow 5 1 (by decide) = 4 := by
  have hle : ordTwoModPow 5 1 (by decide) ≤ 4 :=
    Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one (Units.ext (by decide : (2 : ZMod (5 ^ 1)) ^ 4 = 1)))
  have hpos := ordTwoModPow_pos 5 1 (by decide)
  have hval : (2 : ZMod (5 ^ 1)) ^ ordTwoModPow 5 1 (by decide) = 1 := by
    rw [show (2 : ZMod (5 ^ 1)) = (twoUnit 5 1 (by decide) : ZMod (5 ^ 1)) from rfl, ← Units.val_pow_eq_pow_val]
    exact congrArg Units.val (pow_orderOf_eq_one (twoUnit 5 1 (by decide)))
  generalize ordTwoModPow 5 1 (by decide) = o at hle hpos hval ⊢
  interval_cases o <;> first | rfl | exact absurd hval (by decide)

/-- Surviving `0`-based coset pairs `(a₁, a₂) ∈ [0, d₁)²` satisfying
`2^{-(a₂+1)} - 2^{-(a₁+1)} = q_{r d₁} (mod p)` (`1`-based pairs are `(a₁ + 1, a₂ + 1)`). -/
def survivingCosetPairs0 (p r : ℕ) [NeZero p] [NeZero (p ^ 1)] (hp_odd : p % 2 = 1) : Finset (ℕ × ℕ) :=
  let d₁ := ordTwoModPow p 1 hp_odd
  (Finset.range d₁ ×ˢ Finset.range d₁).filter fun ab =>
    ((2 : ZMod p) ^ (ab.2 + 1))⁻¹ - ((2 : ZMod p) ^ (ab.1 + 1))⁻¹ = ((shiftQuot p 1 (r * d₁) : ZMod (p ^ 1)).val : ZMod p)

/-- **Unique `p = 3, r = 1` surviving coset pair:** `(1, 0)` in `0`-based indexing (`(2, 1)` in `1`-based indexing). -/
theorem p3_r1_unique_surviving_coset_pair :
    survivingCosetPairs0 3 1 (by decide) = {(1, 0)} ∧
    (∀ a₁ a₂ : ℕ, a₁ < 2 → a₂ < 2 →
      (((2 : ZMod 3) ^ (a₂ + 1))⁻¹ - ((2 : ZMod 3) ^ (a₁ + 1))⁻¹ =
        ((shiftQuot 3 1 (1 * ordTwoModPow 3 1 (by decide)) : ZMod (3 ^ 1)).val : ZMod 3) ↔ (a₁, a₂) = (1, 0))) := by
  have hd := ordTwoModPow_three_one
  have h2i : (2 : ZMod 3)⁻¹ = 2 := by rw [← one_mul (2 : ZMod 3)⁻¹, ← (by decide : (2 : ZMod 3) * 2 = 1), mul_assoc, ZMod.mul_inv_of_unit _ (by decide), mul_one]
  have hq : ((shiftQuot 3 1 (1 * ordTwoModPow 3 1 (by decide)) : ZMod (3 ^ 1)).val : ZMod 3) = 1 := by
    rw [hd]; unfold shiftQuot; rw [show (2 ^ (1 * 2) - 1) / 3 = 1 by decide]; simp
  have hiff : ∀ a₁ a₂ : ℕ, a₁ < 2 → a₂ < 2 →
      (((2 : ZMod 3) ^ (a₂ + 1))⁻¹ - ((2 : ZMod 3) ^ (a₁ + 1))⁻¹ =
        ((shiftQuot 3 1 (1 * ordTwoModPow 3 1 (by decide)) : ZMod (3 ^ 1)).val : ZMod 3) ↔ (a₁, a₂) = (1, 0)) :=
    fun a₁ a₂ h1 h2 => by
      rw [hq]; interval_cases a₁ <;> interval_cases a₂ <;>
        simp only [Nat.reduceAdd, pow_one, show (2 : ZMod 3) ^ 2 = 1 by decide, inv_one, h2i] <;> decide
  refine ⟨?_, hiff⟩; ext ⟨a₁, a₂⟩; unfold survivingCosetPairs0; dsimp only
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton]
  exact ⟨fun ⟨⟨h1, h2⟩, he⟩ => (hiff a₁ a₂ (hd ▸ h1) (hd ▸ h2)).mp he,
    fun he => by rcases Prod.mk.inj he with ⟨rfl, rfl⟩; exact ⟨⟨by rw [hd]; decide, by rw [hd]; decide⟩, (hiff 1 0 (by decide) (by decide)).mpr rfl⟩⟩

/-! ## 3. Exact Coset-Norm Scaling (`M ≥ 2`) and Closed-Form `csCosetClosedForm` -/

/-- Squared Haar norm of `u` restricted to `0`-based coset `a ∈ [0, d₁)` (`c * 2^{-(a+1)} * H_1`). -/
def cosetNormSq0 {p M : ℕ} (_hp_odd : p % 2 = 1) (hM : 1 ≤ M)
    [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ M)] (c : ℤ) (u : (ZMod (p ^ M))ˣ → ℂ) (a : ℕ) : ℝ :=
  ((p ^ M).totient : ℝ)⁻¹ * ∑ y : (ZMod (p ^ M))ˣ,
    if modPCast hM (y : ZMod (p ^ M)) = (c : ZMod p) * ((2 : ZMod p) ^ (a + 1))⁻¹ then ‖u y‖ ^ 2 else 0

private lemma modPCast_twoUnit_inv_pow {p M a : ℕ} (hM : 1 ≤ M) (hp_odd : p % 2 = 1) [NeZero p] [NeZero (p ^ M)] :
    modPCast hM (((twoUnit p M hp_odd ^ a)⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) = ((2 : ZMod p) ^ a)⁻¹ := by
  have hm : (2 : ZMod p) ^ a * modPCast hM (((twoUnit p M hp_odd ^ a)⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) = 1 := by
    rw [← modPCast_twoUnit hM hp_odd, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, map_one]
  rw [← one_mul (modPCast _ _), ← ZMod.inv_mul_of_unit _ (isUnit_two_pow_mod_p hp_odd a), mul_assoc, hm, mul_one]

private lemma kpOp_coset_scale_general_c {p m : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ) [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (f : (ZMod (p ^ m))ˣ → ℂ) :
    ∀ a < ordTwoModPow p 1 hp_odd, ∀ z : (ZMod (p ^ (m + 1)))ˣ,
      modPCast (Nat.succ_pos m) z.val = (c : ZMod p) * ((2 : ZMod p) ^ 1)⁻¹ →
      kpOp p c m hp hp_odd hc w f ((twoUnit p (m + 1) hp_odd ^ a)⁻¹ * z) = ((w ^ a : ℝ) : ℂ) * kpOp p c m hp hp_odd hc w f z
  | 0, _, _, _ => by simp
  | a + 1, ha, z, hz => by
      have : Fact p.Prime := ⟨hp⟩
      have hih := kpOp_coset_scale_general_c hp hp_odd hc w f a (by omega) z hz
      set za := (twoUnit p (m + 1) hp_odd ^ a)⁻¹ * z
      have hza_mod : modPCast (Nat.succ_pos m) za.val = (c : ZMod p) * ((2 : ZMod p) ^ (a + 1))⁻¹ := by
        rw [show za.val = (((twoUnit p (m + 1) hp_odd ^ a)⁻¹ : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1))) * z.val from Units.val_mul _ _,
          map_mul, hz, modPCast_twoUnit_inv_pow (Nat.succ_pos m) hp_odd, mul_left_comm _ (c : ZMod p),
          show ((2 : ZMod p) ^ a)⁻¹ * ((2 : ZMod p) ^ 1)⁻¹ = ((2 : ZMod p) ^ (a + 1))⁻¹ by
            rw [show (2 : ZMod p) ^ (a + 1) = (2 : ZMod p) ^ a * (2 : ZMod p) ^ 1 by rw [← pow_add], mul_inv]]
      have hzero_end : ∀ k, k = 0 ∨ k = ordTwoModPow p (m + 1) hp_odd →
          ecOp p c m hp hc f (twoUnit p (m + 1) hp_odd ^ k * za) = 0 := fun k hk =>
        ecOp_eq_zero_of_not_mem hp hc f fun him => by
          rcases Finset.mem_image.mp him with ⟨x, _, hx⟩
          have hm := congrArg (fun u : (ZMod (p ^ (m + 1)))ˣ => modPCast (Nat.succ_pos m) u.val) hx
          have h2k : (2 : ZMod p) ^ k = 1 := hk.elim (fun h0 => by rw [h0, pow_zero])
            (fun hd => by rw [hd]; exact (two_pow_mod_p_eq_one_iff_ord_dvd hp_odd).mpr (ordTwoModPow_one_dvd_succ hp_odd))
          rw [ecEmbed_val, map_intCast, Units.val_mul, map_mul, Units.val_pow_eq_pow_val, map_pow,
            modPCast_twoUnit (Nat.succ_pos m) hp_odd, hza_mod, h2k, one_mul,
            show ((c + (p : ℤ) * x.val.val : ℤ) : ZMod p) = (c : ZMod p) by push_cast; simp] at hm
          have hc_ne : (c : ZMod p) ≠ 0 := fun h0 => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
          have h2t : (2 : ZMod p) ^ (a + 1) = 1 := by
            have hinv : ((2 : ZMod p) ^ (a + 1))⁻¹ = 1 := mul_left_cancel₀ hc_ne (by simpa using hm.symm)
            simpa [ZMod.mul_inv_of_unit _ (isUnit_two_pow_mod_p hp_odd (a + 1))] using (congrArg ((2 : ZMod p) ^ (a + 1) * ·) hinv).symm
          exact absurd (Nat.le_of_dvd (by omega) ((two_pow_mod_p_eq_one_iff_ord_dvd hp_odd).mp h2t)) (not_le_of_gt ha)
      have hstep : kpOp p c m hp hp_odd hc w f ((twoUnit p (m + 1) hp_odd ^ (a + 1))⁻¹ * z) = (w : ℂ) * kpOp p c m hp hp_odd hc w f za := by
        set dCod := ordTwoModPow p (m + 1) hp_odd; unfold kpOp mwOp; dsimp only; rw [mul_left_comm (w : ℂ)]; congr 1
        simp_rw [show ∀ n, twoUnit p (m + 1) hp_odd ^ (n + 1) * ((twoUnit p (m + 1) hp_odd ^ (a + 1))⁻¹ * z) =
            twoUnit p (m + 1) hp_odd ^ n * za from fun n => by dsimp [za]; group]
        have hL := Finset.sum_range_succ' (fun n => ((w ^ n : ℝ) : ℂ) * ecOp p c m hp hc f (twoUnit p (m + 1) hp_odd ^ n * za)) dCod
        have hR := Finset.sum_range_succ (fun n => ((w ^ n : ℝ) : ℂ) * ecOp p c m hp hc f (twoUnit p (m + 1) hp_odd ^ n * za)) dCod
        rw [hzero_end 0 (Or.inl rfl), mul_zero, add_zero] at hL; rw [hzero_end dCod (Or.inr rfl), mul_zero, add_zero] at hR
        rw [← hL.symm.trans hR, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [pow_succ, Complex.ofReal_mul]; ring
      rw [hstep, hih, ← mul_assoc, ← Complex.ofReal_mul, ← pow_succ']

private lemma statH1_coset_scale_general_c {p : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ) [NeZero p] [NeZero (p ^ 1)] :
    ∀ a < ordTwoModPow p 1 hp_odd, ∀ z : (ZMod (p ^ 1))ˣ,
      modPCast (by decide : 1 ≤ 1) z.val = (c : ZMod p) * ((2 : ZMod p) ^ 1)⁻¹ →
      statH1 p c hp hp_odd hc w ((twoUnit p 1 hp_odd ^ a)⁻¹ * z) = ((w ^ a : ℝ) : ℂ) * statH1 p c hp hp_odd hc w z := by
  intro a ha z hz; set d₁ := ordTwoModPow p 1 hp_odd; set cU : (ZMod (p ^ 1))ˣ := (isUnit_intCast_prime_pow hp hc).unit
  have hring : ∀ x : ZMod (p ^ 1), ZMod.ringEquivCongr (pow_one p) x = modPCast (by decide : 1 ≤ 1) x := fun x => by
    rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]
  have hz_eq : twoUnit p 1 hp_odd ^ 1 * z = cU := Units.ext <| (ZMod.ringEquivCongr (pow_one p)).injective <| by
    rw [hring, hring, Units.val_mul, map_mul, Units.val_pow_eq_pow_val, map_pow, modPCast_twoUnit (by decide) hp_odd, hz,
      mul_left_comm _ (c : ZMod p), ZMod.mul_inv_of_unit _ (isUnit_two_pow_mod_p hp_odd 1), mul_one]
    exact (show modPCast (by decide : 1 ≤ 1) cU.val = (c : ZMod p) by rw [IsUnit.unit_spec, map_intCast]).symm
  have huniq : ∀ b < d₁, ∀ n ∈ Finset.range d₁, twoUnit p 1 hp_odd ^ (n + 1) * ((twoUnit p 1 hp_odd ^ b)⁻¹ * z) = cU ↔ n = b :=
    fun b hb n hn => by
      refine ⟨fun he => ?_, fun h => by subst h; rw [show n + 1 = 1 + n by omega, pow_add, mul_assoc, mul_inv_cancel_left]; exact hz_eq⟩
      have hpow : twoUnit p 1 hp_odd ^ n = twoUnit p 1 hp_odd ^ b := by
        have hp1 : twoUnit p 1 hp_odd ^ (n + 1) * (twoUnit p 1 hp_odd ^ b)⁻¹ = twoUnit p 1 hp_odd ^ 1 :=
          mul_right_cancel (by rw [mul_assoc]; exact he.trans hz_eq.symm)
        have hm := congrArg (· * twoUnit p 1 hp_odd ^ b) hp1
        rw [inv_mul_cancel_right, show twoUnit p 1 hp_odd ^ (n + 1) = twoUnit p 1 hp_odd ^ 1 * twoUnit p 1 hp_odd ^ n by
          rw [← pow_add]; congr 1; omega] at hm
        exact mul_left_cancel hm
      have hlt := Finset.mem_range.mp hn
      have heq_lt : ∀ x y : ℕ, x ≤ y → y - x < d₁ → twoUnit p 1 hp_odd ^ x = twoUnit p 1 hp_odd ^ y → x = y := fun x y hxy hdy h => by
        by_contra hne
        exact absurd (Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one (mul_left_cancel (a := twoUnit p 1 hp_odd ^ x)
          (by rw [← pow_add, Nat.add_sub_of_le hxy, mul_one, h])))) (not_le_of_gt hdy)
      rcases le_total n b with hnb | hbn <;> [exact heq_lt n b hnb (by omega) hpow; exact (heq_lt b n hbn (by omega) hpow.symm).symm]
  unfold statH1; dsimp only
  rw [Finset.sum_eq_single a (fun n hn hne => ite_eq_right (mt (huniq a ha n hn).mp hne)) (fun h => absurd (Finset.mem_range.mpr ha) h),
      ite_eq_left ((huniq a ha a (Finset.mem_range.mpr ha)).mpr rfl),
      Finset.sum_eq_single 0 (fun n hn hne => ite_eq_right (by simpa using mt (huniq 0 (ordTwoModPow_pos p 1 hp_odd) n hn).mp hne))
        (fun h => absurd (Finset.mem_range.mpr (ordTwoModPow_pos p 1 hp_odd)) h),
      ite_eq_left (by simpa using hz_eq), pow_zero, Complex.ofReal_one, mul_one]; ring

/-- **Exact coset-norm scaling for all `M = m + 2 ≥ 2`, all odd `p`, `p ∤ c`, `w`, and `0`-based `a < d₁`:**
`‖g_{M, a}‖² = w^{2 a} ‖g_{M, 0}‖²`. -/
theorem primShell_coset_norm_sq_scaling_all_m_ge_two {p : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ) (m : ℕ)
    [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ (m + 2))] {a : ℕ} (ha : a < ordTwoModPow p 1 hp_odd) :
    cosetNormSq0 hp_odd (by omega : 1 ≤ m + 2) c (primShell p c hp hp_odd hc w (m + 1)) a =
      w ^ (2 * a) * cosetNormSq0 hp_odd (by omega : 1 ≤ m + 2) c (primShell p c hp hp_odd hc w (m + 1)) 0 := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
  have hcast_eq : ∀ z : (ZMod (p ^ (m + 2)))ˣ,
      modPCast (by omega : 1 ≤ m + 1) (unitCastDown p (m + 1) z).val = modPCast (by omega : 1 ≤ m + 2) z.val := fun z => by
    change modPCast (by omega : 1 ≤ m + 1) (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (m + 1))) (ZMod (p ^ (m + 1))) z.val) = _
    rw [← ZMod.natCast_zmod_val z.val, map_natCast, map_natCast, map_natCast]
  have hpt : ∀ z : (ZMod (p ^ (m + 2)))ˣ, modPCast (by omega : 1 ≤ m + 2) z.val = (c : ZMod p) * ((2 : ZMod p) ^ 1)⁻¹ →
      primShell p c hp hp_odd hc w (m + 1) ((twoUnit p (m + 2) hp_odd ^ a)⁻¹ * z) =
        ((w ^ a : ℝ) : ℂ) * primShell p c hp hp_odd hc w (m + 1) z := fun z hz => by
    have hstat_lo : fibrePullback p (m + 1) (statH p c hp hp_odd hc w m) ((twoUnit p (m + 2) hp_odd ^ a)⁻¹ * z) =
        ((w ^ a : ℝ) : ℂ) * fibrePullback p (m + 1) (statH p c hp hp_odd hc w m) z := by
      unfold fibrePullback
      rw [show unitCastDown p (m + 1) ((twoUnit p (m + 2) hp_odd ^ a)⁻¹ * z) = (twoUnit p (m + 1) hp_odd ^ a)⁻¹ * unitCastDown p (m + 1) z by
        rw [map_mul, map_inv, map_pow, show unitCastDown p (m + 1) (twoUnit p (m + 2) hp_odd) = twoUnit p (m + 1) hp_odd from
          Units.ext (map_ofNat (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (m + 1))) (ZMod (p ^ (m + 1)))) 2)]]
      cases m with
      | zero => exact statH1_coset_scale_general_c hp hp_odd hc w a ha (unitCastDown p 1 z) ((hcast_eq z).trans hz)
      | succ k =>
        have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
        exact kpOp_coset_scale_general_c hp hp_odd hc w (statH p c hp hp_odd hc w k) a ha (unitCastDown p (k + 2) z) ((hcast_eq z).trans hz)
    simp only [primShell, statH]; rw [kpOp_coset_scale_general_c hp hp_odd hc w (statH p c hp hp_odd hc w m) a ha z hz, hstat_lo]; ring
  have hmod_shift : ∀ z : (ZMod (p ^ (m + 2)))ˣ,
      modPCast (by omega : 1 ≤ m + 2) z.val = (c : ZMod p) * ((2 : ZMod p) ^ 1)⁻¹ ↔
      modPCast (by omega : 1 ≤ m + 2) (((twoUnit p (m + 2) hp_odd ^ a)⁻¹ * z : (ZMod (p ^ (m + 2)))ˣ) : ZMod (p ^ (m + 2))) =
        (c : ZMod p) * ((2 : ZMod p) ^ (a + 1))⁻¹ := fun z => by
    have : Fact p.Prime := ⟨hp⟩
    rw [Units.val_mul, map_mul, modPCast_twoUnit_inv_pow (by omega : 1 ≤ m + 2) hp_odd,
      show ((2 : ZMod p) ^ (a + 1))⁻¹ = ((2 : ZMod p) ^ a)⁻¹ * ((2 : ZMod p) ^ 1)⁻¹ by rw [pow_succ, mul_inv, pow_one], mul_left_comm (c : ZMod p)]
    exact ⟨fun h => by rw [h], fun h => (isUnit_two_pow_mod_p hp_odd a).inv.mul_left_cancel h⟩
  unfold cosetNormSq0; rw [mul_left_comm (w ^ (2 * a))]; congr 1; rw [Finset.mul_sum]; symm
  refine Fintype.sum_equiv (Equiv.mulLeft (twoUnit p (m + 2) hp_odd ^ a)⁻¹) _ _ fun z => ?_
  change w ^ (2 * a) * (if modPCast _ z.val = _ then ‖primShell _ _ _ _ _ _ _ z‖ ^ 2 else 0) =
    if modPCast _ (((twoUnit p (m + 2) hp_odd ^ a)⁻¹ * z : (ZMod (p ^ (m + 2)))ˣ) : ZMod (p ^ (m + 2))) = _ then _ else 0
  simp only [← hmod_shift z]
  by_cases hz : modPCast (by omega : 1 ≤ m + 2) z.val = (c : ZMod p) * ((2 : ZMod p) ^ 1)⁻¹
  · simp only [hz, ↓reduceIte]
    change w ^ (2 * a) * ‖primShell p c hp hp_odd hc w (m + 1) z‖ ^ 2 =
      ‖primShell p c hp hp_odd hc w (m + 1) ((twoUnit p (m + 2) hp_odd ^ a)⁻¹ * z)‖ ^ 2
    rw [hpt z hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← pow_mul, mul_comm a 2]
  · simp only [hz, ↓reduceIte, mul_zero]

/-- Pair-wise coset Cauchy-Schwarz factor `cs_pair(p, r, w) = ((1 - w^2)/(1 - w^{d₁})^2) * ∑ w^{a₁+a₂}`. -/
def csPairClosedForm (p r : ℕ) [NeZero p] [NeZero (p ^ 1)] (hp_odd : p % 2 = 1) (w : ℝ) : ℝ :=
  let d₁ := ordTwoModPow p 1 hp_odd
  ((1 - w ^ 2) / (1 - w ^ d₁) ^ 2) * ∑ ab ∈ survivingCosetPairs0 p r hp_odd, w ^ (ab.1 + ab.2)

/-- Full coset Cauchy-Schwarz factor `cs_coset(p, r, w) = ((1 - w^2)/(1 - w^{2 d₁})) * ∑ w^{a₁+a₂}`. -/
def csCosetClosedForm (p r : ℕ) [NeZero p] [NeZero (p ^ 1)] (hp_odd : p % 2 = 1) (w : ℝ) : ℝ :=
  let d₁ := ordTwoModPow p 1 hp_odd
  ((1 - w ^ 2) / (1 - w ^ (2 * d₁))) * ∑ ab ∈ survivingCosetPairs0 p r hp_odd, w ^ (ab.1 + ab.2)

/-- **Exact closed-form ratio identity:** `cs_coset(r) = cs_pair(r) * (1 - w^{d₁}) / (1 + w^{d₁})`. -/
theorem csCosetClosedForm_eq_csPair_mul_ratio {p r : ℕ} [NeZero p] [NeZero (p ^ 1)]
    (hp_odd : p % 2 = 1) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    let d₁ := ordTwoModPow p 1 hp_odd
    csCosetClosedForm p r hp_odd w = csPairClosedForm p r hp_odd w * ((1 - w ^ d₁) / (1 + w ^ d₁)) := by
  intro d₁; have hwd_lt : w ^ d₁ < 1 := pow_lt_one₀ hw0.le hw1 (ordTwoModPow_pos p 1 hp_odd).ne'
  have hwd_pos : 0 < w ^ d₁ := pow_pos hw0 d₁
  unfold csCosetClosedForm csPairClosedForm; dsimp only
  change (1 - w ^ 2) / (1 - w ^ (2 * d₁)) * ∑ ab ∈ survivingCosetPairs0 p r hp_odd, w ^ (ab.1 + ab.2) =
    ((1 - w ^ 2) / (1 - w ^ d₁) ^ 2 * ∑ ab ∈ survivingCosetPairs0 p r hp_odd, w ^ (ab.1 + ab.2)) * ((1 - w ^ d₁) / (1 + w ^ d₁))
  rw [show 1 - w ^ (2 * d₁) = (1 - w ^ d₁) * (1 + w ^ d₁) by rw [mul_comm, pow_mul]; ring]
  field_simp [(by linarith : 1 - w ^ d₁ ≠ 0), (by linarith : 1 + w ^ d₁ ≠ 0)]

/-! ## 4. Concrete `p = 3` and `p = 5`, `M = 3, w = 1/2` Witnesses -/

/-- **Concrete `p = 3` and `p = 5`, `M = 3, c = 1, w = 1/2, r = 1` witnesses:**
certifies diagonal annihilation, multiplicative off-diagonal vanishing, exact `M = 3` coset-norm
scaling, and exact `csCosetClosedForm` ratios via the general symbolic theorems. -/
theorem exact_p3_p5_m3_whalf_diag_annihilation_witnesses :
    let g3 := primShell 3 1 (by decide) (by decide) (by decide) (1 / 2) 2
    let g5 := primShell 5 1 (by decide) (by decide) (by decide) (1 / 2) 2
    (∀ a < 2, affineCosetPairIP (p := 3) (M := 3) (by decide) (by decide) 1 1 g3 a a = 0) ∧
    (∀ a₁ a₂ : ℕ, a₁ < 2 → a₂ < 2 → a₁ ≠ a₂ → multCosetPairIP (p := 3) (M := 3) (by decide) (by decide) 1 1 g3 a₁ a₂ = 0) ∧
    (∀ a < 2, cosetNormSq0 (p := 3) (M := 3) (by decide) (by decide) 1 g3 a = (1 / 2 : ℝ) ^ (2 * a) * cosetNormSq0 (p := 3) (M := 3) (by decide) (by decide) 1 g3 0) ∧
    (∀ a < 4, affineCosetPairIP (p := 5) (M := 3) (by decide) (by decide) 1 1 g5 a a = 0) ∧
    (∀ a₁ a₂ : ℕ, a₁ < 4 → a₂ < 4 → a₁ ≠ a₂ → multCosetPairIP (p := 5) (M := 3) (by decide) (by decide) 1 1 g5 a₁ a₂ = 0) ∧
    (∀ a < 4, cosetNormSq0 (p := 5) (M := 3) (by decide) (by decide) 1 g5 a = (1 / 2 : ℝ) ^ (2 * a) * cosetNormSq0 (p := 5) (M := 3) (by decide) (by decide) 1 g5 0) ∧
    csCosetClosedForm 3 1 (by decide) (1 / 2) = csPairClosedForm 3 1 (by decide) (1 / 2) * (3 / 5) ∧
    csCosetClosedForm 5 1 (by decide) (1 / 2) = csPairClosedForm 5 1 (by decide) (1 / 2) * (15 / 17) := by
  intro g3 g5; have hd3 := ordTwoModPow_three_one; have hd5 := ordTwoModPow_five_one_eq_four
  have h3a := (affine_shift_diag_annihilation_of_non_wieferich (p := 3) (M := 3) (r := 1) (c := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g3).1
  have h3m := (mult_shift_offdiag_eq_zero_diag_lock (p := 3) (M := 3) (r := 1) (c := 1) (by decide) (by decide) (by decide) (by decide) g3).2
  have h5a := (affine_shift_diag_annihilation_of_non_wieferich (p := 5) (M := 3) (r := 1) (c := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g5).1
  have h5m := (mult_shift_offdiag_eq_zero_diag_lock (p := 5) (M := 3) (r := 1) (c := 1) (by decide) (by decide) (by decide) (by decide) g5).2
  have hr3 := csCosetClosedForm_eq_csPair_mul_ratio (p := 3) (r := 1) (by decide) (w := 1 / 2) (by norm_num) (by norm_num)
  have hr5 := csCosetClosedForm_eq_csPair_mul_ratio (p := 5) (r := 1) (by decide) (w := 1 / 2) (by norm_num) (by norm_num)
  rw [hd3] at hr3; rw [hd5] at hr5
  exact ⟨fun a _ => h3a a, fun a₁ a₂ h1 h2 hne => h3m a₁ a₂ (by omega) (by omega) hne,
    fun a ha => primShell_coset_norm_sq_scaling_all_m_ge_two (p := 3) (c := 1) (by decide) (by decide) (by decide) (1 / 2) 1 (by omega),
    fun a _ => h5a a, fun a₁ a₂ h1 h2 hne => h5m a₁ a₂ (by omega) (by omega) hne,
    fun a ha => primShell_coset_norm_sq_scaling_all_m_ge_two (p := 5) (c := 1) (by decide) (by decide) (by decide) (1 / 2) 1 (by omega),
    by rw [hr3]; norm_num, by rw [hr5]; norm_num⟩

end

end CollatzAnalytic.PadicAdditiveFourierDiagonalAnnihilationAndCosetNormBase

/- APAF Bioinformatics | PadicAdditiveFourierDiagonalAnnihilationAndCosetNormBase.lean | Approved | 2026-12-29 -/
