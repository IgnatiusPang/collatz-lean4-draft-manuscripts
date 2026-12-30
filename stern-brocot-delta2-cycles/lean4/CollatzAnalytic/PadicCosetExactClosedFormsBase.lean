/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PadicH1CosetTensorEliminationBase
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Exact All-`M` `p = 3` and `p = 7` Coset Closed Forms & `H_1`-hat Orthogonality (`SB-735` Module 2 of 4)

Unconditional, non-closing closed forms for `B_coset(p, r, w)` at `p = 3` and `p = 7`, uniform
all-`M` bounds on `η_M(p, w, r)`, exact `M = 3` attainment for `p = 3, r = 1` across all
`w ∈ (0, 1)`, `widehat{H_1}`-coset block orthogonality, and exact `N_2` diagonal-block
`C_2 + tail` decomposition (`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`;
zero `MeasureTheory`, zero `Padic`, zero legacy `#613`/`#614`/`#689` hub imports, zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats`).
-/

namespace CollatzAnalytic.PadicCosetExactClosedFormsBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovWindowedParsevalCarryShellBase
open CollatzAnalytic.OddPrimeLqCollisionTrichotomyBase
open CollatzAnalytic.PadicMellinFactorisationBase
open CollatzAnalytic.PadicMellinShiftAutocorrBase
open CollatzAnalytic.PadicH1CosetTensorEliminationBase

/-! ## 1. Multiplicativity of `κ_r` Modulo `p` and Helper Order Lemmas -/

/-- Binomial linearity mod `p²`: `κ_r = r * κ_1` in `ZMod p` for every odd prime `p` and `r : ℕ`. -/
lemma kappaRModP_eq_mul_one {p r : ℕ} [NeZero p] [NeZero (p ^ 1)] (hp : p.Prime) (hp_odd : p % 2 = 1) :
    kappaRModP p r hp_odd = (r : ZMod p) * kappaRModP p 1 hp_odd := by
  set d₁ := ordTwoModPow p 1 hp_odd; set k₁ := (2 ^ d₁ - 1) / p
  have hdvd1 : p ∣ 2 ^ d₁ - 1 := (ZMod.natCast_eq_zero_iff (2 ^ d₁ - 1) p).mp <| by
    rw [Nat.cast_sub (Nat.one_le_pow d₁ 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, two_pow_ordTwoModPow_one_mod_p hp_odd, sub_self]
  have h2d1 : 2 ^ d₁ = 1 + p * k₁ := by have hge := Nat.one_le_pow d₁ 2 (by decide); have hc := Nat.mul_div_cancel' hdvd1; change p * k₁ = 2 ^ d₁ - 1 at hc; omega
  have hind : ∀ n : ℕ, ((p ^ 2 : ℕ) : ℤ) ∣ ((2 ^ (n * d₁) : ℕ) : ℤ) - (1 + (n : ℤ) * (p : ℤ) * k₁) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨q, hq⟩ := ih; refine ⟨(1 + (p : ℤ) * k₁) * q + (n : ℤ) * k₁ * k₁, ?_⟩
      have hstep : ((2 ^ ((n + 1) * d₁) : ℕ) : ℤ) = ((2 ^ (n * d₁) : ℕ) : ℤ) * (1 + (p : ℤ) * k₁) := by
        rw [Nat.add_mul, one_mul, pow_add, Nat.cast_mul, h2d1]; push_cast; rfl
      rw [hstep, show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; rfl]; push_cast at hq ⊢; linear_combination (1 + (p : ℤ) * k₁) * hq
  have hdvd_r : p ∣ 2 ^ (r * d₁) - 1 := (ZMod.natCast_eq_zero_iff (2 ^ (r * d₁) - 1) p).mp <| by
    rw [Nat.cast_sub (Nat.one_le_pow _ 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, mul_comm, pow_mul, two_pow_ordTwoModPow_one_mod_p hp_odd, one_pow, sub_self]
  have hqr : ((2 ^ (r * d₁) : ℕ) : ℤ) - 1 = (p : ℤ) * (((2 ^ (r * d₁) - 1) / p : ℕ) : ℤ) := by
    have hge := Nat.one_le_pow (r * d₁) 2 (by decide); have hc := Nat.mul_div_cancel' hdvd_r
    have hz : ((2 ^ (r * d₁) : ℕ) : ℤ) = 1 + (p : ℤ) * (((2 ^ (r * d₁) - 1) / p : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 ^ (r * d₁) = 1 + p * ((2 ^ (r * d₁) - 1) / p))
    linarith
  obtain ⟨q, hq⟩ := hind r
  have hp_dvd : (p : ℤ) ∣ (((2 ^ (r * d₁) - 1) / p : ℕ) : ℤ) - (r : ℤ) * k₁ :=
    ⟨q, mul_left_cancel₀ (by exact_mod_cast hp.pos.ne' : (p : ℤ) ≠ 0) (by
      have hq' : ((2 ^ (r * d₁) : ℕ) : ℤ) - (1 + (r : ℤ) * (p : ℤ) * k₁) = (p : ℤ) * ((p : ℤ) * q) := by
        rw [show ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) by push_cast; ring] at hq; rw [show (p : ℤ) * ((p : ℤ) * q) = (p : ℤ) * (p : ℤ) * q by ring]; exact hq
      calc (p : ℤ) * ((((2 ^ (r * d₁) - 1) / p : ℕ) : ℤ) - (r : ℤ) * k₁) = (p : ℤ) * (((2 ^ (r * d₁) - 1) / p : ℕ) : ℤ) - (r : ℤ) * (p : ℤ) * k₁ := by ring
        _ = ((2 ^ (r * d₁) : ℕ) : ℤ) - (1 + (r : ℤ) * (p : ℤ) * k₁) := by linarith
        _ = (p : ℤ) * ((p : ℤ) * q) := hq')⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, sub_eq_zero] at hz
  unfold kappaRModP; simpa [one_mul] using hz

private lemma bCoset_singleton_eq {p r s σ : ℕ} [NeZero p] [NeZero (p ^ 1)] (hp_odd : p % 2 = 1)
    (hact : cosetActiveSet p r hp_odd = {s}) (hσ : σ ∈ Finset.Icc 1 (ordTwoModPow p 1 hp_odd))
    (heq : ((2 : ZMod p) ^ s)⁻¹ + kappaRModP p r hp_odd = ((2 : ZMod p) ^ σ)⁻¹) (w : ℝ) :
    bCoset p r hp_odd w =
      w ^ ((s - 1) + (σ - 1)) / ∑ j ∈ Finset.Icc 1 (ordTwoModPow p 1 hp_odd), w ^ (2 * (j - 1)) := by
  unfold bCoset cosetWeightCoeff
  rw [hact, Finset.sum_singleton, ite_eq_left (by simp), sigmaCoset_eq_of_mem hp_odd hσ heq]

private lemma zmod_inv_eq {N : ℕ} [NeZero N] {a b : ZMod N} (hu : IsUnit a) (hm : a * b = 1) : a⁻¹ = b := by
  rw [← mul_one a⁻¹, ← hm, ← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]

private lemma zmod3_inv2_1 : ((2 : ZMod 3) ^ 1)⁻¹ = 2 := zmod_inv_eq (isUnit_two_pow_mod_p (p := 3) (by decide) 1) (by decide)
private lemma zmod3_inv2_2 : ((2 : ZMod 3) ^ 2)⁻¹ = 1 := zmod_inv_eq (isUnit_two_pow_mod_p (p := 3) (by decide) 2) (by decide)
private lemma zmod7_inv2_1 : ((2 : ZMod 7) ^ 1)⁻¹ = 4 := zmod_inv_eq (isUnit_two_pow_mod_p (p := 7) (by decide) 1) (by decide)
private lemma zmod7_inv2_2 : ((2 : ZMod 7) ^ 2)⁻¹ = 2 := zmod_inv_eq (isUnit_two_pow_mod_p (p := 7) (by decide) 2) (by decide)
private lemma zmod7_inv2_3 : ((2 : ZMod 7) ^ 3)⁻¹ = 1 := zmod_inv_eq (isUnit_two_pow_mod_p (p := 7) (by decide) 3) (by decide)

/-! ## 2. Exact All-`M` Closed Form and `M = 3` Attainment for `p = 3` -/

lemma ordTwoModPow_three_one : ordTwoModPow 3 1 (by decide) = 2 := by
  have : Fact (1 < 3 ^ 1) := ⟨by decide⟩
  exact ordTwoModPow_eq_of_Ioo (by decide) (by decide) (by decide) (by decide)

lemma kappaRModP_three (r : ℕ) : kappaRModP 3 r (by decide) = (r : ZMod 3) := by
  rw [kappaRModP_eq_mul_one (by decide) (by decide)]; unfold kappaRModP; rw [ordTwoModPow_three_one]
  change (r : ZMod 3) * (1 : ZMod 3) = (r : ZMod 3); rw [mul_one]

/-- **Exact `p = 3` closed form:** `B_coset(3, r, w) = w / (1 + w^2)` for all `3 ∤ r` and `w : ℝ`. -/
theorem bCoset_three_eq_w_div_one_add_sq {r : ℕ} (hr : ¬ 3 ∣ r) (w : ℝ) :
    bCoset 3 r (by decide) w = w / (1 + w ^ 2) := by
  have hd : ordTwoModPow 3 1 (by decide) = 2 := ordTwoModPow_three_one
  have hden : ∑ j ∈ Finset.Icc 1 (ordTwoModPow 3 1 (by decide)), w ^ (2 * (j - 1)) = 1 + w ^ 2 := by
    rw [hd]; norm_num [Finset.sum_Icc_succ_top]
  have hcase : ∀ (k s σ : ℕ), r % 3 = k → s ∈ Finset.Icc 1 2 → σ ∈ Finset.Icc 1 2 →
      ((2 : ZMod 3) ^ s)⁻¹ + (k : ZMod 3) = ((2 : ZMod 3) ^ σ)⁻¹ →
      (∀ s' ∈ Finset.Icc 1 2, ∀ σ' ∈ Finset.Icc 1 2, ((2 : ZMod 3) ^ s')⁻¹ + (k : ZMod 3) = ((2 : ZMod 3) ^ σ')⁻¹ → s' = s) →
      bCoset 3 r (by decide) w = w ^ ((s - 1) + (σ - 1)) / (1 + w ^ 2) := by
    intro k s σ hk hs hσ heq huniq
    have hκ : kappaRModP 3 r (by decide) = (k : ZMod 3) := by rw [kappaRModP_three, ← ZMod.natCast_mod, hk]
    have hact : cosetActiveSet 3 r (by decide) = {s} := by
      ext s'; rw [mem_cosetActiveSet_iff, hd, hκ, Finset.mem_singleton]
      exact ⟨fun ⟨hs', ⟨σ', hσ', h'⟩⟩ => huniq s' hs' σ' hσ' h', fun h => h ▸ ⟨hs, ⟨σ, hσ, heq⟩⟩⟩
    rw [bCoset_singleton_eq (by decide) hact (hd ▸ hσ) (hκ ▸ heq), hden]
  rcases (by omega : r % 3 = 1 ∨ r % 3 = 2) with h1 | h2
  · rw [hcase 1 2 1 h1 (by decide) (by decide) (by rw [zmod3_inv2_2, zmod3_inv2_1]; decide) (fun s' hs' σ' hσ' h' => by
      obtain ⟨hs1, hs2⟩ := Finset.mem_Icc.mp hs'; obtain ⟨hσ1, hσ2⟩ := Finset.mem_Icc.mp hσ'
      interval_cases s' <;> interval_cases σ' <;> simp only [zmod3_inv2_1, zmod3_inv2_2] at h' <;> first | rfl | exact absurd h' (by decide))]; norm_num
  · rw [hcase 2 1 2 h2 (by decide) (by decide) (by rw [zmod3_inv2_1, zmod3_inv2_2]; decide) (fun s' hs' σ' hσ' h' => by
      obtain ⟨hs1, hs2⟩ := Finset.mem_Icc.mp hs'; obtain ⟨hσ1, hσ2⟩ := Finset.mem_Icc.mp hσ'
      interval_cases s' <;> interval_cases σ' <;> simp only [zmod3_inv2_1, zmod3_inv2_2] at h' <;> first | rfl | exact absurd h' (by decide))]; norm_num

/-- **Uniform all-`M` bound for `p = 3`:** `η_M(3, w, r) ≤ w / (1 + w^2)` for all `m ≥ 1`, `3 ∤ r`, `w > 0`. -/
theorem eta_m_three_le_w_div_one_add_sq_all_m {m r : ℕ} [NeZero (3 ^ m)] [NeZero (3 ^ (m + 1))]
    (hr : ¬ 3 ∣ r) {w : ℝ} (hw0 : 0 < w)
    (f : (ZMod (3 ^ m))ˣ → ℂ) (hg_pos : 0 < haarNormSq (kpOp 3 1 m (by decide) (by decide) (by decide) w f)) :
    ‖shiftAutocorrRho 3 1 (m + 1) (r * ordTwoModPow 3 1 (by decide))
      (kpOp 3 1 m (by decide) (by decide) (by decide) w f)‖ ≤ w / (1 + w ^ 2) :=
  (eta_m_le_bCoset_all_m (by decide) (by decide) (by decide) r hw0 f hg_pos).trans_eq
    (bCoset_three_eq_w_div_one_add_sq hr w)

lemma w_div_one_add_sq_lt_half {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) : w / (1 + w ^ 2) < 1 / 2 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith

/-- Telescoping exact inversion of `K_rad`: if `ψ(h) = φ(h) - w^{d₁} φ(2^{d₁} h)` on `H_1`,
then `(K_rad ψ)(h) = √p (1 - w) * φ(h)`. -/
private lemma kRadOp_eq_of_coboundary {p M : ℕ} [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ M)]
    (hM : 1 ≤ M) (hp_odd : p % 2 = 1) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (φ ψ : h1Subgroup p M → ℂ)
    (hrec : ∀ h : h1Subgroup p M, ψ h = φ h - ((w ^ ordTwoModPow p 1 hp_odd : ℝ) : ℂ) * φ (twoPowD1H1 p M hM hp_odd * h))
    (h : h1Subgroup p M) :
    kRadOp p M hM hp_odd w ψ h = (((Real.sqrt p * (1 - w) : ℝ) : ℂ)) * φ h := by
  set d₁ := ordTwoModPow p 1 hp_odd; set dCod := ordTwoModPow p M hp_odd; set q := dCod / d₁
  set t := twoPowD1H1 p M hM hp_odd
  have hdvd : d₁ ∣ dCod := by
    have : NeZero (p ^ (M - 1 + 1)) := by rw [Nat.sub_add_cancel hM]; infer_instance
    simpa [Nat.sub_add_cancel hM] using (ordTwoModPow_one_dvd_succ (p := p) (m := M - 1) hp_odd)
  have hqd : q * d₁ = dCod := Nat.div_mul_cancel hdvd
  have htq : t ^ q = 1 := Subtype.ext <| Units.ext <| by
    have hv : ((t ^ q).1 : (ZMod (p ^ M))ˣ) = twoUnit p M hp_odd ^ dCod := by
      rw [Subgroup.coe_pow]; change (twoUnit p M hp_odd ^ d₁) ^ q = _; rw [← pow_mul, mul_comm, hqd]
    rw [hv]; exact congrArg Units.val (pow_orderOf_eq_one (twoUnit p M hp_odd))
  have htel_n : ∀ n : ℕ, ∑ j ∈ Finset.range n, (((w ^ (j * d₁) : ℝ) : ℂ)) * ψ (t ^ j * h) = φ h - (((w ^ (n * d₁) : ℝ) : ℂ)) * φ (t ^ n * h) := fun n => by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hrec (t ^ k * h), mul_sub,
        show (((w ^ (k * d₁) : ℝ) : ℂ)) * (((w ^ d₁ : ℝ) : ℂ) * φ (t * (t ^ k * h))) = (((w ^ ((k + 1) * d₁) : ℝ) : ℂ)) * φ (t ^ (k + 1) * h) by
          rw [← mul_assoc, ← Complex.ofReal_mul, ← pow_add, show k * d₁ + d₁ = (k + 1) * d₁ by ring, show t * (t ^ k * h) = t ^ (k + 1) * h by rw [← mul_assoc, ← pow_succ']]]
      ring
  have htel := htel_n q; rw [hqd, htq, one_mul] at htel
  have h1wd_ne : (1 - (w : ℂ) ^ dCod) ≠ 0 := by
    exact_mod_cast (by linarith [pow_lt_one₀ hw0.le hw1 (ordTwoModPow_pos p M hp_odd).ne'] : 1 - w ^ dCod ≠ 0)
  unfold kRadOp; dsimp only; change (((Real.sqrt p * (1 - w) / (1 - w ^ dCod)) : ℝ) : ℂ) * _ = _
  rw [htel, show φ h - ((w ^ dCod : ℝ) : ℂ) * φ h = (1 - (w : ℂ) ^ dCod) * φ h by push_cast; ring]
  push_cast; field_simp [h1wd_ne]

/-- **Exact `M = 3` attainment for `p = 3, r = 1` across ALL `w ∈ (0, 1)`:**
an explicit nonzero `f ∈ V_2` attains `shiftAutocorrRho 3 1 3 2 (K_3 f) = w / (1 + w^2)`. -/
theorem eta_m_three_attained_at_m3 {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    ∃ f : (ZMod (3 ^ 2))ˣ → ℂ, inVM 3 2 f ∧
      0 < haarNormSq (kpOp 3 1 2 (by decide) (by decide) (by decide) w f) ∧
      shiftAutocorrRho 3 1 3 2 (kpOp 3 1 2 (by decide) (by decide) (by decide) w f) =
        ((w / (1 + w ^ 2) : ℝ) : ℂ) := by
  let phiN : ℕ → ℂ := fun z => match z with | 2 => 1 | 5 => 1 | 8 => -2 | _ => 0
  let φ : h1Subgroup 3 3 → ℂ := fun h => phiN ((h.1 : ZMod (3 ^ 3)).val / 3)
  let f : (ZMod (3 ^ 2))ˣ → ℂ := fun y => match y.val.val with
    | 1 => -((w ^ 2 : ℝ) : ℂ) | 4 => 2 * ((w ^ 2 : ℝ) : ℂ) | 7 => -((w ^ 2 : ℝ) : ℂ)
    | 2 => 1 | 5 => 1 | 8 => -2 | _ => 0
  have hd : ordTwoModPow 3 1 (by decide) = 2 := ordTwoModPow_three_one
  have hunit9 : ∀ (a : ℕ) (ha : Nat.Coprime a (3 ^ 2)), a < 9 →
      (ZMod.unitOfCoprime a ha : (ZMod (3 ^ 2))ˣ).val.val = a := fun a _ hlt => by
    change (a : ZMod 9).val = a; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hmod3 : ∀ u ∈ h1Subgroup 3 3, (u : ZMod 27).val % 3 = 1 := fun u hu => by
    have hm := (mem_h1Subgroup_iff (by decide : 1 ≤ 3) u).mp hu
    have hcast : ((u.val.val : ℕ) : ZMod 3) = 1 := by
      have : modPCast (p := 3) (M := 3) (by decide) ((u.val.val : ℕ) : ZMod 27) = ((u.val.val : ℕ) : ZMod 3) := map_natCast _ _
      rw [ZMod.natCast_zmod_val] at this; exact this.symm.trans hm
    have hmod := congrArg ZMod.val hcast; rwa [ZMod.val_natCast, ZMod.val_one] at hmod
  have hrec : ∀ h : h1Subgroup 3 3, ecOp 3 1 2 (by decide) (by decide) f h.1 =
      ((Real.sqrt 3 : ℝ) : ℂ) * (φ h - ((w ^ 2 : ℝ) : ℂ) * φ (twoPowD1H1 3 3 (by decide) (by decide) * h)) := by
    intro ⟨u, hu⟩; have hv := hmod3 u hu; have hlt := ZMod.val_lt u.val
    set z := u.val.val / 3; have hz_lt : z < 9 := by omega
    have hu_eq : u.val.val = 1 + 3 * z := by omega
    have ht_eq : ((twoPowD1H1 3 3 (by decide) (by decide) * ⟨u, hu⟩ : h1Subgroup 3 3).1 : ZMod 27).val / 3 = (4 * z + 1) % 9 := by
      have hcoe : ((twoPowD1H1 3 3 (by decide) (by decide) * ⟨u, hu⟩ : h1Subgroup 3 3).1 : ZMod 27) =
          (2 : ZMod 27) ^ 2 * u.val := by
        rw [Subgroup.coe_mul, Units.val_mul]
        change ((twoUnit 3 3 (by decide) ^ ordTwoModPow 3 1 (by decide) : (ZMod 27)ˣ) : ZMod 27) * u.val = _
        rw [Units.val_pow_eq_pow_val, hd]; rfl
      rw [hcoe, ← ZMod.natCast_zmod_val u.val, hu_eq,
        show (2 : ZMod 27) ^ 2 * ((1 + 3 * z : ℕ) : ZMod 27) = ((4 * (1 + 3 * z) : ℕ) : ZMod 27) by push_cast; ring,
        ZMod.val_natCast]; omega
    have hφ1 : φ ⟨u, hu⟩ = phiN z := rfl
    have hφ2 : φ (twoPowD1H1 3 3 (by decide) (by decide) * ⟨u, hu⟩) = phiN ((4 * z + 1) % 9) := by
      dsimp only [φ]; rw [ht_eq]
    by_cases hzd : z % 3 = 0
    · have hnot : u ∉ Finset.univ.image (ecEmbed 3 1 2 (by decide) (by decide)) := by
        rintro him; rcases Finset.mem_image.mp him with ⟨y, _, hy⟩
        have hv2 : (ecEmbed 3 1 2 (by decide) (by decide) y : ZMod 27).val = (1 + 3 * y.val.val) % 27 := by
          rw [ecEmbed_val]; norm_cast
        have hylt := ZMod.val_lt y.val
        have h13 : (1 + 3 * y.val.val) % 27 = 1 + 3 * z := by rw [← hv2, hy, hu_eq]
        have hcop : Nat.Coprime y.val.val (3 ^ 2) := (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact y.isUnit)
        have h3d : 3 ∣ Nat.gcd y.val.val (3 ^ 2) := Nat.dvd_gcd (by omega) (by decide)
        rw [hcop.gcd_eq_one] at h3d; omega
      rw [ecOp_eq_zero_of_not_mem (by decide) (by decide) f hnot, hφ1, hφ2]
      rcases (by omega : z = 0 ∨ z = 3 ∨ z = 6) with h | h | h <;> (rw [h]; norm_num [phiN])
    · have hcop : Nat.Coprime z (3 ^ 2) := ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr (by omega)).symm.pow_right 2
      let y : (ZMod (3 ^ 2))ˣ := ZMod.unitOfCoprime z hcop
      have hyv : y.val.val = z := hunit9 z hcop hz_lt
      have hy_eq : ecEmbed 3 1 2 (by decide) (by decide) y = u := Units.ext <| ZMod.val_injective 27 <| by
        rw [ecEmbed_val, hyv]; change ((1 + 3 * z : ℕ) : ZMod 27).val = u.val.val
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), hu_eq]
      have hec := ecOp_apply_embed (p := 3) (c := 1) (m := 2) (by decide) (by decide) f y; rw [hy_eq] at hec
      change ecOp 3 1 2 (by decide) (by decide) f u = _; rw [hec]; congr 1
      rw [hφ1, hφ2]; dsimp only [f]; rw [hyv]
      rcases (by omega : z = 1 ∨ z = 2 ∨ z = 4 ∨ z = 5 ∨ z = 7 ∨ z = 8) with h | h | h | h | h | h <;> rw [h] <;> norm_num [phiN]
      ring
  have hrad : ∀ h : h1Subgroup 3 3, kRadOp 3 3 (by decide) (by decide) w (fun u => ecOp 3 1 2 (by decide) (by decide) f u.1) h =
      ((3 * (1 - w) : ℝ) : ℂ) * φ h := fun h => by
    have h1 := kRadOp_eq_of_coboundary (p := 3) (M := 3) (by decide) (by decide) hw0 hw1
      (fun u => ((Real.sqrt 3 : ℝ) : ℂ) * φ u) (fun u => ecOp 3 1 2 (by decide) (by decide) f u.1)
      (fun u => by rw [hd, hrec u]; push_cast; ring) h
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    rw [h1, ← mul_assoc]; congr 1; rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (by rw [show Real.sqrt ((3 : ℕ) : ℝ) = Real.sqrt 3 by norm_num]; nlinarith)
  have hvm : inVM 3 2 f := by
    unfold inVM; simp only [le_refl, ↓reduceDIte]; intro y₀
    have hlt := ZMod.val_lt y₀.val
    have hne : y₀.val.val ≠ 0 := fun h0 => not_isUnit_zero (ZMod.val_injective 3 (h0.trans (ZMod.val_zero (n := 3)).symm) ▸ y₀.isUnit)
    have hfib : ∀ (a b c : ℕ) (ha : Nat.Coprime a (3 ^ 2)) (hb : Nat.Coprime b (3 ^ 2)) (hc : Nat.Coprime c (3 ^ 2)),
        y₀.val.val = a % 3 → a < 9 → b < 9 → c < 9 → a % 3 = b % 3 → a % 3 = c % 3 → a ≠ b → a ≠ c → b ≠ c →
        ∑ y ∈ Finset.univ.filter (fun y : (ZMod (3 ^ 2))ˣ => (ZMod.cast (y : ZMod (3 ^ 2)) : ZMod 3) = (y₀ : ZMod 3)), f y =
          f (ZMod.unitOfCoprime a ha) + f (ZMod.unitOfCoprime b hb) + f (ZMod.unitOfCoprime c hc) := by
      intro a b c ha hb hc h0 hla hlb hlc hab hac hneab hneac hnebc
      have hset : Finset.univ.filter (fun y : (ZMod (3 ^ 2))ˣ => (ZMod.cast (y : ZMod (3 ^ 2)) : ZMod 3) = (y₀ : ZMod 3)) =
          {ZMod.unitOfCoprime a ha, ZMod.unitOfCoprime b hb, ZMod.unitOfCoprime c hc} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hy; have hy' : y.val.val % 3 = a % 3 := by
            have := congrArg ZMod.val hy; rw [ZMod.cast_eq_val, ZMod.val_natCast, h0] at this; exact this
          have hyl := ZMod.val_lt y.val
          rcases (by omega : y.val.val = a ∨ y.val.val = b ∨ y.val.val = c) with h | h | h
          · left; exact Units.ext (ZMod.val_injective 9 (h.trans (hunit9 a ha hla).symm))
          · right; left; exact Units.ext (ZMod.val_injective 9 (h.trans (hunit9 b hb hlb).symm))
          · right; right; exact Units.ext (ZMod.val_injective 9 (h.trans (hunit9 c hc hlc).symm))
        · rintro (rfl | rfl | rfl) <;> (apply ZMod.val_injective 3; rw [ZMod.cast_eq_val]; change _ % 9 % 3 = _; rw [h0]; omega)
      have hnab : ZMod.unitOfCoprime a ha ≠ ZMod.unitOfCoprime b hb := fun h => hneab (by
        have := congrArg (fun u : (ZMod (3 ^ 2))ˣ => u.val.val) h; rwa [hunit9 a ha hla, hunit9 b hb hlb] at this)
      have hnac : ZMod.unitOfCoprime a ha ≠ ZMod.unitOfCoprime c hc := fun h => hneac (by
        have := congrArg (fun u : (ZMod (3 ^ 2))ˣ => u.val.val) h; rwa [hunit9 a ha hla, hunit9 c hc hlc] at this)
      have hnbc : ZMod.unitOfCoprime b hb ≠ ZMod.unitOfCoprime c hc := fun h => hnebc (by
        have := congrArg (fun u : (ZMod (3 ^ 2))ˣ => u.val.val) h; rwa [hunit9 b hb hlb, hunit9 c hc hlc] at this)
      rw [hset, Finset.sum_insert (by simp [hnab, hnac]), Finset.sum_insert (by simp [hnbc]), Finset.sum_singleton, add_assoc]
    interval_cases h0 : y₀.val.val
    · exact absurd rfl hne
    · rw [hfib 1 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      dsimp only [f]; rw [hunit9 1 _ (by decide), hunit9 4 _ (by decide), hunit9 7 _ (by decide)]; norm_num; ring
    · rw [hfib 2 5 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      dsimp only [f]; rw [hunit9 2 _ (by decide), hunit9 5 _ (by decide), hunit9 8 _ (by decide)]; norm_num
  have hκ1 : kappaRModP 3 1 (by decide) = 1 := by rw [kappaRModP_three]; rfl
  have hact1 : cosetActiveSet 3 1 (by decide) = {2} := by
    ext s; rw [mem_cosetActiveSet_iff, hd, hκ1]; simp only [Finset.mem_Icc, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hs1, hs2⟩, ⟨σ, ⟨hσ1, hσ2⟩, h'⟩⟩ => by
      interval_cases s <;> interval_cases σ <;> simp only [zmod3_inv2_1, zmod3_inv2_2] at h' <;> first | rfl | exact absurd h' (by decide),
      fun h => by rw [h]; exact ⟨by omega, ⟨1, by omega, by rw [zmod3_inv2_2, zmod3_inv2_1]; decide⟩⟩⟩
  have hsig2 : sigmaCoset 3 1 2 (by decide) = 1 :=
    sigmaCoset_eq_of_mem (by decide) (by rw [hd]; decide) (by rw [hκ1, zmod3_inv2_2, zmod3_inv2_1]; decide)
  have hinv7 : (((twoUnit 3 3 (by decide) ^ 2)⁻¹ : (ZMod 27)ˣ) : ZMod 27) = 7 := by
    have hm : ((twoUnit 3 3 (by decide) ^ 2 : (ZMod 27)ˣ) : ZMod 27) * 7 = 1 := by
      rw [Units.val_pow_eq_pow_val]; change (2 : ZMod 27) ^ 2 * 7 = 1; decide
    have hu' : (((twoUnit 3 3 (by decide) ^ 2)⁻¹ : (ZMod 27)ˣ) : ZMod 27) * ((twoUnit 3 3 (by decide) ^ 2 : (ZMod 27)ˣ) : ZMod 27) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc (((twoUnit 3 3 (by decide) ^ 2)⁻¹ : (ZMod 27)ˣ) : ZMod 27) = _ * _ * 7 := by rw [mul_assoc, hm, mul_one]
      _ = 7 := by rw [hu', one_mul]
  have hφ_fixed : ∀ h : h1Subgroup 3 3, ∀ hs : 2 ∈ cosetActiveSet 3 1 (by decide),
      φ (cosetShiftMap 3 3 1 2 (by decide) (by decide) (by decide) hs h) = φ h := by
    intro ⟨u, hu⟩ hs; have hv_m := hmod3 u hu; have hlt := ZMod.val_lt u.val
    set z := u.val.val / 3
    have hz : z < 9 := by omega
    have hu_eq : u.val.val = 1 + 3 * z := by omega
    have hval : (((cosetShiftMap 3 3 1 2 (by decide) (by decide) (by decide) hs ⟨u, hu⟩).1 : ZMod 27).val) =
        (4 + 6 * z) % 27 := by
      dsimp only [cosetShiftMap]; rw [IsUnit.unit_spec, hsig2, hd]; unfold shiftArg shiftQuot
      have h_eq : (2 : ZMod 27) ^ 1 * ((((2 ^ (1 * 2) - 1) / 3 : ℕ) : ZMod 27) * (1 : ZMod 27) +
          (2 : ZMod 27) ^ (1 * 2) * (cosetElem 3 3 (by decide) 2 ⟨u, hu⟩ : ZMod 27)) =
          ((4 + 6 * z : ℕ) : ZMod 27) := by
        rw [show (2 ^ (1 * 2) - 1) / 3 = 1 by decide]
        change (2 : ZMod 27) ^ 1 * ((1 : ZMod 27) * 1 + (2 : ZMod 27) ^ 2 *
          ((((twoUnit 3 3 (by decide) ^ 2)⁻¹ : (ZMod 27)ˣ) : ZMod 27) * u.val)) = _
        rw [hinv7, ← ZMod.natCast_zmod_val u.val, hu_eq]; push_cast
        have h27 : (27 : ZMod 27) = 0 := ZMod.natCast_self 27
        have h54 : (54 : ZMod 27) = 0 := by rw [show (54 : ZMod 27) = 2 * 27 by norm_num, h27, mul_zero]
        have h162 : (162 : ZMod 27) = 0 := by rw [show (162 : ZMod 27) = 6 * 27 by norm_num, h27, mul_zero]
        calc (2 : ZMod 27) ^ 1 * (1 * 1 + 2 ^ 2 * (7 * (1 + 3 * (z : ZMod 27))))
            = 4 + 6 * (z : ZMod 27) + 54 + 162 * (z : ZMod 27) := by ring
          _ = 4 + 6 * (z : ZMod 27) := by rw [h54, h162]; ring
      change ((2 : ZMod 27) ^ 1 * ((((2 ^ (1 * 2) - 1) / 3 : ℕ) : ZMod 27) * (1 : ZMod 27) +
          (2 : ZMod 27) ^ (1 * 2) * (cosetElem 3 3 (by decide) 2 ⟨u, hu⟩ : ZMod 27))).val = _
      rw [h_eq, ZMod.val_natCast]
    have hφ1 : φ (cosetShiftMap 3 3 1 2 (by decide) (by decide) (by decide) hs ⟨u, hu⟩) = phiN ((4 + 6 * z) % 27 / 3) := by
      dsimp only [φ]; rw [hval]
    have hφ2 : φ ⟨u, hu⟩ = phiN z := rfl
    rw [hφ1, hφ2]; interval_cases z <;> norm_num [phiN]
  have h1 := (mem_h1Subgroup_iff (by decide : 1 ≤ 3) (ZMod.unitOfCoprime 7 (by decide : Nat.Coprime 7 (3 ^ 3)))).mpr <| by
    rw [show ((ZMod.unitOfCoprime 7 (by decide : Nat.Coprime 7 (3 ^ 3)) : (ZMod (3 ^ 3))ˣ) : ZMod 27) = ((7 : ℕ) : ZMod 27) from rfl, map_natCast]; decide
  have hv7 : ((ZMod.unitOfCoprime 7 (by decide) : (ZMod (3 ^ 3))ˣ) : ZMod 27).val / 3 = 2 := by change ((7 : ℕ) : ZMod 27).val / 3 = 2; rw [ZMod.val_natCast]
  set u7 : (ZMod (3 ^ 3))ˣ := ZMod.unitOfCoprime 7 (by decide)
  have hsum_pos : 0 < ∑ h : h1Subgroup 3 3, ‖φ h‖ ^ 2 :=
    lt_of_lt_of_le (by dsimp only [φ]; rw [hv7]; norm_num [phiN] : (0 : ℝ) < ‖φ ⟨u7, h1⟩‖ ^ 2)
      (Finset.single_le_sum (f := fun h : h1Subgroup 3 3 => ‖φ h‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨u7, h1⟩ : h1Subgroup 3 3)))
  set c_sc : ℝ := 3 * (1 - w); have hc_pos : 0 < c_sc := by linarith
  have hg_pos : 0 < haarNormSq (kpOp 3 1 2 (by decide) (by decide) (by decide) w f) := by
    let x7 : (ZMod (3 ^ 3))ˣ := cosetElem 3 3 (by decide) 1 ⟨u7, h1⟩
    have hgx : kpOp 3 1 2 (by decide) (by decide) (by decide) w f x7 ≠ 0 := by
      rw [kpOp_coset_slice_eq_kRadOp_ec, hrad]; dsimp only [φ]; rw [hv7]
      change ((c_sc : ℝ) : ℂ) * 1 ≠ 0; rw [mul_one]; exact Complex.ofReal_ne_zero.mpr hc_pos.ne'
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by decide : 0 < 3 ^ 3))))
      (lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hgx) 2)
        (Finset.single_le_sum (f := fun r : (ZMod (3 ^ 3))ˣ => ‖kpOp 3 1 2 (by decide) (by decide) (by decide) w f r‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ x7)))
  refine ⟨f, hvm, hg_pos, ?_⟩
  have hg0 := g0_elimination_exact_identity (p := 3) (m := 2) (by decide) (by decide) (by decide) 1 w f
  dsimp only at hg0; rw [hd] at hg0; rw [hg0]
  have hS_ne : ((∑ h : h1Subgroup 3 3, ‖φ h‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsum_pos.ne'
  have hc_ne : ((c_sc ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hc_pos 2).ne'
  have hnum_eq : ∑ s ∈ cosetActiveSet 3 1 (by decide), (cosetWeightCoeff 3 1 s (by decide) w : ℂ) * (∑ h : h1Subgroup 3 3,
      if hs : s ∈ cosetActiveSet 3 1 (by decide) then
        kRadOp 3 3 (by decide) (by decide) w (fun u => ecOp 3 1 2 (by decide) (by decide) f u.1)
          (cosetShiftMap 3 3 1 s (by decide) (by decide) (by decide) hs h) *
        star (kRadOp 3 3 (by decide) (by decide) w (fun u => ecOp 3 1 2 (by decide) (by decide) f u.1) h) else 0) =
      ((cosetWeightCoeff 3 1 2 (by decide) w : ℝ) : ℂ) * ((c_sc ^ 2 : ℝ) : ℂ) * ((∑ h : h1Subgroup 3 3, ‖φ h‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single 2 (fun s hs hne => absurd (by simpa [hact1] using hs) hne) (fun h => absurd (by simp [hact1]) h), mul_assoc]; congr 1
    simp only [show 2 ∈ cosetActiveSet 3 1 (by decide) by simp [hact1], ↓reduceDIte]
    rw [Complex.ofReal_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => ?_
    rw [hrad, hrad, hφ_fixed h _, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hm : φ h * (starRingEnd ℂ) (φ h) = ((‖φ h‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    push_cast; rw [show (c_sc : ℂ) * φ h * ((c_sc : ℂ) * (starRingEnd ℂ) (φ h)) =
      (c_sc : ℂ) ^ 2 * (φ h * (starRingEnd ℂ) (φ h)) by ring, hm]; push_cast; rfl
  have hden_eq : ((∑ h : h1Subgroup 3 3, ‖kRadOp 3 3 (by decide) (by decide) w
      (fun u => ecOp 3 1 2 (by decide) (by decide) f u.1) h‖ ^ 2 : ℝ) : ℂ) =
      ((c_sc ^ 2 : ℝ) : ℂ) * ((∑ h : h1Subgroup 3 3, ‖φ h‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => ?_
    rw [hrad, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow]
  have hw_eq : cosetWeightCoeff 3 1 2 (by decide) w = w / (1 + w ^ 2) := by
    have := bCoset_three_eq_w_div_one_add_sq (r := 1) (by decide) w
    rwa [bCoset, hact1, Finset.sum_singleton] at this
  rw [hnum_eq, hden_eq, hw_eq]; field_simp [hc_ne, hS_ne]

/-! ## 3. Exact All-`M` Closed Form for `p = 7` -/

lemma ordTwoModPow_seven_one : ordTwoModPow 7 1 (by decide) = 3 := by
  have : Fact (1 < 7 ^ 1) := ⟨by decide⟩
  exact ordTwoModPow_eq_of_Ioo (by decide) (by decide) (by decide) (by decide)

lemma kappaRModP_seven (r : ℕ) : kappaRModP 7 r (by decide) = (r : ZMod 7) := by
  rw [kappaRModP_eq_mul_one (by decide) (by decide)]; unfold kappaRModP; rw [ordTwoModPow_seven_one]
  change (r : ZMod 7) * (1 : ZMod 7) = (r : ZMod 7); rw [mul_one]

/-- **Exact `p = 7` classification by `r mod 7`:** `1, 6 → w³/(1+w²+w⁴)`, `2, 5 → w/(1+w²+w⁴)`, `3, 4 → w²/(1+w²+w⁴)`. -/
theorem bCoset_seven_exact_by_r {r : ℕ} (hr : ¬ 7 ∣ r) (w : ℝ) :
    bCoset 7 r (by decide) w = match r % 7 with
      | 1 | 6 => w ^ 3 / (1 + w ^ 2 + w ^ 4) | 2 | 5 => w / (1 + w ^ 2 + w ^ 4) | _ => w ^ 2 / (1 + w ^ 2 + w ^ 4) := by
  have hd : ordTwoModPow 7 1 (by decide) = 3 := ordTwoModPow_seven_one
  have hden : ∑ j ∈ Finset.Icc 1 (ordTwoModPow 7 1 (by decide)), w ^ (2 * (j - 1)) = 1 + w ^ 2 + w ^ 4 := by
    rw [hd]; norm_num [Finset.sum_Icc_succ_top]
  let inv7 : ℕ → ZMod 7 := fun s => match s with | 1 => 4 | 2 => 2 | 3 => 1 | _ => 0
  have hdec : ∀ (k s σ : ℕ), s ∈ Finset.Icc 1 3 → σ ∈ Finset.Icc 1 3 → inv7 s + (k : ZMod 7) = inv7 σ →
      (∀ s' ∈ Finset.Icc 1 3, ∀ σ' ∈ Finset.Icc 1 3, inv7 s' + (k : ZMod 7) = inv7 σ' → s' = s) →
      r % 7 = k → bCoset 7 r (by decide) w = w ^ ((s - 1) + (σ - 1)) / (1 + w ^ 2 + w ^ 4) := by
    intro k s σ hs hσ hm huniq hk
    have hinv : ∀ j ∈ Finset.Icc 1 3, ((2 : ZMod 7) ^ j)⁻¹ = inv7 j := fun j hj => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      interval_cases j <;> first | exact zmod7_inv2_1 | exact zmod7_inv2_2 | exact zmod7_inv2_3
    have hκ : kappaRModP 7 r (by decide) = (k : ZMod 7) := by rw [kappaRModP_seven, ← ZMod.natCast_mod, hk]
    have heq : ((2 : ZMod 7) ^ s)⁻¹ + (k : ZMod 7) = ((2 : ZMod 7) ^ σ)⁻¹ := by rw [hinv s hs, hinv σ hσ]; exact hm
    have hact : cosetActiveSet 7 r (by decide) = {s} := by
      ext s'; rw [mem_cosetActiveSet_iff, hd, hκ, Finset.mem_singleton]
      exact ⟨fun ⟨hs', ⟨σ', hσ', h'⟩⟩ => huniq s' hs' σ' hσ' (by rwa [← hinv s' hs', ← hinv σ' hσ']),
        fun h => h ▸ ⟨hs, ⟨σ, hσ, heq⟩⟩⟩
    rw [bCoset_singleton_eq (by decide) hact (hd ▸ hσ) (hκ ▸ heq), hden]
  have hrlt : r % 7 < 7 := Nat.mod_lt r (by decide); have hr0 : r % 7 ≠ 0 := fun h0 => hr (Nat.dvd_of_mod_eq_zero h0)
  match hrm : r % 7 with
  | 0 => exact absurd hrm hr0
  | 1 => rw [hdec 1 3 2 (by decide) (by decide) (by decide) (by decide) hrm]; norm_num
  | 2 => rw [hdec 2 2 1 (by decide) (by decide) (by decide) (by decide) hrm]; norm_num
  | 3 => rw [hdec 3 3 1 (by decide) (by decide) (by decide) (by decide) hrm]; norm_num
  | 4 => rw [hdec 4 1 3 (by decide) (by decide) (by decide) (by decide) hrm]; norm_num
  | 5 => rw [hdec 5 1 2 (by decide) (by decide) (by decide) (by decide) hrm]; norm_num
  | 6 => rw [hdec 6 2 3 (by decide) (by decide) (by decide) (by decide) hrm]; norm_num
  | _ + 7 => omega

/-- **Uniform `p = 7` envelope:** `B_coset(7, r, w) ≤ w / (1 + w^2 + w^4)` for all `7 ∤ r` and `w ∈ (0, 1]`. -/
theorem bCoset_seven_le_w_div_one_add_sq_add_fourth {r : ℕ} (hr : ¬ 7 ∣ r) {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    bCoset 7 r (by decide) w ≤ w / (1 + w ^ 2 + w ^ 4) := by
  rw [bCoset_seven_exact_by_r hr w]
  have hden : 0 < 1 + w ^ 2 + w ^ 4 := by positivity
  have h2 : w ^ 2 ≤ w := by nlinarith
  have h3 : w ^ 3 ≤ w := by nlinarith [sq_nonneg w]
  split <;> exact div_le_div_of_nonneg_right (by linarith) hden.le

/-- **Uniform all-`M` bound for `p = 7`:** `η_M(7, w, r) ≤ w / (1 + w^2 + w^4)` for all `m ≥ 1`, `7 ∤ r`, `w ∈ (0, 1]`. -/
theorem eta_m_seven_le_w_div_one_add_sq_add_fourth_all_m {m r : ℕ} [NeZero (7 ^ m)] [NeZero (7 ^ (m + 1))]
    (hr : ¬ 7 ∣ r) {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1)
    (f : (ZMod (7 ^ m))ˣ → ℂ) (hg_pos : 0 < haarNormSq (kpOp 7 1 m (by decide) (by decide) (by decide) w f)) :
    ‖shiftAutocorrRho 7 1 (m + 1) (r * ordTwoModPow 7 1 (by decide))
      (kpOp 7 1 m (by decide) (by decide) (by decide) w f)‖ ≤ w / (1 + w ^ 2 + w ^ 4) :=
  (eta_m_le_bCoset_all_m (by decide) (by decide) (by decide) r hw0 f hg_pos).trans
    (bCoset_seven_le_w_div_one_add_sq_add_fourth hr hw0 hw1)

/-! ## 4. `widehat{H_1}`-Coset Block Orthogonality & Exact `N_2` Diagonal-Block `C_2 + tail` Identity -/

private lemma sum_stdAddChar_mul_eq_zero {N : ℕ} [NeZero N] {x : ZMod N} (hx : x ≠ 0) :
    ∑ a : ZMod N, ZMod.stdAddChar (N := N) (x * a) = 0 := by
  refine AddChar.sum_eq_zero_of_ne_one (ψ := (ZMod.stdAddChar (N := N)).mulShift x) fun h1 => hx ?_
  have hv : ZMod.stdAddChar (N := N) x = 1 := by
    have := DFunLike.congr_fun h1 1; simpa [AddChar.mulShift_apply] using this
  have hval : Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (N : ℂ)) = 1 := by
    rw [← ZMod.toCircle_natCast x.val, ZMod.natCast_zmod_val, ← ZMod.stdAddChar_apply]; exact hv
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hval
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcx : (x.val : ℂ) = (k : ℂ) * (N : ℂ) := by
    have hm := congrArg (· * (N : ℂ)) hk; field_simp [hN_ne] at hm; exact hm.trans (mul_comm _ _)
  have hxz : (x.val : ℤ) = k * (N : ℤ) := Int.cast_injective (α := ℂ) (by push_cast; exact hcx)
  have hd : N ∣ x.val := ⟨k.natAbs, by
    have hnn : (0 : ℤ) ≤ k := by nlinarith [Nat.cast_nonneg (α := ℤ) x.val, Nat.pos_of_ne_zero (NeZero.ne N)]
    exact_mod_cast (by rw [← Int.natAbs_of_nonneg hnn] at hxz; linarith : (x.val : ℤ) = (N : ℤ) * (k.natAbs : ℤ))⟩
  exact ZMod.val_injective N (by rw [Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt x), ZMod.val_zero])

/-- **Exact `widehat{H_1}`-coset block orthogonality:**
1. For any `m ≥ 2` and `j₀ ≢ j₀' (mod p^{m-1})`, the unit-restricted pairing vanishes identically.
2. For `j₀ = j₀'`, the unit-restricted pairing equals `p^m δ_{t, t' (mod p)} - p^{m-1}` (`I_p - (1/p) J_p`). -/
theorem h1_hat_coset_block_orthogonality_of_not_dvd {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    [NeZero (p ^ m)] [NeZero (p ^ (m - 1))] (j₀ j₀' t t' : ℕ) :
    let e := ZMod.stdAddChar (N := p ^ m)
    let j := (j₀ + t * p ^ (m - 1) : ℕ)
    let j' := (j₀' + t' * p ^ (m - 1) : ℕ)
    (¬ (((p ^ (m - 1) : ℕ) : ℤ) ∣ (j₀ : ℤ) - j₀') →
      ∑ a ∈ Finset.univ.filter (fun a : ZMod (p ^ m) => ¬ p ∣ a.val), e ((j : ZMod (p ^ m)) * a) * star (e ((j' : ZMod (p ^ m)) * a)) = 0) ∧
    (j₀ = j₀' →
      ∑ a ∈ Finset.univ.filter (fun a : ZMod (p ^ m) => ¬ p ∣ a.val), e ((j : ZMod (p ^ m)) * a) * star (e ((j' : ZMod (p ^ m)) * a)) =
        (if (t : ZMod p) = (t' : ZMod p) then (p ^ m : ℂ) else 0) - (p ^ (m - 1) : ℂ)) := by
  intro e j j'
  have hsp : p ^ m = p * p ^ (m - 1) := pow_split_succ (by omega : 1 ≤ m)
  have hpair : ∀ a : ZMod (p ^ m), e ((j : ZMod (p ^ m)) * a) * star (e ((j' : ZMod (p ^ m)) * a)) = e ((((j : ℤ) - j' : ℤ) : ZMod (p ^ m)) * a) := fun a => by
    have hst : star (e ((j' : ZMod (p ^ m)) * a)) = e (-((j' : ZMod (p ^ m)) * a)) := by
      have h1 : e ((j' : ZMod (p ^ m)) * a) * star (e ((j' : ZMod (p ^ m)) * a)) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, show ‖e ((j' : ZMod (p ^ m)) * a)‖ = 1 by
          change ‖((ZMod.stdAddChar (N := p ^ m) _) : ℂ)‖ = 1; exact Circle.norm_coe _, one_pow]; norm_num
      have h2 : e ((j' : ZMod (p ^ m)) * a) * e (-((j' : ZMod (p ^ m)) * a)) = 1 := by
        rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      exact mul_left_cancel₀ (fun h0 => by rw [h0, zero_mul] at h2; exact zero_ne_one h2) (h1.trans h2.symm)
    rw [hst, ← AddChar.map_add_eq_mul]; congr 1; push_cast; ring
  have hsplit : ∑ a ∈ Finset.univ.filter (fun a : ZMod (p ^ m) => ¬ p ∣ a.val), e ((((j : ℤ) - j' : ℤ) : ZMod (p ^ m)) * a) =
      (∑ a : ZMod (p ^ m), e ((((j : ℤ) - j' : ℤ) : ZMod (p ^ m)) * a)) -
      (∑ b : ZMod (p ^ (m - 1)), (ZMod.stdAddChar (N := p ^ (m - 1))) ((((j₀ : ℤ) - j₀' : ℤ) : ZMod (p ^ (m - 1))) * b)) := by
    have hcomp := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (ZMod (p ^ m))))
      (p := fun a : ZMod (p ^ m) => ¬ p ∣ a.val) (f := fun a => e ((((j : ℤ) - j' : ℤ) : ZMod (p ^ m)) * a))
    have hdiv_sum : ∑ a ∈ Finset.univ.filter (fun a : ZMod (p ^ m) => ¬ ¬ p ∣ a.val), e ((((j : ℤ) - j' : ℤ) : ZMod (p ^ m)) * a) =
        ∑ b : ZMod (p ^ (m - 1)), (ZMod.stdAddChar (N := p ^ (m - 1))) ((((j₀ : ℤ) - j₀' : ℤ) : ZMod (p ^ (m - 1))) * b) :=
      (Finset.sum_nbij' (fun b : ZMod (p ^ (m - 1)) => ((p * b.val : ℕ) : ZMod (p ^ m)))
        (fun a : ZMod (p ^ m) => ((a.val / p : ℕ) : ZMod (p ^ (m - 1))))
        (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [not_not, ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [hsp]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt b) hp.pos)]; exact dvd_mul_right p b.val⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun b _ => ZMod.val_injective _ (by
          rw [ZMod.val_natCast, show (((p * b.val : ℕ) : ZMod (p ^ m)).val) = p * b.val by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [hsp]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt b) hp.pos)], Nat.mul_div_cancel_left _ hp.pos, Nat.mod_eq_of_lt (ZMod.val_lt b)]))
        (fun a ha => ZMod.val_injective _ (by
          have hd : p ∣ a.val := not_not.mp (Finset.mem_filter.mp ha).2
          rw [ZMod.val_natCast, show (((a.val / p : ℕ) : ZMod (p ^ (m - 1))).val) = a.val / p by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt a) hsp))], Nat.mul_div_cancel' hd, Nat.mod_eq_of_lt (ZMod.val_lt a)]))
        (fun b _ => by
          have hd0 : ((p ^ (m - 1) : ℕ) : ZMod (p ^ m)) * (p : ZMod (p ^ m)) = 0 := by
            rw [← Nat.cast_mul, mul_comm, ← hsp]; exact ZMod.natCast_self (p ^ m)
          have hstep : (((j : ℤ) - j' : ℤ) : ZMod (p ^ m)) =
              (((j₀ : ℤ) - j₀' : ℤ) : ZMod (p ^ m)) + (((t : ℤ) - t' : ℤ) : ZMod (p ^ m)) * ((p ^ (m - 1) : ℕ) : ZMod (p ^ m)) := by
            dsimp only [j, j']; push_cast; ring
          have hexp : (((j : ℤ) - j' : ℤ) : ZMod (p ^ m)) * ((p * b.val : ℕ) : ZMod (p ^ m)) =
              ((p * (((j₀ : ℤ) - j₀' : ℤ) * b.val) : ℤ) : ZMod (p ^ m)) := by
            rw [hstep, show ((p * b.val : ℕ) : ZMod (p ^ m)) = (p : ZMod (p ^ m)) * (b.val : ZMod (p ^ m)) by push_cast; rfl,
              add_mul, mul_assoc, ← mul_assoc ((p ^ (m - 1) : ℕ) : ZMod (p ^ m)), hd0, zero_mul, mul_zero, add_zero]
            push_cast; ring
          rw [hexp]; set z : ℤ := ((j₀ : ℤ) - j₀') * b.val
          rw [show ((((j₀ : ℤ) - j₀' : ℤ) : ZMod (p ^ (m - 1))) * b) = (z : ZMod (p ^ (m - 1))) by
              dsimp only [z]; rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val],
            show e ((p * z : ℤ) : ZMod (p ^ m)) = Complex.exp (2 * Real.pi * Complex.I * ((p * z : ℤ) : ℂ) / ((p ^ m : ℕ) : ℂ)) from by
              dsimp only [e]; rw [ZMod.stdAddChar_apply, ZMod.toCircle_intCast],
            ZMod.stdAddChar_apply, ZMod.toCircle_intCast]
          congr 1; rw [hsp]; push_cast
          field_simp [(by exact_mod_cast hp.pos.ne' : (p : ℂ) ≠ 0),
            (by exact_mod_cast (pow_pos hp.pos (m - 1)).ne' : (p : ℂ) ^ (m - 1) ≠ 0)])).symm
    rw [hdiv_sum] at hcomp; exact eq_sub_of_add_eq hcomp
  simp_rw [hpair]; rw [hsplit]
  constructor
  · intro hnd
    have hne1 : (((j : ℤ) - j' : ℤ) : ZMod (p ^ m)) ≠ 0 := fun h0 => hnd <| by
      have hd := (show ((p ^ (m - 1) : ℕ) : ℤ) ∣ ((p ^ m : ℕ) : ℤ) from ⟨p, by rw [hsp]; push_cast; ring⟩).trans
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ m)).mp h0)
      rw [show ((j : ℤ) - j') = ((j₀ : ℤ) - j₀') + ((t : ℤ) - t') * (p ^ (m - 1) : ℤ) by dsimp only [j, j']; push_cast; ring] at hd
      exact (dvd_add_left (dvd_mul_left _ _)).mp hd
    rw [sum_stdAddChar_mul_eq_zero hne1,
      sum_stdAddChar_mul_eq_zero (fun h0 => hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)), sub_self]
  · intro heq; subst heq
    have hs2 : ∑ b : ZMod (p ^ (m - 1)), (ZMod.stdAddChar (N := p ^ (m - 1)))
        ((((j₀ : ℤ) - j₀ : ℤ) : ZMod (p ^ (m - 1))) * b) = (p ^ (m - 1) : ℂ) := by simp [ZMod.card]
    rw [hs2]; congr 1
    by_cases ht : (t : ZMod p) = (t' : ZMod p)
    · rw [ite_eq_left ht]
      have h0 : (((j : ℤ) - j' : ℤ) : ZMod (p ^ m)) = 0 := by
        obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((t : ℤ) - t') p).mp
          (by rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero]; exact ht)
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ m)).mpr ⟨q, by
          dsimp only [j, j']; rw [hsp]; push_cast
          calc ((j₀ : ℤ) + (t : ℤ) * (p : ℤ) ^ (m - 1)) - ((j₀ : ℤ) + (t' : ℤ) * (p : ℤ) ^ (m - 1))
              = ((t : ℤ) - t') * (p : ℤ) ^ (m - 1) := by ring
            _ = (p : ℤ) * (p : ℤ) ^ (m - 1) * q := by rw [hq]; ring⟩
      simp [h0, ZMod.card]
    · rw [ite_eq_right ht]
      have hne : (((j : ℤ) - j' : ℤ) : ZMod (p ^ m)) ≠ 0 := fun h0 => ht <| by
        obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ m)).mp h0
        have hp_d : (p : ℤ) ∣ (t : ℤ) - t' := ⟨q, mul_right_cancel₀
          (by exact_mod_cast (pow_pos hp.pos (m - 1)).ne' : ((p ^ (m - 1) : ℕ) : ℤ) ≠ 0)
          (by dsimp only [j, j'] at hq; rw [hsp] at hq; push_cast at hq ⊢; linarith)⟩
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_d
        rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero] at hz
      exact sum_stdAddChar_mul_eq_zero hne

/-- **Exact `N_2` diagonal-block `C_2 + tail` decomposition:**
separates `‖K_p f‖² / ‖f‖²` into `C_2(p, w)`, the `O(C_2 w^{dCod})` diagonal tail
`C_2 * 2 w^{dCod} / (1 - w^{dCod})`, and the strict `r < qCod` shift-autocorrelation sum. -/
theorem n2_diag_block_eq_c2_plus_tail {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m)
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    {f : (ZMod (p ^ m))ˣ → ℂ} (hf : inVM p m f) (hfn : 0 < haarNormSq f) :
    let d₁ := ordTwoModPow p 1 hp_odd
    let dCod := ordTwoModPow p (m + 1) hp_odd
    let qCod := dCod / d₁
    haarNormSq (kpOp p c m hp hp_odd hc w f) / haarNormSq f =
      cTwoConst p w + cTwoConst p w * (2 * w ^ dCod / (1 - w ^ dCod)) +
        cTwoConst p w * (2 / (1 - w ^ dCod)) *
          ∑ r ∈ Finset.Ico 1 qCod, w ^ (r * d₁) * (shiftAutocorrRho p c m (r * d₁) f).re := by
  intro d₁ dCod qCod
  have hd1_pos : 0 < d₁ := ordTwoModPow_pos p 1 hp_odd; have hdCod_pos : 0 < dCod := ordTwoModPow_pos p (m + 1) hp_odd
  have hdvd : d₁ ∣ dCod := ordTwoModPow_one_dvd_succ hp_odd; have hqd : qCod * d₁ = dCod := Nat.div_mul_cancel hdvd
  have hc2_pos : 0 < cTwoConst p w := div_pos (mul_pos (Nat.cast_pos.mpr hp.pos) (by linarith)) (by linarith)
  have h1wd_ne : 1 - w ^ dCod ≠ 0 := by linarith [pow_lt_one₀ hw0.le hw1 hdCod_pos.ne']
  have hcov := mellin_periodic_covariance_formula hp hp_odd hc hm hw0 hw1 hf hfn; dsimp only at hcov
  have hsplit : Finset.Icc 1 qCod = insert qCod (Finset.Ico 1 qCod) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; have := Nat.div_pos (Nat.le_of_dvd hdCod_pos hdvd) hd1_pos; omega
  rw [hsplit, Finset.sum_insert (by simp), hqd] at hcov
  have hrho1 : (shiftAutocorrRho p c m dCod f).re = 1 := by
    rw [← mellin_shift_autocorr_eq_rho_of_dvd hp hp_odd hc hm hf hdvd]
    have hpow : ∀ χ : DirichletCharacter ℂ (p ^ (m + 1)), χ (2 : ZMod (p ^ (m + 1))) ^ dCod = 1 := fun χ => by
      rw [show (2 : ZMod (p ^ (m + 1))) = (twoUnit p (m + 1) hp_odd : ZMod (p ^ (m + 1))) from rfl, ← map_pow, ← Units.val_pow_eq_pow_val]
      change χ ((twoUnit p (m + 1) hp_odd ^ orderOf (twoUnit p (m + 1) hp_odd) : (ZMod (p ^ (m + 1)))ˣ) : _) = 1
      rw [pow_orderOf_eq_one, Units.val_one, map_one]
    simp_rw [hpow, mul_one]; rw [← Complex.ofReal_sum, ← Finset.sum_div]
    have hp_c := mellinFT_parseval_complex (ecOp p c m hp hc f) (ecOp p c m hp hc f)
    rw [haarInner_self_eq_haarNormSq, ec_haar_isometry hp hc hm f] at hp_c
    have hsum_ec : ∑ χ ∈ primChars p (m + 1), ‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 = haarNormSq f :=
      (Finset.sum_subset (Finset.subset_univ _) fun χ _ hnp => by
        rw [nonprim_ec_vanishing_on_v hp hc hm hf (by simpa [primChars] using hnp), norm_zero, sq, mul_zero]).trans
        (Complex.ofReal_injective <| by
          rw [← hp_c]; push_cast; exact Finset.sum_congr rfl fun _ _ => by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow])
    rw [hsum_ec, div_self hfn.ne']; norm_num
  rw [hrho1, mul_one] at hcov; have hm_eq := congrArg (cTwoConst p w * ·) hcov
  rw [show cTwoConst p w * (haarNormSq (kpOp p c m hp hp_odd hc w f) / (cTwoConst p w * haarNormSq f)) =
      haarNormSq (kpOp p c m hp hp_odd hc w f) / haarNormSq f by field_simp [hc2_pos.ne', hfn.ne']] at hm_eq
  rw [hm_eq]; change cTwoConst p w * (1 + 2 / (1 - w ^ dCod) * (w ^ dCod + ∑ r ∈ Finset.Ico 1 qCod, w ^ (r * d₁) * _)) = _
  field_simp [h1wd_ne]; ring

end

end CollatzAnalytic.PadicCosetExactClosedFormsBase

/- APAF Bioinformatics | PadicCosetExactClosedFormsBase.lean | Approved | 2026-12-29 -/
