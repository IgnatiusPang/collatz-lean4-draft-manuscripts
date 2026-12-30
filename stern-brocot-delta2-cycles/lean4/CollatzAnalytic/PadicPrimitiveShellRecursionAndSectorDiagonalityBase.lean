/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PadicKpSectorTransitionAndResonantFibreBase

/-!
# Primitive-Shell Recursion, Exact `M = 2` Discrepancy, and Top-Digit Sector Diagonality (`SB-739` Module 3 of 4)
Unconditional finite-ring theorems for all odd primes `p ≥ 3`, `c : ℤ` with `p ∤ c`, `w ∈ (0, 1)`,
and all levels `M` (`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`; zero
`MeasureTheory`, zero `Padic`, zero `ChernoffExpTail`, zero legacy `#613`/`#614`/`#689` hub imports,
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`).
-/

namespace CollatzAnalytic.PadicPrimitiveShellRecursionAndSectorDiagonalityBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.PadicMellinFactorisationBase
open CollatzAnalytic.PadicMellinShiftAutocorrBase
open CollatzAnalytic.PadicH1CosetTensorEliminationBase
open CollatzAnalytic.PadicTopDigitHyperbolaSectorsBase
open CollatzAnalytic.PadicKpSectorTransitionAndResonantFibreBase

/-! ## 1. Fibre Pullback, Fibre Average, Stationary Densities, and Primitive Shells -/
/-- Canonical reduction homomorphism `(ZMod (p ^ (m + 1)))ˣ →* (ZMod (p ^ m))ˣ`. -/
def unitCastDown (p m : ℕ) [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] : (ZMod (p ^ (m + 1)))ˣ →* (ZMod (p ^ m))ˣ := Units.map (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))).toMonoidHom
/-- Pullback `π^* v` from `(ZMod (p ^ m))ˣ` to `(ZMod (p ^ (m + 1)))ˣ`. -/
def fibrePullback (p m : ℕ) [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (v : (ZMod (p ^ m))ˣ → ℂ) (z : (ZMod (p ^ (m + 1)))ˣ) : ℂ := v (unitCastDown p m z)
/-- Fibre average `π_* u` from `(ZMod (p ^ (m + 1)))ˣ` to `(ZMod (p ^ m))ˣ`. -/
def fibreAvg (p m : ℕ) [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (u : (ZMod (p ^ (m + 1)))ˣ → ℂ) (y : (ZMod (p ^ m))ˣ) : ℂ := (p : ℂ)⁻¹ * ∑ z ∈ Finset.univ.filter (fun z : (ZMod (p ^ (m + 1)))ˣ => unitCastDown p m z = y), u z
/-- Level-1 stationary density `H_1` on `(ZMod (p ^ 1))ˣ`. -/
def statH1 (p : ℕ) (c : ℤ) (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ)
    [NeZero (p ^ 1)] (r : (ZMod (p ^ 1))ˣ) : ℂ :=
  let d₁ := ordTwoModPow p 1 hp_odd; let cU : (ZMod (p ^ 1))ˣ := (isUnit_intCast_prime_pow hp hc).unit
  ((((p - 1 : ℕ) : ℝ) * (1 - w) / (1 - w ^ d₁) : ℝ) : ℂ) * ∑ n ∈ Finset.range d₁, if twoUnit p 1 hp_odd ^ (n + 1) * r = cU then ((w ^ n : ℝ) : ℂ) else 0
/-- Stationary density sequence `H_{M+1}` on `(ZMod (p ^ (M + 1)))ˣ`: `H_1 = statH1`, `H_{M+2} = K_p H_{M+1}`. -/
def statH (p : ℕ) (c : ℤ) (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ) :
    (M : ℕ) → (ZMod (p ^ (M + 1)))ˣ → ℂ
  | 0 => let _ : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.pos.ne'⟩; statH1 p c hp hp_odd hc w
  | M + 1 => let _ : NeZero (p ^ (M + 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
             let _ : NeZero (p ^ (M + 2)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
             kpOp p c (M + 1) hp hp_odd hc w (statH p c hp hp_odd hc w M)
/-- Primitive shell `g_{M+1}` on `(ZMod (p ^ (M + 1)))ˣ`: `g_1 = H_1 - 1`, `g_{M+2} = H_{M+2} - π^* H_{M+1}`. -/
def primShell (p : ℕ) (c : ℤ) (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ) :
    (M : ℕ) → (ZMod (p ^ (M + 1)))ˣ → ℂ
  | 0 => fun r => statH p c hp hp_odd hc w 0 r - 1
  | M + 1 => let _ : NeZero (p ^ (M + 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
             let _ : NeZero (p ^ (M + 2)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
             fun z => statH p c hp hp_odd hc w (M + 1) z - fibrePullback p (M + 1) (statH p c hp hp_odd hc w M) z
private lemma zpow_cast_succ (p m : ℕ) : ((p ^ (m + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ m : ℕ) : ℤ) := by
  rw [pow_succ']; push_cast; rfl
private lemma ordTwoModPow_dvd_step {p m : ℕ} [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (hp_odd : p % 2 = 1) :
    ordTwoModPow p m hp_odd ∣ ordTwoModPow p (m + 1) hp_odd := by
  unfold ordTwoModPow; refine orderOf_dvd_of_pow_eq_one (Units.ext ?_); let f := ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)); have h := congrArg (fun u : (ZMod (p ^ (m + 1)))ˣ => f (u : ZMod (p ^ (m + 1)))) (pow_orderOf_eq_one (twoUnit p (m + 1) hp_odd))
  rw [Units.val_pow_eq_pow_val, map_pow, Units.val_one, map_one, show f (twoUnit p (m + 1) hp_odd : ZMod (p ^ (m + 1))) = (twoUnit p m hp_odd : ZMod (p ^ m)) from map_ofNat f 2] at h
  simpa [Units.val_pow_eq_pow_val] using h
private lemma unitCastDown_val_cast {p m : ℕ} [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (z : (ZMod (p ^ (m + 1)))ˣ) :
    ((unitCastDown p m z : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) = ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)) (z : ZMod (p ^ (m + 1))) := rfl
private lemma unitCastDown_twoUnit {p m : ℕ} [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (hp_odd : p % 2 = 1) :
    unitCastDown p m (twoUnit p (m + 1) hp_odd) = twoUnit p m hp_odd :=
  Units.ext (map_ofNat (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))) 2)
private lemma unitCastDown_fibre_card {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (y : (ZMod (p ^ m))ˣ) :
    (Finset.univ.filter (fun z : (ZMod (p ^ (m + 1)))ˣ => unitCastDown p m z = y)).card = p := by
  have hlt_y := ZMod.val_lt y.val; have hcop_y : y.val.val.Coprime p := (Nat.coprime_pow_right_iff (by omega : 0 < m) _ _).mp
    ((ZMod.isUnit_iff_coprime y.val.val (p ^ m)).mp (by rw [ZMod.natCast_zmod_val]; exact y.isUnit))
  let mkLift : Fin p → (ZMod (p ^ (m + 1)))ˣ := fun j =>
    ZMod.unitOfCoprime (y.val.val + j.val * p ^ m) <| (Nat.coprime_pow_right_iff (Nat.succ_pos m) _ p).mpr
      (hp.coprime_iff_not_dvd.mpr fun hd => by
        have h0 : (y.val.val + j.val * p ^ m) % p = 0 := Nat.mod_eq_zero_of_dvd hd; rw [show y.val.val + j.val * p ^ m = y.val.val + (j.val * p ^ (m - 1)) * p by
          rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hm], Nat.add_mul_mod_self_right] at h0
        exact (hp.coprime_iff_not_dvd.mp hcop_y.symm) (Nat.dvd_of_mod_eq_zero h0)).symm
  have hbij : Finset.univ.filter (fun z : (ZMod (p ^ (m + 1)))ˣ => unitCastDown p m z = y) = Finset.univ.image mkLift := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]; refine ⟨fun hz => ?_, ?_⟩
    · have hmod : z.val.val ≡ y.val.val [MOD p ^ m] := (ZMod.natCast_eq_natCast_iff _ _ _).mp <| by
        have h1 := congrArg Units.val hz; rwa [unitCastDown_val_cast, ← ZMod.natCast_zmod_val z.val, map_natCast, ← ZMod.natCast_zmod_val y.val] at h1
      have hdiv : z.val.val % p ^ m = y.val.val := by rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt_y] at hmod
      refine ⟨⟨z.val.val / p ^ m, Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact ZMod.val_lt z.val)⟩, Units.ext ?_⟩; change ((y.val.val + z.val.val / p ^ m * p ^ m : ℕ) : ZMod (p ^ (m + 1))) = (z : ZMod (p ^ (m + 1)))
      rw [show y.val.val + z.val.val / p ^ m * p ^ m = z.val.val by rw [← hdiv, add_comm, mul_comm, Nat.div_add_mod], ZMod.natCast_zmod_val]
    · rintro ⟨j, rfl⟩; apply Units.ext; rw [unitCastDown_val_cast]
      change ZMod.castHom _ (ZMod (p ^ m)) ((y.val.val + j.val * p ^ m : ℕ) : ZMod (p ^ (m + 1))) = y.val; rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
  have hinj : Function.Injective mkLift := fun j₁ j₂ heq => Fin.ext <| by
    have hnat : y.val.val + j₁.val * p ^ m = y.val.val + j₂.val * p ^ m := by
      have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp (congrArg Units.val heq)
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (by rw [pow_succ]; nlinarith [j₁.isLt]), Nat.mod_eq_of_lt (by rw [pow_succ]; nlinarith [j₂.isLt])] at hm
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos m) (Nat.add_left_cancel hnat)
  rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
private lemma fibreAvg_fibrePullback {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (v : (ZMod (p ^ m))ˣ → ℂ) : fibreAvg p m (fibrePullback p m v) = v := by
  funext y; unfold fibreAvg fibrePullback; rw [Finset.sum_congr rfl fun z hz => congrArg v (Finset.mem_filter.mp hz).2, Finset.sum_const, unitCastDown_fibre_card hp hm y, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hp.pos.ne' : (p : ℂ) ≠ 0), one_mul]
private lemma haarInner_fibrePullback_eq_fibreAvg {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (u : (ZMod (p ^ (m + 1)))ˣ → ℂ) (v : (ZMod (p ^ m))ˣ → ℂ) :
    haarInner u (fibrePullback p m v) = haarInner (fibreAvg p m u) v := by
  have htot : ((p ^ (m + 1)).totient : ℂ) = (p : ℂ) * ((p ^ m).totient : ℂ) := by exact_mod_cast totient_prime_pow_succ_eq hp hm
  unfold haarInner fibreAvg fibrePullback; rw [htot, mul_inv, ← Finset.sum_fiberwise_of_maps_to (g := unitCastDown p m) (fun _ _ => Finset.mem_univ _), mul_comm (p : ℂ)⁻¹, mul_assoc, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_assoc, Finset.sum_mul]; exact congrArg ((p : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2])
private lemma haarNormSq_fibrePullback {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (v : (ZMod (p ^ m))ˣ → ℂ) : haarNormSq (fibrePullback p m v) = haarNormSq v :=
  Complex.ofReal_injective <| by
    rw [← haarInner_self_eq_haarNormSq, ← haarInner_self_eq_haarNormSq, haarInner_fibrePullback_eq_fibreAvg hp hm, fibreAvg_fibrePullback hp hm]

/-! ## 2. Exact `M ≥ 3` Commutation, Primitive-Shell Recursion, and Orthogonal `L^2` Decomposition -/
private lemma unitCastDown_ecEmbed {p m : ℕ} {c : ℤ} (hp : p.Prime) (_hm : 1 ≤ m) (hc : ¬ ((p : ℤ) ∣ c))
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] [NeZero (p ^ (m + 2))] (x : (ZMod (p ^ (m + 1)))ˣ) :
    unitCastDown p (m + 1) (ecEmbed p c (m + 1) hp hc x) = ecEmbed p c m hp hc (unitCastDown p m x) := by
  apply Units.ext; rw [unitCastDown_val_cast, ecEmbed_val, ecEmbed_val, map_intCast]; have hx : (unitCastDown p m x).val.val ≡ x.val.val [MOD p ^ m] := (ZMod.natCast_eq_natCast_iff _ _ _).mp <| by
    have h1 := unitCastDown_val_cast (p := p) (m := m) x; rw [← ZMod.natCast_zmod_val x.val, map_natCast, ← ZMod.natCast_zmod_val (unitCastDown p m x).val] at h1; exact h1
  obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp hx; have hdv : ((p ^ (m + 1) : ℕ) : ℤ) ∣ (c + (p : ℤ) * x.val.val) - (c + (p : ℤ) * (unitCastDown p m x).val.val) := ⟨t, by rw [zpow_cast_succ p m, Nat.cast_pow]; rw [Nat.cast_pow] at ht; linear_combination (p : ℤ) * ht⟩
  exact sub_eq_zero.mp (by simpa [Int.cast_sub] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (m + 1))).mpr hdv)
private lemma mem_ecEmbed_iff_unitCastDown {p m : ℕ} {c : ℤ} (hp : p.Prime) (hm : 1 ≤ m) (hc : ¬ ((p : ℤ) ∣ c))
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] [NeZero (p ^ (m + 2))] (z : (ZMod (p ^ (m + 2)))ˣ) :
    z ∈ Finset.univ.image (ecEmbed p c (m + 1) hp hc) ↔ unitCastDown p (m + 1) z ∈ Finset.univ.image (ecEmbed p c m hp hc) := by
  refine ⟨fun hz => let ⟨x, _, hx⟩ := Finset.mem_image.mp hz
    Finset.mem_image.mpr ⟨unitCastDown p m x, Finset.mem_univ _, by rw [← hx, unitCastDown_ecEmbed hp hm hc x]⟩, fun hz => ?_⟩
  rcases Finset.mem_image.mp hz with ⟨x₀, _, hx₀⟩
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((z.val.val : ℤ) - (c + (p : ℤ) * x₀.val.val)) (p ^ (m + 1))).mp <| by
    have h1 := congrArg Units.val hx₀; rw [unitCastDown_val_cast, ecEmbed_val, ← ZMod.natCast_zmod_val z.val, map_natCast] at h1; rw [Int.cast_sub, Int.cast_natCast, h1, sub_self]
  set qZ : ℤ := (x₀.val.val : ℤ) + ((p ^ m : ℕ) : ℤ) * t
  have hq_eq : (z.val.val : ℤ) - c = (p : ℤ) * qZ := by
    rw [zpow_cast_succ p m, Nat.cast_pow] at ht; dsimp [qZ]; linear_combination ht
  have hq_unit : IsUnit (qZ : ZMod (p ^ (m + 1))) := isUnit_intCast_prime_pow hp fun hd => by
    have hpd : (p : ℤ) ∣ ((p ^ m : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega : m ≠ 0))
    have hpx : (p : ℤ) ∣ (x₀.val.val : ℤ) := by simpa [qZ] using dvd_sub hd (hpd.mul_right t)
    have hcop := (Nat.coprime_pow_right_iff (by omega : 0 < m) _ _).mp
      ((ZMod.isUnit_iff_coprime x₀.val.val (p ^ m)).mp (by rw [ZMod.natCast_zmod_val]; exact x₀.isUnit))
    exact (hp.coprime_iff_not_dvd.mp hcop.symm) (Int.natCast_dvd_natCast.mp hpx)
  refine Finset.mem_image.mpr ⟨hq_unit.unit, Finset.mem_univ _, Units.ext ?_⟩; rw [ecEmbed_val]
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((hq_unit.unit.val.val : ℤ) - qZ) (p ^ (m + 1))).mp
    (by rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, hq_unit.unit_spec, sub_self])
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((c + (p : ℤ) * hq_unit.unit.val.val) - z.val.val) (p ^ (m + 2))).mpr
    ⟨s, by rw [zpow_cast_succ p (m + 1)]; linear_combination (p : ℤ) * hs - hq_eq⟩
  rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val] at h0; exact sub_eq_zero.mp h0
private lemma ecOp_comm_fibrePullback_of_ge_one {p m : ℕ} {c : ℤ} (hp : p.Prime) (hm : 1 ≤ m) (hc : ¬ ((p : ℤ) ∣ c))
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] [NeZero (p ^ (m + 2))] (v : (ZMod (p ^ m))ˣ → ℂ) (z : (ZMod (p ^ (m + 2)))ˣ) :
    ecOp p c (m + 1) hp hc (fibrePullback p m v) z = fibrePullback p (m + 1) (ecOp p c m hp hc v) z := by
  unfold fibrePullback
  by_cases hz : z ∈ Finset.univ.image (ecEmbed p c (m + 1) hp hc)
  · rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩; rw [ecOp_apply_embed, unitCastDown_ecEmbed hp hm hc x, ecOp_apply_embed]
  · rw [ecOp_eq_zero_of_not_mem hp hc _ hz, ecOp_eq_zero_of_not_mem hp hc _ (mt (mem_ecEmbed_iff_unitCastDown hp hm hc z).mpr hz)]
private lemma mw_geom_period_collapse {p m : ℕ} (hp_odd : p % 2 = 1) [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (F : ℕ → ℂ) (hper : ∀ n, F (n + ordTwoModPow p m hp_odd) = F n) :
    (((Real.sqrt p * (1 - w) / (1 - w ^ ordTwoModPow p (m + 1) hp_odd)) : ℝ) : ℂ) * ∑ n ∈ Finset.range (ordTwoModPow p (m + 1) hp_odd), ((w ^ n : ℝ) : ℂ) * F n =
      (((Real.sqrt p * (1 - w) / (1 - w ^ ordTwoModPow p m hp_odd)) : ℝ) : ℂ) * ∑ t ∈ Finset.range (ordTwoModPow p m hp_odd), ((w ^ t : ℝ) : ℂ) * F t := by
  set dL := ordTwoModPow p m hp_odd; set dH := ordTwoModPow p (m + 1) hp_odd; have hper_mul : ∀ j t, F (j * dL + t) = F t := fun j t => by
    induction j with | zero => simp | succ j ih => rw [show (j + 1) * dL + t = (j * dL + t) + dL by ring, hper, ih]
  set q := dH / dL; have hqd : q * dL = dH := Nat.div_mul_cancel (ordTwoModPow_dvd_step hp_odd); have hblock : ∀ k : ℕ, ∑ n ∈ Finset.range (k * dL), ((w ^ n : ℝ) : ℂ) * F n =
      ((∑ j ∈ Finset.range k, (w ^ dL) ^ j : ℝ) : ℂ) * ∑ t ∈ Finset.range dL, ((w ^ t : ℝ) : ℂ) * F t := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (k + 1) * dL = k * dL + dL by ring, Finset.sum_range_add, Finset.sum_range_succ, Complex.ofReal_add, add_mul, ih]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
      rw [hper_mul k t, ← pow_mul, mul_comm dL k, pow_add, Complex.ofReal_mul]; ring
  have hwL_lt : w ^ dL < 1 := pow_lt_one₀ hw0.le hw1 (ordTwoModPow_pos p m hp_odd).ne'
  have h1dL : 1 - w ^ dL ≠ 0 := by linarith
  have h1dH : 1 - w ^ dH ≠ 0 := by linarith [pow_lt_one₀ hw0.le hw1 (ordTwoModPow_pos p (m + 1) hp_odd).ne']
  have hgeom : ∑ j ∈ Finset.range q, (w ^ dL) ^ j = (1 - w ^ dH) / (1 - w ^ dL) := by
    rw [geom_sum_eq hwL_lt.ne, ← pow_mul, mul_comm dL q, hqd]; exact (div_eq_div_iff (by linarith) h1dL).mpr (by ring)
  rw [← hqd, hblock q, hqd, hgeom, ← mul_assoc]; congr 1; rw [← Complex.ofReal_mul]; congr 1; field_simp [h1dL, h1dH]
private lemma twoUnit_pow_add_ord {p m : ℕ} [NeZero (p ^ m)] (hp_odd : p % 2 = 1) (n : ℕ) :
    twoUnit p m hp_odd ^ (n + ordTwoModPow p m hp_odd + 1) = twoUnit p m hp_odd ^ (n + 1) := by
  rw [show n + ordTwoModPow p m hp_odd + 1 = (n + 1) + ordTwoModPow p m hp_odd by omega, pow_add, show twoUnit p m hp_odd ^ ordTwoModPow p m hp_odd = 1 from pow_orderOf_eq_one _, mul_one]
/-- **Exact commutation `K_p(π^* v) = π^*(K_p v)` for all `m ≥ 2` (`M = m + 1 ≥ 3`).** -/
theorem kpOp_comm_fibrePullback_of_ge_two {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 1 ≤ m) (hc : ¬ ((p : ℤ) ∣ c))
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] [NeZero (p ^ (m + 2))]
    (v : (ZMod (p ^ m))ˣ → ℂ) (z : (ZMod (p ^ (m + 2)))ˣ) :
    kpOp p c (m + 1) hp hp_odd hc w (fibrePullback p m v) z = fibrePullback p (m + 1) (kpOp p c m hp hp_odd hc w v) z := by
  unfold kpOp mwOp fibrePullback; dsimp only; have hsum : ∑ n ∈ Finset.range (ordTwoModPow p (m + 2) hp_odd), ((w ^ n : ℝ) : ℂ) * ecOp p c (m + 1) hp hc (fibrePullback p m v) (twoUnit p (m + 2) hp_odd ^ (n + 1) * z) =
      ∑ n ∈ Finset.range (ordTwoModPow p (m + 2) hp_odd), ((w ^ n : ℝ) : ℂ) * ecOp p c m hp hc v (twoUnit p (m + 1) hp_odd ^ (n + 1) * unitCastDown p (m + 1) z) :=
    Finset.sum_congr rfl fun n _ => by
      have harg : unitCastDown p (m + 1) (twoUnit p (m + 2) hp_odd ^ (n + 1) * z) = twoUnit p (m + 1) hp_odd ^ (n + 1) * unitCastDown p (m + 1) z := by
        rw [map_mul, map_pow, unitCastDown_twoUnit hp_odd]
      refine congrArg (((w ^ n : ℝ) : ℂ) * ·) ?_; rw [ecOp_comm_fibrePullback_of_ge_one hp hm hc v]; change ecOp p c m hp hc v (unitCastDown p (m + 1) (twoUnit p (m + 2) hp_odd ^ (n + 1) * z)) = _; rw [harg]
  change (((Real.sqrt p * (1 - w) / (1 - w ^ ordTwoModPow p (m + 2) hp_odd)) : ℝ) : ℂ) * ∑ n ∈ Finset.range (ordTwoModPow p (m + 2) hp_odd), ((w ^ n : ℝ) : ℂ) *
        ecOp p c (m + 1) hp hc (fibrePullback p m v) (twoUnit p (m + 2) hp_odd ^ (n + 1) * z) = _
  rw [hsum]; exact mw_geom_period_collapse hp_odd hw0 hw1
    (fun n => ecOp p c m hp hc v (twoUnit p (m + 1) hp_odd ^ (n + 1) * unitCastDown p (m + 1) z))
    (fun n => by rw [twoUnit_pow_add_ord hp_odd])
private lemma kpOp_sub {p m : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (w : ℝ) (f g : (ZMod (p ^ m))ˣ → ℂ) (z : (ZMod (p ^ (m + 1)))ˣ) :
    kpOp p c m hp hp_odd hc w (fun y => f y - g y) z = kpOp p c m hp hp_odd hc w f z - kpOp p c m hp hp_odd hc w g z := by
  have hec : ∀ x, ecOp p c m hp hc (fun y => f y - g y) x = ecOp p c m hp hc f x - ecOp p c m hp hc g x := fun x => by
    unfold ecOp; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  unfold kpOp mwOp; dsimp only; simp_rw [hec, mul_sub, Finset.sum_sub_distrib, mul_sub]
/-- **Exact `M ≥ 3` primitive-shell recursion `g_{M+3} = K_p g_{M+2}`** for all odd `p`, `p ∤ c`, `w ∈ (0, 1)`. -/
theorem primShell_recursion_eq_kpOp_of_ge_three {p : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (M : ℕ) :
    let _ : NeZero (p ^ (M + 2)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
    let _ : NeZero (p ^ (M + 3)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
    primShell p c hp hp_odd hc w (M + 2) = kpOp p c (M + 2) hp hp_odd hc w (primShell p c hp hp_odd hc w (M + 1)) := by
  let _ : NeZero (p ^ (M + 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩; let _ : NeZero (p ^ (M + 2)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
  let _ : NeZero (p ^ (M + 3)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
  funext z; simp only [primShell, statH]; rw [kpOp_sub, kpOp_comm_fibrePullback_of_ge_two hp hp_odd (Nat.succ_pos M) hc hw0 hw1]
private lemma fibreAvg_ecOp_of_ge_one {p m : ℕ} {c : ℤ} (hp : p.Prime) (hm : 1 ≤ m) (hc : ¬ ((p : ℤ) ∣ c))
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] [NeZero (p ^ (m + 2))] (v : (ZMod (p ^ (m + 1)))ˣ → ℂ) (y : (ZMod (p ^ (m + 1)))ˣ) :
    fibreAvg p (m + 1) (ecOp p c (m + 1) hp hc v) y = ecOp p c m hp hc (fibreAvg p m v) y := by
  by_cases hy : y ∈ Finset.univ.image (ecEmbed p c m hp hc)
  · rcases Finset.mem_image.mp hy with ⟨x₀, _, rfl⟩; rw [ecOp_apply_embed]; unfold fibreAvg
    have hsub : (Finset.univ.filter (fun x : (ZMod (p ^ (m + 1)))ˣ => unitCastDown p m x = x₀)).image (ecEmbed p c (m + 1) hp hc) = Finset.univ.filter (fun z : (ZMod (p ^ (m + 2)))ˣ => unitCastDown p (m + 1) z = ecEmbed p c m hp hc x₀) := by
      ext z; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun ⟨x, hx, h⟩ => by rw [← h, unitCastDown_ecEmbed hp hm hc x, hx], fun hz => let ⟨x, _, hx⟩ := Finset.mem_image.mp ((mem_ecEmbed_iff_unitCastDown hp hm hc z).mpr
          (Finset.mem_image.mpr ⟨x₀, Finset.mem_univ _, hz.symm⟩))
          ⟨x, ecEmbed_injective hp hc (by rw [← unitCastDown_ecEmbed hp hm hc, hx, hz]), hx⟩⟩
    rw [← hsub, Finset.sum_image (fun _ _ _ _ h => ecEmbed_injective hp hc h)]; simp_rw [ecOp_apply_embed]; rw [← Finset.mul_sum]; ring
  · rw [ecOp_eq_zero_of_not_mem hp hc _ hy]; unfold fibreAvg
    rw [Finset.sum_eq_zero fun z hz => ecOp_eq_zero_of_not_mem hp hc v fun him =>
      hy (by rw [← (Finset.mem_filter.mp hz).2]; exact (mem_ecEmbed_iff_unitCastDown hp hm hc z).mp him), mul_zero]
private lemma kpOp_comm_fibreAvg_of_ge_one {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 1 ≤ m) (hc : ¬ ((p : ℤ) ∣ c))
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] [NeZero (p ^ (m + 2))]
    (v : (ZMod (p ^ (m + 1)))ˣ → ℂ) (y : (ZMod (p ^ (m + 1)))ˣ) :
    fibreAvg p (m + 1) (kpOp p c (m + 1) hp hp_odd hc w v) y = kpOp p c m hp hp_odd hc w (fibreAvg p m v) y := by
  unfold fibreAvg kpOp mwOp; dsimp only; rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm (p : ℂ)⁻¹]
  have hshift : ∀ n, (p : ℂ)⁻¹ * ∑ z ∈ Finset.univ.filter (fun z : (ZMod (p ^ (m + 2)))ˣ => unitCastDown p (m + 1) z = y), ecOp p c (m + 1) hp hc v (twoUnit p (m + 2) hp_odd ^ (n + 1) * z) = ecOp p c m hp hc (fibreAvg p m v) (twoUnit p (m + 1) hp_odd ^ (n + 1) * y) := fun n => by
    rw [← fibreAvg_ecOp_of_ge_one hp hm hc v]; unfold fibreAvg; congr 1; refine Finset.sum_nbij' (fun z => twoUnit p (m + 2) hp_odd ^ (n + 1) * z) (fun u => (twoUnit p (m + 2) hp_odd ^ (n + 1))⁻¹ * u)
      (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_mul, map_pow, unitCastDown_twoUnit hp_odd, (Finset.mem_filter.mp hz).2]⟩)
      (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_mul, map_inv, map_pow, unitCastDown_twoUnit hp_odd, (Finset.mem_filter.mp hu).2, inv_mul_cancel_left]⟩)
      (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => rfl)
  rw [show (p : ℂ)⁻¹ * ∑ n ∈ Finset.range (ordTwoModPow p (m + 2) hp_odd), ∑ z ∈ Finset.univ.filter (fun z => unitCastDown p (m + 1) z = y), ((w ^ n : ℝ) : ℂ) * ecOp p c (m + 1) hp hc v (twoUnit p (m + 2) hp_odd ^ (n + 1) * z) =
      ∑ n ∈ Finset.range (ordTwoModPow p (m + 2) hp_odd), ((w ^ n : ℝ) : ℂ) * ecOp p c m hp hc (fibreAvg p m v) (twoUnit p (m + 1) hp_odd ^ (n + 1) * y) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by rw [← Finset.mul_sum, mul_left_comm, hshift n]]
  exact mw_geom_period_collapse hp_odd hw0 hw1
    (fun n => ecOp p c m hp hc (fibreAvg p m v) (twoUnit p (m + 1) hp_odd ^ (n + 1) * y))
    (fun n => by rw [twoUnit_pow_add_ord hp_odd])
private lemma sum_statH1_eq_p_sub_one {p : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) [NeZero (p ^ 1)] :
    ∑ r : (ZMod (p ^ 1))ˣ, statH1 p c hp hp_odd hc w r = ((p - 1 : ℕ) : ℂ) := by
  set d₁ := ordTwoModPow p 1 hp_odd; set cU : (ZMod (p ^ 1))ˣ := (isUnit_intCast_prime_pow hp hc).unit; unfold statH1; dsimp only; rw [← Finset.mul_sum, Finset.sum_comm]; have hrow : ∀ n ∈ Finset.range d₁,
      ∑ r : (ZMod (p ^ 1))ˣ, (if twoUnit p 1 hp_odd ^ (n + 1) * r = cU then ((w ^ n : ℝ) : ℂ) else 0) = ((w ^ n : ℝ) : ℂ) :=
    fun n _ => by
      rw [Finset.sum_eq_single ((twoUnit p 1 hp_odd ^ (n + 1))⁻¹ * cU)
        (fun r _ hne => ite_eq_right fun heq => hne (by rw [← heq, inv_mul_cancel_left]))
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left (mul_inv_cancel_left _ _)]
  rw [Finset.sum_congr rfl hrow, ← Complex.ofReal_sum, show ∑ n ∈ Finset.range d₁, w ^ n = (1 - w ^ d₁) / (1 - w) by
      rw [geom_sum_eq hw1.ne]; exact (div_eq_div_iff (by linarith) (by linarith)).mpr (by ring), ← Complex.ofReal_mul]
  have h1wd : 1 - w ^ d₁ ≠ 0 := by linarith [pow_lt_one₀ hw0.le hw1 (ordTwoModPow_pos p 1 hp_odd).ne']
  rw [show ((p - 1 : ℕ) : ℝ) * (1 - w) / (1 - w ^ d₁) * ((1 - w ^ d₁) / (1 - w)) = ((p - 1 : ℕ) : ℝ) by
    field_simp [(by linarith : 1 - w ≠ 0), h1wd]]; norm_cast
/-- **Exact martingale property `π_* H_{M+2} = H_{M+1}` for all odd `p`, `p ∤ c`, `w ∈ (0, 1)`, `M : ℕ`.** -/
theorem fibreAvg_statH_eq_prev {p : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    ∀ (M : ℕ), let _ : NeZero (p ^ (M + 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
      let _ : NeZero (p ^ (M + 2)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
      fibreAvg p (M + 1) (statH p c hp hp_odd hc w (M + 1)) = statH p c hp hp_odd hc w M
  | 0 => by
      let _ : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.pos.ne'⟩; let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.pos.ne'⟩
      have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
      set d₁ := ordTwoModPow p 1 hp_odd; set cU1 : (ZMod (p ^ 1))ˣ := (isUnit_intCast_prime_pow hp hc).unit
      funext y; change fibreAvg p 1 (kpOp p c 1 hp hp_odd hc w (statH1 p c hp hp_odd hc w)) y = statH1 p c hp hp_odd hc w y; unfold fibreAvg kpOp mwOp; dsimp only; rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm (p : ℂ)⁻¹]
      have he_c : ∀ x : (ZMod (p ^ 1))ˣ, unitCastDown p 1 (ecEmbed p c 1 hp hc x) = cU1 := fun x =>
        Units.ext <| by
          rw [unitCastDown_val_cast, ecEmbed_val, map_intCast, Int.cast_add, Int.cast_mul, Int.cast_natCast, show ((p : ℕ) : ZMod (p ^ 1)) = 0 by
              calc ((p : ℕ) : ZMod (p ^ 1)) = ((p ^ 1 : ℕ) : ZMod (p ^ 1)) := by congr 1; exact (pow_one p).symm
                _ = 0 := ZMod.natCast_self (p ^ 1),
            zero_mul, add_zero]
          exact (IsUnit.unit_spec _).symm
      have hterm : ∀ n, (p : ℂ)⁻¹ * ∑ z ∈ Finset.univ.filter (fun z : (ZMod (p ^ 2))ˣ => unitCastDown p 1 z = y), ecOp p c 1 hp hc (statH1 p c hp hp_odd hc w) (twoUnit p 2 hp_odd ^ (n + 1) * z) =
          (Real.sqrt p : ℂ) * (p : ℂ)⁻¹ * ((p - 1 : ℕ) : ℂ) * if twoUnit p 1 hp_odd ^ (n + 1) * y = cU1 then (1 : ℂ) else 0 := fun n => by
        by_cases hm : twoUnit p 1 hp_odd ^ (n + 1) * y = cU1
        · rw [ite_eq_left hm, mul_one]
          let φ : (ZMod (p ^ 1))ˣ → (ZMod (p ^ 2))ˣ := fun x => (twoUnit p 2 hp_odd ^ (n + 1))⁻¹ * ecEmbed p c 1 hp hc x; have hsub : Finset.univ.image φ ⊆ Finset.univ.filter (fun z : (ZMod (p ^ 2))ˣ => unitCastDown p 1 z = y) := fun z hz => by
            rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp [φ]; rw [map_mul, map_inv, map_pow, unitCastDown_twoUnit hp_odd, he_c x, ← hm, inv_mul_cancel_left]⟩
          rw [(Finset.sum_subset hsub fun z _ hnot => ecOp_eq_zero_of_not_mem hp hc _ fun him => by
                rcases Finset.mem_image.mp him with ⟨x, _, hx⟩; exact hnot (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, by dsimp [φ]; rw [hx, inv_mul_cancel_left]⟩)).symm,
            Finset.sum_image (fun _ _ _ _ h => ecEmbed_injective hp hc (mul_left_cancel h))]
          have hev : ∀ x, ecOp p c 1 hp hc (statH1 p c hp hp_odd hc w) (twoUnit p 2 hp_odd ^ (n + 1) * φ x) = (Real.sqrt p : ℂ) * statH1 p c hp hp_odd hc w x := fun x => by dsimp [φ]; rw [mul_inv_cancel_left, ecOp_apply_embed]
          rw [Finset.sum_congr rfl fun x _ => hev x, ← Finset.mul_sum, sum_statH1_eq_p_sub_one hp hp_odd hc hw0 hw1]; ring
        · rw [ite_eq_right hm, mul_zero, Finset.sum_eq_zero fun z hz => ecOp_eq_zero_of_not_mem hp hc _ fun him => by
            rcases Finset.mem_image.mp him with ⟨x, _, hx⟩; have he := he_c x; rw [hx, map_mul, map_pow, unitCastDown_twoUnit hp_odd, (Finset.mem_filter.mp hz).2] at he; exact hm he, mul_zero]
      have hsqp : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p)]; norm_cast
      rw [show (p : ℂ)⁻¹ * ∑ n ∈ Finset.range (ordTwoModPow p 2 hp_odd), ∑ z ∈ Finset.univ.filter (fun z => unitCastDown p 1 z = y), ((w ^ n : ℝ) : ℂ) * ecOp p c 1 hp hc (statH1 p c hp hp_odd hc w) (twoUnit p 2 hp_odd ^ (n + 1) * z) =
          (Real.sqrt p : ℂ) * (p : ℂ)⁻¹ * ((p - 1 : ℕ) : ℂ) * ∑ n ∈ Finset.range (ordTwoModPow p 2 hp_odd), ((w ^ n : ℝ) : ℂ) * (if twoUnit p 1 hp_odd ^ (n + 1) * y = cU1 then (1 : ℂ) else 0) by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_; rw [← Finset.mul_sum, mul_left_comm (p : ℂ)⁻¹, hterm n]; ring,
        mul_left_comm _ ((Real.sqrt p : ℂ) * (p : ℂ)⁻¹ * ((p - 1 : ℕ) : ℂ)),
        mw_geom_period_collapse hp_odd hw0 hw1
          (fun n => if twoUnit p 1 hp_odd ^ (n + 1) * y = cU1 then (1 : ℂ) else 0) (fun n => by rw [twoUnit_pow_add_ord hp_odd])]
      unfold statH1; dsimp only; have hfac : ((Real.sqrt p : ℂ) * (p : ℂ)⁻¹ * ((p - 1 : ℕ) : ℂ)) * (((Real.sqrt p * (1 - w) / (1 - w ^ d₁)) : ℝ) : ℂ) = ((((p - 1 : ℕ) : ℝ) * (1 - w) / (1 - w ^ d₁) : ℝ) : ℂ) := by
        rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul]
        calc _ = ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) * (p : ℂ)⁻¹ *
              ((((p - 1 : ℕ) : ℂ) * ((1 - w : ℝ) : ℂ)) / ((1 - w ^ d₁ : ℝ) : ℂ)) := by ring
          _ = _ := by rw [hsqp, mul_inv_cancel₀ hp_ne, one_mul]; push_cast; rfl
      rw [← mul_assoc, hfac]; congr 1; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  | M + 1 => by
      let _ : NeZero (p ^ (M + 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩; let _ : NeZero (p ^ (M + 2)) := ⟨pow_ne_zero _ hp.pos.ne'⟩; let _ : NeZero (p ^ (M + 3)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
      have hih := fibreAvg_statH_eq_prev hp hp_odd hc hw0 hw1 M
      funext y; change fibreAvg p (M + 2) (kpOp p c (M + 2) hp hp_odd hc w (statH p c hp hp_odd hc w (M + 1))) y = kpOp p c (M + 1) hp hp_odd hc w (statH p c hp hp_odd hc w M) y; rw [kpOp_comm_fibreAvg_of_ge_one hp hp_odd (Nat.succ_pos M) hc hw0 hw1, hih]
/-- **Exact orthogonal `L^2` decomposition `‖H_{M+1} - 1‖² = ∑_{k=0}^M ‖g_{k+1}‖²`.** -/
theorem statH_haarNormSq_eq_sum_primShell {p : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    ∀ (M : ℕ), let _ : NeZero (p ^ (M + 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
      haarNormSq (fun r => statH p c hp hp_odd hc w M r - 1) = ∑ k ∈ Finset.range (M + 1), let _ : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
          haarNormSq (primShell p c hp hp_odd hc w k)
  | 0 => by let _ : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.pos.ne'⟩; simp [primShell]
  | M + 1 => by
      let _ : NeZero (p ^ (M + 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩; let _ : NeZero (p ^ (M + 2)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
      rw [Finset.sum_range_succ, ← statH_haarNormSq_eq_sum_primShell hp hp_odd hc hw0 hw1 M]; set g := primShell p c hp hp_odd hc w (M + 1); set f : (ZMod (p ^ (M + 1)))ˣ → ℂ := fun r => statH p c hp hp_odd hc w M r - 1
      have hdecomp : (fun r => statH p c hp hp_odd hc w (M + 1) r - 1) = fun r => fibrePullback p (M + 1) f r + g r := by
        funext r; simp only [f, g, primShell, fibrePullback]; ring
      have havg_g : fibreAvg p (M + 1) g = 0 := by
        funext y; simp only [g, primShell]; rw [show fibreAvg p (M + 1) (fun z => statH p c hp hp_odd hc w (M + 1) z - fibrePullback p (M + 1) (statH p c hp hp_odd hc w M) z) y =
          fibreAvg p (M + 1) (statH p c hp hp_odd hc w (M + 1)) y - fibreAvg p (M + 1) (fibrePullback p (M + 1) (statH p c hp hp_odd hc w M)) y by
              unfold fibreAvg; rw [Finset.sum_sub_distrib, mul_sub],
          fibreAvg_statH_eq_prev hp hp_odd hc hw0 hw1 M, fibreAvg_fibrePullback hp (Nat.succ_pos M), sub_self]; rfl
      have hcross : haarInner g (fibrePullback p (M + 1) f) = 0 := by
        rw [haarInner_fibrePullback_eq_fibreAvg hp (Nat.succ_pos M), havg_g]; unfold haarInner; simp
      have hpyth : haarNormSq (fun r => fibrePullback p (M + 1) f r + g r) = haarNormSq (fibrePullback p (M + 1) f) + haarNormSq g := Complex.ofReal_injective <| by
          rw [← haarInner_self_eq_haarNormSq, Complex.ofReal_add, ← haarInner_self_eq_haarNormSq, ← haarInner_self_eq_haarNormSq]
          have hst : star (((p ^ (M + 2)).totient : ℂ)⁻¹) = (((p ^ (M + 2)).totient : ℂ)⁻¹) := by
            rw [Complex.star_def, map_inv₀, Complex.conj_natCast]
          have hexp : haarInner (fun r => fibrePullback p (M + 1) f r + g r) (fun r => fibrePullback p (M + 1) f r + g r) = haarInner (fibrePullback p (M + 1) f) (fibrePullback p (M + 1) f) + haarInner g g +
              haarInner g (fibrePullback p (M + 1) f) + star (haarInner g (fibrePullback p (M + 1) f)) := by
            unfold haarInner; rw [star_mul', hst, star_sum]; simp_rw [add_mul, star_add, mul_add, Finset.sum_add_distrib, star_mul', star_star]; rw [show ∑ x : (ZMod (p ^ (M + 2)))ˣ, star (g x) * fibrePullback p (M + 1) f x =
              ∑ x : (ZMod (p ^ (M + 2)))ˣ, fibrePullback p (M + 1) f x * star (g x) from Finset.sum_congr rfl fun _ _ => mul_comm _ _]; ring
          rw [hexp, hcross, star_zero, add_zero, add_zero]
      calc haarNormSq (fun r => statH p c hp hp_odd hc w (M + 1) r - 1)
          = haarNormSq (fun r => fibrePullback p (M + 1) f r + g r) := by rw [hdecomp]
        _ = haarNormSq f + haarNormSq g := by rw [hpyth, haarNormSq_fibrePullback hp (Nat.succ_pos M)]

/-! ## 3. Exact `M = 2` Discrepancy Witness at `(p = 5, c = 1, w = 1/2)` (`DE-0643(b)`) -/
private lemma ordTwoModPow_five_one : ordTwoModPow 5 1 (by decide) = 4 := by
  have h1 : (twoUnit 5 1 (by decide)) ^ 4 = 1 := Units.ext (by decide : (2 : ZMod (5 ^ 1)) ^ 4 = 1); have hle : ordTwoModPow 5 1 (by decide) ≤ 4 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h1); have hpos := ordTwoModPow_pos 5 1 (by decide)
  have hval : (2 : ZMod (5 ^ 1)) ^ ordTwoModPow 5 1 (by decide) = 1 := by
    rw [show (2 : ZMod (5 ^ 1)) = (twoUnit 5 1 (by decide) : ZMod (5 ^ 1)) from rfl, ← Units.val_pow_eq_pow_val]; exact congrArg Units.val (pow_orderOf_eq_one (twoUnit 5 1 (by decide)))
  generalize ordTwoModPow 5 1 (by decide) = o at hle hpos hval ⊢
  interval_cases o <;> first | rfl | exact absurd hval (by decide)
private lemma ordTwoModPow_five_two : ordTwoModPow 5 2 (by decide) = 20 := by
  have h1 : (twoUnit 5 2 (by decide)) ^ 20 = 1 := Units.ext (by decide : (2 : ZMod (5 ^ 2)) ^ 20 = 1); have hdiv : ordTwoModPow 5 2 (by decide) ∣ 20 := orderOf_dvd_of_pow_eq_one h1; have hd4 : 4 ∣ ordTwoModPow 5 2 (by decide) :=
    Nat.dvd_trans (by rw [ordTwoModPow_five_one]) (ordTwoModPow_one_dvd_succ (p := 5) (m := 1) (by decide))
  have hval : (2 : ZMod (5 ^ 2)) ^ ordTwoModPow 5 2 (by decide) = 1 := by
    rw [show (2 : ZMod (5 ^ 2)) = (twoUnit 5 2 (by decide) : ZMod (5 ^ 2)) from rfl, ← Units.val_pow_eq_pow_val]; exact congrArg Units.val (pow_orderOf_eq_one (twoUnit 5 2 (by decide)))
  generalize ordTwoModPow 5 2 (by decide) = o at hdiv hd4 hval ⊢; have hle : o ≤ 20 := Nat.le_of_dvd (by decide) hdiv
  interval_cases o <;> first | rfl | omega | exact absurd hval (by decide)
private lemma twoUnit_pow_inj_of_ord {p m o a b : ℕ} [NeZero (p ^ m)] (hp_odd : p % 2 = 1) (hord : ordTwoModPow p m hp_odd = o) (ha : a < o) (hb : b < o) (heq : twoUnit p m hp_odd ^ (a + 1) = twoUnit p m hp_odd ^ (b + 1)) : a = b := by
  have hstep : ∀ x y : ℕ, x ≤ y → y - x < o → twoUnit p m hp_odd ^ x = twoUnit p m hp_odd ^ y → x = y := fun x y hxy hlt he => by
    by_contra hne; have hpow1 : twoUnit p m hp_odd ^ (y - x) = 1 := mul_left_cancel (a := twoUnit p m hp_odd ^ x) (by rw [← pow_add, Nat.add_sub_of_le hxy, mul_one, he]); exact absurd (Nat.le_of_dvd (by omega) (hord ▸ orderOf_dvd_of_pow_eq_one hpow1)) (not_le_of_gt hlt)
  rcases le_total a b with hle | hle <;> [exact Nat.succ.inj (hstep _ _ (by omega) (by omega) heq); exact (Nat.succ.inj (hstep _ _ (by omega) (by omega) heq.symm)).symm]
private lemma sum_range20_eq_prod (F : ℕ → ℝ) :
    ∑ k ∈ Finset.range 20, F k = ∑ j ∈ Finset.range 5, ∑ t ∈ Finset.range 4, F (j * 4 + t) := by
  symm; rw [← Finset.sum_product (Finset.range 5) (Finset.range 4) (fun p => F (p.1 * 4 + p.2))]; refine Finset.sum_nbij' (fun p => p.1 * 4 + p.2) (fun k => (k / 4, k % 4))
    (fun p hp => Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_product.mp hp).1; have := Finset.mem_range.mp (Finset.mem_product.mp hp).2; omega))
    (fun k hk => Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), Finset.mem_range.mpr (Nat.mod_lt k (by decide))⟩)
    (fun p hp => by have := Finset.mem_range.mp (Finset.mem_product.mp hp).2; exact Prod.ext (by omega) (by omega))
    (fun k _ => by omega) (fun _ _ => rfl)
private lemma p5_m2_diff_closed_form (r : (ZMod (5 ^ 2))ˣ) (n : ℕ) (hn : n < 20) (hnr : twoUnit 5 2 (by decide) ^ (n + 1) * r = 1) :
    kpOp 5 1 1 (by decide) (by decide) (by decide) (1 / 2) (fun _ => 1) r - fibrePullback 5 1 (statH1 5 1 (by decide) (by decide) (by decide) (1 / 2)) r = (((8 / 15 : ℝ) * (1 / 2) ^ (n % 4) - (524288 / 209715 : ℝ) * (1 / 2) ^ n : ℝ) : ℂ) := by
  have hd1 := ordTwoModPow_five_one; have hd2 := ordTwoModPow_five_two; have hc1_1 : ((isUnit_intCast_prime_pow (p := 5) (m := 1) (c := 1) (by decide) (by decide)).unit : (ZMod (5 ^ 1))ˣ) = 1 := Units.ext (by change ((1 : ℤ) : ZMod (5 ^ 1)) = 1; norm_num)
  have hcast_eq : twoUnit 5 1 (by decide) ^ (n + 1) * unitCastDown 5 1 r = 1 := by
    rw [← unitCastDown_twoUnit (p := 5) (m := 1) (by decide), ← map_pow, ← map_mul, hnr, map_one]
  have h2_4 : twoUnit 5 1 (by decide) ^ 4 = 1 := Units.ext (by decide : (2 : ZMod (5 ^ 1)) ^ 4 = 1); have hpow4 : ∀ k, twoUnit 5 1 (by decide) ^ (k + 1) = twoUnit 5 1 (by decide) ^ (k % 4 + 1) := fun k => by
    rw [show twoUnit 5 1 (by decide) ^ (k + 1) = twoUnit 5 1 (by decide) ^ (k % 4 + 1) * (twoUnit 5 1 (by decide) ^ 4) ^ (k / 4) by
      rw [← pow_mul, ← pow_add]; congr 1; omega, h2_4, one_pow, mul_one]
  have hmod4 : ∀ k < 4, twoUnit 5 1 (by decide) ^ (k + 1) * unitCastDown 5 1 r = 1 ↔ k = n % 4 := fun k hk =>
    ⟨fun hkeq => twoUnit_pow_inj_of_ord (by decide) hd1 hk (Nat.mod_lt n (by decide)) (mul_right_cancel (hkeq.trans (hpow4 n ▸ hcast_eq).symm)), fun h => by rw [h, ← hpow4 n]; exact hcast_eq⟩
  have hh1_val : fibrePullback 5 1 (statH1 5 1 (by decide) (by decide) (by decide) (1 / 2)) r = (((32 / 15 : ℝ) * (1 / 2) ^ (n % 4) : ℝ) : ℂ) := by
    unfold fibrePullback statH1; simp only [hd1, hc1_1]; rw [Finset.sum_eq_single (n % 4)
      (fun k hk hne => ite_eq_right (fun h => hne ((hmod4 k (Finset.mem_range.mp hk)).mp h)))
      (fun h => absurd (Finset.mem_range.mpr (Nat.mod_lt n (by decide))) h),
      ite_eq_left ((hmod4 (n % 4) (Nat.mod_lt n (by decide))).mpr rfl), ← Complex.ofReal_mul]; congr 1; norm_num
  have hkp_term : ∀ k < 20, ecOp 5 1 1 (by decide) (by decide) (fun _ => 1) (twoUnit 5 2 (by decide) ^ (k + 1) * r) = if k % 4 = n % 4 ∧ k ≠ n then (Real.sqrt 5 : ℂ) else 0 := fun k hk => by
    have hnot1 : twoUnit 5 2 (by decide) ^ (k + 1) * r = 1 ↔ k = n := ⟨fun hkeq => twoUnit_pow_inj_of_ord (by decide) hd2 hk hn (mul_right_cancel (hkeq.trans hnr.symm)), fun h => h ▸ hnr⟩
    have hmem_iff : twoUnit 5 2 (by decide) ^ (k + 1) * r ∈ Finset.univ.image (ecEmbed 5 1 1 (by decide) (by decide)) ↔ k % 4 = n % 4 ∧ k ≠ n := by
      refine ⟨fun him => ?_, fun ⟨hk4, hne⟩ => ?_⟩
      · rcases Finset.mem_image.mp him with ⟨x, _, hx⟩
        have hmod : twoUnit 5 1 (by decide) ^ (k + 1) * unitCastDown 5 1 r = 1 := by
          rw [← unitCastDown_twoUnit (p := 5) (m := 1) (by decide), ← map_pow, ← map_mul, ← hx]; exact Units.ext (by
            rw [unitCastDown_val_cast, ecEmbed_val, map_intCast, Int.cast_add, Int.cast_mul, Int.cast_natCast, show ((5 : ℕ) : ZMod (5 ^ 1)) = 0 by decide, zero_mul, add_zero, Int.cast_one, Units.val_one])
        refine ⟨(hmod4 (k % 4) (Nat.mod_lt k (by decide))).mp (by rwa [← hpow4 k]), fun hkn => ?_⟩; have hv := congrArg Units.val (hx.trans (hnot1.mpr hkn)); rw [ecEmbed_val] at hv
        obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((5 : ℤ) * x.val.val) (5 ^ 2)).mp
          (by rw [Int.cast_mul]; push_cast at hv ⊢; linear_combination hv)
        have hlt : x.val.val < 5 := ZMod.val_lt x.val
        have hx0 : x.val.val = 0 := by
          have hltz : (x.val.val : ℤ) < 5 := by exact_mod_cast hlt
          have ht' : (x.val.val : ℤ) = 5 * t := by
            have : (5 : ℤ) * x.val.val = 25 * t := by simpa using ht
            omega
          omega
        have : Nontrivial (ZMod (5 ^ 1)) := ⟨⟨0, 1, by decide⟩⟩; exact not_isUnit_zero (ZMod.val_injective (5 ^ 1) (hx0.trans (ZMod.val_zero (n := 5 ^ 1)).symm) ▸ x.isUnit)
      · set u := twoUnit 5 2 (by decide) ^ (k + 1) * r
        have hmod1 : unitCastDown 5 1 u = 1 := by
          rw [map_mul, map_pow, unitCastDown_twoUnit (by decide), hpow4 k, hk4]; exact (hmod4 (n % 4) (Nat.mod_lt n (by decide))).mpr rfl
        have : Nontrivial (ZMod 25) := ⟨⟨0, 1, by decide⟩⟩; have hu_pos : 1 ≤ u.val.val := Nat.pos_of_ne_zero fun h0 =>
          not_isUnit_zero (ZMod.val_injective 25 (h0.trans (ZMod.val_zero (n := 25)).symm) ▸ u.isUnit)
        have hd5_u : 5 ∣ u.val.val - 1 := (ZMod.natCast_eq_zero_iff _ 5).mp <| by
          have hv := congrArg Units.val hmod1; rw [unitCastDown_val_cast, ← ZMod.natCast_zmod_val u.val, map_natCast] at hv; rw [Nat.cast_sub hu_pos]; simpa [pow_one] using sub_eq_zero.mpr hv
        have h1_val : (1 : ZMod 25).val = 1 := by decide
        have hne1 : u.val.val ≠ 1 := fun h1 => hne (hnot1.mp (Units.ext (ZMod.val_injective 25 (by rw [Units.val_one, h1_val]; exact h1))))
        set q := (u.val.val - 1) / 5; have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hd5_u) (by decide); have hq_lt : q < 5 := Nat.div_lt_of_lt_mul (by have := ZMod.val_lt u.val; omega)
        have hcop_q : q.Coprime (5 ^ 1) := by interval_cases q <;> decide
        refine Finset.mem_image.mpr ⟨ZMod.unitOfCoprime q hcop_q, Finset.mem_univ _, Units.ext ?_⟩
        rw [ecEmbed_val]; have hqv : (ZMod.unitOfCoprime q hcop_q).val.val = q := ZMod.val_natCast_of_lt (by rw [pow_one]; exact hq_lt); rw [hqv]; change ((1 + (5 : ℤ) * (q : ℤ) : ℤ) : ZMod 25) = (u : ZMod 25)
        rw [show (1 + (5 : ℤ) * (q : ℤ) : ℤ) = (u.val.val : ℤ) by exact_mod_cast (by have := Nat.mul_div_cancel' hd5_u; omega : 1 + 5 * q = u.val.val), Int.cast_natCast, ZMod.natCast_zmod_val]
    by_cases hcond : k % 4 = n % 4 ∧ k ≠ n
    · rw [ite_eq_left hcond]; rcases Finset.mem_image.mp (hmem_iff.mpr hcond) with ⟨x, _, hx⟩
      rw [← hx, ecOp_apply_embed, mul_one]; norm_num
    · rw [ite_eq_right hcond]; exact ecOp_eq_zero_of_not_mem (by decide) (by decide) _ (mt hmem_iff.mp hcond)
  have hkp_val : kpOp 5 1 1 (by decide) (by decide) (by decide) (1 / 2) (fun _ => 1) r = (((8 / 3 : ℝ) * (1 / 2) ^ (n % 4) - (524288 / 209715 : ℝ) * (1 / 2) ^ n : ℝ) : ℂ) := by
    unfold kpOp mwOp; rw [hd2]; dsimp only; rw [Finset.sum_congr rfl fun k hk => by rw [hkp_term k (Finset.mem_range.mp hk)]]
    set s0 := ∑ k ∈ Finset.range 20, ((1 / 2 : ℝ) ^ k) * (if k % 4 = n % 4 then (1 : ℝ) else 0); have hsplit_eq : ∑ k ∈ Finset.range 20, (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) * (if k % 4 = n % 4 ∧ k ≠ n then (Real.sqrt 5 : ℂ) else 0) =
        ∑ k ∈ Finset.range 20, (Real.sqrt 5 : ℂ) * ((((1 / 2 : ℝ) ^ k * if k % 4 = n % 4 then (1 : ℝ) else 0) - (if k = n then (1 / 2 : ℝ) ^ n else 0) : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun k _ => by
        by_cases hk4 : k % 4 = n % 4
        · by_cases hkn : k = n
          · subst hkn; simp
          · simp [hk4, hkn, mul_comm]
        · have hne : k ≠ n := fun h => hk4 (by rw [h])
          simp [hk4, hne]
    have hsum_split : ∑ k ∈ Finset.range 20, (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) * (if k % 4 = n % 4 ∧ k ≠ n then (Real.sqrt 5 : ℂ) else 0) = (Real.sqrt 5 : ℂ) * (((s0 - (1 / 2 : ℝ) ^ n : ℝ) : ℂ)) := by
      rw [hsplit_eq, ← Finset.mul_sum, ← Complex.ofReal_sum]; congr 1; rw [Finset.sum_sub_distrib, Finset.sum_eq_single n (fun _ _ h => ite_eq_right h) (fun h => absurd (Finset.mem_range.mpr hn) h), ite_eq_left rfl]
    have hs0_eq : s0 = (1 / 2 : ℝ) ^ (n % 4) * (1048575 / 983040) := by
      dsimp only [s0]; rw [sum_range20_eq_prod]; have hinner : ∀ j : ℕ, ∑ t ∈ Finset.range 4, (1 / 2 : ℝ) ^ (j * 4 + t) * (if (j * 4 + t) % 4 = n % 4 then (1 : ℝ) else 0) = (1 / 2 : ℝ) ^ (j * 4 + n % 4) := fun j => by
        rw [Finset.sum_congr rfl fun t ht => by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.mp ht)],
          Finset.sum_eq_single (n % 4) (fun t _ h => by rw [ite_eq_right h, mul_zero]) (fun h => absurd (Finset.mem_range.mpr (Nat.mod_lt n (by decide))) h), ite_eq_left rfl, mul_one]
      simp_rw [hinner, pow_add, ← Finset.sum_mul, mul_comm _ ((1 / 2 : ℝ) ^ (n % 4))]; congr 1; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
    have hsq5 : (Real.sqrt 5 : ℂ) * (Real.sqrt 5 : ℂ) = (5 : ℂ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [hsum_split, ← mul_assoc, mul_comm _ (Real.sqrt 5 : ℂ)]; have hpref : (Real.sqrt 5 : ℂ) * ((Real.sqrt (5 : ℝ) * (1 - 1 / 2) / (1 - (1 / 2) ^ 20) : ℝ) : ℂ) = (((5 * (1 - 1 / 2) / (1 - (1 / 2) ^ 20) : ℝ) : ℂ)) := by
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul, ← mul_div_assoc, ← mul_assoc, hsq5]; push_cast; rfl
    rw [show ((5 : ℕ) : ℝ) = (5 : ℝ) by norm_num, hpref, ← Complex.ofReal_mul, hs0_eq]; congr 1; norm_num; ring
  rw [hkp_val, hh1_val, ← Complex.ofReal_sub]; congr 1; ring
/-- **Exact `M = 2` discrepancy witness at `(p = 5, c = 1, w = 1/2)` (certifies `DE-0643(b)`):**
`g_2 - K_5 g_1 = K_5(1) - π^* H_1`, max modulus `27496/13981` at `r = 13`, and exact `L^2` gap `4505/13981`. -/
theorem m2_discrepancy_p5_whalf_c1_exact :
    let h1 := statH1 5 1 (by decide) (by decide) (by decide) (1 / 2); let g1 := primShell 5 1 (by decide) (by decide) (by decide) (1 / 2) 0; let g2 := primShell 5 1 (by decide) (by decide) (by decide) (1 / 2) 1
    let k5_1 := kpOp 5 1 1 (by decide) (by decide) (by decide) (1 / 2) (fun _ => 1); let diff : (ZMod (5 ^ 2))ˣ → ℂ := fun z => k5_1 z - fibrePullback 5 1 h1 z
    (∀ z, g2 z - kpOp 5 1 1 (by decide) (by decide) (by decide) (1 / 2) g1 z = diff z) ∧
    (∃ r : (ZMod (5 ^ 2))ˣ, r.val.val = 13 ∧ diff r = (-(27496 / 13981 : ℝ) : ℂ) ∧ ‖diff r‖ = 27496 / 13981) ∧
    (∀ r : (ZMod (5 ^ 2))ˣ, ‖diff r‖ ≤ 27496 / 13981) ∧
    haarNormSq diff = 4505 / 13981 := by
  intro h1 g1 g2 k5_1 diff; have hd2 := ordTwoModPow_five_two; let rOf : ℕ → (ZMod (5 ^ 2))ˣ := fun n => (twoUnit 5 2 (by decide) ^ (n + 1))⁻¹; have hsurj : ∀ r : (ZMod (5 ^ 2))ˣ, ∃ n < 20, r = rOf n := fun r => by
    have hcard : (Finset.univ.image (fun n : Fin 20 => rOf n.val)).card = 20 := by
      rw [Finset.card_image_of_injective _ fun i j heq => Fin.ext (twoUnit_pow_inj_of_ord (by decide) hd2 i.isLt j.isLt (inv_injective heq)), Finset.card_univ, Fintype.card_fin]
    have hall := Finset.eq_univ_of_card (Finset.univ.image (fun n : Fin 20 => rOf n.val))
      (by rw [hcard, ZMod.card_units_eq_totient, Nat.totient_prime_pow (by decide : Nat.Prime 5) (by decide : 0 < 2)]; norm_num)
    rcases Finset.mem_image.mp (hall ▸ Finset.mem_univ r) with ⟨n, _, hn⟩; exact ⟨n.val, n.isLt, hn.symm⟩
  have hdiff_rOf : ∀ n < 20, diff (rOf n) = (((8 / 15 : ℝ) * (1 / 2) ^ (n % 4) - (524288 / 209715 : ℝ) * (1 / 2) ^ n : ℝ) : ℂ) := fun n hn => p5_m2_diff_closed_form (rOf n) n hn (mul_inv_cancel _)
  have hr0_val : (rOf 0).val.val = 13 := by
    have hmul : twoUnit 5 2 (by decide) ^ 1 * rOf 0 = 1 := mul_inv_cancel _; have h13 : twoUnit 5 2 (by decide) ^ 1 * ZMod.unitOfCoprime 13 (by decide) = 1 := Units.ext (by decide)
    have heq : rOf 0 = ZMod.unitOfCoprime 13 (by decide) := mul_left_cancel (hmul.trans h13.symm); rw [heq]; exact ZMod.val_natCast_of_lt (by decide)
  refine ⟨fun z => by
      change kpOp 5 1 1 _ _ _ (1 / 2) h1 z - fibrePullback 5 1 h1 z - kpOp 5 1 1 _ _ _ (1 / 2) (fun y => h1 y - 1) z = _; rw [kpOp_sub]; dsimp [diff, k5_1]; ring,
    ⟨rOf 0, hr0_val, by rw [hdiff_rOf 0 (by decide)]; congr 1; norm_num, by rw [hdiff_rOf 0 (by decide), Complex.norm_real]; norm_num⟩,
    fun r => ?_, ?_⟩
  · obtain ⟨n, hn, rfl⟩ := hsurj r; rw [hdiff_rOf n hn, Complex.norm_real, Real.norm_eq_abs]
    have hpow_le : (1 / 2 : ℝ) ^ (n % 4) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    by_cases hj : n < 4
    · rw [Nat.mod_eq_of_lt hj, show (8 / 15 : ℝ) * (1 / 2) ^ n - (524288 / 209715 : ℝ) * (1 / 2) ^ n =
        -(27496 / 13981 : ℝ) * (1 / 2) ^ n by ring, abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    · have h16 : (1 / 2 : ℝ) ^ n ≤ (1 / 16 : ℝ) * (1 / 2) ^ (n % 4) := calc
        (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n % 4) * (1 / 16 : ℝ) ^ (n / 4) := by
          conv_lhs => rw [show n = n % 4 + 4 * (n / 4) by omega, pow_add, pow_mul]; norm_num
        _ ≤ (1 / 2 : ℝ) ^ (n % 4) * (1 / 16 : ℝ) ^ 1 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ n / 4)) (by positivity)
        _ = (1 / 16 : ℝ) * (1 / 2) ^ (n % 4) := by ring
      have hterm_le : (524288 / 209715 : ℝ) * (1 / 2) ^ n ≤ (8 / 15 : ℝ) * (1 / 2) ^ (n % 4) := by
        calc (524288 / 209715 : ℝ) * (1 / 2) ^ n ≤ (524288 / 209715 : ℝ) * ((1 / 16 : ℝ) * (1 / 2) ^ (n % 4)) := by nlinarith
          _ ≤ (8 / 15 : ℝ) * (1 / 2) ^ (n % 4) := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n % 4)]
      rw [abs_of_nonneg (by linarith)]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  · unfold haarNormSq
    have hsum : ∑ r : (ZMod (5 ^ 2))ˣ, ‖diff r‖ ^ 2 = ∑ k ∈ Finset.range 20, ((8 / 15 : ℝ) * (1 / 2) ^ (k % 4) - (524288 / 209715 : ℝ) * (1 / 2) ^ k) ^ 2 := by
      let fInv : (ZMod (5 ^ 2))ˣ → ℕ := fun r => if h : ∃ n < 20, r = rOf n then Classical.choose h else 0; symm; refine Finset.sum_nbij' rOf fInv (fun _ _ => Finset.mem_univ _)
        (fun r _ => by have hex := hsurj r; dsimp [fInv]; rw [dite_eq_left hex]; exact Finset.mem_range.mpr (Classical.choose_spec hex).1)
        (fun k hk => by
          have hex : ∃ m < 20, rOf k = rOf m := ⟨k, Finset.mem_range.mp hk, rfl⟩; dsimp [fInv]; rw [dite_eq_left hex]; exact (twoUnit_pow_inj_of_ord (by decide) hd2 (Finset.mem_range.mp hk) (Classical.choose_spec hex).1 (inv_injective (Classical.choose_spec hex).2)).symm)
        (fun r _ => by have hex := hsurj r; dsimp [fInv]; rw [dite_eq_left hex]; exact (Classical.choose_spec hex).2.symm)
        (fun k hk => by rw [hdiff_rOf k (Finset.mem_range.mp hk), Complex.norm_real, Real.norm_eq_abs, sq_abs])
    have hfac : ∑ j ∈ Finset.range 5, ∑ t ∈ Finset.range 4, ((8 / 15 : ℝ) * (1 / 2) ^ ((j * 4 + t) % 4) - (524288 / 209715 : ℝ) * (1 / 2) ^ (j * 4 + t)) ^ 2 =
        (∑ j ∈ Finset.range 5, ((8 / 15 : ℝ) - (524288 / 209715 : ℝ) * (1 / 16 : ℝ) ^ j) ^ 2) * ∑ t ∈ Finset.range 4, ((1 / 2 : ℝ) ^ t) ^ 2 := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht => ?_
      have h16 : ((1 / 2 : ℝ) ^ j) ^ 4 = (1 / 16 : ℝ) ^ j := by rw [← pow_mul, mul_comm j 4, pow_mul]; norm_num
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.mp ht), pow_add, pow_mul, h16]; ring
    have hsum_j : ∑ j ∈ Finset.range 5, ((8 / 15 : ℝ) - (524288 / 209715 : ℝ) * (1 / 16 : ℝ) ^ j) ^ 2 = 67840 / 13981 := by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
    have hsum_t : ∑ t ∈ Finset.range 4, ((1 / 2 : ℝ) ^ t) ^ 2 = 85 / 64 := by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
    rw [hsum, sum_range20_eq_prod, hfac, hsum_j, hsum_t, Nat.totient_prime_pow (by decide : Nat.Prime 5) (by decide : 0 < 2)]; norm_num

/-! ## 4. Exact Top-Digit Fourier Sector Diagonality for `SB-734` Signed Lag Energy -/
/-- Exact commutation of `shiftArg` with `addTopDigit` whenever `d₁ = ord_p(2) ∣ k`. -/
theorem shiftArg_addTopDigit_comm_of_dvd {p m k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 2 ≤ m) [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)]
    (hk : ordTwoModPow p 1 hp_odd ∣ k) (y : (ZMod (p ^ m))ˣ) (j : ZMod p) :
    shiftArg p c m k (addTopDigit hp hm y j) = shiftArg p c m k y + ((j.val * p ^ (m - 1) : ℕ) : ZMod (p ^ m)) := by
  have h2k_mod : ((2 ^ k : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]; exact (two_pow_mod_p_eq_one_iff_ord_dvd hp_odd).mpr hk
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff (2 ^ k - 1) p).mp
    (by rw [Nat.cast_sub (Nat.one_le_pow k 2 (by decide)), h2k_mod, Nat.cast_one, sub_self])
  have h2k_eq : 2 ^ k = 1 + p * q := by have := Nat.one_le_pow k 2 (by decide); omega
  have hpm : p ^ m = p * p ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have hnat : 2 ^ k * (j.val * p ^ (m - 1)) = j.val * p ^ (m - 1) + (q * j.val) * p ^ m := by
    rw [h2k_eq, hpm]; ring
  unfold shiftArg; rw [addTopDigit_val, mul_add, ← add_assoc]; congr 1; have hl : (2 : ZMod (p ^ m)) ^ k * ((j.val * p ^ (m - 1) : ℕ) : ZMod (p ^ m)) = ((2 ^ k * (j.val * p ^ (m - 1)) : ℕ) : ZMod (p ^ m)) := by
    rw [← Nat.cast_ofNat (n := 2) (R := ZMod (p ^ m)), ← Nat.cast_pow, ← Nat.cast_mul]
  rw [hl, hnat, Nat.cast_add, show ((q * j.val * p ^ m : ℕ) : ZMod (p ^ m)) = 0 by
    rw [Nat.cast_mul, ZMod.natCast_self, mul_zero], add_zero]
/-- Exact equivariance of `topDigitFT` under `shiftedTildeOp` whenever `d₁ = ord_p(2) ∣ k`. -/
theorem topDigitFT_shiftedTildeOp_eq {p m k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 2 ≤ m) [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)]
    (hk : ordTwoModPow p 1 hp_odd ∣ k) (g : (ZMod (p ^ m))ˣ → ℂ) (y : (ZMod (p ^ m))ˣ) (mode : ZMod p) :
    topDigitFT hp hm (shiftedTildeOp p c m k g) y mode = if h : IsUnit (shiftArg p c m k y) then topDigitFT hp hm g h.unit mode else 0 := by
  by_cases hu : IsUnit (shiftArg p c m k y)
  · have hrhs : (if h : IsUnit (shiftArg p c m k y) then topDigitFT hp hm g h.unit mode else 0) =
        topDigitFT hp hm g hu.unit mode := dite_eq_left hu
    rw [hrhs]; unfold topDigitFT; refine congrArg ((p : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ => ?_)
    have ha : shiftArg p c m k (addTopDigit hp hm y j) = ((addTopDigit hp hm hu.unit j : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) := by
      rw [shiftArg_addTopDigit_comm_of_dvd hp hp_odd hm hk y j, addTopDigit_val, hu.unit_spec]
    have hunit : IsUnit (shiftArg p c m k (addTopDigit hp hm y j)) := by rw [ha]; exact (addTopDigit hp hm hu.unit j).isUnit
    have hu_eq : hunit.unit = addTopDigit hp hm hu.unit j := Units.ext (hunit.unit_spec.trans ha)
    have hval : shiftedTildeOp p c m k g (addTopDigit hp hm y j) = g (addTopDigit hp hm hu.unit j) := by
      unfold shiftedTildeOp; rw [dite_eq_left hunit]; exact congrArg g hu_eq
    exact congrArg (· * star (eModP p (mode * j))) hval
  · have hrhs : (if h : IsUnit (shiftArg p c m k y) then topDigitFT hp hm g h.unit mode else 0) = 0 := dite_eq_right hu
    rw [hrhs]; unfold topDigitFT; rw [Finset.sum_eq_zero, mul_zero]; intro j _; have hnu : ¬ IsUnit (shiftArg p c m k (addTopDigit hp hm y j)) := fun h => hu <| by
      have : Fact p.Prime := ⟨hp⟩
      have hcast : modPCast (by omega : 1 ≤ m) (shiftArg p c m k (addTopDigit hp hm y j)) = modPCast (by omega : 1 ≤ m) (shiftArg p c m k y) := by
        rw [shiftArg_addTopDigit_comm_of_dvd hp hp_odd hm hk y j, map_add, map_natCast, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_self, zero_pow (by omega : m - 1 ≠ 0), mul_zero, add_zero]
      have hnd : ¬ p ∣ (shiftArg p c m k y).val := fun hd => not_isUnit_zero <| by
        have h0 : modPCast (by omega : 1 ≤ m) (shiftArg p c m k y) = 0 := by
          rw [← ZMod.natCast_zmod_val (shiftArg p c m k y), map_natCast, ZMod.natCast_eq_zero_iff]; exact hd
        exact h0 ▸ (hcast ▸ h.map (modPCast (by omega : 1 ≤ m)).toMonoidHom)
      rw [← ZMod.natCast_zmod_val (shiftArg p c m k y)]; exact (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right m)
    change shiftedTildeOp p c m k g (addTopDigit hp hm y j) * star (eModP p (mode * j)) = 0; unfold shiftedTildeOp; rw [dite_eq_right hnu, zero_mul]
private lemma topDigitFT_constSectorProj_eq {p m : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 2 ≤ m)
    [NeZero p] [NeZero (p ^ m)] {k₀ : ℕ} (hk₀ : k₀ ∈ Finset.Icc 1 ((p - 1) / 2))
    (u : (ZMod (p ^ m))ˣ → ℂ) (v : (ZMod (p ^ m))ˣ) (mode : ZMod p) :
    topDigitFT hp hm (constSectorProj hp hm k₀ u) v mode = if sectorIdx mode = k₀ then topDigitFT hp hm u v mode else 0 := by
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hsingle : ∀ α : ZMod p, topDigitFT hp hm (fun z => topDigitFT hp hm u z α) v mode = if mode = α then topDigitFT hp hm u v α else 0 := fun α => by
    have hshift : ∀ j : ZMod p, topDigitFT hp hm u (addTopDigit hp hm v j) α = eModP p (α * j) * topDigitFT hp hm u v α := fun j => by
      unfold topDigitFT; rw [mul_left_comm (eModP p (α * j))]; congr 1; rw [Finset.mul_sum]; exact Fintype.sum_equiv (Equiv.addLeft j) _ _ fun i => by
        change u (addTopDigit hp hm (addTopDigit hp hm v j) i) * star (eModP p (α * i)) = eModP p (α * j) * (u (addTopDigit hp hm v (j + i)) * star (eModP p (α * (j + i)))); rw [addTopDigit_add, star_eModP_eq_neg, star_eModP_eq_neg]
        have he : eModP p (-(α * i)) = eModP p (α * j) * eModP p (-(α * (j + i))) := by rw [eModP_mul_eModP]; congr 1; ring
        rw [he]; ring
    change (p : ℂ)⁻¹ * ∑ j : ZMod p, topDigitFT hp hm u (addTopDigit hp hm v j) α * star (eModP p (mode * j)) = _
    simp_rw [show ∀ j : ZMod p, topDigitFT hp hm u (addTopDigit hp hm v j) α * star (eModP p (mode * j)) = topDigitFT hp hm u v α * eModP p ((α - mode) * j) from fun j => by
        rw [hshift j, star_eModP_eq_neg, mul_comm (eModP p (α * j)), mul_assoc, eModP_mul_eModP, show α * j + -(mode * j) = (α - mode) * j by ring]]
    rw [← Finset.mul_sum, sum_eModP_orthog]
    by_cases he : mode = α
    · subst he; rw [sub_self, ite_eq_left rfl, ite_eq_left rfl, mul_comm (topDigitFT _ _ _ _ _), ← mul_assoc, inv_mul_cancel₀ hp_ne, one_mul]
    · rw [ite_eq_right (sub_ne_zero.mpr (Ne.symm he)), ite_eq_right he, mul_zero, mul_zero]
  have hadd : topDigitFT hp hm (constSectorProj hp hm k₀ u) v mode = topDigitFT hp hm (fun z => topDigitFT hp hm u z (k₀ : ZMod p)) v mode + topDigitFT hp hm (fun z => topDigitFT hp hm u z (-(k₀ : ZMod p))) v mode := by
    unfold topDigitFT constSectorProj; rw [← mul_add, ← Finset.sum_add_distrib]; exact congrArg ((p : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ => add_mul _ _ _)
  have hne : (k₀ : ZMod p) ≠ -(k₀ : ZMod p) := by
    have ⟨h1, h2⟩ := Finset.mem_Icc.mp hk₀; intro h; have hv := congrArg ZMod.val (show ((2 * k₀ : ℕ) : ZMod p) = 0 by push_cast; linear_combination h); rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
  rw [hadd, hsingle (k₀ : ZMod p), hsingle (-(k₀ : ZMod p))]
  by_cases h1 : mode = (k₀ : ZMod p)
  · rw [ite_eq_left h1, ite_eq_right (h1 ▸ hne), add_zero, h1, sectorIdx_natCast_of_Icc hp_odd hk₀, ite_eq_left rfl]
  · by_cases h2 : mode = -(k₀ : ZMod p)
    · rw [ite_eq_right h1, ite_eq_left h2, zero_add, h2, sectorIdx_neg, sectorIdx_natCast_of_Icc hp_odd hk₀, ite_eq_left rfl]
    · rw [ite_eq_right h1, ite_eq_right h2, add_zero, ite_eq_right]
      intro hs; rcases (sectorIdx_eq_iff_eq_or_neg mode (k₀ : ZMod p)).mp (hs.trans (sectorIdx_natCast_of_Icc hp_odd hk₀).symm) with a | b <;> contradiction
/-- **Exact top-digit Fourier sector diagonality for `SB-734` signed lag energy:**
for all odd `p`, `c : ℤ`, `m ≥ 2`, `d₁ ∣ k`, distinct `k₁ ≠ k₂ ∈ [1, (p - 1)/2]`, and arbitrary
`u : (ZMod (p ^ m))ˣ → ℂ`, both the individual lag inner product and the symmetrised `S_{k₁, k₂}(u)` vanish. -/
theorem sb734_sector_lag_offdiag_eq_zero {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 2 ≤ m) [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ Finset.Icc 1 ((p - 1) / 2)) (hk₂ : k₂ ∈ Finset.Icc 1 ((p - 1) / 2))
    (hne : k₁ ≠ k₂) (w : ℝ) (u : (ZMod (p ^ m))ˣ → ℂ) :
    (∀ k : ℕ, ordTwoModPow p 1 hp_odd ∣ k → haarInner (constSectorProj hp hm k₁ u) (shiftedTildeOp p c m k (constSectorProj hp hm k₂ u)) = 0) ∧
    (let d₁ := ordTwoModPow p 1 hp_odd; let dCod := ordTwoModPow p (m + 1) hp_odd
     (2 * cTwoConst p w / (1 - w ^ dCod)) * ∑ r ∈ Finset.Icc 1 (dCod / d₁), w ^ (r * d₁) * ((haarInner (constSectorProj hp hm k₁ u) (shiftedTildeOp p c m (r * d₁) (constSectorProj hp hm k₂ u)) +
           haarInner (constSectorProj hp hm k₂ u) (shiftedTildeOp p c m (r * d₁) (constSectorProj hp hm k₁ u))).re / 2) = 0) := by
  have horth : ∀ {a b : ℕ}, a ∈ Finset.Icc 1 ((p - 1) / 2) → b ∈ Finset.Icc 1 ((p - 1) / 2) → a ≠ b → ∀ k : ℕ, ordTwoModPow p 1 hp_odd ∣ k → haarInner (constSectorProj hp hm a u) (shiftedTildeOp p c m k (constSectorProj hp hm b u)) = 0 := by
    intro a b ha hb hab k hk; have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
    set fa := constSectorProj hp hm a u; set gb := shiftedTildeOp p c m k (constSectorProj hp hm b u); have hinv : ∀ j : ZMod p, ∑ y : (ZMod (p ^ m))ˣ, fa (addTopDigit hp hm y j) * star (gb (addTopDigit hp hm y j)) = ∑ z : (ZMod (p ^ m))ˣ, fa z * star (gb z) := fun j =>
      Fintype.sum_equiv { toFun := fun y => addTopDigit hp hm y j, invFun := fun z => addTopDigit hp hm z (-j)
                          left_inv := fun y => by dsimp only; rw [addTopDigit_add, add_neg_cancel, addTopDigit_zero]
                          right_inv := fun z => by dsimp only; rw [addTopDigit_add, neg_add_cancel, addTopDigit_zero] } _ _ (fun _ => rfl)
    have havg : ∑ y : (ZMod (p ^ m))ˣ, fa y * star (gb y) = ∑ y : (ZMod (p ^ m))ˣ, (p : ℂ)⁻¹ * ∑ j : ZMod p, fa (addTopDigit hp hm y j) * star (gb (addTopDigit hp hm y j)) := by
      rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [hinv]; rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hp_ne, one_mul]
    unfold haarInner; rw [havg, Finset.sum_eq_zero, mul_zero]; intro y _; rw [topDigitFT_fibre_parseval hp hm fa gb y y]; refine Finset.sum_eq_zero fun mode _ => ?_
    rw [topDigitFT_constSectorProj_eq hp hp_odd hm ha u y mode, topDigitFT_shiftedTildeOp_eq hp hp_odd hm hk (constSectorProj hp hm b u) y mode]
    by_cases h1 : sectorIdx mode = a
    · by_cases hu : IsUnit (shiftArg p c m k y)
      · rw [ite_eq_left h1, dite_eq_left hu, topDigitFT_constSectorProj_eq hp hp_odd hm hb u hu.unit mode,
          ite_eq_right (fun h2 => hab (h1.symm.trans h2)), star_zero, mul_zero]
      · rw [ite_eq_left h1, dite_eq_right hu, star_zero, mul_zero]
    · rw [ite_eq_right h1, zero_mul]
  refine ⟨horth hk₁ hk₂ hne, ?_⟩; dsimp only; rw [Finset.sum_eq_zero fun r _ => by
    rw [horth hk₁ hk₂ hne (r * _) (dvd_mul_left _ _), horth hk₂ hk₁ hne.symm (r * _) (dvd_mul_left _ _)]; simp, mul_zero]

end

end CollatzAnalytic.PadicPrimitiveShellRecursionAndSectorDiagonalityBase

/- APAF Bioinformatics | PadicPrimitiveShellRecursionAndSectorDiagonalityBase.lean | Approved | 2026-12-29 -/
