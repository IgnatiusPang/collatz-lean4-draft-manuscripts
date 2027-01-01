/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.FixedTotalShellCrossTermBase
import CollatzAnalytic.FixedTotalShellProjectedMixingBase
import CollatzAnalytic.FixedTotalShellFourRegimePhaseCore
import Mathlib.Tactic

/-!
# Fixed-Total Shell Cross-Term and Projected-Modulus Mixing Core (`SB #764`, File 3)

Unconditional formalisation (no additional axioms beyond Mathlib's standard axioms, zero `sorry`,
zero `native_decide`, zero `maxHeartbeats` overrides) combining the exact same-coset cross-term
decomposition (`FixedTotalShellCrossTermBase`), projected-modulus conductor-stratified Parseval
and `L²`-to-`L¹` atom floor bridge (`FixedTotalShellProjectedMixingBase`), exact `n = 3, s = p + 2`
first-nonzero Ramanujan evaluation, and exact zero-Jacobian negative-binomial mixture coupling to
`SB #763`.

1. **Exact `n = 3, s = p + 2` cross-term evaluation (`shellPrimL2Sq_n3_cross_at_p_add_two`):**
   reduces `sameCosetCrossPairs p 2 (p + 2)` to `{(1, p), (p, 1)}` and evaluates the exact
   Ramanujan sum over `j ∈ Finset.Icc 1 p` purely by congruences modulo `p^3` and `p^2`.
2. **Projected Zero-Jacobian Negative-Binomial Mixture Coupling
   (`tiltedProjectedSyracuseLawP`, `shell_proj_window_floor_implies_mixture_floor`,
   `shell_proj_excess_window_implies_mixture_floor`).**
3. **Concrete `p = 3` and `p = 5` non-vacuity and exact odd-`c` parity witnesses (`0`
   `native_decide`).**
4. **Principal `SB #764` exported bundle
   (`sb764_fixed_total_shell_cross_term_and_projected_mixing_core`).**

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
-/

namespace CollatzAnalytic

open Finset
open scoped BigOperators

/-! ## Section 1: Exact `n = 3, s = p + 2` First-Nonzero Cross-Term Evaluation -/

/-- Exact evaluation of `sameCosetCrossPairs p 2 (p + 2)`: only `(1, p)` and `(p, 1)` survive. -/
lemma sameCosetCrossPairs_n2_p_add_two {p : ℕ} (hp : p.Prime) :
    sameCosetCrossPairs p 2 (p + 2) = {(1, p), (p, 1)} := by
  have hp2 : 2 ≤ p := hp.two_le
  ext ⟨a, b⟩
  simp only [sameCosetCrossPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    show p + 2 - 2 = p by omega, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨ha1, hap⟩, ⟨hb1, hbp⟩⟩, hne, ⟨k, hk⟩⟩
    have hpm1 : (0 : ℤ) < (p - 1 : ℤ) := by omega
    have hbounds : -(p - 1 : ℤ) ≤ (b : ℤ) - a ∧ (b : ℤ) - a ≤ (p - 1 : ℤ) := by
      constructor <;> omega
    have hk_cases : k = -1 ∨ k = 1 := by
      rcases lt_trichotomy k 0 with hneg | rfl | hpos
      · left; by_contra hne1
        have hle : k ≤ -2 := by omega
        nlinarith
      · exfalso; rw [mul_zero] at hk; exact hne (by omega)
      · right; by_contra hne1
        have hge : 2 ≤ k := by omega
        nlinarith
    rcases hk_cases with rfl | rfl
    · right; constructor <;> omega
    · left; constructor <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨⟨le_rfl, by omega⟩, ⟨by omega, le_rfl⟩⟩, by omega, ⟨1, by omega⟩⟩
    · exact ⟨⟨⟨by omega, le_rfl⟩, ⟨le_rfl, by omega⟩⟩, by omega, ⟨-1, by omega⟩⟩

/-- **Exact First-Nonzero `n = 3` Cross-Term Formula (`s = p + 2`):** for every Artin-primitive
odd prime `p` and every integer `c`, `shellPrimL2SqSameCosetCross p c 2 (p + 2)` equals an exact
closed-form Ramanujan sum over `j ∈ Finset.Icc 1 p` involving the explicit `n = 2` residues
`z₂ = (p * inv2^2 + inv2) % p^2` and `z₁(j) = (p * inv2^(p+1) + inv2^j) % p^2`. -/
theorem shellPrimL2Sq_n3_cross_at_p_add_two {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (c : ℤ) :
    let inv2 := inv2ModPPow p 2
    let z₂ := (p * inv2 ^ 2 + inv2) % p ^ 2
    shellPrimL2SqSameCosetCross p c 2 (p + 2) =
      (8 * ((p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2 * ((p + 1 : ℕ) : ℝ) ^ 2)) *
        ∑ j ∈ Finset.Icc 1 p,
          let z₁ := (p * inv2 ^ (p + 1) + inv2 ^ j) % p ^ 2
          (if 2 ^ (p - 1) * (p * z₁ + 1) ≡ p * z₂ + 1 [MOD p ^ 3] then ((p * (p - 1) : ℕ) : ℝ)
           else if 2 ^ (p - 1) * (p * z₁ + 1) ≡ p * z₂ + 1 [MOD p ^ 2] then -((p : ℕ) : ℝ)
           else 0) := by
  intro inv2 z₂
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
  have h1_ndvd : ¬ ((p : ℤ) ∣ 1) :=
    fun hd => hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hd))
  unfold shellPrimL2SqSameCosetCross
  rw [sameCosetCrossPairs_n2_p_add_two hp, Finset.sum_pair (fun h => by
    have := (Prod.mk.inj h).1; omega)]
  have hsym : (shellCrossModeSum p 2 (p + 2) p 1).re =
      (shellCrossModeSum p 2 (p + 2) 1 p).re := by
    rw [shellCrossModeSum_swap, Complex.conj_re]
  rw [hsym]
  have hcomb : shellStepWeight 2 (p + 2) 1 * shellStepWeight 2 (p + 2) p *
        (shellCrossModeSum p 2 (p + 2) 1 p).re +
      shellStepWeight 2 (p + 2) p * shellStepWeight 2 (p + 2) 1 *
        (shellCrossModeSum p 2 (p + 2) 1 p).re =
      2 * shellStepWeight 2 (p + 2) 1 * shellStepWeight 2 (p + 2) p *
        (shellCrossModeSum p 2 (p + 2) 1 p).re := by ring
  rw [hcomb]
  have hch_den : (Nat.choose (p + 1) 2 : ℝ) = (p : ℝ) * ((p + 1 : ℕ) : ℝ) / 2 := by
    have hnat : 2 * Nat.choose (p + 1) 2 = (p + 1) * p :=
      Nat.choose_two_right (p + 1) ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self (p + 1)).two_dvd
    have hR : (2 : ℝ) * (Nat.choose (p + 1) 2 : ℝ) = ((p + 1 : ℕ) : ℝ) * (p : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hw1 : shellStepWeight 2 (p + 2) 1 = 2 / ((p + 1 : ℕ) : ℝ) := by
    unfold shellStepWeight
    rw [show p + 2 - 1 - 1 = p by omega, show 2 - 1 = 1 by decide,
      show p + 2 - 1 = p + 1 by omega, Nat.choose_one_right, hch_den]
    field_simp [hp_pos.ne', hp1_pos.ne']
  have hwp : shellStepWeight 2 (p + 2) p = 2 / ((p : ℝ) * ((p + 1 : ℕ) : ℝ)) := by
    unfold shellStepWeight
    rw [show p + 2 - p - 1 = 1 by omega, show 2 - 1 = 1 by decide,
      show p + 2 - 1 = p + 1 by omega, Nat.choose_self, Nat.cast_one, hch_den]
    field_simp [hp_pos.ne', hp1_pos.ne']
  have hlift2 : ∀ m : ℕ, shellLiftFourierP p 2 2 m = chiPPow p 3 m ((p * z₂ + 1) % p ^ 3) := by
    intro m
    have hres_eq : shellWordResNat p 1 [1, 1] = z₂ := by
      have hmod : shellWordResNat p 1 [1, 1] ≡ p * inv2 ^ 2 + inv2 [MOD p ^ 2] := by
        simpa [inv2, pow_one] using shellWordResNat_n2_modEq hp hp_odd (s := 2) (a := 1) le_rfl
      have hlt : shellWordResNat p 1 [1, 1] < p ^ 2 :=
        ((univP_mem_unitModPPow_iff hp).mp (shellWordResNat_mem_unitModPPow hp hp_odd h1_ndvd
          (by simp : ([1, 1] : List ℕ) ≠ []))).1
      change shellWordResNat p 1 [1, 1] % p ^ 2 = (p * inv2 ^ 2 + inv2) % p ^ 2 at hmod
      rwa [Nat.mod_eq_of_lt hlt] at hmod
    have hz2_mem : z₂ ∈ unitModPPow p 2 := by
      rw [← hres_eq]
      exact shellWordResNat_mem_unitModPPow hp hp_odd h1_ndvd (by simp : ([1, 1] : List ℕ) ≠ [])
    have hpos2 : posComps 2 2 = {[1, 1]} := by
      ext w; simp only [mem_posComps_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hlen, hpos, hsum⟩
        cases w with | nil => simp at hlen | cons a r =>
        cases r with | nil => simp at hlen | cons b r' =>
        cases r' with | cons _ _ => simp at hlen | nil =>
        have ha : 1 ≤ a := hpos a (by simp)
        have hb : 1 ≤ b := hpos b (by simp)
        simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        have : a = 1 := by omega
        have : b = 1 := by omega
        simp_all
      · rintro rfl; exact ⟨rfl, fun x hx => by simp at hx; omega, rfl⟩
    unfold shellLiftFourierP
    rw [Finset.sum_eq_single z₂]
    · unfold shellProbP shellCountP
      have hfilt : ({[1, 1]} : Finset (List ℕ)).filter (fun w => shellWordResNat p 1 w = z₂) =
          {[1, 1]} := by simp [hres_eq]
      rw [hpos2, hfilt, Finset.card_singleton, Nat.cast_one, div_one, Complex.ofReal_one, one_mul]
    · intro z _ hne
      unfold shellProbP shellCountP; rw [hpos2]
      have h0 : ({[1, 1]} : Finset (List ℕ)).filter (fun w => shellWordResNat p 1 w = z) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, h⟩; exact hne (h.symm.trans hres_eq)
      rw [h0, Finset.card_empty, Nat.cast_zero, zero_div, Complex.ofReal_zero, zero_mul]
    · intro hn; exact absurd hz2_mem hn
  have hliftp1 : ∀ m : ℕ, shellLiftFourierP p 2 (p + 1) m =
      (1 / (p : ℂ)) * ∑ j ∈ Finset.Icc 1 p,
        chiPPow p 3 m ((p * ((p * inv2 ^ (p + 1) + inv2 ^ j) % p ^ 2) + 1) % p ^ 3) := by
    intro m
    have hcard_p1 : (posComps 2 (p + 1)).card = p := by
      rw [card_posComps_eq_choose 2 (p + 1) (by decide) (by omega)]; simp
    have hmaps : ∀ w ∈ posComps 2 (p + 1), shellWordResNat p 1 w ∈ unitModPPow p 2 :=
      fun w hw => by
        obtain ⟨hlen, _, _⟩ := (mem_posComps_iff 2 (p + 1) w).mp hw
        have hne : w ≠ [] := fun h => by subst h; simp at hlen
        simpa [hlen] using shellWordResNat_mem_unitModPPow hp hp_odd h1_ndvd hne
    have hprob_sum : ∑ z ∈ unitModPPow p 2,
        (shellProbP p 1 2 (p + 1) z : ℂ) * chiPPow p 3 m ((p * z + 1) % p ^ 3) =
        (1 / (p : ℂ)) * ∑ w ∈ posComps 2 (p + 1),
          chiPPow p 3 m ((p * shellWordResNat p 1 w + 1) % p ^ 3) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hconst : ∑ w ∈ (posComps 2 (p + 1)).filter (fun w => shellWordResNat p 1 w = z),
          chiPPow p 3 m ((p * shellWordResNat p 1 w + 1) % p ^ 3) =
          (shellCountP p 1 2 (p + 1) z : ℂ) * chiPPow p 3 m ((p * z + 1) % p ^ 3) := by
        calc _ = ∑ _w ∈ (posComps 2 (p + 1)).filter (fun w => shellWordResNat p 1 w = z),
              chiPPow p 3 m ((p * z + 1) % p ^ 3) :=
              Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
          _ = (shellCountP p 1 2 (p + 1) z : ℂ) * chiPPow p 3 m ((p * z + 1) % p ^ 3) := by
              rw [Finset.sum_const, nsmul_eq_mul]; rfl
      rw [hconst]; unfold shellProbP; rw [hcard_p1]; push_cast; ring
    unfold shellLiftFourierP; rw [hprob_sum]; congr 1; symm
    refine Finset.sum_nbij (fun j => [j, p + 1 - j]) ?_ ?_ ?_ ?_
    · intro j hj; have hj' := Finset.mem_Icc.mp hj
      exact (mem_posComps_iff 2 (p + 1) _).mpr
        ⟨rfl, fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                             rcases hx with rfl | rfl <;> omega, by simp; omega⟩
    · intro _ _ _ _ heq; exact (List.cons.inj heq).1
    · intro w hw
      obtain ⟨hlen, hpos, hsum⟩ := (mem_posComps_iff 2 (p + 1) w).mp (Finset.mem_coe.mp hw)
      cases w with | nil => simp at hlen | cons a r =>
      cases r with | nil => simp at hlen | cons b r' =>
      cases r' with | cons _ _ => simp at hlen | nil =>
      have ha1 : 1 ≤ a := hpos a (by simp)
      have hb1 : 1 ≤ b := hpos b (by simp)
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      exact ⟨a, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨ha1, by omega⟩),
        by simp [show b = p + 1 - a by omega]⟩
    · intro j hj; have hj' := Finset.mem_Icc.mp hj
      have hmod := shellWordResNat_n2_modEq hp hp_odd (s := p + 1) (a := j) (by omega)
      have hlt : shellWordResNat p 1 [j, p + 1 - j] < p ^ 2 :=
        ((univP_mem_unitModPPow_iff hp).mp (shellWordResNat_mem_unitModPPow hp hp_odd h1_ndvd
          (by simp : ([j, p + 1 - j] : List ℕ) ≠ []))).1
      change shellWordResNat p 1 [j, p + 1 - j] % p ^ 2 = (p * inv2 ^ (p + 1) + inv2 ^ j) % p ^ 2 at hmod
      rw [Nat.mod_eq_of_lt hlt] at hmod
      rw [← hmod]
  have hmode : (shellCrossModeSum p 2 (p + 2) 1 p).re =
      (1 / (p : ℝ)) * (((p - 1 : ℕ) : ℝ) *
        ∑ j ∈ Finset.Icc 1 p,
          let z₁ := (p * inv2 ^ (p + 1) + inv2 ^ j) % p ^ 2
          (if 2 ^ (p - 1) * (p * z₁ + 1) ≡ p * z₂ + 1 [MOD p ^ 3] then ((p * (p - 1) : ℕ) : ℝ)
           else if 2 ^ (p - 1) * (p * z₁ + 1) ≡ p * z₂ + 1 [MOD p ^ 2] then -((p : ℕ) : ℝ)
           else 0)) := by
    unfold shellCrossModeSum
    rw [show p + 2 - 1 = p + 1 by omega, show p + 2 - p = 2 by omega]
    have hrew : ∀ m ∈ primModesPPow p 3,
        (starRingEnd ℂ (chiPPow p 3 m 2)) ^ 1 * (chiPPow p 3 m 2) ^ p *
          (shellLiftFourierP p 2 (p + 1) m * starRingEnd ℂ (shellLiftFourierP p 2 2 m)) =
        (1 / (p : ℂ)) * ∑ j ∈ Finset.Icc 1 p,
          (starRingEnd ℂ (chiPPow p 3 m 2)) ^ 1 * (chiPPow p 3 m 2) ^ p *
            (chiPPow p 3 m ((p * ((p * inv2 ^ (p + 1) + inv2 ^ j) % p ^ 2) + 1) % p ^ 3) *
              starRingEnd ℂ (chiPPow p 3 m ((p * z₂ + 1) % p ^ 3))) := fun m _ => by
      rw [hliftp1 m, hlift2 m]
      rw [show (starRingEnd ℂ (chiPPow p 3 m 2)) ^ 1 * (chiPPow p 3 m 2) ^ p *
            ((1 / (p : ℂ)) *
              (∑ j ∈ Finset.Icc 1 p,
                chiPPow p 3 m ((p * ((p * inv2 ^ (p + 1) + inv2 ^ j) % p ^ 2) + 1) % p ^ 3)) *
              starRingEnd ℂ (chiPPow p 3 m ((p * z₂ + 1) % p ^ 3))) =
          (1 / (p : ℂ)) *
            ((starRingEnd ℂ (chiPPow p 3 m 2)) ^ 1 * (chiPPow p 3 m 2) ^ p *
              ((∑ j ∈ Finset.Icc 1 p,
                chiPPow p 3 m ((p * ((p * inv2 ^ (p + 1) + inv2 ^ j) % p ^ 2) + 1) % p ^ 3)) *
                starRingEnd ℂ (chiPPow p 3 m ((p * z₂ + 1) % p ^ 3)))) by ring]
      congr 1; rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, Finset.sum_comm]
    have hreal : (1 / (p : ℂ)) = ((1 / (p : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hreal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum]
    refine congrArg ((1 / (p : ℝ)) * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    exact shell_n2_lift_pair_ramanujan_sum hp hp_odd hord _ z₂
  rw [hw1, hwp, hmode]; field_simp [hp_pos.ne', hp1_pos.ne']; ring

/-! ## Section 2: Exact Coupling to `SB #763`'s Zero-Jacobian Negative-Binomial Mixture -/

/-- Projected `α`-tilted `n`-step Syracuse residue probability modulo `p^m` (`1 ≤ m ≤ n`), defined
by the unconditional zero-Jacobian shell disintegration
`∑'_k π_{α, n}(n + k) * shellModProjProbP p c n m (n + k) v`. -/
noncomputable def tiltedProjectedSyracuseLawP (p : ℕ) (c : ℤ) (α : ℝ) (n m v : ℕ) : ℝ :=
  ∑' k : ℕ, negBinomShellWeight α n (n + k) * shellModProjProbP p c n m (n + k) v

theorem tiltedProjectedSyracuseLawP_eq_sum_tiltedSyracuseLawP {p : ℕ} {c : ℤ} {α : ℝ}
    (hα : 0 < α) {n m : ℕ} (hn : 1 ≤ n) (v : ℕ) :
    tiltedProjectedSyracuseLawP p c α n m v =
      ∑ r ∈ (unitModPPow p n).filter (fun r => r % p ^ m = v),
        tiltedSyracuseLawP p c α n r := by
  unfold tiltedProjectedSyracuseLawP tiltedSyracuseLawP
  simp_rw [shellModProjProbP_eq_sum_shellProbP, Finset.mul_sum]
  exact Summable.tsum_finsetSum fun r _ => summable_shell_disintegration hα hn r

lemma summable_proj_shell_disintegration {p : ℕ} {c : ℤ} {α : ℝ} (hα : 0 < α)
    {n m : ℕ} (hn : 1 ≤ n) (v : ℕ) :
    Summable (fun k : ℕ => negBinomShellWeight α n (n + k) * shellModProjProbP p c n m (n + k) v) := by
  have heq : (fun k : ℕ => negBinomShellWeight α n (n + k) * shellModProjProbP p c n m (n + k) v) =
      fun k => ∑ r ∈ (unitModPPow p n).filter (fun r => r % p ^ m = v),
        negBinomShellWeight α n (n + k) * shellProbP p c n (n + k) r := by
    ext k; rw [shellModProjProbP_eq_sum_shellProbP, Finset.mul_sum]
  rw [heq]; exact summable_sum fun r _ => summable_shell_disintegration hα hn r

/-- **Projected Shell-to-Mixture Uniform Floor Transfer (`SB #763` Analogue).** -/
theorem shell_proj_window_floor_implies_mixture_floor {p : ℕ} {c : ℤ} {α δ ℓ : ℝ}
    (hα : 0 < α) (hℓ : 0 ≤ ℓ) {n m : ℕ} (hn : 1 ≤ n) (v : ℕ) (W : Finset ℕ)
    (hW_mass : δ ≤ ∑ k ∈ W, negBinomShellWeight α n (n + k))
    (hW_floor : ∀ k ∈ W, ℓ ≤ (phiPPow p m : ℝ) * shellModProjProbP p c n m (n + k) v) :
    δ * ℓ ≤ (phiPPow p m : ℝ) * tiltedProjectedSyracuseLawP p c α n m v := by
  have hsum := summable_proj_shell_disintegration (p := p) (c := c) (m := m) hα hn v
  have hle_tsum : ∑ k ∈ W, negBinomShellWeight α n (n + k) * shellModProjProbP p c n m (n + k) v ≤
      tiltedProjectedSyracuseLawP p c α n m v :=
    hsum.sum_le_tsum W fun k _ =>
      mul_nonneg (negBinomShellWeight_nonneg hα _ _) (by unfold shellModProjProbP; positivity)
  calc δ * ℓ
      ≤ (∑ k ∈ W, negBinomShellWeight α n (n + k)) * ℓ := mul_le_mul_of_nonneg_right hW_mass hℓ
    _ = ∑ k ∈ W, negBinomShellWeight α n (n + k) * ℓ := Finset.sum_mul ..
    _ ≤ ∑ k ∈ W, negBinomShellWeight α n (n + k) *
          ((phiPPow p m : ℝ) * shellModProjProbP p c n m (n + k) v) :=
        Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (hW_floor k hk) (negBinomShellWeight_nonneg hα _ _)
    _ = (phiPPow p m : ℝ) *
          ∑ k ∈ W, negBinomShellWeight α n (n + k) * shellModProjProbP p c n m (n + k) v := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (phiPPow p m : ℝ) * tiltedProjectedSyracuseLawP p c α n m v :=
        mul_le_mul_of_nonneg_left hle_tsum (by positivity)

/-- Direct `L²`-excess-to-tilted-mixture-floor transfer using the sharper atom floor. -/
theorem shell_proj_excess_window_implies_mixture_floor {p : ℕ} (hp : p.Prime)
    {c : ℤ} {α δ ε : ℝ} {n m : ℕ} (hα : 0 < α)
    (hε_le : Real.sqrt (phiPPow p m : ℝ) * Real.sqrt ε ≤ 1)
    (hm : 1 ≤ m) (hmn : m ≤ n) {v : ℕ} (hv : v ∈ unitModPPow p m) (W : Finset ℕ)
    (hW_mass : δ ≤ ∑ k ∈ W, negBinomShellWeight α n (n + k))
    (hW_excess : ∀ k ∈ W, shellProjFullL2ExcessSq p c n m (n + k) ≤ ε) :
    δ * (1 - Real.sqrt (phiPPow p m : ℝ) * Real.sqrt ε) ≤
      (phiPPow p m : ℝ) * tiltedProjectedSyracuseLawP p c α n m v := by
  refine shell_proj_window_floor_implies_mixture_floor hα (by linarith) (by omega) v W hW_mass ?_
  intro k hk
  have hfl := (shellModProjProbP_atom_floor hp c hm (n := n) (s := n + k) hv).1
  have hmul : Real.sqrt (phiPPow p m : ℝ) * Real.sqrt (shellProjFullL2ExcessSq p c n m (n + k)) ≤
      Real.sqrt (phiPPow p m : ℝ) * Real.sqrt ε :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hW_excess k hk)) (Real.sqrt_nonneg _)
  linarith

/-! ## Section 3: Concrete `p = 3` and `p = 5` Non-Vacuity & Exact Parity Witnesses -/

/-- Exact `p = 3, n = 3, s = 5` first-nonzero same-coset cross-term evaluation: `= -(1 / 3)`. -/
theorem shellPrimL2SqSameCosetCross_p3_n2_s5 (c : ℤ) :
    shellPrimL2SqSameCosetCross 3 c 2 5 = -(1 / 3 : ℝ) := by
  have h := shellPrimL2Sq_n3_cross_at_p_add_two (p := 3) (by decide) (by decide)
    orderOf_two_zmod_nine c
  dsimp only at h
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [h, hIcc, show inv2ModPPow 3 2 = 5 by decide]
  norm_num [Nat.ModEq]

/-- Exact `p = 5, n = 3, s = 7` first-active same-coset cross-term cancellation: `= 0`. -/
theorem shellPrimL2SqSameCosetCross_p5_n2_s7 (c : ℤ) :
    shellPrimL2SqSameCosetCross 5 c 2 7 = 0 := by
  have h := shellPrimL2Sq_n3_cross_at_p_add_two (p := 5) (by decide) (by decide)
    orderOf_two_zmod_twentyfive c
  dsimp only at h
  have hIcc : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  rw [h, hIcc, show inv2ModPPow 5 2 = 13 by decide]
  norm_num [Nat.ModEq]

/-- Non-vacuous concrete `p = 3` witness (`n = 2, m = 1, s = 3, α = 1`, parity `c = 1` vs `5`). -/
theorem sb764_witness_p3_nonvacuous :
    shellPrimL2SqSameCosetCross 3 1 2 5 = -(1 / 3 : ℝ) ∧
    shellPrimL2SqSameCosetCross 3 5 2 5 = -(1 / 3 : ℝ) ∧
    shellProjFullL2ExcessSq 3 1 2 1 3 = 0 ∧
    shellProjFullL2ExcessSq 3 5 2 1 3 = 0 ∧
    shellProjL1Dist 3 1 2 1 3 = 0 ∧
    (1 / 4 : ℝ) ≤ (phiPPow 3 1 : ℝ) * tiltedProjectedSyracuseLawP 3 1 1 2 1 1 := by
  have hp3 : Nat.Prime 3 := by decide
  have hc5 : ¬ ((3 : ℤ) ∣ 5) := by decide
  have hpar := shellProj_c_invariance hp3 (by decide) orderOf_two_zmod_nine hc5
    (n := 2) (m := 1) (s := 3) le_rfl (by decide)
  have hpos23 : posComps 2 3 = {[1, 2], [2, 1]} := by
    ext w; simp only [mem_posComps_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hlen, hpos, hsum⟩
      cases w with | nil => simp at hlen | cons a r =>
      cases r with | nil => simp at hlen | cons b r' =>
      cases r' with | cons _ _ => simp at hlen | nil =>
      have ha : 1 ≤ a := hpos a (by simp)
      have hb : 1 ≤ b := hpos b (by simp)
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      have : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl) <;> refine ⟨rfl, ?_, rfl⟩ <;> intro x hx <;> simp at hx <;> omega
  have hu : unitModPPow 3 2 = {1, 2, 4, 5, 7, 8} := by decide
  have hcnt1 : shellModProjCountP 3 1 2 1 3 1 = 1 := by
    unfold shellModProjCountP shellCountP; rw [hu, hpos23]; decide
  have hcnt2 : shellModProjCountP 3 1 2 1 3 2 = 1 := by
    unfold shellModProjCountP shellCountP; rw [hu, hpos23]; decide
  have hcard23 : (posComps 2 3).card = 2 := by rw [hpos23]; decide
  have hp1 : shellModProjProbP 3 1 2 1 3 1 = 1 / 2 := by
    unfold shellModProjProbP; rw [hcnt1, hcard23]; norm_num
  have hp2 : shellModProjProbP 3 1 2 1 3 2 = 1 / 2 := by
    unfold shellModProjProbP; rw [hcnt2, hcard23]; norm_num
  have hu31 : unitModPPow 3 1 = {1, 2} := by decide
  have hphi31 : phiPPow 3 1 = 2 := by decide
  have hE0 : shellProjFullL2ExcessSq 3 1 2 1 3 = 0 := by
    unfold shellProjFullL2ExcessSq
    rw [hu31, hphi31, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hp1, hp2]; norm_num
  have hL10 : shellProjL1Dist 3 1 2 1 3 = 0 := by
    unfold shellProjL1Dist
    rw [hu31, hphi31, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hp1, hp2]; norm_num
  have hmix : (1 / 4 : ℝ) ≤ (phiPPow 3 1 : ℝ) * tiltedProjectedSyracuseLawP 3 1 1 2 1 1 := by
    have hw := shell_proj_window_floor_implies_mixture_floor (p := 3) (c := 1) (α := 1)
      (δ := 1 / 4) (ℓ := 1) (by norm_num) (by norm_num) (n := 2) (m := 1) (by decide) 1 {1}
      (by simp only [Finset.sum_singleton]; unfold negBinomShellWeight
          norm_num [show Nat.choose 2 1 = 2 by decide])
      (by intro k hk; rw [Finset.mem_singleton.mp hk, hphi31, hp1]; norm_num)
    simpa only [mul_one] using hw
  exact ⟨shellPrimL2SqSameCosetCross_p3_n2_s5 1, shellPrimL2SqSameCosetCross_p3_n2_s5 5,
    hE0, by rw [hpar.1, hE0], hL10, hmix⟩

/-- Non-vacuous concrete `p = 5` witness (exact `s = 7` cancellation, odd-`c` parity `c = 1` vs `7`,
and exact `s = 6` excess stratification `E = L1_prim`). -/
theorem sb764_witness_p5_nonvacuous :
    shellPrimL2SqSameCosetCross 5 1 2 7 = 0 ∧
    shellPrimL2SqSameCosetCross 5 7 2 7 = 0 ∧
    shellProjFullL2ExcessSq 5 7 2 1 6 = shellProjFullL2ExcessSq 5 1 2 1 6 ∧
    shellProjPrimL2SqAtLevel 5 7 2 1 6 = shellProjPrimL2SqAtLevel 5 1 2 1 6 ∧
    shellProjL1Dist 5 7 2 1 6 = shellProjL1Dist 5 1 2 1 6 ∧
    shellProjFullL2ExcessSq 5 1 2 1 6 = shellProjPrimL2SqAtLevel 5 1 2 1 6 := by
  have hp5 : Nat.Prime 5 := by decide
  have hc1 : ¬ ((5 : ℤ) ∣ 1) := by decide
  have hc7 : ¬ ((5 : ℤ) ∣ 7) := by decide
  have hpar := shellProj_c_invariance hp5 (by decide) orderOf_two_zmod_twentyfive hc7
    (n := 2) (m := 1) (s := 6) le_rfl (by decide)
  have hstrat := shellProjFullL2ExcessSq_eq_sum_levels hp5 (by decide) orderOf_two_zmod_twentyfive
    hc1 (n := 2) (m := 1) (s := 6) le_rfl (by decide) (by decide)
  simp only [Finset.Icc_self, Finset.sum_singleton] at hstrat
  exact ⟨shellPrimL2SqSameCosetCross_p5_n2_s7 1, shellPrimL2SqSameCosetCross_p5_n2_s7 7,
    hpar.1, hpar.2.1, hpar.2.2, hstrat⟩

/-! ## Section 4: Principal `SB #764` Exported Bundle -/

/-- **Principal `SB #764` Core Theorem (Same-Coset Cross-Terms & Projected-Modulus Mixing):**
unconditionally packages zero-`sorry`, zero-`native_decide`, zero-`maxHeartbeats` proofs of the
all-`n` same-coset cross-term decomposition, exact `n = 3, s = p + 2` Ramanujan evaluation,
pairwise Cauchy-Schwarz and residue-class period-block upper bounds, projected-modulus
(`1 ≤ m ≤ n`) conductor-stratified Parseval equality, `L² → L¹` mixing and pointwise atom floors,
exact zero-Jacobian coupling to `SB #763`, and concrete `p = 3, 5` witnesses.

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`. -/
theorem sb764_fixed_total_shell_cross_term_and_projected_mixing_core :
    (∀ (p : ℕ) (_hp : p.Prime) (_hp_odd : p % 2 = 1)
        (_hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
        (c : ℤ) (_hc : ¬ ((p : ℤ) ∣ c)) (n s : ℕ) (_hn : 1 ≤ n) (_hns : n + 1 ≤ s),
      shellPrimL2Sq p c (n + 1) s =
        shellPrimL2SqDiag p c (n + 1) s + shellPrimL2SqSameCosetCross p c n s ∧
      shellPrimL2SqSameCosetCross p c n s = shellPrimL2SqSameCosetCross p 1 n s ∧
      (s - (n + 1) < p - 1 → shellPrimL2SqSameCosetCross p c n s = 0)) ∧
    (∀ (p : ℕ) (_hp : p.Prime) (_hp_odd : p % 2 = 1)
        (_hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (c : ℤ),
      (∀ s < p + 2, shellPrimL2SqSameCosetCross p c 2 s = 0) ∧
      shellPrimL2SqSameCosetCross p c 2 (p + 2) =
        (8 * ((p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2 * ((p + 1 : ℕ) : ℝ) ^ 2)) *
          ∑ j ∈ Finset.Icc 1 p,
            let inv2 := inv2ModPPow p 2
            let z₂ := (p * inv2 ^ 2 + inv2) % p ^ 2
            let z₁ := (p * inv2 ^ (p + 1) + inv2 ^ j) % p ^ 2
            (if 2 ^ (p - 1) * (p * z₁ + 1) ≡ p * z₂ + 1 [MOD p ^ 3] then ((p * (p - 1) : ℕ) : ℝ)
             else if 2 ^ (p - 1) * (p * z₁ + 1) ≡ p * z₂ + 1 [MOD p ^ 2] then -((p : ℕ) : ℝ)
             else 0)) ∧
    (∀ (p : ℕ) (_hp : p.Prime) (_hp_odd : p % 2 = 1)
        (_hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
        (c : ℤ) (_hc : ¬ ((p : ℤ) ∣ c)) (n s : ℕ) (_hn : 2 ≤ n) (_hns : n + 1 ≤ s),
      |shellPrimL2SqSameCosetCross p c n s| ≤
        ∑ ab ∈ sameCosetCrossPairs p n s,
          shellStepWeight n s ab.1 * shellStepWeight n s ab.2 * (p : ℝ) *
            Real.sqrt (shellPrimL2Sq p c n (s - ab.1) * shellPrimL2Sq p c n (s - ab.2)) ∧
      shellPrimL2Sq p c (n + 1) s ≤
        (((s - n - 1) / (p - 1) + 1 : ℕ) : ℝ) * shellDiagPrimL2Sq p n s) ∧
    (∀ (p : ℕ) (_hp : p.Prime) (_hp_odd : p % 2 = 1)
        (_hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
        (c : ℤ) (_hc : ¬ ((p : ℤ) ∣ c)) (n m s : ℕ) (_hm : 1 ≤ m) (_hmn : m ≤ n) (_hns : n ≤ s),
      shellProjFullL2ExcessSq p c n m s =
        ∑ j ∈ Finset.Icc 1 m, shellProjPrimL2SqAtLevel p c n j s ∧
      shellProjL1Dist p c n m s ≤ Real.sqrt (shellProjFullL2ExcessSq p c n m s) ∧
      (∀ v ∈ unitModPPow p m,
        1 - Real.sqrt (phiPPow p m : ℝ) * Real.sqrt (shellProjFullL2ExcessSq p c n m s) ≤
          (phiPPow p m : ℝ) * shellModProjProbP p c n m s v ∧
        1 - (phiPPow p m : ℝ) * Real.sqrt (shellProjFullL2ExcessSq p c n m s) ≤
          (phiPPow p m : ℝ) * shellModProjProbP p c n m s v)) ∧
    ((∀ (p : ℕ) (c : ℤ) (α δ ℓ : ℝ) (_hα : 0 < α) (_hℓ : 0 ≤ ℓ)
        (n m : ℕ) (_hn : 1 ≤ n) (v : ℕ) (W : Finset ℕ),
      δ ≤ ∑ k ∈ W, negBinomShellWeight α n (n + k) →
      (∀ k ∈ W, ℓ ≤ (phiPPow p m : ℝ) * shellModProjProbP p c n m (n + k) v) →
      δ * ℓ ≤ (phiPPow p m : ℝ) * tiltedProjectedSyracuseLawP p c α n m v) ∧
     (shellPrimL2SqSameCosetCross 3 1 2 5 = -(1 / 3 : ℝ) ∧
      shellPrimL2SqSameCosetCross 5 1 2 7 = 0 ∧
      (1 / 4 : ℝ) ≤ (phiPPow 3 1 : ℝ) * tiltedProjectedSyracuseLawP 3 1 1 2 1 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp hp_odd hord c hc n s hn hns
    exact ⟨shellPrimL2Sq_eq_diag_add_same_coset_cross hp hp_odd hord hc hn hns,
      shellPrimL2SqSameCosetCross_c_invariance p c 1 n s,
      fun hex => shellPrimL2SqSameCosetCross_eq_zero_of_excess_lt hp c n s hex⟩
  · intro p hp hp_odd hord c
    exact ⟨fun s hs => shellPrimL2Sq_n3_cross_eq_zero_of_lt hp c hs,
      shellPrimL2Sq_n3_cross_at_p_add_two hp hp_odd hord c⟩
  · intro p hp hp_odd hord c hc n s hn hns
    exact ⟨abs_shellPrimL2SqSameCosetCross_le_pairwise hp hp_odd hord hc hn,
      shellPrimL2Sq_le_period_block_mul_diag hp hp_odd hord hc (by omega) hns⟩
  · intro p hp hp_odd hord c hc n m s hm hmn hns
    exact ⟨shellProjFullL2ExcessSq_eq_sum_levels hp hp_odd hord hc hm hmn hns,
      shellProjL1Dist_le_sqrt_excess hp c hm,
      fun v hv => shellModProjProbP_atom_floor hp c hm hv⟩
  · refine ⟨fun p c α δ ℓ hα hℓ n m hn v W hmass hfl =>
      shell_proj_window_floor_implies_mixture_floor hα hℓ hn v W hmass hfl,
      ⟨shellPrimL2SqSameCosetCross_p3_n2_s5 1,
       shellPrimL2SqSameCosetCross_p5_n2_s7 1,
       sb764_witness_p3_nonvacuous.2.2.2.2.2⟩⟩

end CollatzAnalytic

/- APAF Bioinformatics | FixedTotalShellCrossTermAndProjectedMixingCore.lean | Approved | 2027-01-01 -/
