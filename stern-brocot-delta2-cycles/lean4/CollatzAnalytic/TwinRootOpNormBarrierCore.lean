/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PadicMellinShiftAutocorrBase
import CollatzAnalytic.TwinRootElementaryBoundsBase
import CollatzAnalytic.SignedFixedTotalShellBase

/-!
# Odd-Prime `p`-Adic Mellin Shift-Autocorrelation, Twin-Root Barrier, and Signed Shell Core (`SB-734`)

Thin packaging core uniting Pillars A (`PadicMellinShiftAutocorrBase`), B
(`TwinRootElementaryBoundsBase`), and C (`SignedFixedTotalShellBase`).

Statement-fidelity safeguards (Wave 66 audit):
1. Complex orientation: `∑_{χ ∈ primChars p (m+1)} ‖mellinFT (ecOp ... f) χ‖² * χ(2)^k`
   equals `haarInner (shiftedTildeOp ... f) f` (the conjugate of
   `haarInner f (shiftedTildeOp ... f)`; equal for real-valued `f`).
2. Operator norm vs. `widehat{U_1}`-orbit average (`DE-0634`): `twinBoundD p d₁` upper-bounds
   both `‖K_p f‖² / ‖f‖²` on `V_m` and the `widehat{U_1}`-orbit-averaged primitive maximum
   `O_{d₁,prim}`; we NEVER equate `‖K_p‖_{V_m → V_{m+1}}²` with `O_{d₁,prim}` for `m ≥ 2`.
3. Boundary separation: pure `U_{n-2}` 2-step signed expansion holds for `n ≥ 4`, while the
   boundary-extended `ZMod p` formula via `deltaTildeOne` holds separately at `n = 3`.

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
Zero `MeasureTheory`, zero `Padic`, zero legacy hub imports, zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats`.
-/

namespace CollatzAnalytic.TwinRootOpNormBarrierCore

noncomputable section

open scoped BigOperators Classical
open Filter
open CollatzAnalytic.KirchhoffHolderJacobianDichotomyAndP5TwinCore
open CollatzAnalytic.OddPrimeLqCollisionTrichotomyBase
open CollatzAnalytic.PadicMellinFactorisationBase
open CollatzAnalytic.PadicMellinShiftAutocorrBase
open CollatzAnalytic.TwinRootElementaryBoundsBase
open CollatzAnalytic.SignedFixedTotalShellBase

/-! ## 1. Pillar A + Pillar B Bridge Theorems (Twin-Root Specialisation) -/

/-- **Twin-root operator-norm upper bound on `V_m`:** combining Pillar A
(`mellin_shift_autocorr_d1_upper_bound`) with Pillar B (`twinWeightW`, `twinBoundD`).
Strictly obeys `DE-0634`: this is an upper bound on `‖K_p f‖² / ‖f‖²`, never equating
`‖K_p‖_{V_m → V_{m+1}}²` with the `widehat{U_1}`-orbit average `O_{d₁,prim}` for `m ≥ 2`. -/
theorem twinRoot_opNorm_upper_bound_d1 {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hp5 : 5 ≤ p) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m)
    [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    {f : (ZMod (p ^ m))ˣ → ℂ} (hf : inVM p m f) :
    let d₁ := ordTwoModPow p 1 hp_odd
    haarNormSq (kpOp p c m hp hp_odd hc (twinWeightW p) f) ≤
      twinBoundD p d₁ * haarNormSq f := by
  have hs := twinRoot_spec hp5
  have hw0 : 0 < twinWeightW p := by linarith [hs.2.2.2.2.1]
  have hw1 : twinWeightW p < 1 := hs.2.2.2.2.2
  simpa only [twinBoundD] using
    mellin_shift_autocorr_d1_upper_bound hp hp_odd hc hm hw0 hw1 hf

/-- **Twin-root `widehat{U_1}`-orbit-average primitive maximum envelope:**
`O_{d₁,prim}(p, m, w_*(p)) ≤ twinBoundD p d₁` for all odd primes `p ≥ 5` and all `m ≥ 1`. -/
theorem twinRoot_u1_orbit_avg_prim_max_le_twinBoundD1 {p m : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hp5 : 5 ≤ p) (hm : 1 ≤ m)
    [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] :
    let d₁ := ordTwoModPow p 1 hp_odd
    have hP : (primChars p (m + 1)).Nonempty := Finset.card_pos.mp <| by
      rw [card_primChars_pow_succ hp hm]
      exact Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.totient_pos.mpr (pow_pos hp.pos m))
    (primChars p (m + 1)).sup' hP (fun χ =>
      ((p - 1 : ℕ) : ℝ)⁻¹ * ∑ ψ : DirichletCharacter ℂ p,
        ‖mellinLam p (twinWeightW p)
          (χ * DirichletCharacter.changeLevel (dvd_pow_self p (Nat.succ_ne_zero m)) ψ)‖ ^ 2) ≤
      twinBoundD p d₁ := by
  have hs := twinRoot_spec hp5
  have hw0 : 0 < twinWeightW p := by linarith [hs.2.2.2.2.1]
  have hw1 : twinWeightW p < 1 := hs.2.2.2.2.2
  simpa only [twinBoundD] using
    mellin_u1_orbit_avg_prim_max_le_bound_d1 hp hp_odd hm hw0 hw1

/-! ## 2. Principal Bundled Theorem (`SB-734`) -/

/-- **Principal bundled theorem (`SB-734`):**
unconditional odd-prime `p`-adic Mellin shift-autocorrelation decomposition, pure-`Real`
twin-root barrier and non-Wieferich `d₂` contraction, twin-root operator-norm upper bound
(without equating `‖K_p‖²` to `O_{d₁,prim}` for `m ≥ 2`), and exact signed fixed-total
2-step shell expansions (`n ≥ 4` pure `U_{n-2}`, `n = 3` boundary-extended `ZMod p`).
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`. -/
theorem padic_mellin_shift_autocorr_twin_barrier_and_signed_shell_core :
    -- Pillar A: order compatibility, shift autocorrelation, c-equivariance, d₁ upper bound
    (∀ {p : ℕ} [NeZero (p ^ 1)] [NeZero p] (hp_odd : p % 2 = 1),
      ordTwoModPow p 1 hp_odd = orderOfTwoModP p) ∧
    (∀ {p m : ℕ} [NeZero (p ^ 1)] [NeZero (p ^ (m + 1))] (hp_odd : p % 2 = 1),
      ordTwoModPow p 1 hp_odd ∣ ordTwoModPow p (m + 1) hp_odd) ∧
    (∀ {p m k : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
      (hm : 1 ≤ m) [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
      {f : (ZMod (p ^ m))ˣ → ℂ}, inVM p m f → ¬ ordTwoModPow p 1 hp_odd ∣ k →
        ∑ χ ∈ primChars p (m + 1),
          ((‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 : ℝ) : ℂ) * χ (2 : ZMod (p ^ (m + 1))) ^ k = 0) ∧
    (∀ {p m k : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
      (hm : 1 ≤ m) [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
      {f : (ZMod (p ^ m))ˣ → ℂ}, inVM p m f → ordTwoModPow p 1 hp_odd ∣ k →
        ∑ χ ∈ primChars p (m + 1),
          ((‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 / haarNormSq f : ℝ) : ℂ) *
            χ (2 : ZMod (p ^ (m + 1))) ^ k = shiftAutocorrRho p c m k f) ∧
    (∀ {p m k : ℕ} {c : ℤ} (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c)) [NeZero (p ^ m)]
      (f : (ZMod (p ^ m))ˣ → ℂ),
        let cUnit : (ZMod (p ^ m))ˣ := (isUnit_intCast_prime_pow hp hc).unit
        shiftAutocorrRho p c m k (fun y => f (cUnit⁻¹ * y)) = shiftAutocorrRho p 1 m k f) ∧
    -- Pillar B + Bridge: twin-root bounds, limits, non-Wieferich d₂ contraction, op-norm envelope
    (∀ {p : ℕ}, 5 ≤ p → 1 < twinU p ∧ 1 + 1 / (p : ℝ) ≤ twinU p ∧
      cTwoConst p (twinWeightW p) = (p : ℝ) ^ twinRootS p / ((2 : ℝ) ^ twinRootS p + 1)) ∧
    (∀ {p : ℕ}, 11 ≤ p → twinU p < 2) ∧
    Tendsto twinU atTop (nhds 1) ∧
    (∀ {p : ℕ}, p.Prime → 7 ≤ p → cTwoConst p (twinWeightW p) < 1) ∧
    Tendsto (fun p : ℕ => cTwoConst p (twinWeightW p)) atTop (nhds ((1 : ℝ) / 2)) ∧
    (∀ {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1), 5 ≤ p →
      let _ : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.pos.ne'⟩
      cothHalfOverTwo < twinBoundD p (ordTwoModPow p 1 hp_odd)) ∧
    Tendsto (fun p : ℕ => twinBoundD p (p - 1)) atTop (nhds cothHalfOverTwo) ∧
    (∀ {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1), 7 ≤ p →
      ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1) →
      let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.pos.ne'⟩
      twinBoundD p (ordTwoModPow p 2 hp_odd) < 1) ∧
    (∀ {p m : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hp5 : 5 ≤ p)
      (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m) [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
      {f : (ZMod (p ^ m))ˣ → ℂ}, inVM p m f →
        haarNormSq (kpOp p c m hp hp_odd hc (twinWeightW p) f) ≤
          twinBoundD p (ordTwoModPow p 1 hp_odd) * haarNormSq f) ∧
    -- Pillar C: V_n membership, pure U_{n-2} 2-step shell (n ≥ 4), L^∞ envelope, n = 3 boundary
    (∀ {p n s : ℕ} {c : ℤ} (hp : p.Prime), 2 ≤ n → [NeZero (p ^ n)] →
      inVM p n (fun r => (shellDiscrepancy p c hp n s r : ℂ))) ∧
    (∀ {p n s : ℕ} {c : ℤ} (hp : p.Prime) (_hp_odd : p % 2 = 1) (hn : 4 ≤ n) (_hs : n ≤ s)
      [NeZero p] [NeZero (p ^ (n - 2))] [NeZero (p ^ (n - 1))] [NeZero (p ^ n)]
      (r₀ : (ZMod (p ^ n))ˣ) (j : ZMod p),
        shellDiscrepancy p c hp n s (unitFiberShift p n (by omega) hp r₀ j) =
          ∑ t ∈ Finset.Icc (n - 2) (s - 2), shellTwoStepBlock p c hp n s t r₀ j) ∧
    (∀ {p n s : ℕ} {c : ℤ} (hp : p.Prime) (_hp_odd : p % 2 = 1) (_hn : 4 ≤ n) (_hs : n ≤ s)
      [NeZero p] [NeZero (p ^ (n - 2))] [NeZero (p ^ (n - 1))] [NeZero (p ^ n)],
        Finset.univ.sup (fun r : (ZMod (p ^ n))ˣ => (shellDiscrepancy p c hp n s r).natAbs) ≤
          t2StepSameT p c hp n s ∧
        t2StepSameT p c hp n s ≤ t2StepTri p c hp n s) ∧
    (∀ {p s : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hs : 3 ≤ s)
      [NeZero p] [NeZero (p ^ 2)] [NeZero (p ^ 3)] (r₀ : (ZMod (p ^ 3))ˣ) (j : ZMod p),
        shellDiscrepancy p c hp 3 s (unitFiberShift p 3 (by decide) hp r₀ j) =
          ∑ t ∈ Finset.Icc 1 (s - 2), ∑ a₁ ∈ Finset.Icc 1 (s - t - 1),
            match invSyrStep p c 3 r₀ a₁ with
            | some r1 => match invSyrStepMod2Raw p c r1 (s - t - a₁) with
              | some u₀ => deltaTildeOne p c t (u₀ + (2 : ZMod p) ^ (s - t) * j) | none => 0
            | none => 0) ∧
    (∀ {p n : ℕ} {c : ℤ} {a₁ a₂ : ℕ+} (hp : p.Prime) (hn : 4 ≤ n)
      [NeZero (p ^ (n - 2))] [NeZero (p ^ (n - 1))] [NeZero (p ^ n)]
      (r₀ : ZMod (p ^ n)) (r₁ : ZMod (p ^ (n - 1))) (u : ZMod (p ^ (n - 2))),
        invSyrStep p c n r₀ a₁ = some r₁ → invSyrStep p c (n - 1) r₁ a₂ = some u →
          (2 : ZMod (p ^ n)) ^ ((a₁ : ℕ) + (a₂ : ℕ)) * r₀ =
            (c : ZMod (p ^ n)) * (syrWordNum p [a₂, a₁] : ZMod (p ^ n)) +
              (p : ZMod (p ^ n)) ^ 2 * (u.val : ZMod (p ^ n))) :=
  ⟨fun hp_odd => ordTwoModPow_one_eq_orderOfTwoModP hp_odd,
   fun hp_odd => ordTwoModPow_one_dvd_succ hp_odd,
   fun hp hp_odd hc hm _ _ _ _ hf hk => mellin_shift_autocorr_eq_zero_of_not_dvd hp hp_odd hc hm hf hk,
   fun hp hp_odd hc hm _ _ _ _ hf hk => mellin_shift_autocorr_eq_rho_of_dvd hp hp_odd hc hm hf hk,
   fun hp hc _ f => mellin_shift_autocorr_c_equivariance hp hc f,
   fun hp => ⟨twinRoot_u_lower_gt_one hp, twinRoot_u_lower_ge_one_add_inv_p hp, cTwoConst_twin_eq hp⟩,
   fun hp => twinRoot_u_upper_lt_two hp,
   twinRoot_tendsto_u_one,
   fun hp hp7 => cTwoConst_twin_lt_one_all_p_ge_seven hp hp7,
   cTwoConst_twin_tendsto_half,
   fun hp hp_odd hp5 => twinBoundD1_gt_coth_half_all_odd_p_ge_five hp hp_odd hp5,
   twinBoundD1_prim_root_tendsto_coth_half,
   fun hp hp_odd hp7 hnw => nonWieferich_boundD2_lt_one_all_p_ge_seven hp hp_odd hp7 hnw,
   fun hp hp_odd hp5 hc hm _ _ _ _ hf => twinRoot_opNorm_upper_bound_d1 hp hp_odd hp5 hc hm hf,
   fun hp hn _ => shellDiscrepancy_mem_inVM hp hn,
   fun hp hp_odd hn hs _ _ _ _ r₀ j => shellDiscrepancy_two_step_exact hp hp_odd hn hs r₀ j,
   fun hp hp_odd hn hs _ _ _ _ => shellDiscrepancy_linf_le_t2StepSameT_le_t2StepTri hp hp_odd hn hs,
   fun hp hp_odd hc hs _ _ _ r₀ j => shellDiscrepancy_n3_boundary_exact hp hp_odd hc hs r₀ j,
   fun hp hn _ _ _ r₀ r₁ u h1 h2 => two_step_word_bridge_syrWordNum hp hn r₀ r₁ u h1 h2⟩

/-! ## 3. Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness: `p = 5` twin-root `d₁` floor and `p = 7, 11, 13` non-Wieferich `d₂ < 1`. -/
example :
    let _ : NeZero (5 ^ 1) := ⟨by decide⟩
    let _ : NeZero (7 ^ 2) := ⟨by decide⟩
    let _ : NeZero (11 ^ 2) := ⟨by decide⟩
    let _ : NeZero (13 ^ 2) := ⟨by decide⟩
    cothHalfOverTwo < twinBoundD 5 (ordTwoModPow 5 1 (by decide)) ∧
    cTwoConst 7 (twinWeightW 7) < 1 ∧
    twinBoundD 7 (ordTwoModPow 7 2 (by decide)) < 1 ∧
    twinBoundD 11 (ordTwoModPow 11 2 (by decide)) < 1 ∧
    twinBoundD 13 (ordTwoModPow 13 2 (by decide)) < 1 :=
  ⟨twinBoundD1_gt_coth_half_all_odd_p_ge_five (by decide) (by decide) (by decide),
   cTwoConst_twin_lt_one_all_p_ge_seven (by decide) (by decide),
   nonWieferich_boundD2_lt_one_all_p_ge_seven (by decide) (by decide) (by decide) (by decide),
   nonWieferich_boundD2_lt_one_all_p_ge_seven (by decide) (by decide) (by decide) (by decide),
   nonWieferich_boundD2_lt_one_all_p_ge_seven (by decide) (by decide) (by decide) (by decide)⟩

/-- Non-vacuity witness for Pillar A + B bridge at `p = 5, c = 1, m = 1` on a nonzero `V_1` vector. -/
example :
    let _ : NeZero (5 ^ 1) := ⟨by decide⟩
    let _ : NeZero (5 ^ 2) := ⟨by decide⟩
    let f : (ZMod (5 ^ 1))ˣ → ℂ := fun y =>
      match y.val.val with
      | 1 => 1 | 2 => -1 | _ => 0
    inVM 5 1 f ∧
      haarNormSq (kpOp 5 1 1 (by decide) (by decide) (by decide) (twinWeightW 5) f) ≤
        twinBoundD 5 (ordTwoModPow 5 1 (by decide)) * haarNormSq f := by
  have _ : NeZero (5 ^ 1) := ⟨by decide⟩
  have _ : NeZero (5 ^ 2) := ⟨by decide⟩
  let f : (ZMod (5 ^ 1))ˣ → ℂ := fun y =>
    match y.val.val with
    | 1 => 1 | 2 => -1 | _ => 0
  have hf : inVM 5 1 f := by
    simp only [inVM, show ¬ (2 ≤ 1) by decide, ↓reduceDIte]
    have : Fact (1 < 5) := ⟨by decide⟩
    have hsum : ∑ y : (ZMod (5 ^ 1))ˣ, f y =
        ∑ k ∈ ({1, 2, 3, 4} : Finset ℕ), (match k with | 1 => (1 : ℂ) | 2 => -1 | _ => 0) :=
      Finset.sum_nbij (fun y => y.val.val)
        (fun y _ => by
          have hlt : y.val.val < 5 := by simpa only [pow_one] using ZMod.val_lt y.val
          have hne : y.val.val ≠ 0 := fun h0 => by
            have hy0 : y.val = 0 :=
              ZMod.val_injective (5 ^ 1) (h0.trans (ZMod.val_zero (n := 5 ^ 1)).symm)
            have : Nontrivial (ZMod (5 ^ 1)) := by
              rw [show (5 ^ 1 : ℕ) = 5 by norm_num]; infer_instance
            exact not_isUnit_zero (hy0 ▸ y.isUnit)
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
        (fun _ _ _ _ h => Units.ext (ZMod.val_injective (5 ^ 1) h))
        (fun k hk => by
          have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
            simpa only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using hk
          rcases hk' with rfl | rfl | rfl | rfl
          · exact ⟨ZMod.unitOfCoprime 1 (by decide), Finset.mem_coe.mpr (Finset.mem_univ _), by decide⟩
          · exact ⟨ZMod.unitOfCoprime 2 (by decide), Finset.mem_coe.mpr (Finset.mem_univ _), by decide⟩
          · exact ⟨ZMod.unitOfCoprime 3 (by decide), Finset.mem_coe.mpr (Finset.mem_univ _), by decide⟩
          · exact ⟨ZMod.unitOfCoprime 4 (by decide), Finset.mem_coe.mpr (Finset.mem_univ _), by decide⟩)
        (fun _ _ => rfl)
    rw [hsum]; norm_num
  exact ⟨hf, twinRoot_opNorm_upper_bound_d1 (by decide) (by decide) (by decide) (by decide) le_rfl hf⟩

end
end CollatzAnalytic.TwinRootOpNormBarrierCore

/- APAF Bioinformatics | TwinRootOpNormBarrierCore.lean | Approved | 2026-12-29 -/
