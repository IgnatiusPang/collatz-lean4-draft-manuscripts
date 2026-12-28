/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovT0PrefixFlatteningBase
import CollatzAnalytic.KrasikovT0PrefixFlatteningShifted
import CollatzAnalytic.KrasikovT0PrefixFlatteningUnshifted
import CollatzAnalytic.KrasikovRawCarryMartingaleFlatteningCore

/-!
# Unconditional `T0-prefix` Unshifted & Shifted Flattening (`SB #723` Core)

Unconditional, non-closing Side-A theorem on `p = 3`, all `3 ∤ c`, `α = 1`, all `1 ≤ q < 2`,
all `A ≥ 1`, and all fixed `d ≥ 1` (`collatz_conjecture_closed = false`,
`wall3_q1_closed = false`; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides, zero legacy `#613`/`#614`/`#689` hub imports):

1. Re-exports unconditional `T0-prefix-unshifted` flattening
   (`p3_a1_t0_prefix_unshifted_flattening`) from `KrasikovT0PrefixFlatteningUnshifted`.
2. Proves unconditional `T0-prefix-shifted` flattening (`p3_a1_t0_prefix_shifted_flattening`).
3. Proves principal bundled theorem `#723`
   (`krasikov_t0_prefix_unshifted_and_shifted_flattening_core`) and explicit non-vacuity /
   Ramanujan witness (`krasikov_t0_prefix_nonvacuity_and_ramanujan_witness`).

Scope limit: `collatz_conjecture_closed = false`, `wall3_q1_closed = false`. Does not prove
proportional `0 < d / b < s_q - 1` bounds, `p = 5` unfrozen flattening, or `T2`/`Q1`.
-/

namespace CollatzAnalytic.KrasikovT0PrefixFlatteningCore

noncomputable section

open scoped BigOperators Classical
open Complex Real Filter Topology CollatzLean CollatzAnalytic CollatzSynthesis CollatzSynthesis.Tier3BClosure
open CollatzAnalytic.KrasikovRawCarryMartingaleFlatteningBase
open CollatzAnalytic.KrasikovRawCarryMartingaleFlatteningCore
open CollatzAnalytic.KrasikovT0PrefixFlatteningBase
open CollatzAnalytic.KrasikovT0PrefixFlatteningShifted
open CollatzAnalytic.KrasikovT0PrefixFlatteningUnshifted

export CollatzAnalytic.KrasikovT0PrefixFlatteningShifted
  (p3_a1_pref_l2_poly_bound p3JointDist p3JointDensity p3JointDist_fourier_inversion
   P3Unit card_p3Unit p3UnitLiftEquiv p3_unit_Hb_pos)
export CollatzAnalytic.KrasikovT0PrefixFlatteningUnshifted
  (p3_a1_t0_prefix_unshifted_flattening)

/-! ## 3. Unconditional `T0-prefix-shifted` Flattening (Theorem 1b) -/

/-- Shifted-carry unit-fibre mass `m(x, a) = ∑_{v ∈ U} ν_{x,a}(v)`. -/
def shiftedUnitMass (d : ℕ) [NeZero (3 ^ d)] [NeZero (Nat.totient (3 ^ d))]
    (κ : ZMod (3 ^ d) × ZMod (Nat.totient (3 ^ d)) → ℝ) (a : ZMod (3 ^ d)) : ℝ :=
  ∑ v ∈ (Finset.univ : Finset (ZMod (3 ^ d))).filter (fun v => ¬ 3 ∣ v.val),
    ∑ s : ZMod (Nat.totient (3 ^ d)), κ (a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v, s)

/-- Mass-weighted shifted-carry Rényi-`q` deficit `m(x, a) * d * γ(κ_{x,a}; q)`. -/
def shiftedCarryWeightedGamma (d : ℕ) [NeZero (3 ^ d)] [NeZero (Nat.totient (3 ^ d))]
    (q : ℝ) (κ : ZMod (3 ^ d) × ZMod (Nat.totient (3 ^ d)) → ℝ) (a : ZMod (3 ^ d)) : ℝ :=
  let U := (Finset.univ : Finset (ZMod (3 ^ d))).filter (fun v => ¬ 3 ∣ v.val)
  let ν : ZMod (3 ^ d) → ℝ := fun v => ∑ s : ZMod (Nat.totient (3 ^ d)), κ (a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v, s)
  let m : ℝ := ∑ v ∈ U, ν v
  if m = 0 then 0 else m * Real.log ((Nat.totient (3 ^ d) : ℝ) ^ (q - 1) * ∑ v ∈ U, (ν v / m) ^ q) / ((q - 1) * Real.log 3)

private lemma core_shifted_carry_weighted_nonneg (d : ℕ) (hd : 1 ≤ d) [NeZero (3 ^ d)] [NeZero (Nat.totient (3 ^ d))]
    {q : ℝ} (hq : 1 < q) (κ : ZMod (3 ^ d) × ZMod (Nat.totient (3 ^ d)) → ℝ) (hκ : ∀ p, 0 ≤ κ p) (a : ZMod (3 ^ d)) :
    0 ≤ shiftedCarryWeightedGamma d q κ a := by
  let U := (Finset.univ : Finset (ZMod (3 ^ d))).filter (fun v => ¬ 3 ∣ v.val)
  let φ := Nat.totient (3 ^ d)
  let ν : ZMod (3 ^ d) → ℝ := fun v => ∑ s : ZMod φ, κ (a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v, s)
  have hdef : shiftedCarryWeightedGamma d q κ a = if (∑ v ∈ U, ν v) = 0 then 0 else
      (∑ v ∈ U, ν v) * Real.log ((φ : ℝ) ^ (q - 1) * ∑ v ∈ U, (ν v / ∑ v' ∈ U, ν v') ^ q) / ((q - 1) * Real.log 3) := rfl
  rw [hdef]; split_ifs with hm0
  · rfl
  · have hν : ∀ v, 0 ≤ ν v := fun _ => Finset.sum_nonneg fun _ _ => hκ _
    have hm_pos : 0 < ∑ v ∈ U, ν v := lt_of_le_of_ne (Finset.sum_nonneg fun v _ => hν v) (Ne.symm hm0)
    have hU_card : U.card = φ := by
      have heq : U = (Finset.univ : Finset (ZMod (3 ^ d))).filter (fun v => Nat.Coprime v.val (3 ^ d)) :=
        Finset.filter_congr fun v _ => (ramanujan_coprime_prime_pow_iff (by decide) hd v).symm
      rw [heq]; exact zmod_coprime_filter_card (3 ^ d)
    have hφ_pos : (0 : ℝ) < (φ : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (pow_pos (by decide) d)
    have hj := (convexOn_rpow hq.le).map_sum_le (t := U) (w := fun _ => (φ : ℝ)⁻¹) (p := fun v => ν v / ∑ v' ∈ U, ν v')
      (fun _ _ => inv_nonneg.mpr hφ_pos.le) (by rw [Finset.sum_const, hU_card, nsmul_eq_mul, mul_inv_cancel₀ hφ_pos.ne'])
      (fun v _ => Set.mem_Ici.mpr (div_nonneg (hν v) hm_pos.le))
    simp only [smul_eq_mul, inv_mul_eq_div] at hj
    rw [← Finset.sum_div, ← Finset.sum_div, div_self hm_pos.ne', one_div, ← Finset.sum_div, div_eq_inv_mul] at hj
    have hZ1 : 1 ≤ (φ : ℝ) ^ (q - 1) * ∑ v ∈ U, (ν v / ∑ v' ∈ U, ν v') ^ q := by
      have hm := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hφ_pos.le q)
      have hl : (φ : ℝ) ^ q * ((φ : ℝ)⁻¹) ^ q = 1 := by rw [← Real.mul_rpow hφ_pos.le (inv_nonneg.mpr hφ_pos.le), mul_inv_cancel₀ hφ_pos.ne', Real.one_rpow]
      have hr : (φ : ℝ) ^ q * ((φ : ℝ)⁻¹ * ∑ i ∈ U, (ν i / ∑ v' ∈ U, ν v') ^ q) =
          (φ : ℝ) ^ (q - 1) * ∑ i ∈ U, (ν i / ∑ v' ∈ U, ν v') ^ q := by
        rw [← mul_assoc, Real.rpow_sub hφ_pos, Real.rpow_one, div_eq_mul_inv]
      linarith [hm, hl, hr]
    exact div_nonneg (mul_nonneg hm_pos.le (Real.log_nonneg hZ1)) (mul_pos (sub_pos.mpr hq) (Real.log_pos (by norm_num))).le

private lemma core_nontriv_twist_l1_split (b d : ℕ) (θ : ℝ) :
    ∑ w : ZMod (3 ^ (b + d)), ‖p3TwistedDist 1 b d θ w‖ ≤
      (∑ w : ZMod (3 ^ (b + d)), ‖highShellProj b d (p3TwistedDist 1 b d θ) w‖) +
      ∑ u : ZMod (3 ^ b), ‖syrTwistedDist b θ u‖ := by
  have := neZero_three_pow (b + d); have := neZero_three_pow b
  have h1eq : ((1 : ℤ) : ZMod (3 ^ (b + d)))⁻¹ = 1 := by
    rw [Int.cast_one]; exact (isUnit_one (M := ZMod (3 ^ (b + d)))).mul_left_cancel (by rw [ZMod.mul_inv_of_unit _ isUnit_one, mul_one])
  have hmarg : ∀ w : ZMod (3 ^ (b + d)),
      marginal3C (b + d) b (Nat.le_add_right b d) (p3TwistedDist 1 b d θ) (projMod3Pow (b + d) b (Nat.le_add_right b d) w) =
      syrTwistedDist b θ (projMod3Pow (b + d) b (Nat.le_add_right b d) w) := fun w => by
    unfold marginal3C p3TwistedDist syrTwistedDist; simp_rw [h1eq, one_mul]
    have hite : ∀ x : ZMod (3 ^ (b + d)),
        (if projMod3Pow (b + d) b (Nat.le_add_right b d) x = projMod3Pow (b + d) b (Nat.le_add_right b d) w then
          geomTupleExpect b (fun l => if syracIterOffset (halfMod3Pow (b + d)) l = x then Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0) else 0) =
        geomTupleExpect b (fun l => if projMod3Pow (b + d) b (Nat.le_add_right b d) x = projMod3Pow (b + d) b (Nat.le_add_right b d) w ∧
          syracIterOffset (halfMod3Pow (b + d)) l = x then Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0) := fun x => by
      by_cases hp : projMod3Pow (b + d) b (Nat.le_add_right b d) x = projMod3Pow (b + d) b (Nat.le_add_right b d) w
      · simp [hp]
      · simp only [hp, false_and, ↓reduceIte]
        rw [show (fun _ : List ℕ => (0 : ℂ)) = fun _ => 0 * 1 by funext _; ring, geomTupleExpect_mul_left, zero_mul]
    simp_rw [hite]
    rw [← geomTupleExpect_finset_sum_of_bd Finset.univ b 1 (by norm_num) _ (fun _ _ _ _ _ => by
      split_ifs
      · exact le_of_eq (norm_exp_twist _ _)
      · simp)]
    refine geomTupleExpect_congr_len b _ _ fun l _ => ?_
    have hp_eq : projMod3Pow (b + d) b (Nat.le_add_right b d) (syracIterOffset (halfMod3Pow (b + d)) l) =
        syracIterOffset (halfMod3Pow b) l := by rw [map_syracIterOffset, projMod3Pow_halfMod3Pow]
    by_cases h : syracIterOffset (halfMod3Pow b) l = projMod3Pow (b + d) b (Nat.le_add_right b d) w
    · rw [Finset.sum_eq_single (syracIterOffset (halfMod3Pow (b + d)) l) (fun _ _ hne => by simp [Ne.symm hne]) (by simp)]; simp [hp_eq, h]
    · rw [Finset.sum_eq_zero fun x _ => ite_eq_right_iff.mpr fun hx => absurd (by rw [← hp_eq, hx.2, hx.1]) h]; simp [h]
  have havg_d : ∀ k : ℕ, (1 / (3 : ℝ) ^ k) * ∑ w : ZMod (3 ^ (b + k)), ‖syrTwistedDist b θ (projMod3Pow (b + k) b (Nat.le_add_right b k) w)‖ =
      ∑ u : ZMod (3 ^ b), ‖syrTwistedDist b θ u‖ := by
    intro k; induction k with
    | zero =>
      have : ∀ u : ZMod (3 ^ b), projMod3Pow b b le_rfl u = u := fun u => by simp [projMod3Pow]
      simp [this]
    | succ k ih =>
      have hs := core_succ_avg_eq (b + k) (fun u => ‖syrTwistedDist b θ (projMod3Pow (b + k) b (Nat.le_add_right b k) u)‖)
      have hpow : (1 / (3 : ℝ) ^ (k + 1)) = (1 / (3 : ℝ) ^ k) * (1 / 3 : ℝ) := by rw [pow_succ']; ring
      have hsum_eq : ∑ w : ZMod (3 ^ (b + (k + 1))), ‖syrTwistedDist b θ (projMod3Pow (b + (k + 1)) b (Nat.le_add_right b (k + 1)) w)‖ =
          ∑ w : ZMod (3 ^ (b + k + 1)), ‖syrTwistedDist b θ (projMod3Pow (b + k) b (Nat.le_add_right b k) (projMod3Pow (b + k + 1) (b + k) (Nat.le_succ _) w))‖ :=
        Fintype.sum_congr _ _ fun w => congrArg (fun u => ‖syrTwistedDist b θ u‖) (core_proj_comp w).symm
      rw [hpow, mul_assoc, hsum_eq, hs, ih]
  have hpt_le : ∀ w : ZMod (3 ^ (b + d)), ‖p3TwistedDist 1 b d θ w‖ ≤
      ‖highShellProj b d (p3TwistedDist 1 b d θ) w‖ +
      (1 / (3 : ℝ) ^ d) * ‖syrTwistedDist b θ (projMod3Pow (b + d) b (Nat.le_add_right b d) w)‖ := fun w => by
    have hhs : highShellProj b d (p3TwistedDist 1 b d θ) w = p3TwistedDist 1 b d θ w -
        (1 / (3 : ℂ) ^ d) * syrTwistedDist b θ (projMod3Pow (b + d) b (Nat.le_add_right b d) w) := by
      unfold highShellProj; rw [hmarg w]
    have h := norm_add_le (highShellProj b d (p3TwistedDist 1 b d θ) w)
      ((1 / (3 : ℂ) ^ d) * syrTwistedDist b θ (projMod3Pow (b + d) b (Nat.le_add_right b d) w))
    rwa [show highShellProj b d (p3TwistedDist 1 b d θ) w + (1 / (3 : ℂ) ^ d) * syrTwistedDist b θ (projMod3Pow (b + d) b (Nat.le_add_right b d) w) =
      p3TwistedDist 1 b d θ w by rw [hhs, sub_add_cancel], norm_mul, show ‖(1 / (3 : ℂ) ^ d)‖ = 1 / (3 : ℝ) ^ d by simp] at h
  calc ∑ w : ZMod (3 ^ (b + d)), ‖p3TwistedDist 1 b d θ w‖
      ≤ ∑ w, (‖highShellProj b d (p3TwistedDist 1 b d θ) w‖ + (1 / (3 : ℝ) ^ d) * ‖syrTwistedDist b θ (projMod3Pow (b + d) b (Nat.le_add_right b d) w)‖) :=
        Finset.sum_le_sum fun w _ => hpt_le w
    _ = (∑ w, ‖highShellProj b d (p3TwistedDist 1 b d θ) w‖) + (1 / (3 : ℝ) ^ d) * ∑ w, ‖syrTwistedDist b θ (projMod3Pow (b + d) b (Nat.le_add_right b d) w)‖ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = _ := by rw [havg_d d]

private lemma core_nontriv_chi_lq_bound {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) (A d : ℕ) (hA1 : 1 ≤ A) (hd : 1 ≤ d) :
    let φ := Nat.totient (3 ^ d)
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ b : ℕ, ∀ _hb : 1 ≤ b, ∀ j : ZMod φ, j ≠ 0 →
      ((∑ w : P3Unit (b + d),
          ‖p3TwistedDensity c b d (2 * Real.pi * (j.val : ℝ) / (φ : ℝ)) w.val‖ ^ q) /
        (Fintype.card (P3Unit (b + d)) : ℝ)) ^ (1 / q) ≤ C₃ / ((b + 1 : ℕ) : ℝ) ^ A := by
  intro φ; obtain ⟨c₁, _, hhi⟩ := p3_a1_pref_high_shell_twisted_l1_superpoly
  obtain ⟨c₁', _, hlo⟩ := p3_a1_twisted_low_shell_l1_superpoly
  let β : ℝ := 2 * (q - 1) / q
  let p_deg : ℕ := Nat.ceil (((A : ℝ) + 3) / (1 - β)) + 1
  obtain ⟨hβ0, _, hp1, hexp_ok⟩ := core_interp_params hq1 hq2 A
  let r : ℝ := 1 - 4 / (9 : ℝ) ^ d
  have h9ge9 : (9 : ℝ) ≤ (9 : ℝ) ^ d := (pow_one (9 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) hd)
  have hr_pos : 0 < r := by dsimp [r]; linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) (by norm_num) h9ge9]
  have hr_lt1 : r < 1 := by dsimp [r]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) (by positivity : (0 : ℝ) < (9 : ℝ) ^ d)]
  let C_geom : ℝ := (2 * (1 + (p_deg : ℝ) / (1 - r))) ^ p_deg
  let C_lo : ℝ := (2 : ℝ) ^ p_deg * C_geom + (9 : ℝ) ^ d * Real.exp (Real.exp (c₁' * (p_deg : ℝ))) * ((4 : ℝ) ^ p_deg * C_geom + (2 : ℝ) ^ p_deg)
  let C_l1 : ℝ := Real.exp (Real.exp (c₁ * (p_deg : ℝ))) + C_lo
  let C_l2 : ℝ := Real.sqrt ((44 / 3 : ℝ) * (3 : ℝ) ^ d)
  let B₀ : ℕ := max 60 (20 * ((512 * d) ^ 16 + 1))
  refine ⟨max ((2 : ℝ) ^ ((p_deg : ℝ) * (1 - β)) * C_l1 ^ (1 - β) * C_l2 ^ β)
    (((B₀ + 1 : ℕ) : ℝ) ^ A * (C_l2 * ((B₀ + 1 : ℕ) : ℝ) ^ 3 + 1)), by positivity, fun b hb j hj => ?_⟩
  have : Nonempty (P3Unit (b + d)) := core_p3Unit_nonempty (b + d) (by omega)
  set θ : ℝ := 2 * Real.pi * (j.val : ℝ) / (φ : ℝ)
  have hL2 : (∑ w : P3Unit (b + d), ‖p3TwistedDensity c b d θ w.val‖ ^ 2) /
      (Fintype.card (P3Unit (b + d)) : ℝ) ≤ (C_l2 * ((b + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) ^ 2 := by
    have hM2_sq : (C_l2 * ((b + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) ^ 2 = (44 / 3 : ℝ) * (3 : ℝ) ^ d * ((b + 1 : ℕ) : ℝ) ^ 5 := by
      dsimp [C_l2]; rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (((b + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by positivity), show (5 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [card_p3Unit (b + d) (by omega), hM2_sq, ← one_div_mul_eq_div]
    exact (mul_le_mul_of_nonneg_left (core_sum_p3Unit_le (b + d) (fun w => ‖p3TwistedDensity c b d θ w‖ ^ 2) fun _ => sq_nonneg _) (by positivity)).trans
      ((p3_a1_pref_l2_poly_bound hc b d hb).2 θ)
  by_cases hbig : B₀ ≤ b
  · have hb60 : 60 ≤ b := le_trans (le_max_left _ _) hbig
    have hgap : (512 * d) ^ 16 ≤ (b / 20) ^ 9 :=
      (by have := le_trans (le_max_right _ _) hbig; omega : (512 * d) ^ 16 ≤ b / 20).trans (Nat.le_self_pow (by decide) _)
    have hL1 : (∑ w : P3Unit (b + d), ‖p3TwistedDensity c b d θ w.val‖) /
        (Fintype.card (P3Unit (b + d)) : ℝ) ≤ C_l1 / (b : ℝ) ^ p_deg := by
      rw [card_p3Unit (b + d) (by omega)]
      have hpull : (∑ w : P3Unit (b + d), ‖p3TwistedDensity c b d θ w.val‖) / (Nat.totient (3 ^ (b + d)) : ℝ) ≤
          ∑ w : ZMod (3 ^ (b + d)), ‖p3TwistedDist 1 b d θ w‖ := by
        simp_rw [show ∀ w : P3Unit (b + d), ‖p3TwistedDensity c b d θ w.val‖ = (Nat.totient (3 ^ (b + d)) : ℝ) * ‖p3TwistedDist c b d θ w.val‖ from
          fun _ => by unfold p3TwistedDensity; rw [norm_mul, Complex.norm_natCast], ← Finset.mul_sum]
        rw [mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.totient_pos.mpr (pow_pos (by decide) _)).ne')]
        refine (core_sum_p3Unit_le (b + d) (fun w => ‖p3TwistedDist c b d θ w‖) fun _ => norm_nonneg _).trans_eq ?_
        exact Fintype.sum_equiv (shMulEquiv hc (b + d)) _ _ fun _ => by unfold p3TwistedDist; simp [shMulEquiv]
      have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero fun h0 => hj (ZMod.val_injective φ (by simpa using h0))
      have hrb : r ^ b ≤ ((2 : ℝ) ^ p_deg * C_geom) / (b : ℝ) ^ p_deg := by
        have hg : (b : ℝ) ^ p_deg * r ^ b ≤ C_geom :=
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ b) p_deg) (by positivity)).trans
            (de_poly_mul_geom_bound r hr_pos hr_lt1 p_deg b)
        exact ((le_div_iff₀ (by positivity)).mpr (by linarith)).trans
          (div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))) (by positivity))
      have hrb2 : r ^ (b / 2) ≤ ((4 : ℝ) ^ p_deg * C_geom) / (b : ℝ) ^ p_deg := by
        have hbp : (b : ℝ) ^ p_deg ≤ (4 : ℝ) ^ p_deg * ((b / 2 + 1 : ℕ) : ℝ) ^ p_deg :=
          (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : b ≤ 4 * (b / 2 + 1)) : (b : ℝ) ≤ 4 * ((b / 2 + 1 : ℕ) : ℝ)) p_deg).trans_eq (mul_pow _ _ _)
        exact (le_div_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left hbp (by positivity)).trans
          (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (by simpa [mul_comm] using de_poly_mul_geom_bound r hr_pos hr_lt1 p_deg (b / 2)) (by positivity)))
      have hlo_tot : ∑ u : ZMod (3 ^ b), ‖syrTwistedDist b θ u‖ ≤ C_lo / (b : ℝ) ^ p_deg := by
        have h2p := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ p_deg) (by positivity)
          (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ b : (b : ℝ) ≤ ((b + 1 : ℕ) : ℝ)) p_deg)
        have hsum2 : r ^ (b / 2) + (2 : ℝ) ^ p_deg / ((b + 1 : ℕ) : ℝ) ^ p_deg ≤ ((4 : ℝ) ^ p_deg * C_geom + (2 : ℝ) ^ p_deg) / (b : ℝ) ^ p_deg := by
          rw [add_div]; exact add_le_add hrb2 h2p
        exact (hlo p_deg hp1 d j.val b hd hj1 (ZMod.val_lt j) hb).trans (by
          dsimp [C_lo]; rw [add_div, mul_div_assoc]
          refine add_le_add (by simpa [mul_div_assoc] using hrb) ?_
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (by simpa [r] using hsum2)
            (by positivity : (0 : ℝ) ≤ (9 : ℝ) ^ d * Real.exp (Real.exp (c₁' * (p_deg : ℝ)))))
      exact hpull.trans ((core_nontriv_twist_l1_split b d θ).trans (by dsimp [C_l1]; rw [add_div]; exact add_le_add (hhi p_deg hp1 b d hb60 hgap θ) hlo_tot))
    set fχ : P3Unit (b + d) → ℝ := fun w => ‖p3TwistedDensity c b d θ w.val‖
    have hint := sh_holder_lq_interp fχ (fun _ => norm_nonneg _)
      hq1 hq2 (by positivity) (M2 := C_l2 * ((b + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) (by positivity) hL1 (by simpa [fχ, sq_abs] using hL2)
    have h1 : (C_l1 / (b : ℝ) ^ p_deg) ^ (1 - β) = C_l1 ^ (1 - β) * (b : ℝ) ^ (-(p_deg : ℝ) * (1 - β)) := by
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast (b : ℝ) p_deg,
        ← Real.rpow_mul (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity)]; ring_nf
    have h2 : (C_l2 * ((b + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) ^ β = C_l2 ^ β * ((b + 1 : ℕ) : ℝ) ^ ((5 / 2 : ℝ) * β) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
    have hfin : ((∑ w : P3Unit (b + d), fχ w ^ q) / (Fintype.card (P3Unit (b + d)) : ℝ)) ^ (1 / q) ≤
        C_l1 ^ (1 - β) * C_l2 ^ β * ((b : ℝ) ^ (-(p_deg : ℝ) * (1 - β)) * ((b + 1 : ℕ) : ℝ) ^ ((5 / 2 : ℝ) * β)) :=
      hint.trans_eq (by change (C_l1 / (b : ℝ) ^ p_deg) ^ (1 - β) * (C_l2 * ((b + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) ^ β = _; rw [h1, h2]; ring)
    exact hfin.trans ((sh_asym_rpow_le hb hβ0 (by positivity) (by positivity) hexp_ok).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
  · have hM2' : ((∑ w : P3Unit (b + d), ‖p3TwistedDensity c b d θ w.val‖ ^ q) / (Fintype.card (P3Unit (b + d)) : ℝ)) ^ (1 / q) ≤
        C_l2 * ((b + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) := by
      simpa [lpNorm, lpMean, abs_of_nonneg (norm_nonneg _)] using
        sh_lpNorm_le_l2 (fun w : P3Unit (b + d) => ‖p3TwistedDensity c b d θ w.val‖) hq1 hq2 (by positivity) (by simpa [sq_abs] using hL2)
    exact hM2'.trans ((core_small_b_pow_le (by positivity) (Nat.le_of_lt (Nat.lt_of_not_ge hbig))).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))

private lemma core_lpNorm_pull_fst {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty γ] (q : ℝ) (f : α × β → ℝ) :
    lpNorm q (fun p : α × (β × γ) => f (p.1, p.2.1)) = lpNorm q f := by
  unfold lpNorm lpMean; congr 1
  have hγ : (Fintype.card γ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := γ)
  have hnum : ∑ p : α × (β × γ), |f (p.1, p.2.1)| ^ q =
      (Fintype.card γ : ℝ) * ∑ y : α × β, |f y| ^ q := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by simp [Finset.sum_const, nsmul_eq_mul]
  have hden : (Fintype.card (α × (β × γ)) : ℝ) = (Fintype.card γ : ℝ) * (Fintype.card (α × β) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]; push_cast; ring
  rw [hnum, hden, mul_div_mul_left _ _ hγ]

private lemma core_joint_fourier_lq_bound {c : ℤ} {q C₁ C₃ : ℝ} (hq1 : 1 ≤ q) {A b d : ℕ}
    (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hunsh : lpNorm q (fun y : P3Unit b × ZMod (3 ^ d) => p3PrefDensity c b d (p3UnitLiftEquiv b d hb y).val -
      (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * y.1.val)) ≤ C₁ / ((b + 1 : ℕ) : ℝ) ^ A)
    (hchi : ∀ j : ZMod (Nat.totient (3 ^ d)), j ≠ 0 →
      ((∑ w : P3Unit (b + d), ‖p3TwistedDensity c b d (2 * Real.pi * (j.val : ℝ) / (Nat.totient (3 ^ d) : ℝ)) w.val‖ ^ q) /
        (Fintype.card (P3Unit (b + d)) : ℝ)) ^ (1 / q) ≤ C₃ / ((b + 1 : ℕ) : ℝ) ^ A) :
    let φ := Nat.totient (3 ^ d)
    lpNorm q (fun p : P3Unit b × (ZMod (3 ^ d) × ZMod φ) =>
      p3JointDensity c b d (p3UnitLiftEquiv b d hb (p.1, p.2.1)).val p.2.2 -
      (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * p.1.val)) ≤
      (C₁ + (φ : ℝ) * C₃) / ((b + 1 : ℕ) : ℝ) ^ A := by
  intro φ; have : Nonempty (P3Unit b) := core_p3Unit_nonempty b hb
  have : NeZero (3 ^ d) := ⟨pow_ne_zero d (by decide)⟩
  have : NeZero φ := ⟨(Nat.totient_pos.mpr (pow_pos (by decide : 0 < 3) d)).ne'⟩
  have hq_pos : 0 < q := by linarith
  have hk : (0 : ℝ) < (Fintype.card (P3Unit b × (ZMod (3 ^ d) × ZMod φ)) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hφ_ne : (φ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (pow_pos (by decide) d)).ne'
  have hpt : ∀ p : P3Unit b × (ZMod (3 ^ d) × ZMod φ),
      |p3JointDensity c b d (p3UnitLiftEquiv b d hb (p.1, p.2.1)).val p.2.2 - (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * p.1.val)| ≤
      |p3PrefDensity c b d (p3UnitLiftEquiv b d hb (p.1, p.2.1)).val - (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * p.1.val)| +
      ∑ j ∈ Finset.univ.filter (fun j : ZMod φ => j ≠ 0), ‖p3TwistedDensity c b d (2 * Real.pi * (j.val : ℝ) / (φ : ℝ)) (p3UnitLiftEquiv b d hb (p.1, p.2.1)).val‖ := fun p => by
    set wp := (p3UnitLiftEquiv b d hb (p.1, p.2.1)).val
    have hinv : (p3JointDensity c b d wp p.2.2 : ℂ) = ∑ j : ZMod φ, stdChar φ (-j * p.2.2) *
        p3TwistedDensity c b d (2 * Real.pi * (j.val : ℝ) / (φ : ℝ)) wp := by
      unfold p3JointDensity p3TwistedDensity
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast,
        p3JointDist_fourier_inversion c b d wp p.2.2, mul_assoc, mul_div_cancel₀ _ hφ_ne, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : ZMod φ => stdChar φ (-j * p.2.2) *
      p3TwistedDensity c b d (2 * Real.pi * (j.val : ℝ) / (φ : ℝ)) wp) (Finset.mem_univ 0)
    have h0term : stdChar φ (-(0 : ZMod φ) * p.2.2) *
        p3TwistedDensity c b d (2 * Real.pi * ((0 : ZMod φ).val : ℝ) / (φ : ℝ)) wp = (p3PrefDensity c b d wp : ℂ) := by
      simp [stdChar, p3TwistedDensity, p3TwistedDist_zero, p3PrefDensity]
    have hsub_c : ((p3JointDensity c b d wp p.2.2 - (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * p.1.val) : ℝ) : ℂ) =
        ((p3PrefDensity c b d wp - (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * p.1.val) : ℝ) : ℂ) +
        ∑ j ∈ Finset.univ.filter (fun j : ZMod φ => j ≠ 0), stdChar φ (-j * p.2.2) *
          p3TwistedDensity c b d (2 * Real.pi * (j.val : ℝ) / (φ : ℝ)) wp := by
      rw [Complex.ofReal_sub, Complex.ofReal_sub, hinv, ← hsplit, h0term,
        show Finset.univ.erase (0 : ZMod φ) = Finset.univ.filter (fun j : ZMod φ => j ≠ 0) by ext j; simp]; ring
    have hnorm := congrArg norm hsub_c; rw [Complex.norm_real, Real.norm_eq_abs] at hnorm; rw [hnorm]
    exact (norm_add_le _ _).trans (add_le_add (by rw [Complex.norm_real, Real.norm_eq_abs])
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => by rw [norm_mul, norm_stdChar, one_mul])))
  have hpull_avg : ∀ f : P3Unit b × ZMod (3 ^ d) → ℝ,
      lpNorm q (fun p : P3Unit b × (ZMod (3 ^ d) × ZMod φ) => f (p.1, p.2.1)) = lpNorm q f :=
    fun f => core_lpNorm_pull_fst (γ := ZMod φ) q f
  have hmink_sum : ∀ (S : Finset (ZMod φ)) (F : ZMod φ → P3Unit b × (ZMod (3 ^ d) × ZMod φ) → ℝ),
      lpNorm q (fun p => ∑ j ∈ S, F j p) ≤ ∑ j ∈ S, lpNorm q (F j) := fun S F => by
    induction S using Finset.induction_on with
    | empty =>
      simp [lpNorm, lpMean, Real.zero_rpow hq_pos.ne', Real.zero_rpow (inv_ne_zero hq_pos.ne')]
    | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (core_lpNorm_triangle hq1 _ _).trans (add_le_add le_rfl ih)
  have hmono : lpNorm q (fun p : P3Unit b × (ZMod (3 ^ d) × ZMod φ) =>
        p3JointDensity c b d (p3UnitLiftEquiv b d hb (p.1, p.2.1)).val p.2.2 - (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * p.1.val)) ≤
      lpNorm q (fun p : P3Unit b × (ZMod (3 ^ d) × ZMod φ) =>
        |p3PrefDensity c b d (p3UnitLiftEquiv b d hb (p.1, p.2.1)).val - (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * p.1.val)| +
        ∑ j ∈ Finset.univ.filter (fun j : ZMod φ => j ≠ 0), ‖p3TwistedDensity c b d (2 * Real.pi * (j.val : ℝ) / (φ : ℝ)) (p3UnitLiftEquiv b d hb (p.1, p.2.1)).val‖) :=
    Real.rpow_le_rpow (lpMean_nonneg q _) (div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ =>
      Real.rpow_le_rpow (abs_nonneg _) (by rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))]; exact hpt p) hq_pos.le) hk.le) (by positivity : (0 : ℝ) ≤ 1 / q)
  have hsum_j_eq : ∀ j : ZMod φ,
      lpNorm q (fun p : P3Unit b × (ZMod (3 ^ d) × ZMod φ) => ‖p3TwistedDensity c b d (2 * Real.pi * (j.val : ℝ) / (φ : ℝ)) (p3UnitLiftEquiv b d hb (p.1, p.2.1)).val‖) =
      ((∑ w : P3Unit (b + d), ‖p3TwistedDensity c b d (2 * Real.pi * (j.val : ℝ) / (φ : ℝ)) w.val‖ ^ q) / (Fintype.card (P3Unit (b + d)) : ℝ)) ^ (1 / q) := fun j => by
    rw [hpull_avg (fun y => ‖p3TwistedDensity c b d (2 * Real.pi * (j.val : ℝ) / (φ : ℝ)) (p3UnitLiftEquiv b d hb y).val‖)]
    apply congrArg (· ^ (1 / q))
    change (∑ y : P3Unit b × ZMod (3 ^ d), |‖p3TwistedDensity c b d _ (p3UnitLiftEquiv b d hb y).val‖| ^ q) / (Fintype.card (P3Unit b × ZMod (3 ^ d)) : ℝ) = _
    rw [sh_card_p3Unit_prod b d hb, card_p3Unit (b + d) (by omega)]; congr 1
    exact Fintype.sum_equiv (p3UnitLiftEquiv b d hb) _ _ fun _ => by rw [abs_of_nonneg (norm_nonneg _)]
  have hf0_eq : lpNorm q (fun p : P3Unit b × (ZMod (3 ^ d) × ZMod φ) =>
        |p3PrefDensity c b d (p3UnitLiftEquiv b d hb (p.1, p.2.1)).val - (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * p.1.val)|) =
      lpNorm q (fun y : P3Unit b × ZMod (3 ^ d) => p3PrefDensity c b d (p3UnitLiftEquiv b d hb y).val -
        (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * y.1.val)) := by
    rw [hpull_avg (fun y => |p3PrefDensity c b d (p3UnitLiftEquiv b d hb y).val -
      (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * y.1.val)|)]
    apply congrArg (· ^ (1 / q)); apply congrArg (· / _); exact Finset.sum_congr rfl fun _ _ => by rw [abs_abs]
  have htri := (core_lpNorm_triangle hq1
    (fun p : P3Unit b × (ZMod (3 ^ d) × ZMod φ) => |p3PrefDensity c b d (p3UnitLiftEquiv b d hb (p.1, p.2.1)).val - (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * p.1.val)|)
    (fun p => ∑ j ∈ Finset.univ.filter (fun j : ZMod φ => j ≠ 0), ‖p3TwistedDensity c b d (2 * Real.pi * (j.val : ℝ) / (φ : ℝ)) (p3UnitLiftEquiv b d hb (p.1, p.2.1)).val‖)).trans
    (add_le_add hf0_eq.le ((hmink_sum _ _).trans_eq (Finset.sum_congr rfl fun j _ => hsum_j_eq j)))
  have hcard_lt : ((Finset.univ.filter (fun j : ZMod φ => j ≠ 0)).card : ℝ) ≤ (φ : ℝ) := by exact_mod_cast (Finset.card_le_univ _).trans_eq (ZMod.card φ)
  have hC3_nn : 0 ≤ C₃ / ((b + 1 : ℕ) : ℝ) ^ A := by
    have hφ2 : 2 ≤ φ := by
      dsimp [φ]; rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega : 0 < d)]
      exact Nat.le_mul_of_pos_left 2 (pow_pos (by decide : 0 < 3) (d - 1))
    have : Fact (1 < φ) := ⟨by omega⟩
    refine (Real.rpow_nonneg (div_nonneg
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) q)
      (Nat.cast_nonneg (α := ℝ) _)) _).trans (hchi 1 ?_)
    intro h1; exact absurd (congrArg ZMod.val h1) (by simp [ZMod.val_one φ])
  calc _ ≤ C₁ / ((b + 1 : ℕ) : ℝ) ^ A + ∑ _j ∈ Finset.univ.filter (fun j : ZMod φ => j ≠ 0), (C₃ / ((b + 1 : ℕ) : ℝ) ^ A) :=
        hmono.trans (htri.trans (add_le_add hunsh (Finset.sum_le_sum fun j hj => hchi j (Finset.mem_filter.mp hj).2)))
    _ ≤ C₁ / ((b + 1 : ℕ) : ℝ) ^ A + (φ : ℝ) * (C₃ / ((b + 1 : ℕ) : ℝ) ^ A) := by
        rw [Finset.sum_const, nsmul_eq_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard_lt hC3_nn)
    _ = _ := by ring

private lemma core_shifted_mass_lb {d : ℕ} (hd : 1 ≤ d) [NeZero (3 ^ d)] [NeZero (Nat.totient (3 ^ d))]
    {α : Type*} [Fintype α] [Nonempty α] {q C₄ : ℝ} (hq : 1 < q) {A b : ℕ}
    (Hb : α → ℝ) (Hj : α × (ZMod (3 ^ d) × ZMod (Nat.totient (3 ^ d))) → ℝ)
    (hpos : ∀ x, 0 < Hb x) (havg1 : ∑ x : α, Hb x = (Fintype.card α : ℝ))
    (hjbd : lpNorm q (fun p => Hj p - Hb p.1) ≤ C₄ / ((b + 1 : ℕ) : ℝ) ^ A)
    (hsmall : C₄ / ((b + 1 : ℕ) : ℝ) ^ A ≤ 1 / 6) (a : ZMod (3 ^ d)) :
    (1 / 2 : ℝ) ≤ nuExpect Hb (fun x => shiftedUnitMass d (rawCarry Hb Hj x) a) := by
  let φ := Nat.totient (3 ^ d)
  let U : Finset (ZMod (3 ^ d)) := Finset.univ.filter (fun v => ¬ 3 ∣ v.val)
  have hU_card : (U.card : ℝ) = (2 / 3 : ℝ) * ((3 ^ d : ℕ) : ℝ) := by
    have heq : U = (Finset.univ : Finset (ZMod (3 ^ d))).filter (fun v => Nat.Coprime v.val (3 ^ d)) :=
      Finset.filter_congr fun v _ => (ramanujan_coprime_prime_pow_iff (by decide) hd v).symm
    rw [heq, zmod_coprime_filter_card (3 ^ d), totient_three_pow_eq_two_thirds d hd]; push_cast; rfl
  have h2_unit := isUnit_two_zmod_three_pow d
  have hcard_p : (Fintype.card (α × (ZMod (3 ^ d) × ZMod φ)) : ℝ) = (Fintype.card α : ℝ) * (((3 ^ d : ℕ) : ℝ) * (φ : ℝ)) := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]; push_cast; rfl
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have hφ_ne : (φ : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (pow_pos (by decide) d)).ne'
  have h3d_ne : ((3 ^ d : ℕ) : ℝ) ≠ 0 := by positivity
  have hLHS : nuExpect Hb (fun x => shiftedUnitMass d (rawCarry Hb Hj x) a) - 2 / 3 =
      (∑ x : α, ∑ v ∈ U, ∑ s : ZMod φ, (Hj (x, (a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v, s)) - Hb x)) /
        (Fintype.card (α × (ZMod (3 ^ d) × ZMod φ)) : ℝ) := by
    have h1 : ∀ x : α, Hb x * shiftedUnitMass d (rawCarry Hb Hj x) a =
        (∑ v ∈ U, ∑ s : ZMod φ, Hj (x, (a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v, s))) / (((3 ^ d : ℕ) : ℝ) * (φ : ℝ)) := fun x => by
      unfold shiftedUnitMass rawCarry
      rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by dsimp only [φ]; field_simp [(hpos x).ne']
    have h2 : (2 / 3 : ℝ) = (∑ x : α, ∑ _v ∈ U, ∑ _s : ZMod φ, Hb x) / ((Fintype.card α : ℝ) * (((3 ^ d : ℕ) : ℝ) * (φ : ℝ))) := by
      simp_rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, hU_card, havg1]; field_simp [h3d_ne, hφ_ne, hcard_pos.ne']
    unfold nuExpect; simp_rw [h1]; rw [← Finset.sum_div, div_div, mul_comm (((3 ^ d : ℕ) : ℝ) * (φ : ℝ)), h2, ← sub_div, ← Finset.sum_sub_distrib, hcard_p]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_sub_distrib _ _).symm
  have hl1 : |nuExpect Hb (fun x => shiftedUnitMass d (rawCarry Hb Hj x) a) - 2 / 3| ≤ lpNorm 1 (fun p => Hj p - Hb p.1) := by
    have hcp_pos : (0 : ℝ) < (Fintype.card (α × (ZMod (3 ^ d) × ZMod φ)) : ℝ) := by exact_mod_cast Fintype.card_pos (α := α × (ZMod (3 ^ d) × ZMod φ))
    rw [hLHS, abs_div, abs_of_pos hcp_pos]; unfold lpNorm lpMean; rw [one_div_one, Real.rpow_one]
    refine div_le_div_of_nonneg_right ?_ hcp_pos.le
    simp_rw [Real.rpow_one]; rw [Fintype.sum_prod_type]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    calc |∑ v ∈ U, ∑ s : ZMod φ, (Hj (x, (a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v, s)) - Hb x)|
        ≤ ∑ v ∈ U, |∑ s : ZMod φ, (Hj (x, (a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v, s)) - Hb x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ U, ∑ s : ZMod φ, |Hj (x, (a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v, s)) - Hb x| :=
          Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : ZMod φ, ∑ v ∈ U, |Hj (x, (a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v, s)) - Hb x| :=
          Finset.sum_comm
      _ ≤ ∑ s : ZMod φ, ∑ c' : ZMod (3 ^ d), |Hj (x, (c', s)) - Hb x| :=
          Finset.sum_le_sum fun s _ =>
            (Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans_eq <|
              Fintype.sum_equiv
                { toFun := fun v => a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v
                  invFun := fun c' => (2 : ZMod (3 ^ d)) ^ s.val * (a - c')
                  left_inv := fun v => by
                    dsimp only
                    rw [show a - (a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v) =
                          ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v by ring,
                      ← mul_assoc, ← mul_pow, ZMod.mul_inv_of_unit 2 h2_unit, one_pow, one_mul]
                  right_inv := fun c' => by
                    dsimp only
                    rw [← mul_assoc, ← mul_pow, ZMod.inv_mul_of_unit 2 h2_unit, one_pow, one_mul]; ring }
                _ _ (fun _ => rfl)
      _ = ∑ y : ZMod (3 ^ d) × ZMod φ, |Hj (x, y) - Hb x| := by
          rw [Finset.sum_comm, Fintype.sum_prod_type]
  have hk : (0 : ℝ) < (Fintype.card (α × (ZMod (3 ^ d) × ZMod φ)) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hj := (convexOn_rpow hq.le).map_sum_le (t := Finset.univ)
    (w := fun _ => (Fintype.card (α × (ZMod (3 ^ d) × ZMod φ)) : ℝ)⁻¹) (p := fun p => |Hj p - Hb p.1|)
    (fun _ _ => inv_nonneg.mpr hk.le) (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hk.ne'])
    (fun _ _ => Set.mem_Ici.mpr (abs_nonneg _))
  simp only [smul_eq_mul, inv_mul_eq_div] at hj
  have hl1_lq : lpNorm 1 (fun p => Hj p - Hb p.1) ≤ lpNorm q (fun p => Hj p - Hb p.1) := by
    have h1_nn : 0 ≤ lpMean 1 (fun p => Hj p - Hb p.1) := lpMean_nonneg 1 _
    calc lpNorm 1 (fun p => Hj p - Hb p.1)
        = (lpMean 1 (fun p => Hj p - Hb p.1) ^ q) ^ (1 / q) := by
          unfold lpNorm
          rw [one_div_one, Real.rpow_one, ← Real.rpow_mul h1_nn, mul_one_div_cancel (by linarith), Real.rpow_one]
      _ ≤ (lpMean q (fun p => Hj p - Hb p.1)) ^ (1 / q) :=
          Real.rpow_le_rpow (Real.rpow_nonneg h1_nn q)
            (by simpa [lpMean, ← Finset.sum_div] using hj) (by positivity)
  linarith [(abs_le.mp (hl1.trans hl1_lq)).1, hjbd, hsmall]

private lemma core_shifted_num_bd {d : ℕ} (hd : 1 ≤ d) [NeZero (3 ^ d)] [NeZero (Nat.totient (3 ^ d))]
    {α : Type*} [Fintype α] [Nonempty α] {q : ℝ} (hq : 1 < q)
    (Hb : α → ℝ) (Hj : α × (ZMod (3 ^ d) × ZMod (Nat.totient (3 ^ d))) → ℝ)
    (hpos : ∀ x, 0 < Hb x) (hrc_nn : ∀ x cs, 0 ≤ rawCarry Hb Hj x cs)
    (_hmart : ∀ x, (∑ cs, Hj (x, cs)) / (Fintype.card (ZMod (3 ^ d) × ZMod (Nat.totient (3 ^ d))) : ℝ) = Hb x)
    (a : ZMod (3 ^ d)) :
    nuExpect Hb (fun x => shiftedCarryWeightedGamma d q (rawCarry Hb Hj x) a) ≤
      (2 * q / ((q - 1) * Real.log 3)) * lpNorm q (fun p => Hj p - Hb p.1) := by
  have hW_nn : ∀ x : α, 0 ≤ condDiffW q (rawCarry Hb Hj x) := fun _ =>
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) q)
  have hpt : ∀ x : α, shiftedCarryWeightedGamma d q (rawCarry Hb Hj x) a ≤
      (2 * q / ((q - 1) * Real.log 3)) * (condDiffW q (rawCarry Hb Hj x)) ^ (1 / q) := fun x =>
    (shifted_carry_restricted_renyi_bound d hd hq _ fun _ => Finset.sum_nonneg fun _ _ => hrc_nn x _).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) q))
        (shifted_carry_pushforward_wq_le d hq.le (rawCarry Hb Hj x) a) (by positivity)) (by positivity))
  have hk : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have havg := (convexOn_rpow hq.le).map_sum_le (t := Finset.univ) (w := fun _ : α => (Fintype.card α : ℝ)⁻¹)
    (p := fun x => Hb x * (condDiffW q (rawCarry Hb Hj x)) ^ (1 / q))
    (fun _ _ => inv_nonneg.mpr hk.le) (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hk.ne'])
    (fun x _ => Set.mem_Ici.mpr (mul_nonneg (hpos x).le (Real.rpow_nonneg (hW_nn x) _)))
  simp only [smul_eq_mul, inv_mul_eq_div] at havg
  have hraw_nn : ∀ x cs, 0 ≤ Hj (x, cs) := fun x cs => by
    have h1 := mul_nonneg (hrc_nn x cs) (mul_pos (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < (Fintype.card (ZMod (3 ^ d) × ZMod (Nat.totient (3 ^ d))) : ℝ)) (hpos x)).le
    unfold rawCarry at h1; rwa [div_mul_cancel₀ _ (mul_pos (by exact_mod_cast Fintype.card_pos) (hpos x)).ne'] at h1
  rw [← Finset.sum_div, ← Finset.sum_div, show (∑ x : α, (Hb x * (condDiffW q (rawCarry Hb Hj x)) ^ (1 / q)) ^ q) / (Fintype.card α : ℝ) =
      lpMean q (fun p => Hj p - Hb p.1) by
    rw [← martingale_lq_diff_id_nonneg (Hbd := Hj) (by linarith) hpos]
    exact congrArg (· / _) (Finset.sum_congr rfl fun x _ => by
      rw [Real.mul_rpow (hpos x).le (Real.rpow_nonneg (hW_nn x) _),
        ← Real.rpow_mul (hW_nn x), one_div_mul_cancel (by linarith), Real.rpow_one])] at havg
  have hnn : 0 ≤ nuExpect Hb (fun x => (condDiffW q (rawCarry Hb Hj x)) ^ (1 / q)) :=
    div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hpos x).le (Real.rpow_nonneg (hW_nn x) _)) hk.le
  have hjensen : nuExpect Hb (fun x => (condDiffW q (rawCarry Hb Hj x)) ^ (1 / q)) ≤ lpNorm q (fun p => Hj p - Hb p.1) :=
    (by rw [← Real.rpow_mul hnn, mul_one_div_cancel (by linarith), Real.rpow_one] :
      nuExpect Hb _ = (nuExpect Hb _ ^ q) ^ (1 / q)).trans_le (Real.rpow_le_rpow (Real.rpow_nonneg hnn q) havg (by positivity))
  calc _ ≤ nuExpect Hb (fun x => (2 * q / ((q - 1) * Real.log 3)) * (condDiffW q (rawCarry Hb Hj x)) ^ (1 / q)) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hpos x).le) (Nat.cast_nonneg _)
    _ = (2 * q / ((q - 1) * Real.log 3)) * nuExpect Hb (fun x => (condDiffW q (rawCarry Hb Hj x)) ^ (1 / q)) := by
        unfold nuExpect; rw [show ∑ x : α, Hb x * ((2 * q / ((q - 1) * Real.log 3)) * (condDiffW q (rawCarry Hb Hj x)) ^ (1 / q)) =
          (2 * q / ((q - 1) * Real.log 3)) * ∑ x : α, Hb x * (condDiffW q (rawCarry Hb Hj x)) ^ (1 / q) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hjensen (by positivity)

/-- **Unconditional `T0-prefix-shifted` flattening (Theorem 1b).** -/
theorem p3_a1_t0_prefix_shifted_flattening {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) (A : ℕ) (hA1 : 1 ≤ A) (d : ℕ) (hd : 1 ≤ d) :
    let φ := Nat.totient (3 ^ d)
    letI : NeZero (3 ^ d) := ⟨pow_ne_zero d (by decide)⟩
    letI : NeZero φ := ⟨(Nat.totient_pos.mpr (pow_pos (by decide : 0 < 3) d)).ne'⟩
    let Hb (b : ℕ) : P3Unit b → ℝ := fun x =>
      (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * x.val)
    let Hjoint (b : ℕ) (hb : 1 ≤ b) : P3Unit b × (ZMod (3 ^ d) × ZMod φ) → ℝ := fun p =>
      p3JointDensity c b d (p3UnitLiftEquiv b d hb (p.1, p.2.1)).val p.2.2
    (∃ C₃ : ℝ, 0 < C₃ ∧ ∀ b : ℕ, ∀ _hb : 1 ≤ b, ∀ j : ZMod φ, j ≠ 0 →
      ((∑ w : P3Unit (b + d),
          ‖p3TwistedDensity c b d (2 * Real.pi * (j.val : ℝ) / (φ : ℝ)) w.val‖ ^ q) /
        (Fintype.card (P3Unit (b + d)) : ℝ)) ^ (1 / q) ≤ C₃ / ((b + 1 : ℕ) : ℝ) ^ A) ∧
    (∃ C₄ : ℝ, 0 < C₄ ∧ ∀ b : ℕ, ∀ hb : 1 ≤ b,
      lpNorm q (fun p : P3Unit b × (ZMod (3 ^ d) × ZMod φ) => Hjoint b hb p - Hb b p.1) ≤
        C₄ / ((b + 1 : ℕ) : ℝ) ^ A) ∧
    (1 < q → ∃ B₁ : ℕ, 1 ≤ B₁ ∧ ∃ C₅ : ℝ, 0 < C₅ ∧ ∀ b ≥ B₁, ∀ hb : 1 ≤ b, ∀ a : ZMod (3 ^ d),
      (1 / 2 : ℝ) ≤ nuExpect (Hb b) (fun x => shiftedUnitMass d (rawCarry (Hb b) (Hjoint b hb) x) a) ∧
      nuExpect (Hb b) (fun x => shiftedCarryWeightedGamma d q (rawCarry (Hb b) (Hjoint b hb) x) a) /
        nuExpect (Hb b) (fun x => shiftedUnitMass d (rawCarry (Hb b) (Hjoint b hb) x) a) ≤
        C₅ / ((b + 1 : ℕ) : ℝ) ^ A) := by
  intro φ; have : NeZero (3 ^ d) := ⟨pow_ne_zero d (by decide)⟩
  have : NeZero φ := ⟨(Nat.totient_pos.mpr (pow_pos (by decide : 0 < 3) d)).ne'⟩
  intro Hb Hjoint
  obtain ⟨C₃, hC3_pos, hchi_bd⟩ := core_nontriv_chi_lq_bound hc hq1 hq2 A d hA1 hd
  obtain ⟨⟨C₁, _, hunsh⟩, _, _⟩ := p3_a1_t0_prefix_unshifted_flattening hc hq1 hq2 A hA1 d hd
  let C₄ : ℝ := C₁ + (φ : ℝ) * C₃
  have hjoint_bd : ∀ b : ℕ, ∀ hb : 1 ≤ b,
      lpNorm q (fun p : P3Unit b × (ZMod (3 ^ d) × ZMod φ) => Hjoint b hb p - Hb b p.1) ≤ C₄ / ((b + 1 : ℕ) : ℝ) ^ A :=
    fun b hb => core_joint_fourier_lq_bound hq1 hb hd (hunsh b hb).1 (hchi_bd b hb)
  refine ⟨⟨C₃, hC3_pos, hchi_bd⟩, ⟨C₄, by positivity, hjoint_bd⟩, fun hq_gt1 => ?_⟩
  let B₁ : ℕ := max 1 (Nat.ceil (6 * C₄))
  let C₅ : ℝ := 2 * (2 * q / ((q - 1) * Real.log 3)) * C₄
  refine ⟨B₁, le_max_left _ _, C₅, by positivity, fun b hb_ge hb a => ?_⟩
  have : Nonempty (P3Unit b) := core_p3Unit_nonempty b hb
  have hmart_j : ∀ x : P3Unit b, (∑ cs : ZMod (3 ^ d) × ZMod φ, Hjoint b hb (x, cs)) / (Fintype.card (ZMod (3 ^ d) × ZMod φ) : ℝ) = Hb b x := fun x => by
    have hsum_s : ∀ c' : ZMod (3 ^ d), ∑ s : ZMod φ, p3JointDist c b d (p3UnitLiftEquiv b d hb (x, c')).val s =
        p3PrefDist c b d (p3UnitLiftEquiv b d hb (x, c')).val := fun c' => by
      unfold p3JointDist p3PrefDist syracIterDist
      rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ b 1 (by norm_num) _ (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
      refine geomRealTupleExpect_congr_len b _ _ fun l _ _ => ?_
      by_cases ho : syracIterOffset (halfMod3Pow (b + d)) l = (c : ZMod (3 ^ (b + d)))⁻¹ * (p3UnitLiftEquiv b d hb (x, c')).val
      · rw [Finset.sum_eq_single (l.sum : ZMod φ) (fun s _ hne => by
            simp only [ho, true_and]
            split_ifs with heq
            · exact absurd heq.symm hne
            · rfl) (by simp)]
        simp [ho, Nat.cast_list_sum]
      · simp [ho]
    dsimp [Hjoint, Hb]; unfold p3JointDensity
    rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hsum_s, sh_pref_sum_eq hc b d hb x]
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, totient_three_pow_eq_two_thirds (b + d) (by omega),
      totient_three_pow_eq_two_thirds b hb, pow_add]; push_cast
    field_simp [pow_ne_zero d (by norm_num : (3 : ℝ) ≠ 0), show (φ : ℝ) ≠ 0 by exact_mod_cast (Nat.totient_pos.mpr (pow_pos (by decide) d)).ne']
    exact mul_comm _ _
  have hsmall_c : C₄ / ((b + 1 : ℕ) : ℝ) ^ A ≤ 1 / 6 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by
      have hceil : (Nat.ceil (6 * C₄) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by have := le_trans (le_max_right _ _) hb_ge; omega : Nat.ceil (6 * C₄) ≤ b + 1)
      have h1 : 6 * C₄ ≤ ((b + 1 : ℕ) : ℝ) ^ A :=
        (Nat.le_ceil _).trans (hceil.trans (le_self_pow₀ (by exact_mod_cast Nat.succ_pos b) (by omega)))
      linarith)
  have hmass_lb := core_shifted_mass_lb hd hq_gt1 (Hb b) (Hjoint b hb) (p3_unit_Hb_pos hc b hb)
    (sh_unit_Hb_avg_eq_one hc b hb) (hjoint_bd b hb) hsmall_c a
  have hrc_nn : ∀ x : P3Unit b, ∀ cs : ZMod (3 ^ d) × ZMod φ, 0 ≤ rawCarry (Hb b) (Hjoint b hb) x cs :=
    fun x _ => div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num))
      (mul_pos (by exact_mod_cast Fintype.card_pos) (p3_unit_Hb_pos hc b hb x)).le
  have hnum_bd := core_shifted_num_bd hd hq_gt1 (Hb b) (Hjoint b hb) (p3_unit_Hb_pos hc b hb) hrc_nn hmart_j a
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨hmass_lb, ?_⟩
  calc _ ≤ nuExpect (Hb b) (fun x => shiftedCarryWeightedGamma d q (rawCarry (Hb b) (Hjoint b hb) x) a) / (1 / 2) :=
        div_le_div_of_nonneg_left (div_nonneg (Finset.sum_nonneg fun x _ =>
          mul_nonneg (p3_unit_Hb_pos hc b hb x).le (core_shifted_carry_weighted_nonneg d hd hq_gt1 _ (hrc_nn x) a)) (Nat.cast_nonneg _)) (by norm_num) hmass_lb
    _ ≤ 2 * ((2 * q / ((q - 1) * Real.log 3)) * (C₄ / ((b + 1 : ℕ) : ℝ) ^ A)) := by
        rw [div_div_eq_mul_div, div_one, mul_comm]; exact mul_le_mul_of_nonneg_left (hnum_bd.trans (mul_le_mul_of_nonneg_left (hjoint_bd b hb) (by positivity))) (by norm_num)
    _ = C₅ / ((b + 1 : ℕ) : ℝ) ^ A := by dsimp [C₅]; ring

/-! ## 4. Principal Bundled Theorem (`SB #723`) -/

/-- **Principal `SB #723` theorem (`collatz_conjecture_closed = false`, `wall3_q1_closed = false`):**
Unconditionally proves `T0-prefix-unshifted` and `T0-prefix-shifted` carry flattening on
`p = 3`, all `3 ∤ c`, `α = 1`, all `1 ≤ q < 2`, all `A ≥ 1`, and all fixed `d ≥ 1`, paired with
Ramanujan `d ≥ 2` mean-tail-symbol annihilation and `SB #677` `det1` positive-divergence separation. -/
theorem krasikov_t0_prefix_unshifted_and_shifted_flattening_core :
    (∀ {c : ℤ} {q : ℝ}, ¬ ((3 : ℤ) ∣ c) → 1 ≤ q → q < 2 → ∀ A : ℕ, 1 ≤ A → ∀ d : ℕ, 1 ≤ d →
      let φ := Nat.totient (3 ^ d)
      letI : NeZero (3 ^ d) := ⟨pow_ne_zero d (by decide)⟩
      letI : NeZero φ := ⟨(Nat.totient_pos.mpr (pow_pos (by decide : 0 < 3) d)).ne'⟩
      let Hb (b : ℕ) : P3Unit b → ℝ := fun x =>
        (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * x.val)
      let Hpref (b : ℕ) (hb : 1 ≤ b) : P3Unit b × ZMod (3 ^ d) → ℝ := fun y =>
        p3PrefDensity c b d (p3UnitLiftEquiv b d hb y).val
      let Hjoint (b : ℕ) (hb : 1 ≤ b) : P3Unit b × (ZMod (3 ^ d) × ZMod φ) → ℝ := fun p =>
        p3JointDensity c b d (p3UnitLiftEquiv b d hb (p.1, p.2.1)).val p.2.2
      (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ b : ℕ, ∀ hb : 1 ≤ b,
        lpNorm q (fun y => Hpref b hb y - Hb b y.1) ≤ C₁ / ((b + 1 : ℕ) : ℝ) ^ A ∧
        (1 < q → nuExpect (Hb b) (fun x => (d : ℝ) * condGamma 3 d q (rawCarry (Hb b) (Hpref b hb) x)) ≤
          C₁ / ((b + 1 : ℕ) : ℝ) ^ A)) ∧
      (∃ C₄ : ℝ, 0 < C₄ ∧ ∀ b : ℕ, ∀ hb : 1 ≤ b,
        lpNorm q (fun p : P3Unit b × (ZMod (3 ^ d) × ZMod φ) => Hjoint b hb p - Hb b p.1) ≤
          C₄ / ((b + 1 : ℕ) : ℝ) ^ A) ∧
      (1 < q → ∃ B₁ : ℕ, 1 ≤ B₁ ∧ ∃ C₅ : ℝ, 0 < C₅ ∧ ∀ b ≥ B₁, ∀ hb : 1 ≤ b, ∀ a : ZMod (3 ^ d),
        (1 / 2 : ℝ) ≤ nuExpect (Hb b) (fun x => shiftedUnitMass d (rawCarry (Hb b) (Hjoint b hb) x) a) ∧
        nuExpect (Hb b) (fun x => shiftedCarryWeightedGamma d q (rawCarry (Hb b) (Hjoint b hb) x) a) /
          nuExpect (Hb b) (fun x => shiftedUnitMass d (rawCarry (Hb b) (Hjoint b hb) x) a) ≤
          C₅ / ((b + 1 : ℕ) : ℝ) ^ A)) ∧
    (∀ {p d : ℕ} [NeZero (p ^ d)] [NeZero (Nat.totient (p ^ d))],
      Nat.Prime p → 2 ≤ d → orderOf (2 : ZMod (p ^ d)) = Nat.totient (p ^ d) →
      ∀ (ν : ZMod (p ^ d) → ℝ), (∀ u, ¬ Nat.Coprime u.val (p ^ d) → ν u = 0) →
      ∀ η : ZMod (p ^ d), ¬ p ∣ η.val →
        (∑ s : ZMod (Nat.totient (p ^ d)), ∑ u : ZMod (p ^ d),
          (ν u : ℂ) * stdChar (p ^ d) (η * ((2 : ZMod (p ^ d))⁻¹) ^ s.val * u)) /
          (Nat.totient (p ^ d) : ℂ) = 0) ∧
    (0 < det1StepKL 3 (1 / 3 : ℝ) ∧ 0 < det1StepGamma 3 (1 / 3 : ℝ) (3 / 2 : ℝ)) := by
  refine ⟨fun hc hq1 hq2 A hA1 d hd => ?_, fun hp hd hprim ν hsupp η hη =>
      ramanujan_mean_tail_symbol_annihilation hp hd hprim ν hsupp η hη,
    (sb677_det1_and_zero_carry_raw_carry_separation (p := 3) (c := 1 / 3) (q := 3 / 2)
      (by decide) (by norm_num) (by norm_num) (by norm_num)).1⟩
  have ⟨h1, _, _⟩ := p3_a1_t0_prefix_unshifted_flattening hc hq1 hq2 A hA1 d hd
  have ⟨_, h2, h3⟩ := p3_a1_t0_prefix_shifted_flattening hc hq1 hq2 A hA1 d hd
  exact ⟨h1, h2, h3⟩

/-- Explicit non-vacuity witness at `c = 1`, `q = 3/2`, `A = 2`, `d = 2` and `p = 3, d = 2`
Ramanujan zero-coupling counterexample. -/
theorem krasikov_t0_prefix_nonvacuity_and_ramanujan_witness :
    let κ : ZMod 9 → ℝ := fun c => (1 / 9 : ℝ) * (1 + Real.cos (2 * Real.pi * (c.val : ℝ) / 9))
    (¬ ((3 : ℤ) ∣ (1 : ℤ)) ∧ (1 : ℝ) < (3 / 2 : ℝ) ∧ (3 / 2 : ℝ) < 2) ∧
    (∀ u : ZMod 9, (∑ r : ZMod 6, (κ (u - ((2 : ZMod 9)⁻¹) ^ r.val) : ℂ)) / 6 = 1 / 9) :=
  ⟨⟨by decide, by norm_num, by norm_num⟩, p3_d2_ramanujan_zero_coupling_counterexample.2.2.2⟩

end

end CollatzAnalytic.KrasikovT0PrefixFlatteningCore

/- APAF Bioinformatics | KrasikovT0PrefixFlatteningCore.lean | Approved | 2026-12-28 -/
