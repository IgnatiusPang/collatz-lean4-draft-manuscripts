/- Copyright (c) 2026 Ignatius Pang. SPDX-License-Identifier: Apache-2.0 -/
import CollatzAnalytic.PostAmenableFullSpaceAndLagEnergyBase
import CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase

/-!
# Exact Orbit-Rayleigh Identity and Fixed-Mod-`p^m` Transient Nilpotency (`SB-739` Module 2 of 4)

Standalone finite-ring structural module (`collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`; zero `MeasureTheory`, zero `Padic`, zero `ChernoffExpTail`,
zero legacy hub imports, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`):

1. Primitive orbit iterate `primOrbitG`, exact orbit-Rayleigh identity
   `orbit_rayleigh_exact_identity`, and exact linkage `orbit_rayleigh_eq_sb734_lag_energy`
   to `SB-734` signed lag energy (taking explicit zero-fibre-sum `hV : inVM p (1 + j + k) g`
   and positivity `hgn : 0 < haarNormSq g`; martingale fibre-zero-sum for `statH` shells
   is proved independently in `SB-739` Module 3).
2. Fixed-mod-`p^m` Koopman and Markov operators (`koopmanModPM`, `markovModPM`, `constMod`),
   universal step-reduction `koopmanModPM_preserves_constMod_step`, and universal nilpotency
   upper bounds `koopmanModPM_pow_m_const` and `markovModPM_pow_m_zero_on_zero_sum`.
3. Sharpness of Jordan nilpotency index `m` (certifying `DE-0642(a)`): universal geometric-tail
   bound `markovModPM_pow_m_sub_1_nonzero_geom_tail` for `(1 - w)^(m - 1) > 1/2`, all-`w ∈ (0, 1)`
   exact index `2` theorem `markovModP2_exact_index_two_all_w`, and exact `p = 3, c = 1, w = 1/2`
   certificates `markovMod3_exact_index_m_1to4_at_half` for `m = 1, 2, 3, 4`.
-/

namespace CollatzAnalytic.SyracuseOrbitRayleighAndTransientNilpotencyBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.PadicMellinFactorisationBase CollatzAnalytic.PadicMellinShiftAutocorrBase
open CollatzAnalytic.PostAmenableFullSpaceAndLagEnergyBase CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase

/-! ## 1. Primitive Orbit Iterate and Exact `SB-734` Orbit-Rayleigh Linkage -/

/-- Projection of a unit modulo `p ^ (m + 1)` down to modulo `p ^ m`. -/
def unitProj {p m : ℕ} [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (r : (ZMod (p ^ (m + 1)))ˣ) : (ZMod (p ^ m))ˣ :=
  Units.map (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))).toMonoidHom r

/-- Primitive orbit iterate `g_{j, j+1+k}` on `(ZMod (p ^ (1 + j + k)))ˣ`:
`g_{j, j+1} = H_{j+1} - π^* H_j` for `k = 0`, and `K_p g_{j, j+k}` for `k ≥ 1`. -/
def primOrbitG (p : ℕ) (c : ℤ) (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (w : ℝ) (j : ℕ) : (k : ℕ) → (ZMod (p ^ (1 + j + k)))ˣ → ℂ
  | 0 => fun r => match j with
      | 0 => let _ : NeZero (p ^ 1) := ⟨pow_ne_zero _ hp.pos.ne'⟩; kpFullIter p c hp hp_odd hc w 0 r - 1
      | j' + 1 =>
          let _ : NeZero (p ^ (1 + j')) := ⟨pow_ne_zero _ hp.pos.ne'⟩; let _ : NeZero (p ^ (1 + j' + 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
          kpFullIter p c hp hp_odd hc w (j' + 1) r - kpFullIter p c hp hp_odd hc w j' (unitProj r)
  | k + 1 =>
      let _ : NeZero (p ^ (1 + j + k)) := ⟨pow_ne_zero _ hp.pos.ne'⟩; let _ : NeZero (p ^ (1 + j + k + 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
      kpOp p c (1 + j + k) hp hp_odd hc w (primOrbitG p c hp hp_odd hc w j k)

lemma r2Factor_eq_cTwoConst (p : ℕ) (w : ℝ) : r2Factor p w = cTwoConst p w := rfl

/-- **Exact Orbit-Rayleigh Identity** linking `primOrbitG` to `SB-734` periodic autocorrelation. -/
theorem orbit_rayleigh_exact_identity {p : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (j k : ℕ)
    [NeZero (p ^ 1)] [NeZero (p ^ (1 + j + k))] [NeZero (p ^ (1 + j + k + 1))]
    (hV : inVM p (1 + j + k) (primOrbitG p c hp hp_odd hc w j k))
    (hgn : 0 < haarNormSq (primOrbitG p c hp hp_odd hc w j k)) :
    let d₁ := ordTwoModPow p 1 hp_odd; let dCod := ordTwoModPow p (1 + j + k + 1) hp_odd
    let g := primOrbitG p c hp hp_odd hc w j k; let gNext := primOrbitG p c hp hp_odd hc w j (k + 1)
    haarNormSq gNext / haarNormSq g = r2Factor p w * (1 + 2 / (1 - w ^ dCod) *
        ∑ r ∈ Finset.Icc 1 (dCod / d₁), w ^ (r * d₁) * (shiftAutocorrRho p c (1 + j + k) (r * d₁) g).re) := by
  intro d₁ dCod g gNext
  have hcov := mellin_periodic_covariance_formula hp hp_odd hc (by omega : 1 ≤ 1 + j + k) hw0 hw1 hV hgn
  dsimp only at hcov
  have hc2_pos : 0 < cTwoConst p w := div_pos (mul_pos (Nat.cast_pos.mpr hp.pos) (by linarith)) (by linarith)
  have hmul := congrArg (· * (cTwoConst p w * haarNormSq g)) hcov
  rw [div_mul_cancel₀ _ (mul_pos hc2_pos hgn).ne'] at hmul
  rw [show haarNormSq gNext = _ from hmul, r2Factor_eq_cTwoConst, mul_comm _ (cTwoConst p w * haarNormSq g), mul_comm (cTwoConst p w), mul_assoc, mul_div_cancel_left₀ _ hgn.ne']

/-- **Exact Orbit-Rayleigh to `SB-734` Lag-Energy Identity and Cauchy-Schwarz Bound.** -/
theorem orbit_rayleigh_eq_sb734_lag_energy {p : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (j k : ℕ)
    [NeZero (p ^ 1)] [NeZero (p ^ (1 + j + k))] [NeZero (p ^ (1 + j + k + 1))]
    (hV : inVM p (1 + j + k) (primOrbitG p c hp hp_odd hc w j k))
    (hgn : 0 < haarNormSq (primOrbitG p c hp hp_odd hc w j k)) :
    let d₁ := ordTwoModPow p 1 hp_odd; let dCod := ordTwoModPow p (1 + j + k + 1) hp_odd; let qCod := dCod / d₁
    let g := primOrbitG p c hp hp_odd hc w j k; let gNext := primOrbitG p c hp hp_odd hc w j (k + 1)
    haarNormSq gNext - r2Factor p w * haarNormSq g = 2 * r2Factor p w * haarNormSq g / (1 - w ^ dCod) *
        ∑ r ∈ Finset.Icc 1 qCod, w ^ (r * d₁) * (shiftAutocorrRho p c (1 + j + k) (r * d₁) g).re ∧
    |haarNormSq gNext - r2Factor p w * ((1 + w ^ dCod) / (1 - w ^ dCod)) * haarNormSq g| ≤
      2 * r2Factor p w * haarNormSq g / (1 - w ^ dCod) *
        Real.sqrt (w ^ (2 * d₁) * (1 - w ^ (2 * (qCod - 1) * d₁)) / (1 - w ^ (2 * d₁))) *
        Real.sqrt (∑ r ∈ Finset.Ico 1 qCod, ‖shiftAutocorrRho p c (1 + j + k) (r * d₁) g‖ ^ 2) := by
  intro d₁ dCod qCod g gNext
  refine ⟨?_, kpOp_lag_energy_cauchy_schwarz_exact_bound hp hp_odd hc (by omega : 1 ≤ 1 + j + k) hw0 hw1 hV hgn⟩
  have hmul := congrArg (· * haarNormSq g) (orbit_rayleigh_exact_identity hp hp_odd hc hw0 hw1 j k hV hgn)
  rw [div_mul_cancel₀ _ hgn.ne'] at hmul; rw [hmul]; ring

/-! ## 2. Fixed-Mod-`p^m` Koopman and Markov Operators and Universal Nilpotency -/

/-- Constant function on `(ZMod (p ^ m))ˣ`. -/
def constMod (p m : ℕ) (a : ℝ) : (ZMod (p ^ m))ˣ → ℝ := fun _ => a

/-- Single-step unit map `r ↦ (p * r + c) * 2^{-(n+1)}` in `(ZMod (p ^ m))ˣ`. -/
def stepUnit (p : ℕ) (c : ℤ) (m : ℕ) (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) [NeZero (p ^ m)] (r : (ZMod (p ^ m))ˣ) (n : ℕ) : (ZMod (p ^ m))ˣ :=
  let hunit : IsUnit ((p : ZMod (p ^ m)) * (r : ZMod (p ^ m)) + (c : ZMod (p ^ m))) := by
    by_cases hm0 : m = 0
    · subst hm0; have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      rw [Subsingleton.elim ((p : ZMod (p ^ 0)) * (r : ZMod (p ^ 0)) + (c : ZMod (p ^ 0))) 1]; exact isUnit_one
    · set z : ℤ := (p : ℤ) * (r.val.val : ℤ) + c
      have hz_cop : z.natAbs.Coprime (p ^ m) := (Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hm0) _ _).mpr
        ((hp.coprime_iff_not_dvd.mpr fun hd => hc ((Int.dvd_add_right (dvd_mul_right _ _)).mp (Int.natCast_dvd.mpr hd))).symm)
      have hzu : IsUnit (z : ZMod (p ^ m)) := by
        have h1 := (ZMod.isUnit_iff_coprime z.natAbs (p ^ m)).mpr hz_cop
        rcases Int.natAbs_eq z with he | he
        · rw [show (z : ZMod (p ^ m)) = (z.natAbs : ZMod (p ^ m)) by conv_lhs => rw [he]; exact Int.cast_natCast _]; exact h1
        · rw [show (z : ZMod (p ^ m)) = -(z.natAbs : ZMod (p ^ m)) by conv_lhs => rw [he]; rw [Int.cast_neg, Int.cast_natCast]]; exact h1.neg
      convert hzu using 1; dsimp [z]; push_cast; simp
  hunit.unit * (twoUnit p m hp_odd)⁻¹ ^ (n + 1)
/-- Deterministic single step `T(r) = (p * r + c) * 2^{-1}` in `(ZMod (p ^ m))ˣ`. -/
def detT (p : ℕ) (c : ℤ) (m : ℕ) (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) [NeZero (p ^ m)] (r : (ZMod (p ^ m))ˣ) : (ZMod (p ^ m))ˣ := stepUnit p c m hp hp_odd hc r 0
/-- Fixed-mod-`p^m` Syracuse Koopman operator `U_p^{(m)}`. -/
def koopmanModPM (p : ℕ) (c : ℤ) (m : ℕ) (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ) [NeZero (p ^ m)] (f : (ZMod (p ^ m))ˣ → ℝ) (r : (ZMod (p ^ m))ˣ) : ℝ :=
  let o := ordTwoModPow p m hp_odd; ((1 - w) / (1 - w ^ o)) * ∑ n ∈ Finset.range o, w ^ n * f (stepUnit p c m hp hp_odd hc r n)
/-- Fixed-mod-`p^m` Syracuse Markov pushforward `P_p^{(m)}` (exact adjoint of `koopmanModPM`). -/
def markovModPM (p : ℕ) (c : ℤ) (m : ℕ) (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ) [NeZero (p ^ m)] (v : (ZMod (p ^ m))ˣ → ℝ) (y : (ZMod (p ^ m))ˣ) : ℝ :=
  let o := ordTwoModPow p m hp_odd; ((1 - w) / (1 - w ^ o)) * ∑ n ∈ Finset.range o, w ^ n * ∑ r : (ZMod (p ^ m))ˣ, if stepUnit p c m hp hp_odd hc r n = y then v r else 0

lemma koopman_markov_iter_duality {p m : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (w : ℝ) [NeZero (p ^ m)] (v f : (ZMod (p ^ m))ˣ → ℝ) :
    ∀ t : ℕ, ∑ r, v r * ((koopmanModPM p c m hp hp_odd hc w)^[t] f) r =
        ∑ y, ((markovModPM p c m hp hp_odd hc w)^[t] v) y * f y
  | 0 => rfl
  | t + 1 => by
      have h1 : ∀ (u g : (ZMod (p ^ m))ˣ → ℝ),
          ∑ r, u r * koopmanModPM p c m hp hp_odd hc w g r = ∑ y, markovModPM p c m hp hp_odd hc w u y * g y := fun u g => by
        unfold koopmanModPM markovModPM; set o := ordTwoModPow p m hp_odd; dsimp only
        calc ∑ r, u r * ((1 - w) / (1 - w ^ o) * ∑ n ∈ Finset.range o, w ^ n * g (stepUnit p c m hp hp_odd hc r n))
            = (1 - w) / (1 - w ^ o) * ∑ n ∈ Finset.range o, ∑ r, u r * (w ^ n * g (stepUnit p c m hp hp_odd hc r n)) := by
              simp_rw [mul_left_comm (u _) ((1 - w) / (1 - w ^ o)), ← Finset.mul_sum, Finset.mul_sum]; rw [Finset.sum_comm]
          _ = (1 - w) / (1 - w ^ o) * ∑ n ∈ Finset.range o, ∑ y, w ^ n * (∑ r, if stepUnit p c m hp hp_odd hc r n = y then u r else 0) * g y :=
              congrArg _ <| Finset.sum_congr rfl fun n _ => by
                calc ∑ r, u r * (w ^ n * g (stepUnit p c m hp hp_odd hc r n))
                    = ∑ r, ∑ y, (if stepUnit p c m hp hp_odd hc r n = y then u r * (w ^ n * g y) else 0) :=
                      Finset.sum_congr rfl fun r _ => by rw [Finset.sum_ite_eq]; exact (ite_eq_left (Finset.mem_univ _)).symm
                  _ = ∑ y, ∑ r, (if stepUnit p c m hp hp_odd hc r n = y then u r * (w ^ n * g y) else 0) := Finset.sum_comm
                  _ = ∑ y, w ^ n * (∑ r, if stepUnit p c m hp hp_odd hc r n = y then u r else 0) * g y :=
                      Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
          _ = ∑ y, ((1 - w) / (1 - w ^ o) * ∑ n ∈ Finset.range o, w ^ n * ∑ r, if stepUnit p c m hp hp_odd hc r n = y then u r else 0) * g y := by
              rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul, mul_assoc]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, h1, koopman_markov_iter_duality hp hp_odd hc w _ f t]

/-- `koopmanModPM` preserves constants for all `w ∈ (0, 1)`. -/
lemma koopmanModPM_const {p m : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) [NeZero (p ^ m)] (a : ℝ) :
    koopmanModPM p c m hp hp_odd hc w (constMod p m a) = constMod p m a := by
  funext r; unfold koopmanModPM constMod; dsimp only
  have h1wo : 1 - w ^ ordTwoModPow p m hp_odd ≠ 0 := by linarith [pow_lt_one₀ hw0.le hw1 (ordTwoModPow_pos p m hp_odd).ne']
  rw [← Finset.sum_mul, geom_sum_eq hw1.ne]
  field_simp [h1wo, (by linarith : w - 1 ≠ 0)]; ring

/-- Predicate: `f` depends only on the residue class modulo `p ^ k`. -/
def dependsModPow (p m k : ℕ) [NeZero (p ^ m)] (f : (ZMod (p ^ m))ˣ → ℝ) : Prop :=
  ∀ r1 r2 : (ZMod (p ^ m))ˣ, ((p ^ k : ℕ) : ℤ) ∣ (r1.val.val : ℤ) - (r2.val.val : ℤ) → f r1 = f r2

/-- **Single-step filtration contraction:** `dependsModPow (k + 1)` maps to `dependsModPow k`. -/
theorem koopmanModPM_preserves_constMod_step {p m k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ)
    [NeZero (p ^ m)] (hk : k + 1 ≤ m) {f : (ZMod (p ^ m))ˣ → ℝ}
    (hf : dependsModPow p m (k + 1) f) :
    dependsModPow p m k (koopmanModPM p c m hp hp_odd hc w f) := by
  intro r1 r2 hdvd; unfold koopmanModPM; dsimp only; congr 1
  refine Finset.sum_congr rfl fun n _ => congrArg (w ^ n * ·) (hf _ _ ?_)
  set φ := ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ (k + 1)))
  have hcast : ∀ r : (ZMod (p ^ m))ˣ, ((stepUnit p c m hp hp_odd hc r n).val.val : ZMod (p ^ (k + 1))) =
      φ (((p : ZMod (p ^ m)) * r + c) * (((twoUnit p m hp_odd)⁻¹ ^ (n + 1) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) := fun r => by
    have hs : ((stepUnit p c m hp hp_odd hc r n : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) =
        ((p : ZMod (p ^ m)) * r + c) * (((twoUnit p m hp_odd)⁻¹ ^ (n + 1) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) := by
      unfold stepUnit; rw [Units.val_mul, IsUnit.unit_spec]
    conv_rhs => rw [← hs, ← ZMod.natCast_zmod_val ((stepUnit p c m hp hp_odd hc r n : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)), map_natCast]
  have hpr : (p : ZMod (p ^ (k + 1))) * φ (r1 : ZMod (p ^ m)) = (p : ZMod (p ^ (k + 1))) * φ (r2 : ZMod (p ^ m)) := by
    rcases hdvd with ⟨q, hq⟩
    have hpow : ((p ^ (k + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_succ' p k
    have hz : (((p : ℤ) * ((r1.val.val : ℤ) - (r2.val.val : ℤ)) : ℤ) : ZMod (p ^ (k + 1))) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨q, by rw [hpow, hq]; ring⟩
    have hcr : ∀ r : (ZMod (p ^ m))ˣ, φ (r : ZMod (p ^ m)) = (r.val.val : ZMod (p ^ (k + 1))) := fun r => by
      conv_lhs => rw [← ZMod.natCast_zmod_val (r : ZMod (p ^ m)), map_natCast]
    rw [hcr r1, hcr r2]; push_cast at hz; linear_combination hz
  have hzeq : ((stepUnit p c m hp hp_odd hc r1 n).val.val : ZMod (p ^ (k + 1))) =
      ((stepUnit p c m hp hp_odd hc r2 n).val.val : ZMod (p ^ (k + 1))) := by
    rw [hcast r1, hcast r2, map_mul, map_mul, map_add, map_add, map_mul, map_mul, map_natCast, hpr]
  exact Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ (p ^ (k + 1))).mp (by simpa using hzeq)).symm

/-- **Universal upper bound (Koopman):** `(koopmanModPM)^m f` is constant. -/
theorem koopmanModPM_pow_m_const {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ)
    [NeZero (p ^ m)] (f : (ZMod (p ^ m))ˣ → ℝ) :
    ∃ a : ℝ, (koopmanModPM p c m hp hp_odd hc w)^[m] f = constMod p m a := by
  have hdep : ∀ t ≤ m, dependsModPow p m (m - t) ((koopmanModPM p c m hp hp_odd hc w)^[t] f) := by
    intro t ht; induction t with
    | zero =>
        intro r1 r2 ⟨q, hq⟩; rw [Nat.sub_zero] at hq
        have hlt1 : (r1.val.val : ℤ) < (p ^ m : ℕ) := by exact_mod_cast ZMod.val_lt r1.val
        have hlt2 : (r2.val.val : ℤ) < (p ^ m : ℕ) := by exact_mod_cast ZMod.val_lt r2.val
        have hq0 : q = 0 := by by_contra hne; rcases lt_or_gt_of_ne hne with hn | hp' <;> nlinarith
        subst hq0; exact congrArg f (Units.ext (ZMod.val_injective _ (by omega)))
    | succ t ih =>
        rw [Function.iterate_succ_apply']
        have hp' := ih (by omega); rw [show m - t = (m - (t + 1)) + 1 by omega] at hp'
        exact koopmanModPM_preserves_constMod_step hp hp_odd hc w (by omega) hp'
  exact ⟨((koopmanModPM p c m hp hp_odd hc w)^[m] f) 1, funext fun r => hdep m le_rfl r 1 (by simp)⟩

/-- **Universal upper bound (Markov):** `(markovModPM)^m v = 0` for every zero-sum `v`. -/
theorem markovModPM_pow_m_zero_on_zero_sum {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ)
    [NeZero (p ^ m)] {v : (ZMod (p ^ m))ˣ → ℝ} (hv : ∑ r, v r = 0) :
    (markovModPM p c m hp hp_odd hc w)^[m] v = 0 := by
  funext y; let δ : (ZMod (p ^ m))ˣ → ℝ := fun z => if z = y then 1 else 0
  have hpair := koopman_markov_iter_duality hp hp_odd hc w v δ m
  obtain ⟨a, ha⟩ := koopmanModPM_pow_m_const hp hp_odd hc w δ
  rw [ha] at hpair; unfold constMod at hpair; rw [← Finset.sum_mul, hv, zero_mul] at hpair
  simpa [δ, Finset.sum_ite_eq'] using hpair.symm

/-! ## 3. Universal Geometric-Tail Sharpness and All-`w` Exact `m = 2` Index (`DE-0642(a)`) -/

private lemma koopmanModPM_iter_lower_detT {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) [NeZero (p ^ m)]
    {f : (ZMod (p ^ m))ˣ → ℝ} (hf0 : ∀ r, 0 ≤ f r) :
    ∀ (t : ℕ) (r : (ZMod (p ^ m))ˣ),
      (1 - w) ^ t * f ((detT p c m hp hp_odd hc)^[t] r) ≤ ((koopmanModPM p c m hp hp_odd hc w)^[t] f) r
  | 0, _ => by simp
  | t + 1, r => by
      have ho_pos := ordTwoModPow_pos p m hp_odd
      have h1wo : 0 < 1 - w ^ ordTwoModPow p m hp_odd := by linarith [pow_lt_one₀ hw0.le hw1 ho_pos.ne']
      have hfac_ge : 1 - w ≤ (1 - w) / (1 - w ^ ordTwoModPow p m hp_odd) := by
        rw [le_div_iff₀ h1wo]; nlinarith [pow_pos hw0 (ordTwoModPow p m hp_odd)]
      have hnn : ∀ s z, 0 ≤ ((koopmanModPM p c m hp hp_odd hc w)^[s] f) z := fun s => by
        induction s with
        | zero => exact hf0
        | succ s ih => intro z; rw [Function.iterate_succ_apply']; unfold koopmanModPM
                       exact mul_nonneg (div_nonneg (by linarith) h1wo.le)
                         (Finset.sum_nonneg fun n _ => mul_nonneg (pow_nonneg hw0.le n) (ih _))
      have hterm0 : ((koopmanModPM p c m hp hp_odd hc w)^[t] f) (detT p c m hp hp_odd hc r) ≤
          ∑ n ∈ Finset.range (ordTwoModPow p m hp_odd),
            w ^ n * ((koopmanModPM p c m hp hp_odd hc w)^[t] f) (stepUnit p c m hp hp_odd hc r n) := by
        simpa [detT] using Finset.single_le_sum
          (f := fun n => w ^ n * ((koopmanModPM p c m hp hp_odd hc w)^[t] f) (stepUnit p c m hp hp_odd hc r n))
          (fun n _ => mul_nonneg (pow_nonneg hw0.le n) (hnn t _)) (Finset.mem_range.mpr ho_pos)
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      calc (1 - w) ^ (t + 1) * f ((detT p c m hp hp_odd hc)^[t] (detT p c m hp hp_odd hc r))
          = (1 - w) * ((1 - w) ^ t * f ((detT p c m hp hp_odd hc)^[t] (detT p c m hp hp_odd hc r))) := by ring
        _ ≤ (1 - w) * ((koopmanModPM p c m hp hp_odd hc w)^[t] f) (detT p c m hp hp_odd hc r) :=
            mul_le_mul_of_nonneg_left (koopmanModPM_iter_lower_detT hp hp_odd hc hw0 hw1 hf0 t _) (by linarith)
        _ ≤ ((1 - w) / (1 - w ^ ordTwoModPow p m hp_odd)) * ∑ n ∈ Finset.range (ordTwoModPow p m hp_odd), w ^ n * ((koopmanModPM p c m hp hp_odd hc w)^[t] f) (stepUnit p c m hp hp_odd hc r n) :=
            mul_le_mul hfac_ge hterm0 (hnn t _) (by linarith)
        _ = koopmanModPM p c m hp hp_odd hc w ((koopmanModPM p c m hp hp_odd hc w)^[t] f) r := rfl
        _ = ((koopmanModPM p c m hp hp_odd hc w)^[t] (koopmanModPM p c m hp hp_odd hc w f)) r :=
            congrFun (Function.iterate_succ_apply' _ t f).symm r |>.trans (congrFun (Function.iterate_succ_apply _ t f) r)

private lemma detT_pow_m_sub_1_one_ne_two {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m) [NeZero (p ^ m)] :
    (detT p c m hp hp_odd hc)^[m - 1] (1 : (ZMod (p ^ m))ˣ) ≠
      (detT p c m hp hp_odd hc)^[m - 1] (twoUnit p m hp_odd) := by
  have hdiff : ∀ (r1 r2 : (ZMod (p ^ m))ˣ) (t : ℕ),
      (((detT p c m hp hp_odd hc)^[t] r1 : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) -
        (((detT p c m hp hp_odd hc)^[t] r2 : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) =
      ((p : ZMod (p ^ m)) * (((twoUnit p m hp_odd)⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) ^ t *
        ((r1 : ZMod (p ^ m)) - (r2 : ZMod (p ^ m))) := fun r1 r2 t => by
    induction t with
    | zero => simp
    | succ t ih =>
        have hs : ∀ r : (ZMod (p ^ m))ˣ, ((detT p c m hp hp_odd hc r : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) =
            ((p : ZMod (p ^ m)) * r + c) * ((twoUnit p m hp_odd)⁻¹ : (ZMod (p ^ m))ˣ) := fun r => by
          unfold detT stepUnit; rw [Units.val_mul, IsUnit.unit_spec, pow_one]
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hs, hs]
        linear_combination ((p : ZMod (p ^ m)) * (((twoUnit p m hp_odd)⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) * ih
  intro heq; have hsub := hdiff 1 (twoUnit p m hp_odd) (m - 1); rw [heq, sub_self] at hsub
  have hu : IsUnit ((((twoUnit p m hp_odd)⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) ^ (m - 1)) :=
    ((twoUnit p m hp_odd)⁻¹.isUnit).pow (m - 1)
  have hzero : (p : ZMod (p ^ m)) ^ (m - 1) = 0 :=
    neg_eq_zero.mp (hu.mul_left_cancel (by
      rw [mul_zero]; have h1 : (((1 : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) - (twoUnit p m hp_odd : ZMod (p ^ m))) = -1 := by
        rw [Units.val_one]; change (1 : ZMod (p ^ m)) - 2 = -1; ring
      rw [h1, mul_pow] at hsub; linear_combination -hsub))
  have hdvd := (ZMod.natCast_eq_zero_iff (p ^ (m - 1)) (p ^ m)).mp (by simpa [Nat.cast_pow] using hzero)
  have := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
  have := Nat.pow_lt_pow_right hp.one_lt (by omega : m - 1 < m); omega

/-- **Universal geometric-tail sharpness:** when `(1 - w)^(m - 1) > 1/2`, `(markovModPM)^(m - 1) (δ_1 - δ_2) ≠ 0`. -/
theorem markovModPM_pow_m_sub_1_nonzero_geom_tail {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m)
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (htail : (1 / 2 : ℝ) < (1 - w) ^ (m - 1)) [NeZero (p ^ m)] :
    let v : (ZMod (p ^ m))ˣ → ℝ := fun r => (if r = 1 then 1 else 0) - (if r = twoUnit p m hp_odd then 1 else 0)
    (∑ r, v r = 0) ∧ (markovModPM p c m hp hp_odd hc w)^[m - 1] v ≠ 0 := by
  intro v; refine ⟨by dsimp [v]; simp [Finset.sum_sub_distrib, Finset.sum_ite_eq'], fun hz => ?_⟩
  let u2 := twoUnit p m hp_odd; let x0 := (detT p c m hp hp_odd hc)^[m - 1] 1
  let δ : (ZMod (p ^ m))ˣ → ℝ := fun r => if r = x0 then 1 else 0
  have h1 := koopmanModPM_iter_lower_detT hp hp_odd hc hw0 hw1 (f := δ) (fun r => by dsimp [δ]; split_ifs <;> norm_num) (m - 1) 1
  have h2 := koopmanModPM_iter_lower_detT hp hp_odd hc hw0 hw1 (f := fun r => 1 - δ r) (fun r => by dsimp [δ]; split_ifs <;> norm_num) (m - 1) u2
  have hcomp : ∀ t r, ((koopmanModPM p c m hp hp_odd hc w)^[t] (fun r => 1 - δ r)) r =
      1 - ((koopmanModPM p c m hp hp_odd hc w)^[t] δ) r := fun t => by
    induction t with
    | zero => intro _; simp
    | succ t ih =>
        intro r; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          show (koopmanModPM p c m hp hp_odd hc w)^[t] (fun r => 1 - δ r) = fun z => 1 - ((koopmanModPM p c m hp hp_odd hc w)^[t] δ) z from funext ih]
        have hlin : koopmanModPM p c m hp hp_odd hc w (fun z => 1 - ((koopmanModPM p c m hp hp_odd hc w)^[t] δ) z) r =
            koopmanModPM p c m hp hp_odd hc w (constMod p m 1) r - koopmanModPM p c m hp hp_odd hc w ((koopmanModPM p c m hp hp_odd hc w)^[t] δ) r := by
          unfold koopmanModPM constMod; simp [mul_sub, Finset.sum_sub_distrib]
        rw [hlin, koopmanModPM_const hp hp_odd hc hw0 hw1 1]; rfl
  rw [hcomp] at h2; simp only [δ, x0, ↓reduceIte, mul_one] at h1
  have hne : (detT p c m hp hp_odd hc)^[m - 1] u2 ≠ x0 := (detT_pow_m_sub_1_one_ne_two hp hp_odd hc hm).symm
  rw [show 1 - δ ((detT p c m hp hp_odd hc)^[m - 1] u2) = 1 by dsimp [δ]; rw [ite_eq_right hne]; norm_num, mul_one] at h2
  have hpair := koopman_markov_iter_duality hp hp_odd hc w v δ (m - 1)
  rw [hz] at hpair; dsimp [v] at hpair
  have hL : (∑ r, ((if r = 1 then (1 : ℝ) else 0) - if r = u2 then 1 else 0) * ((koopmanModPM p c m hp hp_odd hc w)^[m - 1] δ) r) =
      ((koopmanModPM p c m hp hp_odd hc w)^[m - 1] δ) 1 - ((koopmanModPM p c m hp hp_odd hc w)^[m - 1] δ) u2 := by
    simp [sub_mul, Finset.sum_sub_distrib]
  rw [hL] at hpair; simp only [zero_mul, Finset.sum_const_zero] at hpair; linarith

/-- **All-`w ∈ (0, 1)` exact Jordan index `2` at `m = 2`.** -/
theorem markovModP2_exact_index_two_all_w {p : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) [NeZero (p ^ 2)] :
    let v : (ZMod (p ^ 2))ˣ → ℝ := fun r => (if r = 1 then 1 else 0) - (if r = twoUnit p 2 hp_odd then 1 else 0)
    (∀ z, ∑ r, z r = 0 → (markovModPM p c 2 hp hp_odd hc w)^[2] z = 0) ∧
    (markovModPM p c 2 hp hp_odd hc w)^[1] v ≠ 0 := by
  intro v; refine ⟨fun _ hz => markovModPM_pow_m_zero_on_zero_sum hp hp_odd hc w hz, fun hzero => ?_⟩
  let u2 := twoUnit p 2 hp_odd; let x0 := detT p c 2 hp hp_odd hc 1
  let δ : (ZMod (p ^ 2))ˣ → ℝ := fun r => if r = x0 then 1 else 0
  set o := ordTwoModPow p 2 hp_odd; have ho_pos : 0 < o := ordTwoModPow_pos p 2 hp_odd
  have hfac_pos : 0 < (1 - w) / (1 - w ^ o) := div_pos (by linarith) (by linarith [pow_lt_one₀ hw0.le hw1 ho_pos.ne'])
  have hlow : (1 - w) / (1 - w ^ o) ≤ koopmanModPM p c 2 hp hp_odd hc w δ 1 := by
    unfold koopmanModPM; dsimp only
    have h := Finset.single_le_sum (f := fun n => w ^ n * δ (stepUnit p c 2 hp hp_odd hc 1 n))
      (fun n _ => mul_nonneg (pow_nonneg hw0.le n) (by dsimp [δ]; split_ifs <;> norm_num)) (Finset.mem_range.mpr ho_pos)
    rw [show w ^ 0 * δ (stepUnit p c 2 hp hp_odd hc 1 0) = 1 by simp [δ, x0, detT]] at h
    simpa [mul_one] using mul_le_mul_of_nonneg_left h hfac_pos.le
  have hstep_inj : ∀ n1 n2, n1 < o → n2 < o →
      stepUnit p c 2 hp hp_odd hc u2 n1 = stepUnit p c 2 hp hp_odd hc u2 n2 → n1 = n2 := fun n1 n2 h1 h2 heq => by
    have hb : ∀ n, stepUnit p c 2 hp hp_odd hc u2 n = detT p c 2 hp hp_odd hc u2 * u2⁻¹ ^ n := fun n => by
      apply Units.ext; unfold detT stepUnit; simp [Units.val_mul, IsUnit.unit_spec, pow_succ']; ring
    rw [hb n1, hb n2] at heq; have hp_eq := mul_left_cancel heq; have ho_eq : orderOf u2 = o := rfl
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hd := orderOf_dvd_of_pow_eq_one (show u2⁻¹ ^ (n2 - n1) = 1 by
        have h := congrArg (· * u2 ^ n1) hp_eq.symm
        rwa [← pow_sub_mul_pow _ hlt.le, mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, mul_one] at h)
      rw [orderOf_inv, ho_eq] at hd; have := Nat.le_of_dvd (by omega) hd; omega
    · have hd := orderOf_dvd_of_pow_eq_one (show u2⁻¹ ^ (n1 - n2) = 1 by
        have h := congrArg (· * u2 ^ n2) hp_eq
        rwa [← pow_sub_mul_pow _ hlt.le, mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, mul_one] at h)
      rw [orderOf_inv, ho_eq] at hd; have := Nat.le_of_dvd (by omega) hd; omega
  have hup : koopmanModPM p c 2 hp hp_odd hc w δ u2 ≤ (1 - w) / (1 - w ^ o) * w := by
    unfold koopmanModPM; dsimp only; refine mul_le_mul_of_nonneg_left ?_ hfac_pos.le
    by_cases hex : ∃ n ∈ Finset.range o, stepUnit p c 2 hp hp_odd hc u2 n = x0
    · rcases hex with ⟨n0, hn0, hsn0⟩
      have hne0 : n0 ≠ 0 := fun h0 => by subst h0; exact (detT_pow_m_sub_1_one_ne_two hp hp_odd hc (by decide : 1 ≤ 2)).symm hsn0
      rw [Finset.sum_eq_single n0 (fun n hn hne => by simp [δ, show stepUnit p c 2 hp hp_odd hc u2 n ≠ x0 from fun he =>
        hne (hstep_inj n n0 (Finset.mem_range.mp hn) (Finset.mem_range.mp hn0) (he.trans hsn0.symm))]) (fun h => absurd hn0 h)]
      simp only [δ, hsn0, ↓reduceIte, mul_one]; simpa using pow_le_pow_of_le_one hw0.le hw1.le (by omega : 1 ≤ n0)
    · push Not at hex; rw [Finset.sum_eq_zero fun n hn => by simp [δ, hex n hn]]; linarith
  have hpair := koopman_markov_iter_duality hp hp_odd hc w v δ 1
  rw [hzero] at hpair; dsimp [v] at hpair
  have hL : (∑ r, ((if r = 1 then (1 : ℝ) else 0) - if r = u2 then 1 else 0) * koopmanModPM p c 2 hp hp_odd hc w δ r) =
      koopmanModPM p c 2 hp hp_odd hc w δ 1 - koopmanModPM p c 2 hp hp_odd hc w δ u2 := by
    simp [sub_mul, Finset.sum_sub_distrib]
  simp only [zero_mul, Finset.sum_const_zero] at hpair; rw [hL] at hpair; nlinarith

/-! ## 4. Exact `p = 3, c = 1, w = 1/2` Certificates for `m = 1, 2, 3, 4` -/

private def uStepInt (modM inv2 o : ℕ) (f : ℕ → ℤ) (r : ℕ) : ℤ :=
  ∑ n ∈ Finset.range o, ((2 ^ (o - 1 - n) : ℕ) : ℤ) * f (((3 * r + 1) * inv2 ^ (n + 1)) % modM)

private def uStepFast (modM inv2 o : ℕ) (f : ℕ → ℤ) (r : ℕ) : ℤ :=
  let rec go : ℕ → ℕ → ℕ → ℤ → ℤ
    | 0, _, _, acc => acc
    | k + 1, pInv, wPow, acc =>
        go k ((pInv * inv2) % modM) (wPow / 2) (acc + (wPow : ℤ) * f (((3 * r + 1) * ((pInv * inv2) % modM)) % modM))
  go o 1 (2 ^ (o - 1)) 0

private lemma uStepFast_eq (modM inv2 o : ℕ) (hmod : 1 < modM) (f : ℕ → ℤ) (r : ℕ) :
    uStepFast modM inv2 o f r = uStepInt modM inv2 o f r := by
  have hgo : ∀ (k j : ℕ) (acc : ℤ), j + k = o →
      uStepFast.go modM inv2 f r k (inv2 ^ j % modM) (2 ^ (k - 1)) acc =
        acc + ∑ i ∈ Finset.range k, ((2 ^ (k - 1 - i) : ℕ) : ℤ) * f (((3 * r + 1) * inv2 ^ (j + i + 1)) % modM) := by
    intro k; induction k with
    | zero => intro j acc _; simp [uStepFast.go]
    | succ k ih =>
        intro j acc hjk; simp only [uStepFast.go, Nat.add_sub_cancel]
        rw [Nat.mod_mul_mod, ← pow_succ, Nat.mul_mod_mod]
        cases k with
        | zero => simp [uStepFast.go]
        | succ k' =>
            have ih' := ih (j + 1) (acc + ((2 ^ (k' + 1) : ℕ) : ℤ) * f (((3 * r + 1) * inv2 ^ (j + 1)) % modM)) (by omega)
            simp only [Nat.add_sub_cancel] at ih'
            rw [show 2 ^ (k' + 1) / 2 = 2 ^ k' by rw [pow_succ, Nat.mul_div_cancel _ (by decide)], ih', add_assoc]
            congr 1; rw [Finset.sum_range_succ' (f := fun i => ((2 ^ (k' + 1 - i) : ℕ) : ℤ) * f (((3 * r + 1) * inv2 ^ (j + i + 1)) % modM)), add_comm]
            simp only [Nat.sub_zero, Nat.add_zero]; congr 1
            exact Finset.sum_congr rfl fun i _ => by rw [show k' + 1 - (i + 1) = k' - i by omega, show j + (i + 1) + 1 = j + 1 + i + 1 by omega]
  simpa [uStepFast, uStepInt, Nat.mod_eq_of_lt hmod] using hgo o 0 0 (by omega)

private def vecLookup (xs : List ℤ) (modP x : ℕ) : ℤ := xs.getD (x % modP) 0

private lemma uStepInt_mod_eq (modM modNext inv2 o : ℕ) (hdiv : 3 * modNext ∣ modM) (f : ℕ → ℤ) (r : ℕ) :
    uStepInt modM inv2 o (fun x => f (x % (3 * modNext))) r = uStepInt modM inv2 o (fun x => f (x % (3 * modNext))) (r % modNext) := by
  unfold uStepInt; refine Finset.sum_congr rfl fun n _ => congrArg _ (congrArg f ?_)
  rw [Nat.mod_mod_of_dvd _ hdiv, Nat.mod_mod_of_dvd _ hdiv, Nat.mul_mod, Nat.mul_mod (3 * (r % modNext) + 1),
    show (3 * r + 1) % (3 * modNext) = (3 * (r % modNext) + 1) % (3 * modNext) by
      rw [Nat.add_mod, Nat.add_mod (3 * (r % modNext)), Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]]

private lemma uStepInt_delta_eq_pow (m inv2 o x0 r n0 : ℕ) [NeZero (3 ^ m)]
    (ho : ordTwoModPow 3 m (by decide) = o) (hi : (inv2 : ZMod (3 ^ m)) = (2 : ZMod (3 ^ m))⁻¹)
    (hn0 : n0 < o) (hhit : ((3 * r + 1) * inv2 ^ (n0 + 1)) % 3 ^ m = x0) :
    uStepInt (3 ^ m) inv2 o (fun a => if a = x0 then 1 else 0) r = (2 ^ (o - 1 - n0) : ℕ) := by
  have h2v : (((twoUnit 3 m (by decide))⁻¹ : (ZMod (3 ^ m))ˣ) : ZMod (3 ^ m)) = (inv2 : ZMod (3 ^ m)) := by
    rw [hi, ← ZMod.inv_coe_unit]; rfl
  have hinv_u : IsUnit (inv2 : ZMod (3 ^ m)) := h2v ▸ (twoUnit 3 m (by decide))⁻¹.isUnit
  have h3r_u : IsUnit ((3 * r + 1 : ℕ) : ZMod (3 ^ m)) := by
    by_cases hm0 : m = 0
    · subst hm0; rw [Subsingleton.elim ((3 * r + 1 : ℕ) : ZMod 1) 1]; exact isUnit_one
    · exact (ZMod.isUnit_iff_coprime _ _).mpr ((Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hm0) _ _).mpr ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by omega)).symm)
  have hord_inv : orderOf ((twoUnit 3 m (by decide))⁻¹) = o := by rw [orderOf_inv]; exact ho
  unfold uStepInt; rw [Finset.sum_eq_single n0]
  · simp [hhit]
  · intro n hn hne
    have hns : ((3 * r + 1) * inv2 ^ (n + 1)) % 3 ^ m ≠ x0 := fun he => by
      have hz : ((3 * r + 1 : ℕ) : ZMod (3 ^ m)) * (inv2 : ZMod (3 ^ m)) ^ (n + 1) =
          ((3 * r + 1 : ℕ) : ZMod (3 ^ m)) * (inv2 : ZMod (3 ^ m)) ^ (n0 + 1) := by
        simpa [Nat.cast_mul, Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ (3 ^ m)).mpr (he.trans hhit.symm)
      have hpu : (twoUnit 3 m (by decide))⁻¹ ^ n = (twoUnit 3 m (by decide))⁻¹ ^ n0 :=
        Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, h2v]; exact hinv_u.mul_right_cancel (by simpa [pow_succ] using h3r_u.mul_left_cancel hz))
      have hn_lt := Finset.mem_range.mp hn
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hd := orderOf_dvd_of_pow_eq_one (show (twoUnit 3 m (by decide))⁻¹ ^ (n0 - n) = 1 by
          have h := congrArg (· * (twoUnit 3 m (by decide)) ^ n) hpu.symm
          rwa [← pow_sub_mul_pow _ hlt.le, mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, mul_one] at h)
        rw [hord_inv] at hd; have := Nat.le_of_dvd (by omega) hd; omega
      · have hd := orderOf_dvd_of_pow_eq_one (show (twoUnit 3 m (by decide))⁻¹ ^ (n - n0) = 1 by
          have h := congrArg (· * (twoUnit 3 m (by decide)) ^ n0) hpu
          rwa [← pow_sub_mul_pow _ hlt.le, mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, mul_one] at h)
        rw [hord_inv] at hd; have := Nat.le_of_dvd (by omega) hd; omega
    simp [hns]
  · intro h; exact absurd (Finset.mem_range.mpr hn0) h

private lemma koopman_half_eq_scaled (m inv2 o : ℕ) [NeZero (3 ^ m)]
    (ho : ordTwoModPow 3 m (by decide) = o) (hi : (inv2 : ZMod (3 ^ m)) = (2 : ZMod (3 ^ m))⁻¹)
    (f : (ZMod (3 ^ m))ˣ → ℝ) (fI : ℕ → ℤ) (hf : ∀ r, f r = (fI r.val.val : ℝ)) (r : (ZMod (3 ^ m))ˣ) :
    koopmanModPM 3 1 m (by decide) (by decide) (by decide) (1 / 2) f r =
      (uStepInt (3 ^ m) inv2 o fI r.val.val : ℝ) / ((2 ^ o - 1 : ℕ) : ℝ) := by
  have ho_pos : 0 < o := ho ▸ ordTwoModPow_pos 3 m (by decide)
  have h12o : (1 - (1 / 2 : ℝ) ^ o) = ((2 ^ o - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ o) := by
    rw [one_div, inv_pow, Nat.cast_sub (Nat.one_le_pow o 2 (by decide))]; push_cast; field_simp
  unfold koopmanModPM; dsimp only; rw [ho, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, h12o]
  have hstep_val : ∀ n, (stepUnit 3 1 m (by decide) (by decide) (by decide) r n).val.val =
      ((3 * r.val.val + 1) * inv2 ^ (n + 1)) % 3 ^ m := fun n => by
    have hv : ((stepUnit 3 1 m (by decide) (by decide) (by decide) r n : (ZMod (3 ^ m))ˣ) : ZMod (3 ^ m)) =
        (((3 * r.val.val + 1) * inv2 ^ (n + 1) : ℕ) : ZMod (3 ^ m)) := by
      unfold stepUnit; rw [Units.val_mul, IsUnit.unit_spec, Units.val_pow_eq_pow_val]
      rw [show (((twoUnit 3 m (by decide))⁻¹ : (ZMod (3 ^ m))ˣ) : ZMod (3 ^ m)) = (inv2 : ZMod (3 ^ m)) by
        rw [hi, ← ZMod.inv_coe_unit]; rfl]; push_cast; simp
    rw [hv, ZMod.val_natCast]
  have hterm : ∀ n ∈ Finset.range o,
      (1 / 2 : ℝ) ^ n * f (stepUnit 3 1 m (by decide) (by decide) (by decide) r n) =
        (((2 ^ (o - 1 - n) : ℕ) : ℝ) * (fI (((3 * r.val.val + 1) * inv2 ^ (n + 1)) % 3 ^ m) : ℝ)) / ((2 : ℝ) ^ (o - 1)) := fun n hn => by
    have hn_lt := Finset.mem_range.mp hn; rw [hf, hstep_val n, one_div, inv_pow]; push_cast
    field_simp; rw [← show (2 : ℝ) ^ n * (2 : ℝ) ^ (o - 1 - n) = (2 : ℝ) ^ (o - 1) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]; unfold uStepInt; push_cast
  have hden_ne : ((2 ^ o - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by have := Nat.one_lt_pow ho_pos.ne' (by decide : 1 < 2); omega : 2 ^ o - 1 ≠ 0)
  rw [show (2 : ℝ) ^ o = 2 * (2 : ℝ) ^ (o - 1) by rw [← pow_succ', Nat.sub_add_cancel ho_pos]]; field_simp [hden_ne]

private lemma inv2_zmod_eq_nat (m invN : ℕ) [NeZero (3 ^ m)] (h : (2 * invN) % 3 ^ m = 1 % 3 ^ m) : (invN : ZMod (3 ^ m)) = (2 : ZMod (3 ^ m))⁻¹ := by
  have h1 : (2 : ZMod (3 ^ m)) * invN = 1 := by simpa [Nat.cast_mul, Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff (2 * invN) 1 (3 ^ m)).2 h
  have h2i : (2 : ZMod (3 ^ m)) * (2 : ZMod (3 ^ m))⁻¹ = 1 := by rw [← show ((twoUnit 3 m (by decide) : (ZMod (3 ^ m))ˣ) : ZMod (3 ^ m)) = 2 from rfl, ZMod.inv_coe_unit, Units.mul_inv]
  calc (invN : ZMod (3 ^ m)) = (2 : ZMod (3 ^ m))⁻¹ * ((2 : ZMod (3 ^ m)) * invN) := by rw [← mul_assoc, mul_comm (2 : ZMod (3 ^ m))⁻¹, h2i, one_mul]
    _ = (2 : ZMod (3 ^ m))⁻¹ := by rw [h1, mul_one]
private def m3Exps1 : List ℕ := [15, 13, 17, 9, 7, 11, 3, 1, 5]
private def m4Exps1 : List ℕ := [9, 7, 47, 39, 1, 5, 15, 49, 17, 45, 43, 29, 21, 37, 41, 51, 31, 53, 27, 25, 11, 3, 19, 23, 33, 13, 35]
private def m4Xs2 : List ℤ :=
  [22837666934548028018891903206536, 6977067333865812796603238252802, 81130234773852013093348443165216, 436076380068608604175881375744, 148633176292731061715428614144,
   1744266834647053827067475542080, 9521762870418914207611298304, 2385427536610638896971663488, 38086749102646800583491889152]

private lemma m_delta_step_cert (m inv2 o modPrev x0 : ℕ) (exps : List ℕ) [NeZero (3 ^ m)]
    (ho : ordTwoModPow 3 m (by decide) = o) (hi : (inv2 : ZMod (3 ^ m)) = (2 : ZMod (3 ^ m))⁻¹)
    (hmp : 3 * modPrev = 3 ^ m) (hpm_pos : 0 < modPrev) (hlen : exps.length = modPrev)
    (hchk : (List.range modPrev).all (fun k => decide (exps.getD k 0 < o ∧ ((3 * k + 1) * inv2 ^ (o - exps.getD k 0)) % 3 ^ m = x0)) = true) :
    koopmanModPM 3 1 m (by decide) (by decide) (by decide) (1 / 2)
      (fun z : (ZMod (3 ^ m))ˣ => if z.val.val = x0 then (1 : ℝ) else 0) =
      fun z => (vecLookup (exps.map (fun e => (2 ^ e : ℤ))) modPrev z.val.val : ℝ) / ((2 ^ o - 1 : ℕ) : ℝ) := by
  funext z; rw [koopman_half_eq_scaled m inv2 o ho hi _ (fun a => if a = x0 then 1 else 0) (fun _ => by split_ifs <;> norm_num)]
  have he : ∀ r, uStepInt (3 ^ m) inv2 o (fun a => if a = x0 then 1 else 0) r =
      uStepInt (3 ^ m) inv2 o (fun x => if x % (3 * modPrev) = x0 then 1 else 0) r := fun r =>
    Finset.sum_congr rfl fun _ _ => by dsimp only; rw [hmp, Nat.mod_mod]
  have hm : uStepInt (3 ^ m) inv2 o (fun a => if a = x0 then 1 else 0) z.val.val =
      uStepInt (3 ^ m) inv2 o (fun a => if a = x0 then 1 else 0) (z.val.val % modPrev) := by
    rw [he, he]; exact uStepInt_mod_eq (3 ^ m) modPrev inv2 o (hmp ▸ dvd_refl _) (fun a => if a = x0 then 1 else 0) z.val.val
  set k := z.val.val % modPrev; set e := exps.getD k 0
  have hk_lt : k < exps.length := by rw [hlen]; exact Nat.mod_lt _ hpm_pos
  have hke := of_decide_eq_true (List.all_eq_true.mp hchk k (List.mem_range.mpr (by omega)))
  have hpow := uStepInt_delta_eq_pow m inv2 o x0 k (o - 1 - e) ho hi (by omega) (by rw [show o - 1 - e + 1 = o - e by omega]; exact hke.2)
  rw [hm, hpow, show o - 1 - (o - 1 - e) = e by omega]
  have hvl : vecLookup (exps.map (fun e => (2 ^ e : ℤ))) modPrev z.val.val = ((2 ^ e : ℕ) : ℤ) := by
    change (exps.map (fun e => (2 ^ e : ℤ))).getD k 0 = ((2 ^ e : ℕ) : ℤ)
    simp only [e, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk_lt, Option.map_some, Option.getD_some]; push_cast; rfl
  rw [hvl]

private def uStepExp (modM inv2 o : ℕ) (exps : List ℕ) (modP r : ℕ) : ℤ :=
  let rec go : ℕ → ℕ → ℤ → ℤ
    | 0, _, acc => acc
    | k + 1, pInv, acc =>
        go k ((pInv * inv2) % modM) (acc + ((2 ^ (k + exps.getD ((((3 * r + 1) * ((pInv * inv2) % modM)) % modM) % modP) 0) : ℕ) : ℤ))
  go o 1 0

private lemma uStepExp_eq (modM inv2 o : ℕ) (hmod : 1 < modM) (exps : List ℕ) (modP r : ℕ) (hmp : 0 < modP) (hlen : exps.length = modP) :
    uStepExp modM inv2 o exps modP r = uStepInt modM inv2 o (vecLookup (exps.map (fun e => (2 ^ e : ℤ))) modP) r := by
  have hvl : ∀ x, vecLookup (exps.map (fun e => (2 ^ e : ℤ))) modP x = ((2 ^ exps.getD (x % modP) 0 : ℕ) : ℤ) := fun x => by
    have hlt : x % modP < exps.length := by rw [hlen]; exact Nat.mod_lt _ hmp
    simp [vecLookup, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
  have hgo : ∀ (k j : ℕ) (acc : ℤ), j + k = o →
      uStepExp.go modM inv2 exps modP r k (inv2 ^ j % modM) acc =
        acc + ∑ i ∈ Finset.range k, ((2 ^ (k - 1 - i) : ℕ) : ℤ) * vecLookup (exps.map (fun e => (2 ^ e : ℤ))) modP (((3 * r + 1) * inv2 ^ (j + i + 1)) % modM) := by
    intro k; induction k with
    | zero => intro _ _ _; simp [uStepExp.go]
    | succ k ih =>
        intro j acc hjk; simp only [uStepExp.go, Nat.mod_mul_mod, ← pow_succ, Nat.mul_mod_mod]
        rw [ih (j + 1) _ (by omega), Finset.sum_range_succ']; simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.add_zero]
        rw [hvl, add_assoc]; congr 1; rw [add_comm]; congr 1
        · exact Finset.sum_congr rfl fun i _ => by rw [show k - 1 - i = k - (i + 1) by omega, show j + 1 + i + 1 = j + (i + 1) + 1 by omega]
        · push_cast; rw [← pow_add]
  simpa [uStepExp, uStepInt, Nat.mod_eq_of_lt hmod] using hgo o 0 0 (by omega)

/-- Exact `p = 3, c = 1, w = 1/2` transient nilpotency differences at `m = 1, 2, 3, 4`
matching Wave 77 oracle (`1/1`, `8/21`, `302/1533`, `166685101496/1672180312771`). -/
theorem markovMod3_exact_index_m_1to4_at_half :
    let uDiff (m x0 : ℕ) [NeZero (3 ^ m)] : ℝ :=
      let δ : (ZMod (3 ^ m))ˣ → ℝ := fun z => if z.val.val = x0 then 1 else 0
      ((koopmanModPM 3 1 m (by decide) (by decide) (by decide) (1 / 2))^[m - 1] δ) 1 -
        ((koopmanModPM 3 1 m (by decide) (by decide) (by decide) (1 / 2))^[m - 1] δ) (twoUnit 3 m (by decide))
    uDiff 1 1 = 1 ∧ uDiff 2 2 = 8 / 21 ∧ uDiff 3 17 = 302 / 1533 ∧
    uDiff 4 26 = 166685101496 / 1672180312771 := by
  intro uDiff
  have hdiv : ∀ (m : ℕ) [NeZero (3 ^ m)] (c : ℝ) (g : (ZMod (3 ^ m))ˣ → ℝ),
      koopmanModPM 3 1 m (by decide) (by decide) (by decide) (1 / 2) (fun z => g z / c) =
        fun z => koopmanModPM 3 1 m (by decide) (by decide) (by decide) (1 / 2) g z / c := fun _ _ _ _ => by
    funext _; unfold koopmanModPM; simp [mul_div_assoc, Finset.sum_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [uDiff]; change (if ((1 : (ZMod (3 ^ 1))ˣ).val.val) = 1 then (1 : ℝ) else 0) -
      (if ((twoUnit 3 1 (by decide)).val.val) = 1 then (1 : ℝ) else 0) = 1
    rw [show ((1 : (ZMod (3 ^ 1))ˣ).val.val) = 1 by decide, show ((twoUnit 3 1 (by decide)).val.val) = 2 by decide]; norm_num
  · have ho : ordTwoModPow 3 2 (by decide) = 6 := by have : Fact (1 < 3 ^ 2) := ⟨by decide⟩; exact ordTwoModPow_eq_of_Ioo (by decide) (by decide) (by decide) (by decide)
    have hi := inv2_zmod_eq_nat 2 5 (by decide); dsimp only [uDiff]; rw [show (2 - 1 : ℕ) = 1 from rfl, Function.iterate_one]
    rw [koopman_half_eq_scaled 2 5 6 ho hi _ (fun a => if a = 2 then 1 else 0) (fun _ => by split_ifs <;> norm_num),
      koopman_half_eq_scaled 2 5 6 ho hi _ (fun a => if a = 2 then 1 else 0) (fun _ => by split_ifs <;> norm_num),
      show ((1 : (ZMod (3 ^ 2))ˣ).val.val) = 1 by decide, show ((twoUnit 3 2 (by decide)).val.val) = 2 by decide,
      uStepInt_delta_eq_pow 2 5 6 2 1 0 ho hi (by decide) (by decide),
      uStepInt_delta_eq_pow 2 5 6 2 2 2 ho hi (by decide) (by decide)]; norm_num
  · have ho : ordTwoModPow 3 3 (by decide) = 18 := by have : Fact (1 < 3 ^ 3) := ⟨by decide⟩; exact ordTwoModPow_eq_of_Ioo (by decide) (by decide) (by decide) (by decide)
    have hi := inv2_zmod_eq_nat 3 14 (by decide)
    have hstep1 := m_delta_step_cert 3 14 18 9 17 m3Exps1 ho hi (by decide) (by decide) (by decide) (by decide)
    dsimp only [uDiff]; rw [show (3 - 1 : ℕ) = 2 from rfl, Function.iterate_succ_apply, Function.iterate_one]
    rw [hstep1, hdiv]; dsimp only
    rw [koopman_half_eq_scaled 3 14 18 ho hi _ (vecLookup (m3Exps1.map fun e => (2 ^ e : ℤ)) 9) (fun _ => rfl),
      koopman_half_eq_scaled 3 14 18 ho hi _ (vecLookup (m3Exps1.map fun e => (2 ^ e : ℤ)) 9) (fun _ => rfl),
      show ((1 : (ZMod (3 ^ 3))ˣ).val.val) = 1 by decide, show ((twoUnit 3 3 (by decide)).val.val) = 2 by decide,
      ← uStepExp_eq _ _ _ (by decide) _ _ _ (by decide) (by decide), ← uStepExp_eq _ _ _ (by decide) _ _ _ (by decide) (by decide),
      show uStepExp (3 ^ 3) 14 18 m3Exps1 9 1 = 18066895560 by decide,
      show uStepExp (3 ^ 3) 14 18 m3Exps1 9 2 = 4529306754 by decide]; norm_num
  · have ho : ordTwoModPow 3 4 (by decide) = 54 := by have : Fact (1 < 3 ^ 4) := ⟨by decide⟩; exact ordTwoModPow_eq_of_Ioo (by decide) (by decide) (by decide) (by decide)
    have hi := inv2_zmod_eq_nat 4 41 (by decide)
    have hstep1 := m_delta_step_cert 4 41 54 27 26 m4Exps1 ho hi (by decide) (by decide) (by decide) (by decide)
    have hstep2 : koopmanModPM 3 1 4 (by decide) (by decide) (by decide) (1 / 2)
        (fun z : (ZMod (3 ^ 4))ˣ => (vecLookup (m4Exps1.map fun e => (2 ^ e : ℤ)) 27 z.val.val : ℝ)) =
        fun z => (vecLookup m4Xs2 9 z.val.val : ℝ) / ((2 ^ 54 - 1 : ℕ) : ℝ) := by
      funext z; let f1 := vecLookup (m4Exps1.map fun e => (2 ^ e : ℤ)) 27
      rw [koopman_half_eq_scaled 4 41 54 ho hi _ f1 (fun _ => rfl)]
      have hm : uStepInt (3 ^ 4) 41 54 f1 z.val.val = uStepInt (3 ^ 4) 41 54 f1 (z.val.val % 9) := by
        have h := uStepInt_mod_eq (3 ^ 4) 9 41 54 (by decide) f1 z.val.val
        have he : ∀ r, uStepInt (3 ^ 4) 41 54 f1 r = uStepInt (3 ^ 4) 41 54 (fun x => f1 (x % (3 * 9))) r := fun r =>
          Finset.sum_congr rfl fun _ _ => by dsimp only [f1, vecLookup]; congr 2; exact (Nat.mod_mod_of_dvd _ (by decide)).symm
        rw [he, he]; exact h
      have hchk : (List.range 9).all (fun k => uStepExp (3 ^ 4) 41 54 m4Exps1 27 k == m4Xs2.getD k 0) = true := by decide
      rw [hm, ← uStepExp_eq _ _ _ (by decide) _ _ _ (by decide) (by decide),
        beq_iff_eq.mp (List.all_eq_true.mp hchk (z.val.val % 9) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))]; rfl
    dsimp only [uDiff]; rw [show (4 - 1 : ℕ) = 3 from rfl, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_one]
    rw [hstep1, hdiv, hdiv, hstep2, hdiv]; dsimp only
    rw [koopman_half_eq_scaled 4 41 54 ho hi _ (vecLookup m4Xs2 9) (fun _ => rfl),
      koopman_half_eq_scaled 4 41 54 ho hi _ (vecLookup m4Xs2 9) (fun _ => rfl),
      show ((1 : (ZMod (3 ^ 4))ˣ).val.val) = 1 by decide, show ((twoUnit 3 4 (by decide)).val.val) = 2 by decide,
      ← uStepFast_eq _ _ _ (by decide), ← uStepFast_eq _ _ _ (by decide),
      show uStepFast (3 ^ 4) 41 54 (vecLookup m4Xs2 9) 1 = 778333268293408540755529796991987102629649805344 by decide,
      show uStepFast (3 ^ 4) 41 54 (vecLookup m4Xs2 9) 2 = 195595756328851839390349633964478882615457767432 by decide]; norm_num

end

end CollatzAnalytic.SyracuseOrbitRayleighAndTransientNilpotencyBase

/- APAF Bioinformatics | SyracuseOrbitRayleighAndTransientNilpotencyBase.lean | Approved | 2026-12-29 -/
